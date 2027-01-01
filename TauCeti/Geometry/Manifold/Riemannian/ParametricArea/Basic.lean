/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# Parametric area and Dirichlet energy

The parametric area of a map from a finite-dimensional Euclidean domain is the integral
of the Riemannian Jacobian. Its Dirichlet energy density is half the squared Frobenius
norm of its manifold derivative. In dimension two area is at most energy.
For a.e. measurable energy density and finite area, equality holds exactly when the two
densities agree almost everywhere. They agree at a point exactly when the derivative columns
there are orthogonal and of equal length, so for a `C¹` map of finite energy equality forces this
almost everywhere. Area only depends on the germs of the map at almost every point of
the carrier, vanishes for constant maps, and is invariant under linear changes of parameters.
If the parametrization is differentiable almost everywhere on the carrier and the outer map is
differentiable with differential norm at most `C` at the corresponding image points, the area
of the composite is at most `C ^ dim F` times the original area.
The estimate `parametricAreaOn_le_mul_volume_of_directional_bound` bounds area in domain
dimension `n + 1` by a directional bound times a uniform bound to the power `n` times volume.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open Filter Function
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable (I) in
/-- Half the squared Frobenius norm of the derivative in the target metric. -/
def mapDirichletEnergyDensity (f : F → M) (x : F) : ℝ :=
  UnitarilyInvariantSeminorm.frobenius ℝ F (TangentSpace I (f x))
    (mfderiv 𝓘(ℝ, F) I f x).toLinearMap ^ 2 / 2

/-- The Dirichlet energy density is half the sum of squared derivative lengths in
any orthonormal basis of the source. -/
theorem mapDirichletEnergyDensity_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ F) (f : F → M) (x : F) :
    mapDirichletEnergyDensity I f x = (∑ i, ‖mfderiv 𝓘(ℝ, F) I f x (b i)‖ ^ 2) / 2 := by
  let D : F →L[ℝ] TangentSpace I (f x) := mfderiv 𝓘(ℝ, F) I f x
  exact congrArg (fun a : ℝ ↦ a / 2)
    (UnitarilyInvariantSeminorm.sq_frobenius_apply b D.toLinearMap)

/-- The Dirichlet energy density is nonnegative. -/
theorem mapDirichletEnergyDensity_nonneg (f : F → M) (x : F) :
    0 ≤ mapDirichletEnergyDensity I f x := by
  unfold mapDirichletEnergyDensity
  positivity

/-- On a two-dimensional domain the Riemannian Jacobian is bounded by the
Dirichlet energy density. -/
theorem riemannianJacobian_le_mapDirichletEnergyDensity
    (b : OrthonormalBasis (Fin 2) ℝ F) (f : F → M) (x : F) :
    riemannianJacobian (I := I) b.toBasis f x ≤ mapDirichletEnergyDensity I f x := by
  rw [riemannianJacobian_eq_normDet, mapDirichletEnergyDensity_eq_sum b, Fin.sum_univ_two]
  calc
    _ ≤ ∏ i, ‖(mfderiv 𝓘(ℝ, F) I f x).toLinearMap (b i)‖ :=
      LinearMap.normDet_le_prod_norm _ b
    _ ≤ _ := by
      rw [Fin.prod_univ_two]
      simp only [ContinuousLinearMap.coe_coe]
      nlinarith [sq_nonneg (‖mfderiv 𝓘(ℝ, F) I f x (b 0)‖ - ‖mfderiv 𝓘(ℝ, F) I f x (b 1)‖)]

/-- On a two-dimensional domain the squared Riemannian Jacobian is the Gram determinant
`|D b₀|² |D b₁|² − ⟪D b₀, D b₁⟫²` of the derivative columns in an orthonormal basis `b₀, b₁`. -/
theorem riemannianJacobian_sq_eq_norm_sq_mul_norm_sq_sub_inner_sq
    (b : OrthonormalBasis (Fin 2) ℝ F) (f : F → M) (x : F) :
    riemannianJacobian (I := I) b.toBasis f x ^ 2 =
      ‖mfderiv 𝓘(ℝ, F) I f x (b 0)‖ ^ 2 * ‖mfderiv 𝓘(ℝ, F) I f x (b 1)‖ ^ 2 -
        ⟪mfderiv 𝓘(ℝ, F) I f x (b 0), mfderiv 𝓘(ℝ, F) I f x (b 1)⟫_ℝ ^ 2 := by
  let D : F →L[ℝ] TangentSpace I (f x) := mfderiv 𝓘(ℝ, F) I f x
  let u := D (b 0)
  let v := D (b 1)
  have hpair : (fun i : Fin 2 ↦ D (b i)) = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  have hJ : riemannianJacobian (I := I) b.toBasis f x ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [riemannianJacobian_eq_normDet]
    calc
      D.toLinearMap.normDet ^ 2 = (Matrix.gram ℝ ![u, v]).det := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe, hpair] using
          D.toLinearMap.normDet_sq_eq_det_gram b
      _ = _ := by
        rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact hJ

/-- Equality of Jacobian and energy in dimension two says that the derivative columns
are orthogonal and have equal length. This includes the zero derivative. -/
theorem riemannianJacobian_eq_mapDirichletEnergyDensity_iff
    (b : OrthonormalBasis (Fin 2) ℝ F) (f : F → M) (x : F) :
    riemannianJacobian (I := I) b.toBasis f x = mapDirichletEnergyDensity I f x ↔
      ⟪mfderiv 𝓘(ℝ, F) I f x (b 0), mfderiv 𝓘(ℝ, F) I f x (b 1)⟫_ℝ = 0 ∧
        ‖mfderiv 𝓘(ℝ, F) I f x (b 0)‖ = ‖mfderiv 𝓘(ℝ, F) I f x (b 1)‖ := by
  let D : F →L[ℝ] TangentSpace I (f x) := mfderiv 𝓘(ℝ, F) I f x
  let u := D (b 0)
  let v := D (b 1)
  have hJ : riemannianJacobian (I := I) b.toBasis f x ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 :=
    riemannianJacobian_sq_eq_norm_sq_mul_norm_sq_sub_inner_sq b f x
  have hE : mapDirichletEnergyDensity I f x = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
    rw [mapDirichletEnergyDensity_eq_sum b, Fin.sum_univ_two]
    rfl
  constructor
  · intro h
    rw [h, hE] at hJ
    have hsum : (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 + 4 * ⟪u, v⟫_ℝ ^ 2 = 0 := by
      nlinarith only [hJ]
    have horth : ⟪u, v⟫_ℝ = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (by
      nlinarith only [hsum, sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2), sq_nonneg (⟪u, v⟫_ℝ)])
    have hlength : ‖u‖ ^ 2 = ‖v‖ ^ 2 := sub_eq_zero.mp
      ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (by rw [horth] at hsum; simpa using hsum))
    exact ⟨horth, (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp hlength⟩
  · rintro ⟨horth, hlength⟩
    have horth' : ⟪u, v⟫_ℝ = 0 := horth
    have hlength' : ‖u‖ = ‖v‖ := hlength
    apply (sq_eq_sq₀ (riemannianJacobian_nonneg b.toBasis f x)
      (mapDirichletEnergyDensity_nonneg f x)).mp
    rw [hJ, hE, horth', hlength']
    ring

variable [MeasurableSpace F] [BorelSpace F]

variable (I) in
/-- The parametric Riemannian area is the integral of the Jacobian over the given carrier. -/
def parametricAreaOn (f : F → M) (s : Set F) : ℝ≥0∞ :=
  ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) (stdOrthonormalBasis ℝ F).toBasis f x)

open Classical in
/-- Parametric area can be read in any orthonormal basis of the source. -/
theorem parametricAreaOn_eq_lintegral {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ F) (f : F → M) (s : Set F) :
    parametricAreaOn I f s =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) := by
  unfold parametricAreaOn
  simp only [riemannianJacobian_eq_normDet]

open Classical in
omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Parametric area in a chosen target metric is the integral of its Jacobian in any
orthonormal basis of the source. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.parametricAreaOn_eq_lintegral
    [IsManifold I 1 M] {κ : Type*} [Fintype κ] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (b : OrthonormalBasis κ ℝ F) (f : F → M) (s : Set F) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
     parametricAreaOn I f s) =
      ∫⁻ x in s, (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
        ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact TauCeti.parametricAreaOn_eq_lintegral (I := I) b f s

/-- Suppose that almost everywhere on `s`, `f` is differentiable and `g` is differentiable at
`f x` with differential norm at most `C`. Then the composite area is at most `C ^ dim F` times
the original area. This extends the planar integration step in
[`m67PostcomposeDisk_area_le`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/RicciFlow/Extinction/Width/Transport/Event/Geometry.lean#L60)
to arbitrary dimension. -/
theorem _root_.Filter.Eventually.parametricAreaOn_postcomp_le {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
    {f : F → M} {g : M → N} {s : Set F} {C : ℝ≥0}
    (h : ∀ᵐ x ∂volume.restrict s, MDifferentiableAt 𝓘(ℝ, F) I f x ∧
      MDifferentiableAt I J g (f x) ∧ ‖mfderiv I J g (f x)‖ ≤ (C : ℝ)) :
    parametricAreaOn J (g ∘ f) s ≤
      (C : ℝ≥0∞) ^ Module.finrank ℝ F * parametricAreaOn I f s := by
  classical
  let b := stdOrthonormalBasis ℝ F
  -- Match the classical `DecidableEq` fixed by `parametricAreaOn_eq_lintegral`.
  let : DecidableEq (Fin (Module.finrank ℝ F)) := Classical.decEq _
  have hpow : ENNReal.ofReal ((C : ℝ) ^ Module.finrank ℝ F) =
      (C : ℝ≥0∞) ^ Module.finrank ℝ F := by
    rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [parametricAreaOn_eq_lintegral b, parametricAreaOn_eq_lintegral b, ← hpow,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg C) _)]
  exact ENNReal.ofReal_le_ofReal (b.toBasis.riemannianJacobian_postcomp_le hx.1 hx.2.1 hx.2.2)

/-- Parametric area is monotone under inclusion of its carrier sets. -/
theorem parametricAreaOn_mono (f : F → M) {s t : Set F} (hst : s ⊆ t) :
    parametricAreaOn I f s ≤ parametricAreaOn I f t :=
  lintegral_mono_set hst

/-- Parametric area vanishes on the empty carrier. -/
@[simp] theorem parametricAreaOn_empty (f : F → M) : parametricAreaOn I f ∅ = 0 :=
  setLIntegral_empty _

/-- Parametric area adds over disjoint carrier pieces when the second piece is measurable. -/
theorem parametricAreaOn_union (f : F → M) {s t : Set F} (ht : MeasurableSet t)
    (hst : Disjoint s t) :
    parametricAreaOn I f (s ∪ t) = parametricAreaOn I f s + parametricAreaOn I f t :=
  lintegral_union ht hst

/-- Parametric area is subadditive over carrier sets. -/
theorem parametricAreaOn_union_le (f : F → M) (s t : Set F) :
    parametricAreaOn I f (s ∪ t) ≤ parametricAreaOn I f s + parametricAreaOn I f t :=
  lintegral_union_le _ _ _

/-- Parametric area only depends on the germs of the map at almost every point of the carrier. -/
theorem parametricAreaOn_congr_ae {f g : F → M} {s : Set F}
    (h : ∀ᵐ x ∂volume.restrict s, f =ᶠ[nhds x] g) :
    parametricAreaOn I f s = parametricAreaOn I g s :=
  lintegral_congr_ae (h.mono fun _ hx ↦ congrArg ENNReal.ofReal (hx.riemannianJacobian_eq _))

/-- A constant map has zero parametric area, on a source of positive dimension. -/
@[simp] theorem parametricAreaOn_const [Nontrivial F] (p : M) (s : Set F) :
    parametricAreaOn I (fun _ : F ↦ p) s = 0 := by
  have : Nonempty (Fin (Module.finrank ℝ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hJ (x : F) :
      riemannianJacobian (I := I) (stdOrthonormalBasis ℝ F).toBasis (fun _ : F ↦ p) x = 0 :=
    riemannianJacobian_eq_zero_of_mfderiv_eq_zero _ mfderiv_const
  simp [parametricAreaOn, hJ]

/-- Parametric area is invariant under a continuous linear equivalence of parameter spaces
when the carrier is pulled back along the equivalence. -/
theorem parametricAreaOn_comp_continuousLinearEquiv {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] (A : G ≃L[ℝ] F) (f : F → M) (s : Set F) :
    parametricAreaOn I (f ∘ A) (A ⁻¹' s) = parametricAreaOn I f s := by
  classical
  let e := (stdOrthonormalBasis ℝ F).reindex (finCongr A.toLinearEquiv.finrank_eq.symm)
  let b := e.toBasis
  let d := (stdOrthonormalBasis ℝ G).toBasis
  let c := b.map A.symm.toLinearEquiv
  have hcb : c.map A.toLinearEquiv = b := by
    ext i
    simp [c, Module.Basis.map_apply]
  have hJ (x : G) :
      riemannianJacobian (I := I) c (f ∘ A) x = riemannianJacobian (I := I) b f (A x) := by
    by_cases hf : MDifferentiableAt 𝓘(ℝ, F) I f (A x)
    · rw [riemannianJacobian_comp_continuousLinearEquiv A c hf, hcb]
    · -- Both differentials vanish, since `f = (f ∘ A) ∘ A.symm` is not differentiable at `A x`.
      have hfA : ¬MDifferentiableAt 𝓘(ℝ, G) I (f ∘ A) x := fun h ↦ hf <| by
        have h' : MDifferentiableAt 𝓘(ℝ, G) I (f ∘ A) (A.symm (A x)) := by
          rwa [A.symm_apply_apply]
        simpa [Function.comp_def] using h'.comp (A x) A.symm.differentiableAt.mdifferentiableAt
      rcases isEmpty_or_nonempty (Fin (Module.finrank ℝ G)) with hF | hF
      · simp [riemannianJacobian_eq_sqrt_det_gram]
      · rw [riemannianJacobian_eq_zero_of_not_mdifferentiableAt c hfA,
          riemannianJacobian_eq_zero_of_not_mdifferentiableAt b hf]
  have hpres : MeasurePreserving A c.addHaar b.addHaar :=
    ⟨A.continuous.measurable, by rw [Module.Basis.map_addHaar, hcb]⟩
  have hvol : (volume : Measure G) = d.addHaar := (stdOrthonormalBasis ℝ G).addHaar_eq_volume.symm
  calc parametricAreaOn I (f ∘ A) (A ⁻¹' s)
      = ∫⁻ x in A ⁻¹' s, ENNReal.ofReal (riemannianJacobian (I := I) d (f ∘ A) x) * 1
          ∂d.addHaar := by
        simp only [parametricAreaOn, mul_one, ← hvol, d]
    _ = ∫⁻ x in A ⁻¹' s, ENNReal.ofReal (riemannianJacobian (I := I) c (f ∘ A) x) * 1
          ∂c.addHaar :=
        setLIntegral_riemannianJacobian_changeBasis d c _ _ _
    _ = ∫⁻ y in s, ENNReal.ofReal (riemannianJacobian (I := I) b f y) ∂b.addHaar := by
        simp only [mul_one, hJ]
        exact hpres.setLIntegral_comp_preimage_emb A.toHomeomorph.measurableEmbedding
          (fun y ↦ ENNReal.ofReal (riemannianJacobian (I := I) b f y)) s
    _ = parametricAreaOn I f s := by
        rw [parametricAreaOn_eq_lintegral e f s, e.addHaar_eq_volume]
        simp only [b, riemannianJacobian_eq_normDet]

/-- Parametric area is invariant under dilation of the parameters: precomposing with `x ↦ c • x`
for `c ≠ 0` and pulling the carrier back along it gives the same area. -/
theorem parametricAreaOn_comp_smul {c : ℝ} (hc : c ≠ 0) (f : F → M) (s : Set F) :
    parametricAreaOn I (fun x ↦ f (c • x)) ((c • ·) ⁻¹' s) = parametricAreaOn I f s :=
  parametricAreaOn_comp_continuousLinearEquiv (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)) f s

/-- Pointwise bounds for a unit-direction derivative and the full derivative bound the
area by the directional bound times the full bound to the power of the remaining
dimension, multiplied by the volume of the parameter set. -/
theorem parametricAreaOn_le_mul_volume_of_directional_bound
    {n : ℕ} (hdim : Module.finrank ℝ F = n + 1) (f : F → M) {s : Set F}
    {A B : ℝ≥0} (hf : ∀ x ∈ s, ∃ v : F, ‖v‖ = 1 ∧
      ‖mfderiv 𝓘(ℝ, F) I f x v‖ ≤ (A : ℝ) ∧
      ∀ w : F, ‖w‖ = 1 → ‖mfderiv 𝓘(ℝ, F) I f x w‖ ≤ (B : ℝ)) :
    parametricAreaOn I f s ≤ (A : ℝ≥0∞) * (B : ℝ≥0∞) ^ n * volume s := by
  let b := (stdOrthonormalBasis ℝ F).reindex (finCongr hdim)
  simp only [parametricAreaOn_eq_lintegral b, riemannianJacobian_eq_normDet]
  calc
    _ ≤ ∫⁻ _ in s, (A : ℝ≥0∞) * (B : ℝ≥0∞) ^ n := by
      refine setLIntegral_mono measurable_const fun x hx ↦ ?_
      obtain ⟨v, hv, hA, hB⟩ := hf x hx
      let D : F →ₗ[ℝ] TangentSpace I (f x) := (mfderiv 𝓘(ℝ, F) I f x).toLinearMap
      have hD : D.normDet ≤ (A : ℝ) * (B : ℝ) ^ n :=
        (D.normDet_le_norm_apply_mul_of_norm_eq_one hdim hv hB).trans
          (mul_le_mul_of_nonneg_right hA (pow_nonneg B.coe_nonneg _))
      simpa [ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_pow B.coe_nonneg] using
        ENNReal.ofReal_le_ofReal hD
    _ = _ := by simp

variable (I) in
/-- The Dirichlet energy of a manifold-valued map over its parameter set. -/
def mapDirichletEnergyOn (f : F → M) (s : Set F) : ℝ≥0∞ :=
  ∫⁻ x in s, ENNReal.ofReal (mapDirichletEnergyDensity I f x)

/-- The energy over a parameter set is the integral of its pointwise density. -/
theorem mapDirichletEnergyOn_eq_lintegral (f : F → M) (s : Set F) :
    mapDirichletEnergyOn I f s = ∫⁻ x in s, ENNReal.ofReal (mapDirichletEnergyDensity I f x) :=
  (rfl)

/-- The real Dirichlet energy is the integral of the density where it is integrable. -/
theorem mapDirichletEnergyOn_toReal_eq_integral {f : F → M} {s : Set F}
    (h : IntegrableOn (mapDirichletEnergyDensity I f) s) :
    (mapDirichletEnergyOn I f s).toReal = ∫ x in s, mapDirichletEnergyDensity I f x := by
  have hnonneg := mapDirichletEnergyDensity_nonneg (I := I) f
  rw [mapDirichletEnergyOn_eq_lintegral,
    ← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

/-- Dirichlet energy is monotone under inclusion of its carrier sets. -/
theorem mapDirichletEnergyOn_mono (f : F → M) {s t : Set F} (hst : s ⊆ t) :
    mapDirichletEnergyOn I f s ≤ mapDirichletEnergyOn I f t :=
  lintegral_mono_set hst

/-- Dirichlet energy vanishes on the empty carrier. -/
@[simp] theorem mapDirichletEnergyOn_empty (f : F → M) : mapDirichletEnergyOn I f ∅ = 0 :=
  setLIntegral_empty _

/-- Dirichlet energy adds over disjoint carrier pieces when the second piece is measurable. -/
theorem mapDirichletEnergyOn_union (f : F → M) {s t : Set F} (ht : MeasurableSet t)
    (hst : Disjoint s t) :
    mapDirichletEnergyOn I f (s ∪ t) = mapDirichletEnergyOn I f s + mapDirichletEnergyOn I f t :=
  lintegral_union ht hst

/-- The parametric area of a map from a two-dimensional domain is at most
its Dirichlet energy on the same carrier. -/
theorem parametricAreaOn_le_mapDirichletEnergyOn
    (b : OrthonormalBasis (Fin 2) ℝ F) (f : F → M) (s : Set F) :
    parametricAreaOn I f s ≤ mapDirichletEnergyOn I f s := by
  rw [parametricAreaOn_eq_lintegral b, mapDirichletEnergyOn]
  exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
    (by simpa only [riemannianJacobian_eq_normDet] using
      riemannianJacobian_le_mapDirichletEnergyDensity b f x)

/-- If the derivative columns are orthogonal and have equal length almost everywhere,
the total area equals the total Dirichlet energy. -/
theorem parametricAreaOn_eq_mapDirichletEnergyOn_of_ae
    (b : OrthonormalBasis (Fin 2) ℝ F) (f : F → M) (s : Set F)
    (h : ∀ᵐ x ∂volume.restrict s,
      ⟪mfderiv 𝓘(ℝ, F) I f x (b 0), mfderiv 𝓘(ℝ, F) I f x (b 1)⟫_ℝ = 0 ∧
        ‖mfderiv 𝓘(ℝ, F) I f x (b 0)‖ = ‖mfderiv 𝓘(ℝ, F) I f x (b 1)‖) :
    parametricAreaOn I f s = mapDirichletEnergyOn I f s := by
  rw [parametricAreaOn_eq_lintegral b, mapDirichletEnergyOn_eq_lintegral]
  exact lintegral_congr_ae (h.mono fun x hx ↦ congrArg ENNReal.ofReal
    (by simpa only [riemannianJacobian_eq_normDet] using
      (riemannianJacobian_eq_mapDirichletEnergyDensity_iff b f x).2 hx))

/-- In dimension two, for a.e. measurable energy density, area equals energy precisely
when area is infinite or the Jacobian equals the energy density almost everywhere. -/
theorem _root_.AEMeasurable.parametricAreaOn_eq_mapDirichletEnergyOn_iff_eq_top_or_ae_eq
    {f : F → M} {s : Set F}
    (hm : AEMeasurable (mapDirichletEnergyDensity I f) (volume.restrict s))
    (b : OrthonormalBasis (Fin 2) ℝ F) :
    parametricAreaOn I f s = mapDirichletEnergyOn I f s ↔
      parametricAreaOn I f s = ⊤ ∨ ∀ᵐ z ∂volume.restrict s,
        riemannianJacobian (I := I) b.toBasis f z = mapDirichletEnergyDensity I f z := by
  by_cases ha : parametricAreaOn I f s = ⊤
  · have hle := parametricAreaOn_le_mapDirichletEnergyOn (I := I) b f s
    rw [ha] at hle
    simp [ha, top_unique hle]
  rw [or_iff_right ha]
  -- Use the same choice of decidable equality as in the area integral.
  let : DecidableEq (Fin 2) := Classical.decEq _
  have hle : (fun z ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f z))
      ≤ᵐ[volume.restrict s] fun z ↦ ENNReal.ofReal (mapDirichletEnergyDensity I f z) :=
    Eventually.of_forall fun z ↦ ENNReal.ofReal_le_ofReal
      (by simpa only [riemannianJacobian_eq_normDet] using
        riemannianJacobian_le_mapDirichletEnergyDensity (I := I) b f z)
  rw [parametricAreaOn_eq_lintegral b, mapDirichletEnergyOn_eq_lintegral]
  rw [parametricAreaOn_eq_lintegral b] at ha
  rw [lintegral_eq_iff_ae_eq_of_ae_le ha hm.ennreal_ofReal hle]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  simpa only [riemannianJacobian_eq_normDet] using
    (ENNReal.ofReal_eq_ofReal_iff (riemannianJacobian_nonneg (I := I) b.toBasis f z)
      (mapDirichletEnergyDensity_nonneg (I := I) f z))

/-- **Equality of area and finite energy forces weak conformality.** Let `f` be `C¹` on an open
set `U` of a two-dimensional domain, into a manifold with a continuous Riemannian metric. If the
energy of `f` on a subset `s ⊆ U` is finite and equal to its area there, then almost everywhere
on `s` the derivative columns in any orthonormal basis are orthogonal and have equal length.
The converse, with no hypotheses, is
`TauCeti.parametricAreaOn_eq_mapDirichletEnergyOn_of_ae`. -/
theorem ae_inner_eq_zero_and_norm_eq_of_parametricAreaOn_eq [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (b : OrthonormalBasis (Fin 2) ℝ F) {f : F → M} {U s : Set F} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, F) I 1 f U) (hsU : s ⊆ U) (hE : mapDirichletEnergyOn I f s ≠ ⊤)
    (hA : parametricAreaOn I f s = mapDirichletEnergyOn I f s) :
    ∀ᵐ x ∂volume.restrict s,
      ⟪mfderiv 𝓘(ℝ, F) I f x (b 0), mfderiv 𝓘(ℝ, F) I f x (b 1)⟫_ℝ = 0 ∧
        ‖mfderiv 𝓘(ℝ, F) I f x (b 0)‖ = ‖mfderiv 𝓘(ℝ, F) I f x (b 1)‖ := by
  -- The energy density is continuous on `U`, hence almost everywhere measurable on `U ⊇ s`.
  have hcont : ContinuousOn (mapDirichletEnergyDensity I f) U := by
    have h0 := hf.continuousOn_norm_mfderiv le_rfl hU (b 0)
    have h1 := hf.continuousOn_norm_mfderiv le_rfl hU (b 1)
    exact (((h0.pow 2).add (h1.pow 2)).div_const 2).congr fun x _ ↦ by
      simp [mapDirichletEnergyDensity_eq_sum b, Fin.sum_univ_two]
  have hmeas : AEMeasurable (mapDirichletEnergyDensity I f) (volume.restrict s) :=
    (hcont.aemeasurable hU.measurableSet).mono_measure (Measure.restrict_mono hsU le_rfl)
  have hae := (hmeas.parametricAreaOn_eq_mapDirichletEnergyOn_iff_eq_top_or_ae_eq b).1 hA
  filter_upwards [hae.resolve_left (hA.trans_ne hE)] with x hx
  exact (riemannianJacobian_eq_mapDirichletEnergyDensity_iff b f x).1 hx

end TauCeti

end
