/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Gram
import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Parametric area and Dirichlet energy

The parametric area of a map from a finite-dimensional Euclidean domain is the integral
of the Riemannian Jacobian. Its Dirichlet energy density is half the squared Frobenius
norm of its manifold derivative. In dimension two area is at most energy.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Bundle ENNReal InnerProductSpace Manifold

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

variable (I) in
/-- The Dirichlet energy of a manifold-valued map over its parameter set. -/
def mapDirichletEnergyOn (f : F → M) (s : Set F) : ℝ≥0∞ :=
  ∫⁻ x in s, ENNReal.ofReal (mapDirichletEnergyDensity I f x)

/-- The energy over a parameter set is the integral of its pointwise density. -/
theorem mapDirichletEnergyOn_eq_lintegral (f : F → M) (s : Set F) :
    mapDirichletEnergyOn I f s = ∫⁻ x in s, ENNReal.ofReal (mapDirichletEnergyDensity I f x) :=
  (rfl)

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

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti
open scoped ContDiff

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- For an explicitly supplied target metric `g`, the Jacobian of a parametrization is the
square root of the determinant of the matrix of `g`-pairings of the images of the basis vectors
under the differential. -/
theorem riemannianJacobian_eq_sqrt_det_inner {n : ℕ∞ω} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (b : Module.Basis ι ℝ F) (f : F → M) (x : F) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
     riemannianJacobian (I := I) b f x) =
      Real.sqrt (Matrix.of fun i j ↦
        g.inner (f x) (mfderiv 𝓘(ℝ, F) I f x (b i)) (mfderiv 𝓘(ℝ, F) I f x (b j))).det := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let v (i : ι) := mfderiv 𝓘(ℝ, F) I f x (b i)
  exact (riemannianJacobian_eq_sqrt_det_gram (I := I) b f x).trans
    (congrArg (fun A : Matrix ι ι ℝ ↦ Real.sqrt A.det) (g.gram_eq_matrix_inner (f x) v))

end Bundle.ContMDiffRiemannianMetric

end
