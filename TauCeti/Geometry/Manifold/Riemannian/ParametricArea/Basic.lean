/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Convex.Measure

/-!
# Parametric area and Dirichlet energy

The parametric area of a map from a finite-dimensional Euclidean domain is the integral
of the Riemannian Jacobian. Its Dirichlet energy density is half the squared Frobenius
norm of its manifold derivative. In dimension two area is at most energy.

The area of a piecewise map splits across a measurable set with null frontier
(`parametricAreaOn_piecewise_of_null_frontier`). A bound on the derivative in one
unit direction and a uniform bound on all unit directions give a directional area
estimate (`parametricAreaOn_le_mul_volume_of_directional_bound`).

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped Bundle ENNReal InnerProductSpace Manifold NNReal Topology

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

/-- Cutting a parameter set along a measurable set with null frontier gives the sum of the
areas of the corresponding branches of the piecewise map. -/
theorem parametricAreaOn_piecewise_of_null_frontier {t : Set F} (ht : MeasurableSet t)
    (hnull : volume (frontier t) = 0) [∀ x, Decidable (x ∈ t)] (f g : F → M) (s : Set F) :
    parametricAreaOn I (t.piecewise f g) s =
      parametricAreaOn I f (t ∩ s) + parametricAreaOn I g (tᶜ ∩ s) := by
  let b := stdOrthonormalBasis ℝ F
  let d (u : F → M) (x : F) :=
    ENNReal.ofReal (LinearMap.normDet (U := F) (mfderiv 𝓘(ℝ, F) I u x).toLinearMap)
  have hd_congr {u w : F → M} {x : F} (h : u =ᶠ[𝓝 x] w) : d u x = d w x := by
    simpa only [d, riemannianJacobian_eq_normDet b] using
      congrArg ENNReal.ofReal (riemannianJacobian_congr_of_eventuallyEq b.toBasis h)
  have hd : d (t.piecewise f g) =ᵐ[volume] t.piecewise (d f) (d g) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    rw [compl_frontier_eq_union_interior] at hx
    rcases hx with hx | hx
    · have heq : t.piecewise f g =ᶠ[𝓝 x] f := by
        filter_upwards [isOpen_interior.mem_nhds hx] with y hy
        exact piecewise_eq_of_mem _ _ _ (interior_subset hy)
      rw [piecewise_eq_of_mem _ _ _ (interior_subset hx)]
      exact hd_congr heq
    · have heq : t.piecewise f g =ᶠ[𝓝 x] g := by
        filter_upwards [isOpen_interior.mem_nhds hx] with y hy
        exact piecewise_eq_of_notMem _ _ _ (interior_subset hy)
      rw [piecewise_eq_of_notMem _ _ _ (interior_subset hx)]
      exact hd_congr heq
  simp only [parametricAreaOn_eq_lintegral (stdOrthonormalBasis ℝ F), riemannianJacobian_eq_normDet]
  trans ∫⁻ x in s, t.piecewise (d f) (d g) x
  · apply lintegral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_le_self (s := s)) hd] with x hx
    exact hx
  · rw [lintegral_piecewise ht.nullMeasurableSet,
      Measure.restrict_restrict ht, Measure.restrict_restrict ht.compl]

/-- Cutting the parameter set along a sphere gives the areas of the two piecewise branches. -/
theorem parametricAreaOn_piecewise_closedBall (c : F) (r : ℝ)
    [∀ x, Decidable (x ∈ closedBall c r)] (f g : F → M) (s : Set F) :
    parametricAreaOn I ((closedBall c r).piecewise f g) s =
      parametricAreaOn I f (closedBall c r ∩ s) +
        parametricAreaOn I g ((closedBall c r)ᶜ ∩ s) :=
  parametricAreaOn_piecewise_of_null_frontier measurableSet_closedBall
    ((convex_closedBall c r).addHaar_frontier volume) f g s

/-- Pointwise bounds for a unit-direction derivative and the full derivative bound the
area by the directional bound times the full bound to the power of the remaining
dimension, multiplied by the volume of the parameter set. -/
theorem parametricAreaOn_le_mul_volume_of_directional_bound
    {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ F) (f : F → M) {s : Set F} (hs : MeasurableSet s)
    {A B : ℝ≥0} (hf : ∀ x ∈ s, ∃ v : F, ‖v‖ = 1 ∧
      ‖mfderiv 𝓘(ℝ, F) I f x v‖ ≤ (A : ℝ) ∧
      ∀ w : F, ‖w‖ = 1 → ‖mfderiv 𝓘(ℝ, F) I f x w‖ ≤ (B : ℝ)) :
    parametricAreaOn I f s ≤ (A : ℝ≥0∞) * (B : ℝ≥0∞) ^ n * volume s := by
  have hdim : Module.finrank ℝ F = n + 1 := by simpa using Module.finrank_eq_card_basis b.toBasis
  simp only [parametricAreaOn_eq_lintegral b, riemannianJacobian_eq_normDet]
  calc
    _ ≤ ∫⁻ _ in s, (A : ℝ≥0∞) * (B : ℝ≥0∞) ^ n := by
      refine setLIntegral_mono' hs fun x hx ↦ ?_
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

end
