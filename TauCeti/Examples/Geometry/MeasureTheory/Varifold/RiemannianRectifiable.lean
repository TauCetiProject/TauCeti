/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Rectifiable.Immersion
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Checks for rectifiable and integral varifolds on a Riemannian manifold

* *Countable sets.* For `k ≥ 1` the varifold of a countable set is zero
  (`rectifiableVarifold_eq_zero_of_countable`).
* *Dirac varifolds.* For `k ≥ 1` the Dirac varifold `δ_{(x, P)}` is not rectifiable
  (`not_isRectifiable_dirac`).
* *Fractional multiplicity.* If `S` is not a null set, `v(S, 1/2)` is rectifiable and not integral
  (`isRectifiable_and_not_isIntegerRectifiable_inv_two`).
* *The whole manifold.* For `k = dim M` the varifold of the identity of `M`, for the Riemannian
  volume, is `v(M, 1)` (`immersionMeasure_id_eq_rectifiableVarifold`).
-/

open Bundle Function MeasureTheory Measure Module Set TauCeti TauCeti.grassmannBundle
open scoped ENNReal Manifold

public section

namespace TauCeti.Examples.RiemannianVarifoldRectifiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {k : ℕ} {S : Set M}

omit [SecondCountableTopology M] [ChartedSpace H M] in
private theorem measure_countable (hk : k ≠ 0) (hS : S.Countable) : (μHE[k] : Measure M) S = 0 := by
  rw [euclideanHausdorffMeasure_eq_zero_iff]
  have := nullSingletonClass_hausdorff M (d := (k : ℝ)) (by positivity)
  exact hS.measure_zero _

section Continuous

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Countable sets have zero varifold** in positive dimension. -/
theorem rectifiableVarifold_eq_zero_of_countable (hk : k ≠ 0) (hS : S.Countable) (θ : M → ℝ≥0∞) :
    rectifiableVarifold I k S θ = 0 :=
  rectifiableVarifold_eq_zero_of_null (measure_countable hk hS)

/-- **Dirac varifolds are not rectifiable** in positive dimension. -/
theorem not_isRectifiable_dirac (hk : k ≠ 0)
    (p : grassmannBundle E (TangentSpace I : M → Type _) k) :
    ¬ IsRectifiable (Measure.dirac p) := by
  intro h
  have h0 := h.weight_absolutelyContinuous (measure_countable hk (countable_singleton (proj p)))
  simp [weight_dirac] at h0

/-- **The varifold `v(S, 1/2)` is rectifiable and not integral**, unless `S` is a null set. -/
theorem isRectifiable_and_not_isIntegerRectifiable_inv_two (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) (h0 : (μHE[k] : Measure M) S ≠ 0) :
    IsRectifiable (rectifiableVarifold I k S fun _ ↦ 2⁻¹) ∧
      ¬ IsIntegerRectifiable (rectifiableVarifold I k S fun _ ↦ 2⁻¹) := by
  refine ⟨isRectifiable_rectifiableVarifold hS hSm aemeasurable_const, ?_⟩
  rw [isIntegerRectifiable_rectifiableVarifold_iff hS hSm aemeasurable_const]
  refine fun h ↦ h0 (measure_eq_zero_iff_ae_notMem.2 (h.mono fun x hx hxS ↦ ?_))
  obtain ⟨n, hn⟩ := hx hxS
  have hn' : (1 : ℝ≥0∞) = 2 * n := by
    rw [← hn]
    simp [ENNReal.mul_inv_cancel]
  have h2 : 1 = 2 * n := by exact_mod_cast hn'
  omega

end Continuous

/-- **The whole manifold.** The varifold of the identity of `M`, for the Riemannian volume, is
`v(M, 1)`, whose planes are the tangent spaces of `M`. -/
theorem immersionMeasure_id_eq_rectifiableVarifold
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hi : ∀ x : M, Injective (mfderiv I I (id : M → M) x)) :
    immersionMeasure I I hi (riemannianVolume I M) 1 =
      rectifiableVarifold I (finrank ℝ E) univ 1 := by
  rw [immersionMeasure_riemannianVolume_eq_rectifiableVarifold_of_injective hi contMDiff_id
    (fun x v w ↦ by rw [mfderiv_id]; rfl) 1 injective_id, range_id, Nat.cast_one]
  rfl

end TauCeti.Examples.RiemannianVarifoldRectifiable
