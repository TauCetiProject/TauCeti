/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
public import TauCeti.MeasureTheory.Measure.DyadicLevel
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition

/-!
# Predictable adjoints on finite dyadic levels

On a finite window of a filtration with dyadic conditioning levels, an operator-valued
martingale transform admits coefficients that are strongly predictable in operator norm.
The new coefficients retain the separate orbitwise bounds of the original coefficients
and preserve every truncation through the horizon for every almost everywhere strongly
measurable process.
In particular the Banach adjoints of the new coefficients are strongly predictable,
even when the original coefficients are only predictable on each fixed vector.

Only the conditioning levels used in the window need be dyadic. They need not split
at every step, and the sample space and Banach fibres need not be finite or separable.
The initial coefficient is included. This replacement permits applying transform
estimates to the adjoint without adding an adjoint-measurability assumption to finite
binary tests.

The construction reuses `TauCeti.exists_stronglyMeasurable_clm_ae_apply_eq`, which
averages each orbit over the conditioning cells, and `TauCeti.martingaleTransform_ae_eq`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 3.5.4 and §3.5.a.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped NNReal

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
  [SMulCommClass ℝ 𝕜 Y] [CompleteSpace Y]
  {F : Filtration ℤ m} {a b : ℤ}
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y}
  {K₀ : ℝ≥0} {K : ℤ → ℝ≥0}

/-- On dyadic conditioning levels, replace orbitwise predictable coefficients by
operator-norm predictable coefficients with predictable Banach adjoints. The original
bounds hold everywhere for the replacements, and every truncation through the horizon
is unchanged almost everywhere for every process with almost everywhere strongly
measurable levels in the window. No completeness of the input fibre or measurability
of the original adjoints is required. -/
theorem exists_predictable_adjoint_coefficients
    (hinit : DyadicLevel μ (F a))
    (hlevels : ∀ j ∈ Ioc a b, DyadicLevel μ (F (j - 1)))
    (hz : ∀ x, AEStronglyMeasurable[F a] (fun ω ↦ z ω x) μ)
    (hzK : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ K₀ * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x,
      AEStronglyMeasurable[F (j - 1)] (fun ω ↦ v j ω x) μ)
    (hvK : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ K j * ‖x‖) :
    ∃ (z' : Ω → E →L[𝕜] Y) (v' : ℤ → Ω → E →L[𝕜] Y),
      StronglyMeasurable[F a] z' ∧
      (∀ j ∈ Ioc a b, StronglyMeasurable[F (j - 1)] (v' j)) ∧
      (∀ ω, ‖z' ω‖ ≤ K₀) ∧
      (∀ j ω, ‖v' j ω‖ ≤ K j) ∧
      StronglyMeasurable[F a] (fun ω ↦ (ContinuousLinearMap.precomp 𝕜 (z' ω) :
        StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 E)) ∧
      (∀ j ∈ Ioc a b, StronglyMeasurable[F (j - 1)]
        (fun ω ↦ (ContinuousLinearMap.precomp 𝕜 (v' j ω) :
          StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 E))) ∧
      ∀ f : ℤ → Ω → E, AEStronglyMeasurable (f a) μ →
        (∀ j ∈ Ioc a b, AEStronglyMeasurable (f j) μ) →
        ∀ n ≤ b, martingaleTransform z' v' a f n =ᵐ[μ]
          martingaleTransform z v a f n := by
  classical
  let := hinit.isProbabilityMeasure (F.le a)
  -- Apply the existing cell-average construction at each conditioning level.
  have hav {c : MeasurableSpace Ω} (hc : c ≤ m) (hdy : DyadicLevel μ c)
      (u : Ω → E →L[𝕜] Y) (L : ℝ≥0)
      (hu : ∀ x, AEStronglyMeasurable[c] (fun ω ↦ u ω x) μ)
      (hL : ∀ x, ∀ᵐ ω ∂μ, ‖u ω x‖ ≤ L * ‖x‖) :
      ∃ w : Ω → E →L[𝕜] Y, StronglyMeasurable[c] w ∧
        (∀ ω, ‖w ω‖ ≤ L) ∧ ∀ x, (fun ω ↦ w ω x) =ᵐ[μ] fun ω ↦ u ω x := by
    obtain ⟨k, D, hD, hdisj, _, hae⟩ := dyadicLevel_iff.mp hdy
    obtain ⟨w, hw, hbound, _, heq⟩ := exists_stronglyMeasurable_clm_ae_apply_eq hc
      (fun i ↦ (hD i).1) hdisj hae hu hL
    exact ⟨w, hw, hbound, heq⟩
  obtain ⟨z', hz', hz'K, hz'eq⟩ := hav (F.le a) hinit z K₀ hz hzK
  have hw (j : Ioc a b) := hav (F.le (j - 1)) (hlevels j j.property)
    (v j) (K j) (hv j j.property) (hvK j j.property)
  choose w hw hwK hweq using hw
  let v' (j : ℤ) := if hj : j ∈ Ioc a b then w ⟨j, hj⟩ else 0
  have hv' (j : ℤ) (hj : j ∈ Ioc a b) : v' j = w ⟨j, hj⟩ := dite_eq_left hj
  refine ⟨z', v', hz', fun j hj ↦ (hv' j hj).symm ▸ hw ⟨j, hj⟩, hz'K, ?_, ?_, ?_, ?_⟩
  · intro j ω
    by_cases hj : j ∈ Ioc a b
    · simpa only [hv' j hj] using hwK ⟨j, hj⟩ ω
    · have hzero : v' j = 0 := dite_eq_right hj
      rw [hzero]
      simpa only [Pi.zero_apply, norm_zero] using (K j).coe_nonneg
  -- Banach adjunction is the flipped continuous composition map.
  · exact (ContinuousLinearMap.compL 𝕜 E Y 𝕜).flip.continuous.comp_stronglyMeasurable hz'
  · intro j hj
    exact (ContinuousLinearMap.compL 𝕜 E Y 𝕜).flip.continuous.comp_stronglyMeasurable
      ((hv' j hj).symm ▸ hw ⟨j, hj⟩)
  · intro f hfa hf n hn
    have hsub : Ioc a n ⊆ Ioc a b := Ioc_subset_Ioc_right hn
    exact martingaleTransform_ae_eq hfa (fun j hj ↦ hf j (hsub hj)) hz'eq fun j hj x ↦ by
      simpa only [hv' j (hsub hj)] using hweq ⟨j, hsub hj⟩ x

end TauCeti
