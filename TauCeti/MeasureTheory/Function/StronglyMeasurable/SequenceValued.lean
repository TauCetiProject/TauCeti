/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Strong measurability of `ℓᵖ`-valued functions for finite `p`

For a countable index type and a finite exponent `1 ≤ p < ∞`, a function with values in `ℓᵖ` is
almost everywhere strongly measurable exactly when each of its coordinates is
(`MeasureTheory.aestronglyMeasurable_lp_iff`). Every element of `ℓᵖ` is the sum of its
coordinates placed at their indices, so the function is the pointwise limit of its finite
truncations, each of which is a finite sum of almost everywhere strongly measurable functions.

For arbitrary index types, a.e. strongly measurable functions have common countable support
almost everywhere (`MeasureTheory.AEStronglyMeasurable.exists_countable_lp_support`).
Conversely, measurable coefficients with common countable support and a.e. membership in
`ℓᵖ` assemble to an a.e. strongly measurable function (`TauCeti.aestronglyMeasurable_ofCoeffs`).

The finiteness of `p` matters: `ℓ^∞` is not separable, and a function with values in it whose
coordinates are all strongly measurable need not be strongly measurable
(see `TauCeti.stronglyMeasurable_lp_infty_of_forall_dist_lt` for a sufficient condition).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set Function
open scoped ENNReal

namespace MeasureTheory

variable {α ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {m : MeasurableSpace α}
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a countable index type and a finite exponent `1 ≤ p < ∞`, a function with values in `ℓᵖ`
is almost everywhere strongly measurable if and only if each of its coordinates is. -/
theorem aestronglyMeasurable_lp_iff [Countable ι] (hp : p ≠ ∞) {v : α → lp E p} :
    AEStronglyMeasurable v μ ↔ ∀ i, AEStronglyMeasurable (fun x ↦ v x i) μ := by
  classical
  refine ⟨fun hv i ↦ (lp.lipschitzWith_one_eval p i).continuous.comp_aestronglyMeasurable hv,
    fun hv ↦ aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun s x ↦ ∑ i ∈ s, lp.single p i (v x i)) (fun s ↦ ?_)
      (.of_forall fun x ↦ lp.hasSum_single hp (v x))⟩
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (lp.singleContinuousAddMonoidHom E p i).continuous.comp_aestronglyMeasurable (hv i)

/-- An almost everywhere strongly measurable `ℓᵖ`-valued function has an essentially countable
common support. -/
theorem AEStronglyMeasurable.exists_countable_lp_support {F : α → lp E p}
    (hF : AEStronglyMeasurable F μ) (hp : p ≠ ∞) :
    ∃ s : Set ι, s.Countable ∧ ∀ᵐ t ∂μ, ∀ i ∉ s, F t i = 0 := by
  obtain ⟨c, hc, hclosure⟩ := hF.stronglyMeasurable_mk.isSeparable_range
  let s : Set ι := ⋃ x ∈ c, {i | x i ≠ 0}
  have hs : s.Countable := hc.biUnion fun x _ ↦ (lp.memℓp x).countable_dsupport hp
  refine ⟨s, hs, ?_⟩
  filter_upwards [hF.ae_eq_mk] with t ht i hi
  rw [ht]
  apply closure_minimal (s := c) (t := {x : lp E p | x i = 0}) ?_
    (isClosed_eq (lp.lipschitzWith_one_eval p i).continuous continuous_const)
    (hclosure (mem_range_self t))
  intro x hx
  by_contra hn
  exact hi (mem_iUnion₂.mpr ⟨x, hx, hn⟩)

end MeasureTheory

namespace TauCeti

open MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set ι}
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ENNReal} [Fact (1 ≤ p)]

/-- Measurable coordinates with common countable support and a.e. membership in `ℓᵖ`
assemble to an a.e. strongly measurable sequence-valued function. -/
theorem aestronglyMeasurable_ofCoeffs (hp : p ≠ ∞) (hs : s.Countable) {a : α → ∀ i, E i}
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ)
    (hmem : ∀ᵐ t ∂μ, Memℓp (a t) p) : AEStronglyMeasurable (fun t ↦ lp.ofCoeffs p (a t)) μ := by
  classical
  have := hs.to_subtype
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset s))
    (f := fun u t ↦ ∑ i ∈ u, lp.single p (i : ι) (a t i))
  · intro u
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (lp.singleContinuousAddMonoidHom E p (i : ι)).continuous.comp_aestronglyMeasurable (ha i)
  filter_upwards [hsupp, hmem] with t ht hmemt
  have H := lp.hasSum_single hp (lp.ofCoeffs p (a t))
  simp only [lp.ofCoeffs_apply hmemt] at H
  exact (hasSum_subtype_iff_of_support_subset (s := s) (f := fun i ↦ lp.single p i (a t i))
    (fun i hi ↦ by by_contra hn; exact hi (by simp [ht i hn]))).mpr H

end TauCeti
