/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import TauCeti.Analysis.Normed.Lp.Coefficients
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum

/-!
# Strong measurability of `ℓᵖ`-valued functions for finite `p`

For a countable index type and a finite exponent `1 ≤ p < ∞`, a function with values in `ℓᵖ` is
almost everywhere strongly measurable exactly when each of its coordinates is
(`MeasureTheory.aestronglyMeasurable_lp_iff`). Every element of `ℓᵖ` is the sum of its
coordinates placed at their indices, so the function is the pointwise limit of its finite
truncations, each of which is a finite sum of almost everywhere strongly measurable functions.

For arbitrary index types, a.e. strongly measurable functions have common countable support
almost everywhere (`MeasureTheory.AEStronglyMeasurable.exists_countable_lp_support`), and so do
countable families of them (`MeasureTheory.exists_countable_ae_forall_lp_support`).
Conversely, a.e. strongly measurable coordinates with common countable support assemble to an a.e.
strongly measurable function (`TauCeti.aestronglyMeasurable_ofCoeffs`), which is zero where the
coordinates do not form an element of `ℓᵖ`. In particular the coordinatewise supremum of the
norms of a countable family of a.e. strongly measurable functions is a.e. strongly measurable in
`ℓᵖ` (`TauCeti.aestronglyMeasurable_ofCoeffs_iSup_norm`).

The finiteness of `p` matters: `ℓ^∞` is not separable, and a function with values in it whose
coordinates are all strongly measurable need not be strongly measurable
(see `TauCeti.stronglyMeasurable_lp_infty_of_forall_dist_lt` for a sufficient condition).
Coordinatewise suprema of countable families in `ℓ^∞` need not be strongly measurable either
(`TauCeti.BoundedFn.exists_not_aestronglyMeasurable_iSupAbs_Iic`).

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
    fun hv ↦ aestronglyMeasurable_of_ae_hasSum
      (f := fun i x ↦ lp.single p i (v x i)) (fun i ↦ ?_)
      (.of_forall fun x ↦ lp.hasSum_single hp (v x))⟩
  exact (lp.isometry_single (E := E) (p := p) i).continuous.comp_aestronglyMeasurable (hv i)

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

/-- A countable family of almost everywhere strongly measurable `ℓᵖ`-valued functions has an
essentially countable common support. -/
theorem exists_countable_ae_forall_lp_support {κ : Type*} [Countable κ] {F : κ → α → lp E p}
    (hF : ∀ k, AEStronglyMeasurable (F k) μ) (hp : p ≠ ∞) :
    ∃ s : Set ι, s.Countable ∧ ∀ᵐ t ∂μ, ∀ k, ∀ i ∉ s, F k t i = 0 := by
  choose s hs hsupp using fun k ↦ (hF k).exists_countable_lp_support hp
  refine ⟨⋃ k, s k, countable_iUnion hs, ?_⟩
  filter_upwards [ae_all_iff.2 hsupp] with t ht k i hi
  exact ht k i fun h ↦ hi (mem_iUnion.2 ⟨k, h⟩)

end MeasureTheory

namespace TauCeti

open MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set ι}
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ENNReal} [Fact (1 ≤ p)]

/-- A.e. strongly measurable coordinates with common countable support assemble to an a.e. strongly
measurable sequence-valued function. No membership in `ℓᵖ` is assumed: `lp.ofCoeffs` is zero where
it fails. -/
theorem aestronglyMeasurable_ofCoeffs (hp : p ≠ ∞) (hs : s.Countable) {a : α → ∀ i, E i}
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ) :
    AEStronglyMeasurable (fun t ↦ lp.ofCoeffs p (a t)) μ := by
  classical
  have := hs.to_subtype
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  -- The coefficients lie in `ℓᵖ` on a null-measurable set `S`; off `S` the function is zero.
  let S : Set α := {t | Memℓp (a t) p}
  have hmemS (t : α) : t ∈ S ↔ Memℓp (a t) p := by simp only [S, mem_ofPred_eq]
  have hS : NullMeasurableSet S μ := by
    have hm : AEMeasurable (fun t ↦ ∑' i, ‖a t i‖ₑ ^ p.toReal) μ :=
      hs.aemeasurable_tsum_of_ae_support
        (hsupp.mono fun t ht i hi ↦ by rw [ht i hi, eNorm_zero, ENNReal.zero_rpow_of_pos hpos])
        fun i ↦ (ha i).eNorm.pow_const _
    simpa only [S, memℓp_iff_tsum_eNorm_rpow_ne_top hpos, ← lt_top_iff_ne_top] using
      nullMeasurableSet_lt hm (aemeasurable_const (b := ∞))
  refine aestronglyMeasurable_of_ae_hasSum
    (f := fun i : s ↦ S.indicator fun t ↦ lp.single p (i : ι) (a t i))
    (fun i ↦ ((lp.isometry_single (E := E) (p := p) (i : ι)).continuous.comp_aestronglyMeasurable
      (ha i)).indicator₀ hS) ?_
  filter_upwards [hsupp] with t ht
  by_cases hmemt : t ∈ S
  · have H := lp.hasSum_single hp (lp.ofCoeffs p (a t))
    simp only [lp.ofCoeffs_apply ((hmemS t).1 hmemt)] at H
    simp only [indicator_of_mem hmemt]
    exact (hasSum_subtype_iff_of_support_subset (s := s) (f := fun i ↦ lp.single p i (a t i))
      (Function.support_subset_iff'.2 fun i hi ↦ by rw [ht i hi, lp.single_zero])).mpr H
  · simpa only [indicator_of_notMem hmemt,
      lp.ofCoeffs_of_not_memℓp (mt (hmemS t).2 hmemt)] using hasSum_zero

/-- **Coordinatewise suprema are strongly measurable in `ℓᵖ` for finite `p`.** For a countable
family of a.e. strongly measurable functions `x k` with values in `ℓᵖ(E)`, `1 ≤ p < ∞`, the
coordinatewise supremum `t ↦ (i ↦ ⨆ k, ‖x k t i‖)` is a.e. strongly measurable as a function with
values in the real space `ℓᵖ`. The index set of the coordinates may be uncountable. The real
supremum `⨆ k, ‖x k t i‖` is zero where the norms are unbounded in `k`, and the value of the
function is the zero vector where the resulting real sequence does not lie in `ℓᵖ`. For nonempty
`κ`, `lp.isLUB_ofCoeffs_iSup_norm` identifies the coordinates as least upper bounds at every `t`
for which `∑ᵢ (⨆ k, ‖x k t i‖ₑ) ^ p` is finite. -/
theorem aestronglyMeasurable_ofCoeffs_iSup_norm {κ : Type*} [Countable κ] (hp : p ≠ ∞)
    {x : κ → α → lp E p} (hx : ∀ k, AEStronglyMeasurable (x k) μ) :
    AEStronglyMeasurable (fun t ↦ lp.ofCoeffs (E := fun _ ↦ ℝ) p fun i ↦ ⨆ k, ‖x k t i‖) μ := by
  obtain ⟨s, hs, hsupp⟩ := exists_countable_ae_forall_lp_support hx hp
  refine aestronglyMeasurable_ofCoeffs hp hs (hsupp.mono fun t ht i hi ↦ ?_) fun i ↦ ?_
  · simp only [ht _ i hi, norm_zero, Real.iSup_const_zero]
  · have hxi (k : κ) : AEStronglyMeasurable (fun t ↦ x k t i) μ :=
      (lp.lipschitzWith_one_eval p i).continuous.comp_aestronglyMeasurable (hx k)
    exact (AEMeasurable.iSup fun k ↦ (hxi k).norm.aemeasurable).aestronglyMeasurable

end TauCeti
