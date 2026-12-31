/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Stieltjes

import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Identifying a function by its integrals over the intervals `(s, t]`

On a second-countable linear order with its Borel σ-algebra, the intervals `(s, t]` form a π-system
which generates the σ-algebra. They cover the order up to its least element, if it has one. So if a
measure gives no mass to the least element, a function that is integrable on each of these intervals
is determined almost everywhere by its integrals over them. The statement here is local: up to a
point `b`, among the functions that are integrable on `(s, b]` for every `s`, a function is
determined by its integrals over the intervals `(s, t]` with `t ≤ b`. Integrability is needed: if
every interval that is not empty has infinite measure, all the constant functions have the integrals
zero. The result applies to the densities of a function `f` with
`f t - f s = ∫ u in (s, t], h u ∂μ`, for instance when `μ` is a Stieltjes measure.

## Main results

* `TauCeti.ae_eq_on_Iic_of_forall_setIntegral_Ioc_eq`: for a measure without mass at a least
  element, two functions that are integrable on every interval `(s, b]`, and have the same integrals
  over the intervals `(s, t]` with `t ≤ b`, are equal almost everywhere up to `b`.
-/

public section

open Filter MeasureTheory Set

namespace TauCeti

variable {R E : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Uniqueness of densities on intervals.** Let `μ` be a measure without mass at a least element.
If two functions are integrable on every interval `(s, b]`, and have the same integral over every
interval `(s, t]` with `t ≤ b`, then they are equal at `μ`-almost every `t ≤ b`. The order need not
be complete, and may have gaps. -/
theorem ae_eq_on_Iic_of_forall_setIntegral_Ioc_eq {μ : Measure R} (hbot : μ botSet = 0)
    {h h' : R → E} {b : R} (hh : ∀ s, IntegrableOn h (Ioc s b) μ)
    (hh' : ∀ s, IntegrableOn h' (Ioc s b) μ)
    (hint : ∀ s t, s ≤ t → t ≤ b → ∫ u in Ioc s t, h u ∂μ = ∫ u in Ioc s t, h' u ∂μ) :
    ∀ᵐ t ∂μ, t ≤ b → h t = h' t := by
  have hzero (s t : R) (ht : t ≤ b) : ∫ u in Ioc s t, (h - h') u ∂μ = 0 := by
    rcases le_total s t with hst | hts
    · have hsub : Ioc s t ⊆ Ioc s b := Ioc_subset_Ioc_right ht
      simp only [Pi.sub_apply]
      rw [integral_sub ((hh s).mono_set hsub) ((hh' s).mono_set hsub), hint s t hst ht, sub_self]
    · simp [Ioc_eq_empty_of_le hts]
  have key (s : R) : h - h' =ᵐ[μ.restrict (Ioc s b)] 0 := by
    have hi := (hh s).sub (hh' s)
    refine hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun u hu _ ↦
      setIntegral_eq_zero_of_isPiSystem le_rfl
        (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc R)) (isPiSystem_Ioc id id) hi
        (hzero s b le_rfl) ?_ u hu
    rintro _ ⟨x, y, -, rfl⟩
    rw [Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc]
    exact hzero _ _ inf_le_right
  have : Nonempty R := ⟨b⟩
  obtain ⟨a, -, ha⟩ := exists_seq_antitone_tendsto_atTop_atBot R
  filter_upwards [ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_Ioc).1 (key (a n)),
    measure_eq_zero_iff_ae_notMem.1 hbot] with t ht hbt htb
  obtain ⟨y, hy⟩ : ∃ y, y < t := by simpa [botSet, IsBot] using hbt
  obtain ⟨n, hn⟩ := (ha.eventually_le_atBot y).exists
  exact sub_eq_zero.1 (ht n ⟨hn.trans_lt hy, htb⟩)

end TauCeti
