/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Order.IsLUB

/-!
# A function is bounded by its essential suprema on left half-lines

For every measure `μ` on `ℝ` and any `u : ℝ → ℝ≥0∞`, almost every `t` satisfies
`u t ≤ eLpNormEssSup ((Iic t).indicator u) μ`: the value at `t` is at most the essential supremum
of `u` on the half-line ending at `t`. Since `eLpNorm f ∞ μ` is at least `eLpNormEssSup f μ` (it is
equal for almost everywhere strongly measurable `f` and `∞` otherwise), the same bound holds with
`eLpNorm ((Iic t).indicator u) ∞ μ`.

## Main results

* `TauCeti.measure_eq_zero_of_forall_inter_Iic`: a set `S ⊆ ℝ` whose truncations `S ∩ (-∞, t]`,
  `t ∈ S`, are all null is null.
* `TauCeti.ae_le_eLpNormEssSup_indicator_Iic`: `u t ≤ eLpNormEssSup ((Iic t).indicator u) μ` for
  `μ`-almost every `t`.
* `TauCeti.ae_le_eLpNorm_top_indicator_Iic`: `u t ≤ eLpNorm ((Iic t).indicator u) ∞ μ` for
  `μ`-almost every `t`.

## Proof

Write `g t = eLpNormEssSup ((Iic t).indicator u) μ`. The exceptional set is the union over
rationals `r` of `S_r = {t | g t < r < u t}`. For `t ∈ S_r`, every `s ∈ S_r` with `s ≤ t` has
`u s > r > g t`, so `S_r ∩ (-∞, t]` is null. A set `S` all of whose truncations `S ∩ (-∞, t]`,
`t ∈ S`, are null is null. This is clear if `S` is empty. If `S` is nonempty and bounded above and
`sup S` lies in `S`, then `S` is one of them. Otherwise `S` is covered by countably many of them:
along a sequence in `S` tending to `sup S` if `S` is bounded above, and along elements `t n ∈ S`
with `n ≤ t n` for each natural `n` if it is not.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {μ : Measure ℝ}

/-- A set `S ⊆ ℝ` whose truncations `S ∩ (-∞, t]`, `t ∈ S`, are all null is null. -/
theorem measure_eq_zero_of_forall_inter_Iic {S : Set ℝ}
    (h : ∀ t ∈ S, μ (S ∩ Iic t) = 0) : μ S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact measure_empty
  by_cases hbdd : BddAbove S
  · by_cases hc : sSup S ∈ S
    · exact measure_mono_null (fun s hs ↦ mem_inter hs (mem_Iic.2 (le_csSup hbdd hs))) (h _ hc)
    obtain ⟨t, -, ht, htS⟩ := exists_seq_tendsto_sSup hne hbdd
    -- Every `s ∈ S` lies below `sup S ∉ S`, hence below some `t n`.
    have hcover : S ⊆ ⋃ n, S ∩ Iic (t n) := fun s hs ↦ by
      have hlt : s < sSup S := (le_csSup hbdd hs).lt_of_ne fun heq ↦ hc (heq ▸ hs)
      obtain ⟨n, hn⟩ := (ht.eventually (Ioi_mem_nhds hlt)).exists
      exact mem_iUnion.2 ⟨n, hs, (mem_Ioi.1 hn).le⟩
    exact measure_mono_null hcover (measure_iUnion_null fun n ↦ h _ (htS n))
  · -- Unbounded above: every `s ∈ S` lies below some element of `S` above `n`.
    have hex : ∀ n : ℕ, ∃ t ∈ S, (n : ℝ) ≤ t := fun n ↦ by
      by_contra hn
      simp only [not_exists, not_and, not_le] at hn
      exact hbdd ⟨n, fun t ht ↦ (hn t ht).le⟩
    choose t htS hnt using hex
    have hcover : S ⊆ ⋃ n, S ∩ Iic (t n) := fun s hs ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact mem_iUnion.2 ⟨n, hs, hn.trans (hnt n)⟩
    exact measure_mono_null hcover (measure_iUnion_null fun n ↦ h _ (htS n))

/-- For every measure `μ` on `ℝ`, almost every `t` satisfies
`u t ≤ eLpNormEssSup ((Iic t).indicator u) μ`. -/
theorem ae_le_eLpNormEssSup_indicator_Iic (u : ℝ → ℝ≥0∞) :
    ∀ᵐ t ∂μ, u t ≤ eLpNormEssSup ((Iic t).indicator u) μ := by
  set g : ℝ → ℝ≥0∞ := fun t ↦ eLpNormEssSup ((Iic t).indicator u) μ
  set S : ℚ → Set ℝ := fun r ↦ {t | g t < ENNReal.ofReal r ∧ ENNReal.ofReal r < u t}
  -- For `t ∈ S r`, `u ≤ g t` almost everywhere on `(-∞, t]`, so `S r ∩ (-∞, t]` is null.
  have hS : ∀ r t, t ∈ S r → μ (S r ∩ Iic t) = 0 := fun r t ht ↦ by
    have hae : ∀ᵐ s ∂μ, (Iic t).indicator u s ≤ g t :=
      (ae_le_eLpNormEssSup (μ := μ) (f := (Iic t).indicator u)).mono fun s hs ↦
        eNorm_eq_self (x := (Iic t).indicator u s) ▸ hs
    refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.1 hae)
    have hst : (Iic t).indicator u s = u s := indicator_of_mem hs.2 u
    simp only [mem_ofPred_eq, hst, not_le]
    exact ht.1.trans hs.1.2
  have hnull : μ (⋃ r, S r) = 0 :=
    measure_iUnion_null fun r ↦ measure_eq_zero_of_forall_inter_Iic (hS r)
  refine measure_mono_null (fun t ht ↦ ?_) hnull
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 ht)
  exact mem_iUnion.2 ⟨r, hr1, hr2⟩

/-- For every measure `μ` on `ℝ`, almost every `t` satisfies
`u t ≤ eLpNorm ((Iic t).indicator u) ∞ μ`. -/
theorem ae_le_eLpNorm_top_indicator_Iic (u : ℝ → ℝ≥0∞) :
    ∀ᵐ t ∂μ, u t ≤ eLpNorm ((Iic t).indicator u) ∞ μ :=
  (ae_le_eLpNormEssSup_indicator_Iic u).mono fun _ ht ↦ ht.trans eLpNormEssSup_le_eLpNorm_top

end TauCeti
