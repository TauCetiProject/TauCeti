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

More generally, the half-lines may be pulled back along any real function `φ` on a measure space
`(α, ν)`: almost every `y` satisfies `f y ≤ essSup f (ν.restrict (φ ⁻¹' Iic (φ y)))` for every
`f : α → ℝ≥0∞`, with no measurability assumption on `f` or `φ`. For `φ = -‖·‖` on a normed space
this bounds a function almost everywhere by its essential supremum outside the ball through the
point, which is how radially decreasing majorants of kernels are built.

## Main results

* `TauCeti.measure_eq_zero_of_forall_inter_preimage_Iic`: a set `S` whose truncations
  `S ∩ φ ⁻¹' (-∞, φ t]`, `t ∈ S`, are all null is null.
* `TauCeti.measure_eq_zero_of_forall_inter_Iic`: the case `φ = id` on `ℝ`.
* `TauCeti.ae_le_essSup_restrict_preimage_Iic`: `f y ≤ essSup f (ν.restrict (φ ⁻¹' Iic (φ y)))`
  for `ν`-almost every `y`.
* `TauCeti.ae_le_eLpNormEssSup_indicator_Iic`: `u t ≤ eLpNormEssSup ((Iic t).indicator u) μ` for
  `μ`-almost every `t`.
* `TauCeti.ae_le_eLpNorm_top_indicator_Iic`: `u t ≤ eLpNorm ((Iic t).indicator u) ∞ μ` for
  `μ`-almost every `t`.

## Proof

Write `g t = eLpNormEssSup ((Iic t).indicator u) μ`. The exceptional set is the union over
rationals `r` of `S_r = {t | g t < r < u t}`. For `t ∈ S_r`, every `s ∈ S_r` with `s ≤ t` has
`u s > r > g t`, so `S_r ∩ (-∞, t]` is null. A set `S` all of whose truncations
`S ∩ φ ⁻¹' (-∞, φ t]`, `t ∈ S`, are null is null. This is clear if `S` is empty. If `φ` is
bounded above on `S` and attains its supremum there at `t`, then `S` is the truncation at `t`.
Otherwise `S` is covered by countably many truncations: at points of `S` whose values tend to
the supremum if `φ` is bounded above on `S`, and at points `t n ∈ S` with `n ≤ φ (t n)` for each
natural `n` if it is not. The pulled-back statement has the same proof.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {μ : Measure ℝ}

section Preimage

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Let `φ` be a real function. A set `S` whose truncations `S ∩ φ ⁻¹' (-∞, φ t]`, `t ∈ S`, are
all null is null. -/
theorem measure_eq_zero_of_forall_inter_preimage_Iic (φ : α → ℝ) {S : Set α}
    (h : ∀ t ∈ S, ν (S ∩ φ ⁻¹' Iic (φ t)) = 0) : ν S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact measure_empty
  -- It suffices to cover `S` by countably many of its truncations.
  suffices ∃ t : ℕ → α, (∀ n, t n ∈ S) ∧ S ⊆ ⋃ n, S ∩ φ ⁻¹' Iic (φ (t n)) by
    obtain ⟨t, htS, hcover⟩ := this
    exact measure_mono_null hcover (measure_iUnion_null fun n ↦ h _ (htS n))
  by_cases hbdd : BddAbove (φ '' S)
  · by_cases hc : sSup (φ '' S) ∈ φ '' S
    · -- The supremum is attained at `t₀`, and `S` is the truncation at `t₀`.
      obtain ⟨t₀, ht₀, he⟩ := hc
      exact ⟨fun _ ↦ t₀, fun _ ↦ ht₀, fun s hs ↦ mem_iUnion.2
        ⟨0, hs, mem_preimage.2 (mem_Iic.2 (he ▸ le_csSup hbdd (mem_image_of_mem φ hs)))⟩⟩
    -- Every `s ∈ S` has `φ s < sup φ(S)`, hence `φ s` lies below some value tending to it.
    obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup (hne.image φ) hbdd
    choose t htS hφt using huS
    refine ⟨t, htS, fun s hs ↦ ?_⟩
    have hlt : φ s < sSup (φ '' S) := (le_csSup hbdd (mem_image_of_mem φ hs)).lt_of_ne
      fun heq ↦ hc (heq ▸ mem_image_of_mem φ hs)
    obtain ⟨n, hn⟩ := (hu.eventually (Ioi_mem_nhds hlt)).exists
    exact mem_iUnion.2 ⟨n, hs, mem_preimage.2 (mem_Iic.2 ((hφt n).symm ▸ (mem_Ioi.1 hn).le))⟩
  · -- Unbounded above: every `s ∈ S` lies below some point of `S` with value above `n`.
    have hex : ∀ n : ℕ, ∃ t ∈ S, (n : ℝ) ≤ φ t := fun n ↦ by
      by_contra hn
      simp only [not_exists, not_and, not_le] at hn
      exact hbdd ⟨n, forall_mem_image.2 fun t ht ↦ (hn t ht).le⟩
    choose t htS hnt using hex
    refine ⟨t, htS, fun s hs ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (φ s)
    exact mem_iUnion.2 ⟨n, hs, mem_preimage.2 (mem_Iic.2 (hn.trans (hnt n)))⟩

/-- Let `φ` be a real function. Every `f : α → ℝ≥0∞` is almost everywhere at most its essential
supremum on the sublevel set of `φ` through the point:
`f y ≤ essSup f (ν.restrict (φ ⁻¹' Iic (φ y)))` for `ν`-almost every `y`. -/
theorem ae_le_essSup_restrict_preimage_Iic (φ : α → ℝ) (f : α → ℝ≥0∞) :
    ∀ᵐ y ∂ν, f y ≤ essSup f (ν.restrict (φ ⁻¹' Iic (φ y))) := by
  set g : α → ℝ≥0∞ := fun y ↦ essSup f (ν.restrict (φ ⁻¹' Iic (φ y)))
  set S : ℚ → Set α := fun r ↦ {y | g y < ENNReal.ofReal r ∧ ENNReal.ofReal r < f y}
  -- For `y ∈ S r`, `f ≤ g y` almost everywhere on the sublevel set through `y`, so the
  -- truncation of `S r` at `y` is null.
  have hS : ∀ r y, y ∈ S r → ν (S r ∩ φ ⁻¹' Iic (φ y)) = 0 := fun r y hy ↦ by
    have hae : ν.restrict (φ ⁻¹' Iic (φ y)) {z | ¬ f z ≤ g y} = 0 :=
      ae_iff.1 (ENNReal.ae_le_essSup f)
    refine measure_mono_null (t := {z | ¬ f z ≤ g y} ∩ φ ⁻¹' Iic (φ y))
      (fun z hz ↦ ⟨not_le.2 (hy.1.trans hz.1.2), hz.2⟩)
      (nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply _ _).trans hae.le))
  have hnull : ν (⋃ r, S r) = 0 :=
    measure_iUnion_null fun r ↦ measure_eq_zero_of_forall_inter_preimage_Iic φ (hS r)
  refine measure_mono_null (fun y hy ↦ ?_) hnull
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 hy)
  exact mem_iUnion.2 ⟨r, hr1, hr2⟩

end Preimage

/-- A set `S ⊆ ℝ` whose truncations `S ∩ (-∞, t]`, `t ∈ S`, are all null is null. -/
theorem measure_eq_zero_of_forall_inter_Iic {S : Set ℝ}
    (h : ∀ t ∈ S, μ (S ∩ Iic t) = 0) : μ S = 0 :=
  measure_eq_zero_of_forall_inter_preimage_Iic id h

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
