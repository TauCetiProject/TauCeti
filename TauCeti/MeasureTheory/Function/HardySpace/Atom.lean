/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# `(1, q)`-atoms

This file defines the `(1, q)`-atoms of Coifman and Weiss (1977) on a pseudometric measure space
`(X, d, μ)` for functions valued in a real normed space `E`.

For an exponent `q`, a **`(1, q)`-atom** (`TauCeti.IsHardyAtom a q μ`) is either:

* a *ball atom*: an a.e. strongly measurable function `a` vanishing almost everywhere outside some
  open ball `B = ball x r` (`r > 0`) of finite measure, with `eLpNorm a q μ ≤ μ(B)^(1/q - 1)` and
  `∫ a ∂μ = 0` (where `1 / q.toReal - 1 = -1` in `ℝ` for `q = ∞`, since `(∞).toReal = 0`); or
* a *constant atom* (present only when `μ(univ) < ∞`): a function equal almost everywhere to a
  constant `c` with `‖c‖ₑ * μ(univ) ≤ 1`.

## Main declarations

* `TauCeti.IsHardyAtom`: `(1, q)`-atoms (ball atoms and, when `μ(univ) < ∞`, constant atoms).
* `TauCeti.IsHardyAtom.aestronglyMeasurable`: every `(1, q)`-atom is a.e. strongly measurable.
* `TauCeti.IsHardyAtom.memLp`: every `(1, q)`-atom lies in `L^q`.
* `TauCeti.IsHardyAtom.integral_eq_zero`: if `μ(univ) = ∞`, every `(1, q)`-atom has mean zero.
* `TauCeti.IsHardyAtom.congr_ae`: being an atom is invariant under a.e. equality.
* `TauCeti.IsHardyAtom.mono_exponent`: for `q₂ ≤ q₁`, every `(1, q₁)`-atom is a `(1, q₂)`-atom.
* `TauCeti.IsHardyAtom.eLpNorm_one_le_one`: every `(1, q)`-atom (`1 ≤ q`) satisfies `‖a‖₁ ≤ 1`.
* `TauCeti.IsHardyAtom.integrable`: every `(1, q)`-atom (`1 ≤ q`) is integrable.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {q : ℝ≥0∞} {a b : X → E}

/-- A **`(1, q)`-atom** with respect to a measure `μ` on a pseudometric space `X`.

Either `a` is supported a.e. on an open ball `B = ball x r` (`r > 0`, `μ B < ∞`) with
`eLpNorm a q μ ≤ (μ B) ^ (1 / q.toReal - 1)` and `∫ y, a y ∂μ = 0`, or `μ univ < ∞` and `a` is
a.e. equal to a constant `c` with `‖c‖ₑ * μ univ ≤ 1`. When `q = ∞`, `1 / q.toReal - 1 = -1` in
`ℝ`, so the size bound reads `eLpNorm a ∞ μ ≤ (μ B)⁻¹`. -/
inductive IsHardyAtom (a : X → E) (q : ℝ≥0∞) (μ : Measure X) : Prop
  | of_ball {x : X} {r : ℝ} (hr : 0 < r) (hμ : μ (ball x r) < ∞)
      (hmeas : AEStronglyMeasurable a μ)
      (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → a y = 0)
      (hnorm : eLpNorm a q μ ≤ μ (ball x r) ^ (1 / q.toReal - 1))
      (hmean : ∫ y, a y ∂μ = 0) : IsHardyAtom a q μ
  | of_const {c : E} (hμ : μ univ < ∞) (hae : a =ᵐ[μ] fun _ ↦ c)
      (hnorm : ‖c‖ₑ * μ univ ≤ 1) : IsHardyAtom a q μ

/-- Every `(1, q)`-atom is a.e. strongly measurable. -/
theorem IsHardyAtom.aestronglyMeasurable (ha : IsHardyAtom a q μ) :
    AEStronglyMeasurable a μ := by
  rcases ha with ⟨_, _, hmeas, _, _, _⟩ | ⟨_, hae, _⟩
  · exact hmeas
  · exact aestronglyMeasurable_const.congr hae.symm

/-- Every `(1, q)`-atom lies in `L^q`. -/
theorem IsHardyAtom.memLp (ha : IsHardyAtom a q μ) : MemLp a q μ := by
  rcases ha with @⟨x, r, _, hμ, hmeas, hsupp, hnorm, _⟩ | @⟨c, hμ, hae, _⟩
  · by_cases hq0 : q = 0
    · subst hq0
      rw [memLp_exponent_zero_of_enorm hmeas]
      refine (measure_mono_ae ?_).trans_lt hμ
      filter_upwards [hsupp] with y hy hmem
      by_contra hn
      exact hmem (by simp [hy hn])
    rw [memLp_iff_eLpNorm_of_ne_zero hq0]
    by_cases hμ0 : μ (ball x r) = 0
    · have h0 : a =ᵐ[μ] 0 := by
        filter_upwards [hsupp, measure_eq_zero_iff_ae_notMem.1 hμ0] with y hy hmem using hy hmem
      rw [eLpNorm_congr_ae h0, eLpNorm_zero]
      exact ENNReal.zero_lt_top
    · exact hnorm.trans_lt (ENNReal.rpow_ne_top_of_ne_zero hμ0 hμ.ne).lt_top
  · have : IsFiniteMeasure μ := ⟨hμ⟩
    exact (memLp_const c).ae_eq hae.symm

/-- On a space of infinite total measure, every `(1, q)`-atom has integral zero (constant atoms
only exist when `μ univ < ∞`). -/
theorem IsHardyAtom.integral_eq_zero (hμ : μ univ = ∞) (ha : IsHardyAtom a q μ) :
    ∫ y, a y ∂μ = 0 := by
  rcases ha with ⟨_, _, _, _, _, hmean⟩ | ⟨hlt, _, _⟩
  · exact hmean
  · exact absurd hμ hlt.ne

/-- Being a `(1, q)`-atom is invariant under almost everywhere equality. -/
theorem IsHardyAtom.congr_ae (ha : IsHardyAtom a q μ) (hab : a =ᵐ[μ] b) :
    IsHardyAtom b q μ := by
  rcases ha with ⟨hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | ⟨hμ, hae, hnorm⟩
  · refine IsHardyAtom.of_ball hr hμ (hmeas.congr hab) ?_ ?_ ?_
    · filter_upwards [hsupp, hab] with y hy heq hmem using heq ▸ hy hmem
    · rwa [← eLpNorm_congr_ae hab]
    · rwa [← integral_congr_ae hab]
  · exact IsHardyAtom.of_const hμ (hab.symm.trans hae) hnorm

/-- Exponent monotonicity for atoms: for `q₂ ≤ q₁`, every `(1, q₁)`-atom is a
`(1, q₂)`-atom. -/
theorem IsHardyAtom.mono_exponent {q₁ q₂ : ℝ≥0∞}
    (hq : q₂ ≤ q₁) (ha : IsHardyAtom a q₁ μ) : IsHardyAtom a q₂ μ := by
  rcases ha with @⟨x, r, hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | @⟨c₀, hμ, hae, hnorm⟩
  · refine IsHardyAtom.of_ball hr hμ hmeas hsupp ?_ hmean
    by_cases hμ0 : μ (ball x r) = 0
    · have h0 : a =ᵐ[μ] 0 := by
        filter_upwards [hsupp, measure_eq_zero_iff_ae_notMem.1 hμ0] with y hy hmem using hy hmem
      rw [eLpNorm_congr_ae h0, eLpNorm_zero]
      exact bot_le
    · calc eLpNorm a q₂ μ
          ≤ eLpNorm a q₁ μ * μ (ball x r) ^ (1 / q₂.toReal - 1 / q₁.toReal) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_compl_eq_zero hq hmeas hsupp
        _ ≤ μ (ball x r) ^ (1 / q₁.toReal - 1) *
              μ (ball x r) ^ (1 / q₂.toReal - 1 / q₁.toReal) := by gcongr
        _ = μ (ball x r) ^ ((1 / q₁.toReal - 1) + (1 / q₂.toReal - 1 / q₁.toReal)) :=
            (ENNReal.rpow_add _ _ hμ0 hμ.ne).symm
        _ = μ (ball x r) ^ (1 / q₂.toReal - 1) := by ring_nf
  · exact IsHardyAtom.of_const hμ hae hnorm

/-- Every `(1, q)`-atom (`1 ≤ q`) has `L¹` seminorm at most `1`. -/
theorem IsHardyAtom.eLpNorm_one_le_one (hq : 1 ≤ q)
    (ha : IsHardyAtom a q μ) : eLpNorm a 1 μ ≤ 1 := by
  rcases ha.mono_exponent hq with ⟨_, _, _, _, hnorm, _⟩ | @⟨c₀, _, hae, hnorm⟩
  · simpa using hnorm
  · rw [eLpNorm_congr_ae hae, eLpNorm_const' (c := c₀) one_ne_zero ENNReal.one_ne_top]
    simpa using hnorm

/-- Every `(1, q)`-atom (`1 ≤ q`) is integrable. -/
theorem IsHardyAtom.integrable (hq : 1 ≤ q)
    (ha : IsHardyAtom a q μ) : Integrable a μ :=
  memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_pos zero_lt_one).2
    ((ha.eLpNorm_one_le_one hq).trans_lt ENNReal.one_lt_top)

end TauCeti
