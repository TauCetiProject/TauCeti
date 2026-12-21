/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# `(1, q)`-atoms

This file defines the `(1, q)`-atoms of Coifman and Weiss (1977) on a pseudometric measure space
`(X, d, μ)` for scalar-valued functions `a : X → 𝕜` (`[RCLike 𝕜]`, covering `ℝ` and `ℂ`).

For `1 ≤ q ≤ ∞`, a **`(1, q)`-atom** (`TauCeti.IsHardyAtom a q μ`) is either:

* a *ball atom*: an a.e. strongly measurable function `a` vanishing almost everywhere outside an
  open ball `B = ball x r` (`r > 0`, `μ B < ∞`), with `eLpNorm a q μ ≤ μ(B)^(1/q - 1)` and
  `∫ a ∂μ = 0` (where `1 / q.toReal - 1 = -1` in `ℝ` for `q = ∞`, since `(∞).toReal = 0`); or
* a *constant atom* (when `μ(univ) < ∞`): a function equal almost everywhere to `μ(univ)⁻¹`.

Requiring `1 ≤ q` (with `[RCLike 𝕜]`, hence `[CompleteSpace 𝕜]`) ensures every atom is integrable,
so `∫ a ∂μ = 0` is always a genuine Bochner integral rather than a junk value. Coifman–Weiss's
atomic Hardy space `H¹_q` uses `1 < q ≤ ∞`; `q = 1` is included since all basic `L¹` and
exponent-monotonicity properties hold for `1 ≤ q ≤ ∞`.

## Main declarations

* `TauCeti.IsHardyAtom`: `(1, q)`-atoms (ball atoms and, when `μ(univ) < ∞`, the constant atom).
* `TauCeti.IsHardyAtom.one_le`, `aestronglyMeasurable`, `memLp`, `integral_eq_zero`, `congr_ae`,
  `mono_exponent`, `eLpNorm_one_le_one`, `integrable`: basic `L¹`/measurability API.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {X 𝕜 : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [RCLike 𝕜]
  {μ : Measure X} {q : ℝ≥0∞} {a b : X → 𝕜}

/-- A **`(1, q)`-atom** (`1 ≤ q ≤ ∞`) with respect to a measure `μ` on a pseudometric space `X`.

Either `a` is supported a.e. on an open ball `B = ball x r` (`r > 0`, `μ B < ∞`) with
`eLpNorm a q μ ≤ (μ B) ^ (1 / q.toReal - 1)` and `∫ y, a y ∂μ = 0`, or `μ univ < ∞` and `a` is
a.e. equal to the normalized constant `(μ univ)⁻¹`. When `q = ∞`, `1 / q.toReal - 1 = -1` in `ℝ`,
so the size bound reads `eLpNorm a ∞ μ ≤ (μ B)⁻¹`. -/
inductive IsHardyAtom (a : X → 𝕜) (q : ℝ≥0∞) (μ : Measure X) : Prop
  | of_ball {x : X} {r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) (hμ : μ (ball x r) < ∞)
      (hmeas : AEStronglyMeasurable a μ)
      (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → a y = 0)
      (hnorm : eLpNorm a q μ ≤ μ (ball x r) ^ (1 / q.toReal - 1))
      (hmean : ∫ y, a y ∂μ = 0) : IsHardyAtom a q μ
  | of_const (hq : 1 ≤ q) (hμ : μ univ < ∞)
      (hae : a =ᵐ[μ] fun _ ↦ (RCLike.ofReal (μ univ).toReal⁻¹ : 𝕜)) : IsHardyAtom a q μ

/-- Every `(1, q)`-atom has exponent `1 ≤ q`. -/
theorem IsHardyAtom.one_le (ha : IsHardyAtom a q μ) : 1 ≤ q := by
  cases ha <;> assumption

/-- Every `(1, q)`-atom is a.e. strongly measurable. -/
theorem IsHardyAtom.aestronglyMeasurable (ha : IsHardyAtom a q μ) :
    AEStronglyMeasurable a μ := by
  rcases ha with ⟨_, _, _, hmeas, _, _, _⟩ | ⟨_, _, hae⟩
  · exact hmeas
  · exact aestronglyMeasurable_const.congr hae.symm

/-- Every `(1, q)`-atom lies in `L^q`. -/
theorem IsHardyAtom.memLp (ha : IsHardyAtom a q μ) : MemLp a q μ := by
  rcases ha with @⟨x, r, hq, _, hμ, _, hsupp, hnorm, _⟩ | ⟨_, hμ, hae⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne']
    by_cases hμ0 : μ (ball x r) = 0
    · have h0 : a =ᵐ[μ] 0 := by
        filter_upwards [hsupp, measure_eq_zero_iff_ae_notMem.1 hμ0] with y hy hmem using hy hmem
      rw [eLpNorm_congr_ae h0, eLpNorm_zero]
      exact ENNReal.zero_lt_top
    · exact hnorm.trans_lt (ENNReal.rpow_ne_top_of_ne_zero hμ0 hμ.ne).lt_top
  · have : IsFiniteMeasure μ := ⟨hμ⟩
    exact (memLp_const _).ae_eq hae.symm

/-- On a space of infinite total measure, every `(1, q)`-atom has integral zero (the constant
atom only exists when `μ univ < ∞`). -/
theorem IsHardyAtom.integral_eq_zero (hμ : μ univ = ∞) (ha : IsHardyAtom a q μ) :
    ∫ y, a y ∂μ = 0 := by
  rcases ha with ⟨_, _, _, _, _, _, hmean⟩ | ⟨_, hlt, _⟩
  · exact hmean
  · exact absurd hμ hlt.ne

/-- Being a `(1, q)`-atom is invariant under almost everywhere equality. -/
theorem IsHardyAtom.congr_ae (ha : IsHardyAtom a q μ) (hab : a =ᵐ[μ] b) :
    IsHardyAtom b q μ := by
  rcases ha with ⟨hq, hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | ⟨hq, hμ, hae⟩
  · refine IsHardyAtom.of_ball hq hr hμ (hmeas.congr hab) ?_ ?_ ?_
    · filter_upwards [hsupp, hab] with y hy heq hmem using heq ▸ hy hmem
    · rwa [← eLpNorm_congr_ae hab]
    · rwa [← integral_congr_ae hab]
  · exact IsHardyAtom.of_const hq hμ (hab.symm.trans hae)

/-- Exponent monotonicity for atoms: for `1 ≤ q₂ ≤ q₁`, every `(1, q₁)`-atom is a
`(1, q₂)`-atom. -/
theorem IsHardyAtom.mono_exponent {q₁ q₂ : ℝ≥0∞}
    (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁) (ha : IsHardyAtom a q₁ μ) : IsHardyAtom a q₂ μ := by
  rcases ha with @⟨x, r, _, hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | ⟨_, hμ, hae⟩
  · refine IsHardyAtom.of_ball hq₂ hr hμ hmeas hsupp ?_ hmean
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
  · exact IsHardyAtom.of_const hq₂ hμ hae

/-- Every `(1, q)`-atom has `L¹` seminorm at most `1`. -/
theorem IsHardyAtom.eLpNorm_one_le_one (ha : IsHardyAtom a q μ) : eLpNorm a 1 μ ≤ 1 := by
  rcases ha.mono_exponent le_rfl ha.one_le with ⟨_, _, _, _, _, hnorm, _⟩ | ⟨_, hμ, hae⟩
  · simpa using hnorm
  · rw [eLpNorm_congr_ae hae, eLpNorm_const' (c := _) one_ne_zero ENNReal.one_ne_top]
    by_cases hμ0 : μ univ = 0
    · simp [hμ0]
    · simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
      rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hμ0 hμ.ne),
        ENNReal.ofReal_toReal hμ.ne, ENNReal.inv_mul_cancel hμ0 hμ.ne]

/-- Every `(1, q)`-atom is integrable. -/
theorem IsHardyAtom.integrable (ha : IsHardyAtom a q μ) : Integrable a μ :=
  memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_pos zero_lt_one).2
    (ha.eLpNorm_one_le_one.trans_lt ENNReal.one_lt_top)

end TauCeti
