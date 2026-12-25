/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# `(1, q)`-atoms

This file defines the `(1, q)`-atoms of Coifman and Weiss (1977) on a pseudometric measure space
`(X, d, μ)` for scalar-valued functions `a : X → 𝕜` (`[RCLike 𝕜]`, covering `ℝ` and `ℂ`).

For `1 ≤ q ≤ ∞`, a **`(1, q)`-atom** (`TauCeti.IsHardyAtom a q μ`) is either:

* a *ball atom*: a function `a` vanishing almost everywhere outside an open ball `B = ball x r`
  (`r > 0`), with `eLpNorm a q μ ≤ μ(B)^(1/q - 1)` and `∫ a ∂μ = 0` (where
  `1 / q.toReal - 1 = -1` in `ℝ` for `q = ∞`, since `(∞).toReal = 0`); or
* a *constant atom* (when `μ(univ) < ∞`): a function equal almost everywhere to `μ(univ)⁻¹`.

Requiring `1 ≤ q` (with `[RCLike 𝕜]`, hence `[CompleteSpace 𝕜]`) ensures every atom is integrable
(and a.e. strongly measurable via `eLpNorm`), so `∫ a ∂μ = 0` is always a genuine Bochner integral
rather than a junk value. Coifman–Weiss's atomic Hardy space `H¹_q` uses `1 < q ≤ ∞`; `q = 1` is
included since all basic `L¹` and exponent-monotonicity properties hold for `1 ≤ q ≤ ∞`.

## Main declarations

* `TauCeti.IsHardyAtom`: `(1, q)`-atoms (ball atoms and, when `μ(univ) < ∞`, the constant atom).
* `TauCeti.isHardyAtom_zero_iff`, `isHardyAtom_measure_zero_iff`, `isHardyAtom_congr_ae`:
  characterizations for the zero function, the zero measure, and a.e.-equivalent functions.
* `TauCeti.IsHardyAtom.one_le`, `memLp`, `aestronglyMeasurable`, `integral_eq_zero`, `congr_ae`,
  `mono_exponent`, `eLpNorm_one_le_one`, `integrable`: basic `L¹`/measurability API.
* `TauCeti.eLpNorm_const_inv_measure_univ_le`: `μ(univ)⁻¹` has norm at most `μ(univ)^(1/q - 1)`.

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

Either `a` is supported a.e. on an open ball `B = ball x r` (`r > 0`) with
`eLpNorm a q μ ≤ (μ B) ^ (1 / q.toReal - 1)` and `∫ y, a y ∂μ = 0`, or `μ univ < ∞` and `a` is
a.e. equal to the normalized constant `(μ univ)⁻¹`. When `q = ∞`, `1 / q.toReal - 1 = -1` in `ℝ`,
so the size bound reads `eLpNorm a ∞ μ ≤ (μ B)⁻¹`. -/
inductive IsHardyAtom (a : X → 𝕜) (q : ℝ≥0∞) (μ : Measure X) : Prop
  | of_ball {x : X} {r : ℝ} (hq : 1 ≤ q) (hr : 0 < r)
      (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → a y = 0)
      (hnorm : eLpNorm a q μ ≤ μ (ball x r) ^ (1 / q.toReal - 1))
      (hmean : ∫ y, a y ∂μ = 0) : IsHardyAtom a q μ
  | of_const (hq : 1 ≤ q) (hμ : μ univ < ∞)
      (hae : a =ᵐ[μ] fun _ ↦ (RCLike.ofReal (μ univ).toReal⁻¹ : 𝕜)) : IsHardyAtom a q μ

/-- Every `(1, q)`-atom has exponent `1 ≤ q`. -/
theorem IsHardyAtom.one_le (ha : IsHardyAtom a q μ) : 1 ≤ q := by
  cases ha <;> assumption

/-- The zero function is a `(1, q)`-atom if and only if `1 ≤ q`. -/
@[to_fun (attr := simp) isHardyAtom_fun_zero_iff]
theorem isHardyAtom_zero_iff : IsHardyAtom (0 : X → 𝕜) q μ ↔ 1 ≤ q := by
  refine ⟨IsHardyAtom.one_le, fun hq ↦ ?_⟩
  rcases isEmpty_or_nonempty X with _ | hX
  · exact .of_const hq (by simp) (Eventually.of_forall isEmptyElim)
  · exact .of_ball (x := hX.some) (r := 1) hq zero_lt_one (by simp) (by simp) (by simp)

/-- Every function is a `(1, q)`-atom for the zero measure if and only if `1 ≤ q`. -/
@[simp]
theorem isHardyAtom_measure_zero_iff : IsHardyAtom a q (0 : Measure X) ↔ 1 ≤ q :=
  ⟨IsHardyAtom.one_le, fun hq ↦ .of_const hq (by simp) (by simp [EventuallyEq])⟩

/-- Every `(1, q)`-atom lies in `L^q`. -/
theorem IsHardyAtom.memLp (ha : IsHardyAtom a q μ) : MemLp a q μ := by
  rcases ha with @⟨x, r, hq, _, hsupp, hnorm, _⟩ | ⟨_, hμ, hae⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne']
    by_cases hμ0 : μ (ball x r) = 0
    · rw [← eLpNorm_restrict_eq_of_ae_compl_eq_zero hsupp, Measure.restrict_eq_zero.mpr hμ0,
        eLpNorm_measure_zero]
      exact ENNReal.zero_lt_top
    · refine hnorm.trans_lt (lt_top_iff_ne_top.2 ?_)
      have : q.toReal⁻¹ ≤ 1 := by
        rcases eq_or_ne q ∞ with rfl | hq'
        · simp
        · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hq' hq)
      simp [ENNReal.rpow_eq_top_iff, hμ0, this]
  · have : IsFiniteMeasure μ := ⟨hμ⟩
    exact (memLp_const _).ae_eq hae.symm

/-- Every `(1, q)`-atom is a.e. strongly measurable. -/
@[fun_prop]
theorem IsHardyAtom.aestronglyMeasurable (ha : IsHardyAtom a q μ) :
    AEStronglyMeasurable a μ :=
  ha.memLp.aestronglyMeasurable

/-- On a space of infinite total measure, every `(1, q)`-atom has integral zero (the constant
atom only exists when `μ univ < ∞`). -/
theorem IsHardyAtom.integral_eq_zero (ha : IsHardyAtom a q μ) (hμ : μ univ = ∞) :
    ∫ y, a y ∂μ = 0 := by
  rcases ha with ⟨_, _, _, _, hmean⟩ | ⟨_, hlt, _⟩
  · exact hmean
  · exact absurd hμ hlt.ne

/-- Being a `(1, q)`-atom is invariant under almost everywhere equality. -/
theorem IsHardyAtom.congr_ae (ha : IsHardyAtom a q μ) (hab : a =ᵐ[μ] b) :
    IsHardyAtom b q μ := by
  rcases ha with @⟨x, r, hq, hr, hsupp, hnorm, hmean⟩ | ⟨hq, hμ, hae⟩
  · refine IsHardyAtom.of_ball (x := x) (r := r) hq hr ?_ ?_ ?_
    · filter_upwards [hsupp, hab] with y hy heq hmem using heq ▸ hy hmem
    · rwa [← eLpNorm_congr_ae hab]
    · rwa [← integral_congr_ae hab]
  · exact IsHardyAtom.of_const hq hμ (hab.symm.trans hae)

/-- Being a `(1, q)`-atom depends only on the almost everywhere equivalence class of the
function. -/
theorem isHardyAtom_congr_ae (hab : a =ᵐ[μ] b) :
    IsHardyAtom a q μ ↔ IsHardyAtom b q μ :=
  ⟨fun ha ↦ ha.congr_ae hab, fun hb ↦ hb.congr_ae hab.symm⟩

/-- Exponent monotonicity for atoms: for `1 ≤ q₂ ≤ q₁`, every `(1, q₁)`-atom is a
`(1, q₂)`-atom. -/
theorem IsHardyAtom.mono_exponent {q₁ q₂ : ℝ≥0∞}
    (ha : IsHardyAtom a q₁ μ) (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁) : IsHardyAtom a q₂ μ := by
  have hmeas := ha.aestronglyMeasurable
  rcases ha with @⟨x, r, _, hr, hsupp, hnorm, hmean⟩ | ⟨_, hμ, hae⟩
  · refine IsHardyAtom.of_ball hq₂ hr hsupp ?_ hmean
    calc eLpNorm a q₂ μ
        ≤ eLpNorm a q₁ μ * μ (ball x r) ^ (1 / q₂.toReal - 1 / q₁.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_compl_eq_zero hq hmeas hsupp
      _ ≤ μ (ball x r) ^ (1 / q₁.toReal - 1) *
            μ (ball x r) ^ (1 / q₂.toReal - 1 / q₁.toReal) := by gcongr
      _ ≤ μ (ball x r) ^ ((1 / q₁.toReal - 1) + (1 / q₂.toReal - 1 / q₁.toReal)) :=
          ENNReal.le_rpow_add _ _ _
      _ = μ (ball x r) ^ (1 / q₂.toReal - 1) := by congr 1; ring
  · exact IsHardyAtom.of_const hq₂ hμ hae

omit [PseudoMetricSpace X] in
/-- The constant function `(μ univ)⁻¹` (`0` if `μ univ` is `0` or `∞`) satisfies the size bound of a
ball atom with `univ` in place of the ball: its `eLpNorm` for `q` and `μ` is at most
`(μ univ) ^ (1 / q.toReal - 1)`, for every measure `μ` and every exponent `q`. -/
theorem eLpNorm_const_inv_measure_univ_le :
    eLpNorm (fun _ : X ↦ (RCLike.ofReal (μ univ).toReal⁻¹ : 𝕜)) q μ ≤
      μ univ ^ (1 / q.toReal - 1) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [aestronglyMeasurable_const]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have hc : ‖(RCLike.ofReal (μ univ).toReal⁻¹ : 𝕜)‖ₑ ≤ (μ univ)⁻¹ := by
    simp only [← ofReal_norm, RCLike.norm_ofReal, ← ENNReal.toReal_inv,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  calc eLpNorm (fun _ : X ↦ (RCLike.ofReal (μ univ).toReal⁻¹ : 𝕜)) q μ
      = ‖(RCLike.ofReal (μ univ).toReal⁻¹ : 𝕜)‖ₑ * μ univ ^ (1 / q.toReal) :=
        eLpNorm_const _ hq hμ
    _ ≤ μ univ ^ (-1 : ℝ) * μ univ ^ (1 / q.toReal) := by
        rw [ENNReal.rpow_neg_one]
        gcongr
    _ ≤ μ univ ^ (1 / q.toReal - 1) :=
        (ENNReal.le_rpow_add _ _ _).trans_eq (by rw [neg_add_eq_sub])

/-- Every `(1, q)`-atom has `L¹` seminorm at most `1`. -/
theorem IsHardyAtom.eLpNorm_one_le_one (ha : IsHardyAtom a q μ) : eLpNorm a 1 μ ≤ 1 := by
  rcases ha.mono_exponent le_rfl ha.one_le with ⟨_, _, _, hnorm, _⟩ | ⟨_, _, hae⟩
  · simpa using hnorm
  · rw [eLpNorm_congr_ae hae]
    exact eLpNorm_const_inv_measure_univ_le.trans_eq (by simp)

/-- Every `(1, q)`-atom is integrable. -/
@[fun_prop]
theorem IsHardyAtom.integrable (ha : IsHardyAtom a q μ) : Integrable a μ :=
  memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_pos zero_lt_one).2
    (ha.eLpNorm_one_le_one.trans_lt ENNReal.one_lt_top)

end TauCeti
