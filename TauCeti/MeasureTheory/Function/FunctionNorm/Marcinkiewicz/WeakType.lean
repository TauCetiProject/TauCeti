/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.DilationGap
public import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz.Basic
import TauCeti.Algebra.Order.Archimedean.Basic

/-!
# The Marcinkiewicz norm and the weak-type quantity

For a gauge `ψ`, the Marcinkiewicz norm `‖f‖_{M_ψ} = sup_{t > 0} ψ(t)⁻¹ ∫₀ᵗ f*` dominates the
weak-type quantity `‖f‖'_{M_ψ} = sup_{t > 0} t f*(t) / ψ(t)`
(`TauCeti.FunctionNorm.iSup_mul_decreasingRearrangement_div_le_marcinkiewicz`). This file proves
the reverse comparison when `ψ` has a uniform lower dilation gap: if `c ψ(t) ≤ ψ(s t)` for all
`t > 0`, with `s > 1` and `c > 1`, then

`‖f‖_{M_ψ} ≤ (s - 1) / (c - 1) ‖f‖'_{M_ψ}`.

The bound `t f*(t) ≤ C ψ(t)` and the antitonicity of `f*` give `f* ≤ C ψ(a) / a` on each
interval `(a, s a]` with `a = t / s ^ (k + 1)`, so the integral of `f*` over that interval is at
most `(s - 1) C ψ(a) ≤ (s - 1) c⁻¹ ^ (k + 1) C ψ(t)`, by iterating the gap. These intervals cover
`(0, t]`, and summing the geometric series gives `∫₀ᵗ f* ≤ (s - 1) / (c - 1) C ψ(t)`. No
monotonicity or sign condition on `ψ` is needed.

Consequently, under a uniform lower gap, a class has finite Marcinkiewicz norm exactly when its
weak-type quantity is finite, and on the Marcinkiewicz space `M_ψ(μ)` the two are equivalent. For
the power gauge `ψ(t) = t ^ (1 - 1 / p)` with `1 < p`, the weak-type quantity is the weak `Lᵖ`
quasi-norm `sup_{t > 0} t ^ (1 / p) f*(t)`.

## Main results

* `MeasureTheory.Measure.integratedDecreasingRearrangement_le_of_mul_decreasingRearrangement_le`:
  `t f*(t) ≤ C ψ(t)` for every `t > 0` implies `∫₀ᵗ f* ≤ (s - 1) / (c - 1) C ψ(t)`.
* `TauCeti.FunctionNorm.marcinkiewicz_le_mul_iSup_mul_decreasingRearrangement_div`:
  `‖f‖_{M_ψ} ≤ (s - 1) / (c - 1) ‖f‖'_{M_ψ}`.
* `TauCeti.HasLowerDilationGap.exists_marcinkiewicz_le_mul_iSup_mul_decreasingRearrangement_div`:
  under a uniform lower dilation gap, one constant bounds `‖f‖_{M_ψ}` by `‖f‖'_{M_ψ}` for every
  measure and every class.
* `TauCeti.FunctionNorm.marcinkiewicz_lt_top_iff_iSup_mul_decreasingRearrangement_div_lt_top`:
  under a uniform lower dilation gap, `‖f‖_{M_ψ}` is finite exactly when `‖f‖'_{M_ψ}` is.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Lemma 3.31.
* B. de Pagter and F. A. Sukochev, *The Grothendieck property in Marcinkiewicz spaces*,
  arXiv:1912.01162, §5.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞} {ψ : ℝ → ℝ}

/-- Let `c ψ(t) ≤ ψ(s t)` for every `t > 0`, where `s > 1` and `c > 1`. If `t f*(t) ≤ C ψ(t)` for
every `t > 0`, then `∫₀ᵗ f* ≤ (s - 1) / (c - 1) C ψ(t)` for every `t`. -/
theorem integratedDecreasingRearrangement_le_of_mul_decreasingRearrangement_le {s c : ℝ}
    (hs : 1 < s) (hc : 1 < c) (h : ∀ t, 0 < t → c * ψ t ≤ ψ (s * t)) {C : ℝ≥0∞}
    (hf : ∀ t, 0 < t →
      ENNReal.ofReal t * μ.decreasingRearrangement f t ≤ C * ENNReal.ofReal (ψ t))
    (t : ℝ) :
    μ.integratedDecreasingRearrangement f t ≤
      ENNReal.ofReal ((s - 1) / (c - 1)) * C * ENNReal.ofReal (ψ t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [μ.integratedDecreasingRearrangement_of_nonpos f ht]
    exact zero_le
  have hs₀ : 0 < s := zero_lt_one.trans hs
  have hc₀ : 0 < c := zero_lt_one.trans hc
  -- On `(a, s a]` with `a = t / s ^ (k + 1)`, the antitone `f*` is at most `f*(a) ≤ C ψ(a) / a`,
  -- so the integral over this interval is at most `(s - 1) C ψ(a) ≤ (s - 1) c⁻¹ ^ (k + 1) C ψ(t)`.
  have hpiece (k : ℕ) : ∫⁻ u in Ioc (t / s ^ (k + 1)) (t / s ^ k), μ.decreasingRearrangement f u ≤
      ENNReal.ofReal ((s - 1) * c⁻¹ ^ (k + 1)) * (C * ENNReal.ofReal (ψ t)) := by
    set a := t / s ^ (k + 1)
    have ha : 0 < a := by positivity
    have hlen : t / s ^ k - a = (s - 1) * a := by
      simp only [a]
      field_simp
      ring
    calc ∫⁻ u in Ioc a (t / s ^ k), μ.decreasingRearrangement f u
        ≤ ∫⁻ _ in Ioc a (t / s ^ k), μ.decreasingRearrangement f a :=
          setLIntegral_mono' measurableSet_Ioc fun u hu ↦
            μ.antitone_decreasingRearrangement f hu.1.le
      _ = ENNReal.ofReal (s - 1) * (ENNReal.ofReal a * μ.decreasingRearrangement f a) := by
          rw [setLIntegral_const, Real.volume_Ioc, hlen, ENNReal.ofReal_mul (by linarith)]
          ring
      _ ≤ ENNReal.ofReal (s - 1) * (C * ENNReal.ofReal (ψ a)) :=
          mul_le_mul_right (hf a ha) _
      _ ≤ ENNReal.ofReal (s - 1) * (C * ENNReal.ofReal (c⁻¹ ^ (k + 1) * ψ t)) := by
          gcongr
          exact TauCeti.apply_div_pow_le_inv_pow_mul hs₀ hc₀ h ht (k + 1)
      _ = ENNReal.ofReal ((s - 1) * c⁻¹ ^ (k + 1)) * (C * ENNReal.ofReal (ψ t)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by linarith)]
          ring
  -- The geometric series `∑ (s - 1) c⁻¹ ^ (k + 1)` sums to `(s - 1) / (c - 1)`.
  have hr : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hgeom : Summable fun k : ℕ ↦ (s - 1) * c⁻¹ ^ (k + 1) := by
    simpa only [pow_succ, ← mul_assoc] using
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left (s - 1)).mul_right c⁻¹
  have hsum : ∑' k : ℕ, (s - 1) * c⁻¹ ^ (k + 1) = (s - 1) / (c - 1) := by
    simp only [pow_succ, ← mul_assoc]
    rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
    have : c - 1 ≠ 0 := by linarith
    field_simp
  rw [integratedDecreasingRearrangement_apply]
  calc ∫⁻ u in Ioc 0 t, μ.decreasingRearrangement f u
      ≤ ∫⁻ u in ⋃ k : ℕ, Ioc (t / s ^ (k + 1)) (t / s ^ k), μ.decreasingRearrangement f u :=
        lintegral_mono_set (TauCeti.iUnion_Ioc_div_pow_succ_div_pow hs t).superset
    _ ≤ ∑' k : ℕ, ∫⁻ u in Ioc (t / s ^ (k + 1)) (t / s ^ k), μ.decreasingRearrangement f u :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((s - 1) * c⁻¹ ^ (k + 1)) * (C * ENNReal.ofReal (ψ t)) :=
        tsum_le_tsum hpiece
    _ = ENNReal.ofReal ((s - 1) / (c - 1)) * C * ENNReal.ofReal (ψ t) := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (by linarith) (by positivity)) hgeom, hsum, mul_assoc]

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ψ : ℝ → ℝ}

namespace FunctionNorm

/-- **Comparison of the Marcinkiewicz norm with the weak-type quantity.** If
`c ψ(t) ≤ ψ(s t)` for every `t > 0`, where `s > 1` and `c > 1`, then
`‖f‖_{M_ψ} ≤ (s - 1) / (c - 1) sup_{t > 0} t f*(t) / ψ(t)`. -/
theorem marcinkiewicz_le_mul_iSup_mul_decreasingRearrangement_div {s c : ℝ} (hs : 1 < s)
    (hc : 1 < c) (h : ∀ t, 0 < t → c * ψ t ≤ ψ (s * t)) (f : α →ₘ[μ] ℝ≥0∞) :
    marcinkiewicz μ ψ f ≤ ENNReal.ofReal ((s - 1) / (c - 1)) *
      ⨆ (t : ℝ) (_ : 0 < t),
        ENNReal.ofReal t * μ.decreasingRearrangement f t / ENNReal.ofReal (ψ t) := by
  set W := ⨆ (t : ℝ) (_ : 0 < t),
    ENNReal.ofReal t * μ.decreasingRearrangement f t / ENNReal.ofReal (ψ t)
  rcases eq_or_ne W ∞ with hW | hW
  · rw [hW, ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos (sub_pos.2 hs) (sub_pos.2 hc))).ne']
    exact le_top
  rw [marcinkiewicz_le_iff (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW)]
  refine fun t _ ↦ μ.integratedDecreasingRearrangement_le_of_mul_decreasingRearrangement_le
    hs hc h (fun u hu ↦ ?_) t
  rw [← ENNReal.div_le_iff_le_mul (Or.inr hW) (Or.inl ENNReal.ofReal_ne_top)]
  exact le_iSup₂_of_le u hu le_rfl

end FunctionNorm

/-- If `ψ` has a uniform lower dilation gap, then a single finite constant bounds the
Marcinkiewicz norm `‖f‖_{M_ψ}` by the weak-type quantity `sup_{t > 0} t f*(t) / ψ(t)`, for every
measure and every class `f`. -/
theorem HasLowerDilationGap.exists_marcinkiewicz_le_mul_iSup_mul_decreasingRearrangement_div
    (hgap : HasLowerDilationGap ψ (𝓟 (Ioi 0))) :
    ∃ C : ℝ, ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α →ₘ[μ] ℝ≥0∞),
      FunctionNorm.marcinkiewicz μ ψ f ≤ ENNReal.ofReal C *
        ⨆ (t : ℝ) (_ : 0 < t),
          ENNReal.ofReal t * μ.decreasingRearrangement f t / ENNReal.ofReal (ψ t) := by
  obtain ⟨s, hs, c, hc, h⟩ := hasLowerDilationGap_principal_iff.1 hgap
  exact ⟨(s - 1) / (c - 1), fun _ f ↦
    FunctionNorm.marcinkiewicz_le_mul_iSup_mul_decreasingRearrangement_div hs hc h f⟩

namespace FunctionNorm

/-- If `ψ` has a uniform lower dilation gap, then a class has finite Marcinkiewicz norm exactly
when its weak-type quantity `sup_{t > 0} t f*(t) / ψ(t)` is finite. -/
theorem marcinkiewicz_lt_top_iff_iSup_mul_decreasingRearrangement_div_lt_top
    (hgap : HasLowerDilationGap ψ (𝓟 (Ioi 0))) (f : α →ₘ[μ] ℝ≥0∞) :
    marcinkiewicz μ ψ f < ∞ ↔
      ⨆ (t : ℝ) (_ : 0 < t),
        ENNReal.ofReal t * μ.decreasingRearrangement f t / ENNReal.ofReal (ψ t) < ∞ := by
  refine ⟨(iSup_mul_decreasingRearrangement_div_le_marcinkiewicz ψ f).trans_lt, fun hW ↦ ?_⟩
  obtain ⟨C, hC⟩ :=
    hgap.exists_marcinkiewicz_le_mul_iSup_mul_decreasingRearrangement_div
  exact (hC μ f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW)

end FunctionNorm

end TauCeti
