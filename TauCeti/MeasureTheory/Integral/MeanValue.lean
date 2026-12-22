/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered

/-!
# A mean value theorem for integrals with an interior point

Mathlib's first mean value theorem for integrals (`exists_eq_const_mul_setIntegral_of_nonneg`)
writes `∫ F w dμ` as `F ξ ∫ w dμ` for a weight `w ≥ 0` and a continuous `F` on a connected set,
with `ξ` in that set; for a closed interval `[a, b]` this is a point of `[a, b]`. When `μ` has atoms
at `a` or `b`, the endpoints cannot simply be discarded: here `ξ` is placed in the open interval
`(a, b)` as soon as the points where `w ≠ 0` and the integrand is given by a value of `F` at an
interior point have positive `μ`-measure.

The integrand need not be of the form `F t · w t`. It suffices that `g t = F η · w t` for some
`η ∈ [a, b]` depending on `t`, which is how the remainders of interpolation and quadrature formulas
arrive: `f t - p t = f⁽ᴺ⁾(η) / N! · ω t` with an unknown point `η` depending on `t`.

## Main results

* `TauCeti.exists_mem_Ioo_integral_eq_mul_integral`: if `w` is integrable and `w ≥ 0` almost
  everywhere, `F` is continuous on `[a, b]`, `g t = F η · w t` with `η ∈ [a, b]` almost
  everywhere, and the set of `t` with `w t ≠ 0` and `g t = F η · w t` for some `η ∈ (a, b)` is
  not `μ`-null, then `∫ g dμ = F ξ ∫ w dμ` for some `ξ ∈ (a, b)`.

## Implementation notes

Let `c = ∫ g / ∫ w`. If `F` takes the value `c` nowhere on `(a, b)`, then by the intermediate value
theorem `F - c` has constant sign on `(a, b)`, hence weakly on `[a, b]` by continuity. Then
`g - c w` has that sign almost everywhere and integrates to `0`, so it vanishes almost everywhere;
at a point of the non-null set this contradicts the strict sign of `F - c` on `(a, b)`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c : ℝ} {F : ℝ → ℝ} {g w : α → ℝ}

/-- The contradiction behind `exists_mem_Ioo_integral_eq_mul_integral`: the mean `c` cannot lie
strictly below every value of `F` on `(a, b)`. -/
private theorem false_of_forall_lt (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hg : Integrable g μ) (hw : Integrable w μ) (hw0 : 0 ≤ᵐ[μ] w)
    (hIcc : ∀ᵐ t ∂μ, ∃ η ∈ Icc a b, g t = F η * w t)
    (hIoo : μ {t | w t ≠ 0 ∧ ∃ η ∈ Ioo a b, g t = F η * w t} ≠ 0)
    (hc : ∫ t, g t ∂μ = c * ∫ t, w t ∂μ) (hlt : ∀ ξ ∈ Ioo a b, c < F ξ) : False := by
  -- By continuity, `c ≤ F` on the closure `[a, b]` of `(a, b)`.
  have hle (η : ℝ) (hη : η ∈ Icc a b) : c ≤ F η := by
    have hη' : η ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    exact ContinuousWithinAt.closure_le hη' continuousWithinAt_const
      ((hF η hη).mono Ioo_subset_Icc_self) fun ξ hξ ↦ (hlt ξ hξ).le
  have hgw : Integrable (fun t ↦ g t - c * w t) μ := hg.sub (hw.const_mul c)
  have h0 : 0 ≤ᵐ[μ] fun t ↦ g t - c * w t := by
    filter_upwards [hIcc, hw0] with t ⟨η, hη, ht⟩ hwt
    rw [Pi.zero_apply, ht, ← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (hle η hη)) hwt
  have hzero : (fun t ↦ g t - c * w t) =ᵐ[μ] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg_ae h0 hgw, integral_sub hg (hw.const_mul c),
      integral_const_mul, hc, sub_self]
  obtain ⟨t, ⟨hwt, η, hη, ht⟩, ht0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIoo
    (ae_restrict_of_ae hzero)
  simp only [Pi.zero_apply, ht, ← sub_mul] at ht0
  exact hwt ((mul_eq_zero.1 ht0).resolve_left (sub_pos.2 (hlt η hη)).ne')

/-- **The first mean value theorem for integrals, with an interior point.** Let `w` be integrable
and `μ`-almost everywhere nonnegative, let `g` be almost everywhere strongly measurable, and let
`F` be continuous on `[a, b]`. Suppose that for `μ`-almost every `t` the integrand is
`g t = F η * w t` for some `η ∈ [a, b]`, and that the points `t` with `w t ≠ 0` and
`g t = F η * w t` for some `η ∈ (a, b)` do not form a `μ`-null set. Then
`∫ g dμ = F ξ * ∫ w dμ` for some `ξ ∈ (a, b)`.

The measure `μ` may have atoms at `a` and `b`: only the non-null set of the hypothesis needs
interior points. -/
theorem exists_mem_Ioo_integral_eq_mul_integral (hF : ContinuousOn F (Icc a b))
    (hg : AEStronglyMeasurable g μ) (hw : Integrable w μ) (hw0 : 0 ≤ᵐ[μ] w)
    (hIcc : ∀ᵐ t ∂μ, ∃ η ∈ Icc a b, g t = F η * w t)
    (hIoo : μ {t | w t ≠ 0 ∧ ∃ η ∈ Ioo a b, g t = F η * w t} ≠ 0) :
    ∃ ξ ∈ Ioo a b, ∫ t, g t ∂μ = F ξ * ∫ t, w t ∂μ := by
  -- `g` is integrable: `|g| ≤ C w` for a bound `C` of `|F|` on `[a, b]`.
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  replace hg : Integrable g μ := by
    refine (hw.norm.const_mul C).mono' hg ?_
    filter_upwards [hIcc] with t ⟨η, hη, ht⟩
    rw [ht, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC η hη) (norm_nonneg _)
  obtain ⟨-, -, η₀, hη₀, -⟩ := nonempty_of_measure_ne_zero hIoo
  have hab : a < b := hη₀.1.trans hη₀.2
  have hI : 0 < ∫ t, w t ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae hw0 hw).2 (pos_iff_ne_zero.2 fun h ↦ hIoo ?_)
    exact measure_mono_null (fun t ht ↦ ht.1) h
  set c := (∫ t, g t ∂μ) / ∫ t, w t ∂μ
  have hc : ∫ t, g t ∂μ = c * ∫ t, w t ∂μ := (div_mul_cancel₀ _ hI.ne').symm
  suffices ∃ ξ ∈ Ioo a b, F ξ = c from
    let ⟨ξ, hξ, hFξ⟩ := this
    ⟨ξ, hξ, hFξ ▸ hc⟩
  by_contra! hne
  -- By the intermediate value theorem, `F - c` has constant sign on `(a, b)`.
  have hsign : (∀ ξ ∈ Ioo a b, c < F ξ) ∨ ∀ ξ ∈ Ioo a b, F ξ < c := by
    by_contra! h
    obtain ⟨⟨ξ₁, hξ₁, h₁⟩, ξ₂, hξ₂, h₂⟩ := h
    obtain ⟨ξ, hξ, hFξ⟩ := isPreconnected_Ioo.intermediate_value hξ₁ hξ₂
      (hF.mono Ioo_subset_Icc_self) ⟨h₁, h₂⟩
    exact hne ξ hξ hFξ
  rcases hsign with hlt | hgt
  · exact false_of_forall_lt hab hF hg hw hw0 hIcc hIoo hc hlt
  · -- The other sign is the first one for `-F`, `-g` and `-c`.
    refine false_of_forall_lt (F := -F) (g := -g) (c := -c) hab hF.neg hg.neg hw hw0 ?_ ?_ ?_
      fun ξ hξ ↦ neg_lt_neg (hgt ξ hξ)
    · filter_upwards [hIcc] with t ⟨η, hη, ht⟩
      exact ⟨η, hη, by simp [ht]⟩
    · refine fun h ↦ hIoo (measure_mono_null ?_ h)
      rintro t ⟨hwt, η, hη, ht⟩
      exact ⟨hwt, η, hη, by simp [ht]⟩
    · simp only [Pi.neg_apply, integral_neg, hc, neg_mul]

end TauCeti
