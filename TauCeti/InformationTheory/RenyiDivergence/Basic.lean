/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.InformationTheory.Hellinger.Integral

/-!
# Rényi divergence

The Rényi divergence `renyiDiv` is defined from `hellingerIntegral`.
The lemmas `renyiDiv_eq_top_iff` and `renyiDiv_ne_top_iff` characterize when it is infinite
or finite, respectively. The computation lemmas `renyiDiv_eq_top_of_hellingerIntegral_eq_zero`
and `renyiDiv_eq_top_of_hellingerIntegral_eq_top` cover the two exceptional values of the integral,
and `renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top` gives the logarithmic formula otherwise.
For finite measures and orders in `(0, 1)`, `renyiDiv_eq_top_iff_mutuallySingular` characterizes
infinite divergence using `hellingerIntegral_lt_top` and `hellingerIntegral_eq_zero_iff`.
The skew symmetry `ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub` follows from
`hellingerIntegral_one_sub`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Definition 2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Rényi divergence of order `α` from `P` to `Q`. For probability measures and
`0 < α` with `α ≠ 1`, this is the divergence of van Erven and Harremoës (Definition 2).
It is infinite when `hellingerIntegral α P Q` is zero or infinite, and otherwise is
`ENNReal.ofReal` of the real logarithm of that integral divided by `α - 1`. -/
noncomputable def renyiDiv (α : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  if hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ then ∞
  else ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1))

/-- The Rényi divergence is infinite exactly when the Hellinger integral is zero or infinite. -/
@[simp]
theorem renyiDiv_eq_top_iff {α : ℝ} {P Q : Measure X} :
    renyiDiv α P Q = ∞ ↔ hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ := by
  by_cases h : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rw [renyiDiv, ite_eq_left h]
    exact iff_of_true rfl h
  · rw [renyiDiv, ite_eq_right h]
    exact iff_of_false ENNReal.ofReal_ne_top h

/-- The Rényi divergence is finite exactly when the Hellinger integral is nonzero and finite.
This is not a `simp` rule because `renyiDiv_eq_top_iff` already gives the same normal form
under negation. -/
theorem renyiDiv_ne_top_iff {α : ℝ} {P Q : Measure X} :
    renyiDiv α P Q ≠ ∞ ↔ hellingerIntegral α P Q ≠ 0 ∧ hellingerIntegral α P Q ≠ ∞ := by
  simpa only [ne_eq, not_or] using not_congr renyiDiv_eq_top_iff

/-- For finite measures `P` and `Q` and `0 < α < 1`, the Rényi divergence is infinite exactly
when `P` and `Q` are mutually singular (cf. van Erven and Harremoës, Theorem 24). -/
theorem renyiDiv_eq_top_iff_mutuallySingular {P Q : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    renyiDiv α P Q = ∞ ↔ P ⟂ₘ Q := by
  have hfinite : hellingerIntegral α P Q ≠ ∞ :=
    (hellingerIntegral_lt_top hα0.le hα1.le).ne
  rw [renyiDiv_eq_top_iff, or_iff_left hfinite, hellingerIntegral_eq_zero_iff hα0 hα1]

/-- The Rényi divergence is infinite when the Hellinger integral is zero. -/
theorem renyiDiv_eq_top_of_hellingerIntegral_eq_zero {α : ℝ} {P Q : Measure X}
    (h : hellingerIntegral α P Q = 0) : renyiDiv α P Q = ∞ :=
  renyiDiv_eq_top_iff.mpr (Or.inl h)

/-- The Rényi divergence is infinite when the Hellinger integral is infinite. -/
theorem renyiDiv_eq_top_of_hellingerIntegral_eq_top {α : ℝ} {P Q : Measure X}
    (h : hellingerIntegral α P Q = ∞) : renyiDiv α P Q = ∞ :=
  renyiDiv_eq_top_iff.mpr (Or.inr h)

/-- For a nonzero finite Hellinger integral, the Rényi divergence is its real logarithm
divided by `α - 1`, converted to `ℝ≥0∞` by `ENNReal.ofReal`. -/
theorem renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top {α : ℝ} {P Q : Measure X}
    (h₀ : hellingerIntegral α P Q ≠ 0) (htop : hellingerIntegral α P Q ≠ ∞) :
    renyiDiv α P Q = ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1)) := by
  rw [renyiDiv, ite_eq_right (fun h ↦ h.elim h₀ htop)]

/-- For `0 < α < 1`, swapping the measures and complementing the order preserves
the weighted Rényi divergence for arbitrary measures, with weights embedded by
`ENNReal.ofReal` (cf. van Erven and Harremoës, Proposition 2). -/
theorem ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub {P Q : Measure X} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ENNReal.ofReal (1 - α) * renyiDiv α P Q =
      ENNReal.ofReal α * renyiDiv (1 - α) Q P := by
  have hswap : hellingerIntegral (1 - α) Q P = hellingerIntegral α P Q :=
    hellingerIntegral_one_sub α Q P
  by_cases h : renyiDiv α P Q = ∞
  · have htop : renyiDiv (1 - α) Q P = ∞ :=
      renyiDiv_eq_top_iff.mpr (hswap ▸ renyiDiv_eq_top_iff.mp h)
    rw [h, htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hα₁)),
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hα₀)]
  · obtain ⟨hzero, htop⟩ := renyiDiv_ne_top_iff.mp h
    have hzeroSwap : hellingerIntegral (1 - α) Q P ≠ 0 := hswap ▸ hzero
    have htopSwap : hellingerIntegral (1 - α) Q P ≠ ∞ := hswap ▸ htop
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hzero htop,
      renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hzeroSwap htopSwap, hswap,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hα₁.le), ← ENNReal.ofReal_mul hα₀.le]
    congr 1
    have hleft : 1 - α = -(α - 1) := by ring
    have hden : (1 - α) - 1 = -α := sub_sub_cancel_left 1 α
    rw [hden, hleft]
    have hαne : α ≠ 0 := ne_of_gt hα₀
    have hαsubne : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁.ne
    field_simp [hαne, hαsubne]

end TauCeti
