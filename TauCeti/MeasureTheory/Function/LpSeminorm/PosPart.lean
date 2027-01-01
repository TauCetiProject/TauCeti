/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The `Lᵖ` seminorm of a deviation from a level

The deviation `f - m` of a real function from a level `m` is the difference of its parts
`(f - m)⁺` above and `(m - f)⁺` below the level. For `q ≥ 1` the triangle inequality bounds its
`L^q` seminorm by the sum of theirs. Level-set arguments estimate the two parts separately, for
instance around a median `m`, where each of them vanishes on a set of at least half the measure.

Scaling a real function by a constant `s ≥ 0` scales its positive part, and hence the `L^q`
seminorm of the positive part, by `s`. This is how the right-hand side of an equation enters
after the solution is normalised by a level.

The level may also be a function `A`. Truncating `f` from above at `A` removes the positive part of
`f - A`, so it changes `f` in `L^q` by at most the seminorm of any `D` with `f ≤ A + D`.

## Main declarations

* `TauCeti.eLpNorm_sub_const_le_add`: `‖f - m‖_q ≤ ‖(f - m)⁺‖_q + ‖(m - f)⁺‖_q` for `q ≥ 1`.
* `TauCeti.eLpNorm_posPart_const_mul`: `‖(s f)⁺‖_q = s ‖f⁺‖_q` for `s ≥ 0`.
* `TauCeti.eLpNorm_negPart_le`: `‖f⁻‖_q ≤ ‖f‖_q`.
* `TauCeti.eLpNorm_sub_inf_le`: `‖f - min f A‖_q ≤ ‖D‖_q` if `f ≤ A + D` almost everywhere.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

/-- The deviation of `f` from a level `m` is the difference of `(f - m)⁺` and `(m - f)⁺`, so its
`L^q` seminorm is at most the sum of theirs for `q ≥ 1`. -/
theorem eLpNorm_sub_const_le_add {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (m : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun x => f x - m) q ν ≤
      eLpNorm (fun x => max (f x - m) 0) q ν + eLpNorm (fun x => max (m - f x) 0) q ν := by
  have heq : (fun x => f x - m) =
      (fun x => max (f x - m) 0) - fun x => max (m - f x) 0 := by
    funext x
    simp only [Pi.sub_apply]
    rcases le_total (f x) m with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
  rw [heq]
  exact eLpNorm_sub_le hq

/-- Scaling a real function by `s ≥ 0` scales its positive part, and hence the `L^q` seminorm of
its positive part, by `s`. -/
theorem eLpNorm_posPart_const_mul {α : Type*} [MeasurableSpace α] {ν : Measure α} {s : ℝ}
    (hs : 0 ≤ s) (f : α → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun x => (s * f x)⁺) q ν = ENNReal.ofReal s * eLpNorm (fun x => (f x)⁺) q ν := by
  have h : (fun x => (s * f x)⁺) = s • fun x => (f x)⁺ := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, posPart_def, mul_max_of_nonneg _ _ hs, mul_zero]
  rw [h, eLpNorm_const_smul, Real.eNorm_eq_ofReal hs]

/-- The negative part of a real function is at most its absolute value, so the `L^q` seminorm of
the negative part is at most that of the function. -/
theorem eLpNorm_negPart_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f ν) (q : ℝ≥0∞) :
    eLpNorm (fun x => (f x)⁻) q ν ≤ eLpNorm f q ν :=
  eLpNorm_mono (continuous_negPart.comp_aestronglyMeasurable hf) fun x => by
    rw [Real.norm_of_nonneg (negPart_nonneg _), Real.norm_eq_abs]
    exact sup_le (neg_le_abs (f x)) (abs_nonneg _)

/-- **Truncation error.** If `f ≤ A + D` almost everywhere, then truncating `f` from above at `A`
changes it by at most `‖D‖_q` in `L^q`. -/
theorem eLpNorm_sub_inf_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f A D : α → ℝ}
    (hf : AEStronglyMeasurable f ν) (hA : AEStronglyMeasurable A ν) (hle : f ≤ᵐ[ν] A + D)
    (q : ℝ≥0∞) : eLpNorm (f - f ⊓ A) q ν ≤ eLpNorm D q ν := by
  refine eLpNorm_mono_ae (hf.sub (hf.inf hA)) (hle.mono fun x hx ↦ ?_)
  rw [Pi.sub_apply, Pi.inf_apply, Real.norm_of_nonneg (sub_nonneg.2 inf_le_left), Real.norm_eq_abs]
  exact sub_le_comm.1 (le_inf (sub_le_self _ (abs_nonneg _))
    (sub_le_iff_le_add.2 (hx.trans (add_le_add_right (le_abs_self (D x)) (A x)))))

end TauCeti

namespace MeasureTheory

open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {δ : ℝ} {p : ℝ≥0∞}

/-- A vanishing positive part of the shortfall gives an almost sure lower bound. -/
theorem ae_le_of_eLpNorm_max_sub_eq_zero (hp : p ≠ 0)
    (h : eLpNorm (fun x ↦ max (δ - f x) 0) p μ = 0) : ∀ᵐ x ∂μ, δ ≤ f x := by
  filter_upwards [(eLpNorm_eq_zero_iff hp).1 h] with x hx
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq hx)

/-- The shortfall below a level is dominated in Lᵖ by the distance to any function above it. -/
theorem _root_.AEMeasurable.eLpNorm_max_sub_le (hf : AEMeasurable f μ)
    (hg : ∀ᵐ x ∂μ, δ ≤ g x) :
    eLpNorm (fun x ↦ max (δ - f x) 0) p μ ≤ eLpNorm (fun x ↦ g x - f x) p μ := by
  refine eLpNorm_mono_ae ((hf.const_sub δ).max aemeasurable_const).aestronglyMeasurable
    (hg.mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_sub_right hx _).trans (Real.le_norm_self _)) (norm_nonneg _)

end MeasureTheory
