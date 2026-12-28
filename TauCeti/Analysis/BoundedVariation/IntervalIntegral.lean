/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation

/-!
# Bounded variation and interval integrals

A function of bounded variation on `[a, b]` with values in a normed group is interval integrable
(`BoundedVariationOn.intervalIntegrable`, in `Mathlib.Analysis.BoundedVariation`). Here we bound
the distance between such a function and its mean on `[a, b]` by its variation there, and record
that a function of locally bounded variation on an open set is locally integrable there.

## Main results

* `BoundedVariationOn.norm_sub_inv_smul_integral_le`: for `f : ℝ → E` with `E` a real Banach
  space, `a < b` and `y ∈ [a, b]`, `‖f y - (b - a)⁻¹ • ∫_a^b f‖ ≤ eVariationOn f [a, b]`.
* `BoundedVariationOn.intervalIntegrable_comp_of_antitoneOn`: if `f` has bounded variation on `s`
  and `φ` is antitone from `[a, b]` to `s`, then `f ∘ φ` is integrable on `[a, b]`.
* `LocallyBoundedVariationOn.locallyIntegrableOn`: a function of locally bounded variation on an
  open set `s` is locally integrable on `s`.
-/

public section

open Set

/-- On an interval `[a, b]`, a function of bounded variation with values in a real Banach space
differs from its mean by at most its variation. -/
theorem BoundedVariationOn.norm_sub_inv_smul_integral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b y : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hab : a < b) (hy : y ∈ Icc a b) :
    ‖f y - (b - a)⁻¹ • ∫ t in a..b, f t‖ ≤ (eVariationOn f (Icc a b)).toReal := by
  have hba := sub_pos.2 hab
  have heq : f y - (b - a)⁻¹ • ∫ t in a..b, f t = (b - a)⁻¹ • ∫ t in a..b, (f y - f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable (by rw [uIcc_of_le hab.le])), intervalIntegral.integral_const,
      smul_sub, inv_smul_smul₀ hba.ne']
  -- Every value `f y - f t` with `t ∈ (a, b]` is bounded by the variation on `[a, b]`.
  have hint : ‖∫ t in a..b, (f y - f t)‖ ≤ (eVariationOn f (Icc a b)).toReal * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht
      rw [← dist_eq_norm, dist_edist]
      exact ENNReal.toReal_mono hf (eVariationOn.edist_le f hy (Ioc_subset_Icc_self ht))
  rw [abs_of_pos hba] at hint
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hba), inv_mul_le_iff₀ hba]
  exact hint.trans_eq (mul_comm _ _)

/-- If `f` with values in a normed group has bounded variation on `s`, and `φ` is antitone on
`uIcc a b` and maps it into `s`, then `f ∘ φ` is integrable there for a locally finite measure. -/
theorem BoundedVariationOn.intervalIntegrable_comp_of_antitoneOn {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] {f : α → E} {φ : ℝ → α} {s : Set α} {a b : ℝ}
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsLocallyFiniteMeasure μ]
    (hf : BoundedVariationOn f s) (hφ : AntitoneOn φ (uIcc a b)) (hmap : MapsTo φ (uIcc a b) s) :
    IntervalIntegrable (f ∘ φ) μ a b :=
  BoundedVariationOn.intervalIntegrable
    (ne_top_of_le_ne_top hf (eVariationOn.comp_le_of_antitoneOn f φ hφ hmap)) subset_rfl

/-- A function of locally bounded variation on an open set `s`, with values in a normed group, is
locally integrable on `s` for a locally finite measure. -/
theorem LocallyBoundedVariationOn.locallyIntegrableOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {s : Set ℝ} {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsLocallyFiniteMeasure μ]
    (hf : LocallyBoundedVariationOn f s) (hs : IsOpen s) :
    MeasureTheory.LocallyIntegrableOn f s μ := fun x hx ↦ by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  rw [Real.closedBall_eq_Icc] at hsub
  have hle : x - ε ≤ x + ε := by linarith
  exact ⟨Ioc (x - ε) (x + ε),
    mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds (by linarith) (by linarith)),
    ((hf _ _ (hsub (left_mem_Icc.mpr hle)) (hsub (right_mem_Icc.mpr hle))).intervalIntegrable
      (by simpa only [uIcc_of_le hle] using subset_inter hsub subset_rfl)).1⟩
