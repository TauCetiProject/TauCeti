/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Tail integrals as absolutely continuous functions

For `f` integrable on `(c, ∞)` the tail `x ↦ ∫ y in Ioi x, f y` is absolutely continuous on compact
subintervals of `[c, ∞)`, with derivative `-f x` at almost every `x > c` if the values lie in a
complete space. No continuity of `f` is needed; at a point of continuity the derivative is given by
`MeasureTheory.IntegrableOn.hasDerivAt_integral_Ioi` in
`TauCeti.MeasureTheory.Integral.IntegralEqImproper`.

## Main results

* `MeasureTheory.IntegrableOn.absolutelyContinuousOnInterval_integral_Ioi`: absolute continuity.
* `MeasureTheory.IntegrableOn.ae_hasDerivAt_integral_Ioi`: the derivative almost everywhere.
-/

public section

open Set

namespace MeasureTheory.IntegrableOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {c : ℝ}

/-- The tail integral of a function integrable on `(c, ∞)` is absolutely continuous on compact
subintervals of `[c, ∞)`. -/
theorem absolutelyContinuousOnInterval_integral_Ioi (hf : IntegrableOn f (Ioi c)) {a b : ℝ}
    (ha : c ≤ a) (hb : c ≤ b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ y in Ioi x, f y) a b := by
  have hi : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.2 (hf.mono_set fun x hx ↦ (le_min ha hb).trans_lt hx.1)
  have h := (hi.absolutelyContinuousOnInterval_intervalIntegral_left right_mem_uIcc).add
    ((LipschitzWith.const (∫ y in Ioi b, f y)).lipschitzOnWith.absolutelyContinuousOnInterval)
  exact h.congr fun x hx ↦ intervalIntegral.integral_interval_add_Ioi
    (hf.mono_set (Ioi_subset_Ioi ((le_min ha hb).trans hx.1))) (hf.mono_set (Ioi_subset_Ioi hb))

/-- The tail integral of a function `f` integrable on `(c, ∞)`, with values in a complete space, has
derivative `-f x` at almost every `x > c`. -/
theorem ae_hasDerivAt_integral_Ioi [CompleteSpace E] (hf : IntegrableOn f (Ioi c)) :
    ∀ᵐ x, x ∈ Ioi c → HasDerivAt (fun x ↦ ∫ y in Ioi x, f y) (-f x) x := by
  have hn (n : ℕ) : c ≤ c + n := le_add_of_nonneg_right n.cast_nonneg
  have h (n : ℕ) : ∀ᵐ x, x ∈ uIcc c (c + n) → HasDerivAt (fun t ↦ ∫ y in t..c + n, f y) (-f x) x :=
    (intervalIntegrable_iff.2 (hf.mono_set fun x hx ↦ (le_min le_rfl (hn n)).trans_lt hx.1)
      ).ae_hasDerivAt_intervalIntegral_left right_mem_uIcc
  filter_upwards [ae_all_iff.2 h] with x hx (hcx : c < x)
  obtain ⟨n, hxn⟩ := exists_nat_ge (x - c)
  have hmem : x ∈ uIcc c (c + n) := by
    rw [uIcc_of_le (hn n)]
    exact ⟨hcx.le, by linarith⟩
  refine ((hx n hmem).add_const (∫ y in Ioi (c + n), f y)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hcx] with t (ht : c < t)
  exact (intervalIntegral.integral_interval_add_Ioi (hf.mono_set (Ioi_subset_Ioi ht.le))
    (hf.mono_set (Ioi_subset_Ioi (hn n)))).symm

end MeasureTheory.IntegrableOn
