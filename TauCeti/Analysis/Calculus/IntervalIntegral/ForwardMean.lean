/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Regularity from the difference with a forward integral

For a continuous function `f` on a half-line `(a, ∞)` and `L ≥ 0`, the forward integral
`t ↦ ∫ u in t..t + L, f u` has one more derivative than `f`. So if the difference
`f t - ∫ u in t..t + L, f u` is `C ^ n` on `(a, ∞)`, then `f` is `C ^ n` there
(`TauCeti.contDiffOn_of_contDiffOn_sub_intervalIntegral`). For `L = 1` the difference is the mean
over `h ∈ [0, 1]` of `f t - f (t + h)`. This is how smoothness of a continuous function follows
from smoothness of averages of its finite differences.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` is continuous on `(a, ∞)`, `L ≥ 0`, and `t ↦ f t - ∫ u in t..t + L, f u` is `C ^ n` on
`(a, ∞)`, then `f` is `C ^ n` on `(a, ∞)`. -/
theorem contDiffOn_of_contDiffOn_sub_intervalIntegral {f : ℝ → E} {a L : ℝ} {n : ℕ∞} (hL : 0 ≤ L)
    (hf : ContinuousOn f (Ioi a))
    (h : ContDiffOn ℝ n (fun t ↦ f t - ∫ u in t..t + L, f u) (Ioi a)) :
    ContDiffOn ℝ n f (Ioi a) := by
  refine contDiffOn_iff_forall_nat_le.2 fun k hk ↦ ?_
  induction k with
  | zero => exact contDiffOn_zero.2 hf
  | succ k ih =>
    have ih := ih ((Nat.cast_le.2 k.le_succ).trans hk)
    have hint {b c : ℝ} (hb : a < b) (hc : a < c) : IntervalIntegrable f volume b c :=
      (hf.mono fun _ hu ↦ (lt_min hb hc).trans_le (mem_Icc.1 hu).1).intervalIntegrable
    have ha : a < a + 1 := lt_add_one a
    -- the primitive of `f` has one more derivative than `f`
    have hprim : ContDiffOn ℝ (k + 1 : ℕ) (fun t ↦ ∫ u in (a + 1)..t, f u) (Ioi a) := by
      exact_mod_cast ih.contDiffOn_primitive ordConnected_Ioi (a + 1)
    have hmaps {t : ℝ} (ht : a < t) : a < t + L := ht.trans_le (le_add_of_nonneg_right hL)
    have hshift : ContDiffOn ℝ (k + 1 : ℕ) (fun t ↦ ∫ u in (a + 1)..t + L, f u) (Ioi a) :=
      hprim.comp (g := fun t ↦ ∫ u in (a + 1)..t, f u) (f := fun t ↦ t + L) (by fun_prop)
        fun _ ht ↦ hmaps ht
    refine ((h.of_le (by exact_mod_cast hk)).add (hshift.sub hprim)).congr fun t ht ↦ ?_
    rw [intervalIntegral.integral_interval_sub_left (hint ha (hmaps ht)) (hint ha ht),
      sub_add_cancel]

end TauCeti
