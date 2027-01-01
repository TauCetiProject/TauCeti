/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Polynomial growth on the half-line from a bound on the derivative

Let `f` be differentiable on `[0, R]`, with one-sided derivatives at the endpoints, and suppose that
its derivative is bounded by `C (1 + t) ^ m`. By the mean value inequality `f` is Lipschitz on
`[0, R]` with constant `C (1 + R) ^ m`. If the bound holds on every such interval, then `f` grows at
most like a polynomial of degree `m + 1` on `[0, ∞)`. This is the form needed to compose `f` with a
norm or a seminorm, where the derivative of `f` at negative arguments plays no role. For functions
differentiable on a whole normed space, see `Differentiable.norm_le_mul_one_add_norm_pow_succ`.

## Main results

* `TauCeti.norm_sub_le_of_norm_hasDerivWithinAt_Icc_le`: the bound for the increments on `[0, R]`.
* `TauCeti.norm_le_of_norm_hasDerivWithinAt_Icc_le`: the bound for the value at the right endpoint.
-/

public section

open Set

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ → F} {C : ℝ} {m : ℕ}

/-- **Increments on an interval `[0, R]`.** If `‖f' t‖ ≤ C (1 + t) ^ m` for `t ∈ [0, R]`, then `f`
is Lipschitz on `[0, R]` with constant `C (1 + R) ^ m`. -/
theorem norm_sub_le_of_norm_hasDerivWithinAt_Icc_le {a b R : ℝ}
    (hf : ∀ t ∈ Icc 0 R, HasDerivWithinAt f (f' t) (Icc 0 R) t)
    (h : ∀ t ∈ Icc 0 R, ‖f' t‖ ≤ C * (1 + t) ^ m) (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) :
    ‖f b - f a‖ ≤ C * (1 + R) ^ m * |b - a| := by
  have hC : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (h 0 (left_mem_Icc.2 (ha.1.trans ha.2)))
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := f') hf
    (fun t ht ↦ (h t ht).trans ?_) (convex_Icc 0 R) ha hb
  have := ht.1
  gcongr
  exact ht.2

/-- **Polynomial growth on the half-line.** If `‖f' s‖ ≤ C (1 + s) ^ m` for `s ∈ [0, t]`, then
`‖f t‖ ≤ (‖f 0‖ + C) (1 + t) ^ (m + 1)`. -/
theorem norm_le_of_norm_hasDerivWithinAt_Icc_le {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (f' s) (Icc 0 t) s)
    (h : ∀ s ∈ Icc 0 t, ‖f' s‖ ≤ C * (1 + s) ^ m) :
    ‖f t‖ ≤ (‖f 0‖ + C) * (1 + t) ^ (m + 1) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0 (left_mem_Icc.2 ht))
  have hinc := norm_sub_le_of_norm_hasDerivWithinAt_Icc_le hf h (left_mem_Icc.2 ht)
    (right_mem_Icc.2 ht)
  rw [sub_zero, abs_of_nonneg ht] at hinc
  calc ‖f t‖ ≤ ‖f 0‖ + ‖f t - f 0‖ := norm_le_insert' (f t) (f 0)
    _ ≤ ‖f 0‖ * (1 + t) ^ (m + 1) + C * (1 + t) ^ m * (1 + t) :=
        add_le_add (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith)))
          (hinc.trans (by gcongr; linarith))
    _ = (‖f 0‖ + C) * (1 + t) ^ (m + 1) := by ring

end TauCeti
