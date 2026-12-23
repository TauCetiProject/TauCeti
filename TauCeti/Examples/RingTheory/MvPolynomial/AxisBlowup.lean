/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AxisBlowup
import Mathlib.Tactic.Ring

/-!
# Axis blowups of `(x², 1)` and `(x, 1)`

These examples on the affine line over `ℚ`, with `x = X 0`, follow the axis blowups recovering the
normalized order. After the product with a line, `t = X none` is the new coordinate and `v`, the
coordinate `X (some 0)` of the chart, is the ratio `x / t`.

* For `(x², 1)`, of normalized order `2`, one point blowup pulls `x²` back to `t²v²`, so the
  controlled transform is `tv²`, of order `3` at the origin, and the hypersurface `t = 0` lies in
  its cosupport: `(1, 0) ∈ S`, as `1 · (2 - 1) - 0 = 1`. One more blowup of `t = 0` gives `v²`,
  which is still admissible, but `t = 0` does not lie in its cosupport: `(1, 1) ∉ S`, as
  `1 · (2 - 1) - 1 = 0 < 1`.
* For `(x, 1)`, of normalized order `1`, the set `S` is empty.
* For the zero polynomial, of normalized order `∞`, every pair with `β ≥ 1` lies in `S`.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), proof of Proposition 4.8
  via Lemma 5.2, pp. 248–250.
-/

public section

open MvPolynomial TauCeti

namespace TauCeti.Examples.AxisBlowup

/-- One point blowup pulls `x²` back to `t²v² = t · tv²`. -/
theorem axisBlowupSubst_one_X_sq :
    axisBlowupSubst 1 (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) =
      X none ^ 1 * (X none * X (some 0) ^ 2) := by
  simp only [map_pow, axisBlowupSubst_X]
  ring

/-- The controlled transform `tv²` has order `3` at the origin. -/
example : (X none * X (some 0) ^ 2 : MvPolynomial (Option (Fin 1)) ℚ).orderAt 0 = 3 := by
  rw [orderAt_mul, orderAt_pow, orderAt_X, orderAt_X]
  norm_num

/-- `(1, 0)` lies in `S` for `(x², 1)`. -/
example : (1, 0) ∈ axisTestSet (fun _ : Unit ↦ (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)) 1 0 := by
  rw [mem_axisTestSet_iff]
  refine ⟨one_pos, fun _ ↦ ?_⟩
  rw [orderAt_pow, orderAt_X]
  simp

/-- `(1, 1)` does not lie in `S` for `(x², 1)`. -/
example : (1, 1) ∉ axisTestSet (fun _ : Unit ↦ (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)) 1 0 := by
  rw [mem_axisTestSet_iff]
  rintro ⟨-, h⟩
  have := h ()
  rw [orderAt_pow, orderAt_X] at this
  simp only [Pi.one_apply, Pi.zero_apply, ↓reduceIte, mul_one] at this
  exact absurd this (by norm_num)

/-- For `(x, 1)` the set `S` is empty. -/
example : axisTestSet (fun _ : Unit ↦ (X 0 : MvPolynomial (Fin 1) ℚ)) 1 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨β, α⟩ hq ↦ ?_
  obtain ⟨-, h⟩ := mem_axisTestSet_iff.mp hq
  have := h ()
  rw [orderAt_X] at this
  simp only [Pi.one_apply, Pi.zero_apply, ↓reduceIte, mul_one] at this
  norm_cast at this
  omega

/-- For the zero polynomial, every pair with `β ≥ 1` lies in `S`. -/
example (β α : ℕ) (hβ : 0 < β) :
    (β, α) ∈ axisTestSet (fun _ : Unit ↦ (0 : MvPolynomial (Fin 1) ℚ)) 1 0 := by
  rw [mem_axisTestSet_iff]
  exact ⟨hβ, fun _ ↦ by simp [ENat.mul_top (by exact_mod_cast hβ.ne' : (β : ℕ∞) ≠ 0)]⟩

end TauCeti.Examples.AxisBlowup
