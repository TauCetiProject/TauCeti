/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import TauCeti.Dynamics.Ergodic.GaussMap
import TauCeti.Algebra.ContinuedFractions.Euclidean

/-!
# The digits of the Gauss map

The digit `n` of a real number `x` is `gaussDigit x n = ⌊(T^[n] x)⁻¹⌋₊`, where `T` is the
Gauss map `x ↦ Int.fract x⁻¹`. The digits are indexed from zero. On an irrational `x ∈ [0, 1]`
each digit is positive, and digit `n` is the partial denominator `n` of Mathlib's continued
fraction `GenContFract.of x`. Lean's total inverse gives `⌊0⁻¹⌋₊ = 0`, so a digit at an iterate
equal to `0` is `0`.

## Main definitions

* `TauCeti.gaussDigit`: the digit `⌊(T^[n] x)⁻¹⌋₊` of `x` at the index `n`.

## Main statements

* `TauCeti.gaussDigit_zero`: digit `0` of `x` is `⌊x⁻¹⌋₊`.
* `TauCeti.gaussDigit_gaussMap`: digit `n` of `T x` is digit `n + 1` of `x`.
* `Irrational.gaussDigit_pos`: on an irrational `x ∈ [0, 1]`, each digit is positive.
* `Irrational.of_partDens_get?_eq_gaussDigit_fract`: for each irrational `v`, the partial
  denominator `n` of `GenContFract.of v` is `some` of the digit `n` of `Int.fract v`.
* `Irrational.of_partDens_get?_eq_gaussDigit`: for an irrational `x ∈ [0, 1]`, the partial
  denominator `n` of `GenContFract.of x` is `some` of the digit `n` of `x`.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  §2.3.
-/

public section

open GenContFract (of)

namespace TauCeti

/-- The digit `n` of `x` for the Gauss map: the natural floor of `(gaussMap^[n] x)⁻¹`. The
digits are indexed from zero. -/
noncomputable def gaussDigit (x : ℝ) (n : ℕ) : ℕ := ⌊((gaussMap^[n]) x)⁻¹⌋₊

/-- The defining formula of `gaussDigit`. -/
theorem gaussDigit_def (x : ℝ) (n : ℕ) : gaussDigit x n = ⌊((gaussMap^[n]) x)⁻¹⌋₊ := by
  rw [gaussDigit]

/-- Digit `0` of `x` is the natural floor of `x⁻¹`. -/
@[simp]
theorem gaussDigit_zero (x : ℝ) : gaussDigit x 0 = ⌊x⁻¹⌋₊ := by
  rw [gaussDigit_def, Function.iterate_zero_apply]

/-- Digit `n` of `gaussMap x` is digit `n + 1` of `x`. -/
theorem gaussDigit_gaussMap (x : ℝ) (n : ℕ) : gaussDigit (gaussMap x) n = gaussDigit x (n + 1) := by
  rw [gaussDigit_def, gaussDigit_def, Function.iterate_succ_apply]

/-- On an irrational `x ∈ [0, 1]`, each digit is positive. -/
theorem _root_.Irrational.gaussDigit_pos {x : ℝ} (hx : Irrational x) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (n : ℕ) : 0 < gaussDigit x n := by
  induction n generalizing x with
  | zero =>
    rw [gaussDigit_zero, Nat.floor_pos]
    exact (one_le_inv₀ (h0.lt_of_ne hx.ne_zero.symm)).2 h1
  | succ n ih =>
    rw [← gaussDigit_gaussMap]
    exact ih hx.gaussMap (gaussMap_mem_Ico x).1 (gaussMap_mem_Ico x).2.le

/-- For an irrational `v`, the partial denominator `n` of `GenContFract.of v` is `some` of the
digit `n` of `Int.fract v`. -/
theorem _root_.Irrational.of_partDens_get?_eq_gaussDigit_fract {v : ℝ} (hv : Irrational v)
    (n : ℕ) : (of v).partDens.get? n = some (gaussDigit (Int.fract v) n : ℝ) := by
  have hfract : ∀ {w : ℝ}, Irrational w → Irrational (Int.fract w) := fun hw ↦ by
    rw [← Int.self_sub_floor]
    exact hw.sub_intCast _
  induction n generalizing v with
  | zero =>
    -- `Stream'.Seq.head s` is `s.get? 0` by definition, so `of_s_head` gives the entry `0`.
    rw [GenContFract.partDen_eq_s_b (GenContFract.of_s_head (hfract hv).ne_zero),
      gaussDigit_zero, natCast_floor_eq_intCast_floor (inv_nonneg.2 (Int.fract_nonneg v))]
  | succ n ih =>
    rw [GenContFract.of_partDens_get?_succ, ih (hfract hv).inv, ← gaussMap_apply,
      gaussDigit_gaussMap]

/-- For an irrational `x ∈ [0, 1]`, the partial denominator `n` of `GenContFract.of x` is `some`
of the digit `n` of `x`. -/
theorem _root_.Irrational.of_partDens_get?_eq_gaussDigit {x : ℝ} (hx : Irrational x)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (of x).partDens.get? n = some (gaussDigit x n : ℝ) := by
  rw [hx.of_partDens_get?_eq_gaussDigit_fract,
    Int.fract_eq_self.2 ⟨h0, h1.lt_of_ne hx.ne_one⟩]

/-! ### The checks of the roadmap -/

/-- The Gauss map sends `1 / 2` to `0`. -/
private theorem gaussMap_inv_two : gaussMap 2⁻¹ = 0 := by
  simpa using gaussMap_inv_intCast_add 2 (x := 0) (by simp)

/-- The Gauss map sends `2 / 3` to `1 / 2`. -/
private theorem gaussMap_two_div_three : gaussMap (2 / 3) = 2⁻¹ := by
  have h := gaussMap_inv_intCast_add 1 (x := 2⁻¹) ⟨by norm_num, by norm_num⟩
  norm_num at h ⊢
  exact h

example : gaussDigit 2⁻¹ 0 = 2 := by
  rw [gaussDigit_zero, inv_inv, Nat.floor_ofNat]

example : gaussDigit 2⁻¹ 1 = 0 := by
  rw [← gaussDigit_gaussMap, gaussMap_inv_two, gaussDigit_zero, inv_zero, Nat.floor_zero]

example : gaussDigit (2 / 3) 0 = 1 := by
  rw [gaussDigit_zero, inv_div, Nat.floor_eq_iff (by norm_num)]
  norm_num

example : gaussDigit (2 / 3) 1 = 2 := by
  rw [← gaussDigit_gaussMap, gaussMap_two_div_three, gaussDigit_zero, inv_inv, Nat.floor_ofNat]

example : gaussDigit (2 / 3) 2 = 0 := by
  rw [← gaussDigit_gaussMap, gaussMap_two_div_three, ← gaussDigit_gaussMap, gaussMap_inv_two,
    gaussDigit_zero, inv_zero, Nat.floor_zero]

end TauCeti
