/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import TauCeti.Dynamics.Ergodic.GaussMap.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import TauCeti.Algebra.ContinuedFractions.Euclidean
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents

/-!
# The digits of the Gauss map

The digit `n` of a real number `x` is `Real.gaussDigit x n = ⌊(T^[n] x)⁻¹⌋₊`, where `T` is the
Gauss map `x ↦ Int.fract x⁻¹`. The digits are indexed from zero. Lean's total inverse gives
`⌊0⁻¹⌋₊ = 0`, so a digit at an iterate equal to `0` is `0`. For each real `v`, the partial
denominator `n` of Mathlib's continued fraction `GenContFract.of v` is `none` when the digit `n`
of `Int.fract v` is `0`, and is that digit otherwise. On an irrational `x ∈ [0, 1]` each digit is
positive.

If `Int.fract v` is fixed by `y ↦ (a + y)⁻¹` for a natural number `a`, the digits of
`Int.fract v` are all `a`.

## Main definitions

* `Real.gaussDigit`: the digit `⌊(T^[n] x)⁻¹⌋₊` of `x` at the index `n`.

## Main statements

* `Real.gaussDigit_zero`: digit `0` of `x` is `⌊x⁻¹⌋₊`.
* `Real.gaussDigit_zero_left`: each digit of `0` is `0`.
* `Real.gaussDigit_gaussMap`: digit `n` of `T x` is digit `n + 1` of `x`.
* `Real.gaussDigit_iterate_gaussMap`: digit `n` of `T^[k] x` is digit `n + k` of `x`.
* `Real.inv_eq_gaussDigit_zero_add_gaussMap`: for `0 ≤ x`, `x⁻¹` is digit `0` of `x` plus `T x`.
* `Real.inv_iterate_gaussMap_eq_gaussDigit_add`: for `0 ≤ x`, `(T^[n] x)⁻¹` is digit `n` of `x`
  plus `T^[n + 1] x`.
* `Real.gaussDigit_inv_natCast_add_zero`: for `a : ℕ` and `y ∈ [0, 1)`, digit `0` of
  `(a + y)⁻¹` is `a`.
* `Real.measurable_gaussDigit`: each digit is a measurable function of `x`.
* `Real.gaussDigit_pos_iff`: digit `n` of `x` is positive if and only if `T^[n] x ∈ (0, 1]`.
* `Real.partDens_get?_eq_ite_gaussDigit`: for each real `v`, the partial denominator `n` of
  `GenContFract.of v` is `none` if the digit `n` of `Int.fract v` is `0`, and is `some` of this
  digit otherwise.
* `Real.partQuot_eq_gaussDigit_fract`: the partial quotient `Real.partQuot v n` is the digit `n`
  of `Int.fract v`.
* `Real.partQuot_eq_of_inv_natCast_add_fract_eq_fract`: the fixed-point equation
  `(a + Int.fract v)⁻¹ = Int.fract v` gives `v.partQuot n = a` for every `n`.
* `Real.partDens_get?_eq_some_gaussDigit_fract_of_not_terminatedAt`,
  `Real.partDens_get?_eq_some_gaussDigit_of_not_terminatedAt`: before the continued fraction
  of `v` terminates, its partial denominator `n` is `some` of the digit `n` of `Int.fract v`,
  and of `v` itself for `v ∈ [0, 1)`.
* `Real.terminatedAt_iff_iterate_gaussMap_fract_eq_zero`: the continued fraction of `v` has
  terminated at `n` if and only if `T^[n] (Int.fract v) = 0`.
* `Real.intFractPair_stream_succ_eq_some`: before termination, the entry `n + 1` of the stream
  computing the continued fraction of `v` consists of the digit `n` of `Int.fract v` and the
  iterate `T^[n + 1] (Int.fract v)`.
* `Irrational.partDens_get?_eq_some_gaussDigit_fract`: for each irrational `v`, the partial
  denominator `n` of `GenContFract.of v` is `some` of the digit `n` of `Int.fract v`.
* `Irrational.partDens_get?_eq_some_gaussDigit`: for an irrational `x ∈ [0, 1]`, the partial
  denominator `n` of `GenContFract.of x` is `some` of the digit `n` of `x`.
* `Irrational.gaussDigit_pos`: on an irrational `x ∈ [0, 1]`, each digit is positive.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  §2.3.
-/

public section

open GenContFract (of IntFractPair)
open TauCeti

namespace Real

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

/-- Each digit of `0` is `0`. -/
@[simp]
theorem gaussDigit_zero_left (n : ℕ) : gaussDigit 0 n = 0 := by
  rw [gaussDigit_def, Function.iterate_fixed gaussMap_zero, inv_zero, Nat.floor_zero]

/-- Digit `n` of `gaussMap x` is digit `n + 1` of `x`. -/
@[simp]
theorem gaussDigit_gaussMap (x : ℝ) (n : ℕ) : gaussDigit (gaussMap x) n = gaussDigit x (n + 1) := by
  rw [gaussDigit_def, gaussDigit_def, Function.iterate_succ_apply]

/-- Digit `n` of `gaussMap^[k] x` is digit `n + k` of `x`. -/
@[simp]
theorem gaussDigit_iterate_gaussMap (x : ℝ) (k n : ℕ) :
    gaussDigit ((gaussMap^[k]) x) n = gaussDigit x (n + k) := by
  rw [gaussDigit_def, gaussDigit_def, Function.iterate_add_apply]

/-- For `0 ≤ x`, the inverse `x⁻¹` is digit `0` of `x` plus `gaussMap x`. -/
theorem inv_eq_gaussDigit_zero_add_gaussMap {x : ℝ} (hx : 0 ≤ x) :
    x⁻¹ = gaussDigit x 0 + gaussMap x := by
  rw [gaussDigit_zero, gaussMap_apply, natCast_floor_eq_intCast_floor (inv_nonneg.2 hx),
    Int.floor_add_fract]

/-- For `0 ≤ x`, the inverse of `gaussMap^[n] x` is digit `n` of `x` plus `gaussMap^[n + 1] x`. -/
theorem inv_iterate_gaussMap_eq_gaussDigit_add {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ((gaussMap^[n]) x)⁻¹ = gaussDigit x n + (gaussMap^[n + 1]) x := by
  have hn : 0 ≤ (gaussMap^[n]) x := by
    cases n with
    | zero => rwa [Function.iterate_zero_apply]
    | succ n => rw [Function.iterate_succ_apply']; exact (gaussMap_mem_Ico _).1
  rw [inv_eq_gaussDigit_zero_add_gaussMap hn, gaussDigit_iterate_gaussMap, Nat.zero_add,
    Function.iterate_succ_apply']

/-- For a natural number `a` and `y ∈ [0, 1)`, digit `0` of `(a + y)⁻¹` is `a`. For `a ≥ 1` the
maps `y ↦ (a + y)⁻¹` are the inverse branches of the Gauss map, see
`TauCeti.gaussMap_inv_intCast_add`. -/
theorem gaussDigit_inv_natCast_add_zero (a : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    gaussDigit (a + y)⁻¹ 0 = a := by
  rw [gaussDigit_zero, inv_inv, add_comm, Nat.floor_add_natCast hy.1, Nat.floor_eq_zero.2 hy.2,
    Nat.zero_add]

/-- Each digit is a Borel measurable function of `x`. -/
@[fun_prop]
theorem measurable_gaussDigit (n : ℕ) : Measurable (fun x : ℝ => gaussDigit x n) :=
  (measurable_inv.comp (measurable_gaussMap.iterate n)).nat_floor

/-- Digit `n` of `x` is positive if and only if `gaussMap^[n] x ∈ (0, 1]`. -/
theorem gaussDigit_pos_iff (x : ℝ) (n : ℕ) :
    0 < gaussDigit x n ↔ (gaussMap^[n]) x ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [gaussDigit_def, Nat.floor_pos, one_le_inv_iff₀, Set.mem_Ioc]

/-- For each real `v`, the partial denominator `n` of `GenContFract.of v` is `none` if the
digit `n` of `Int.fract v` is `0`, and is `some` of this digit otherwise. -/
theorem partDens_get?_eq_ite_gaussDigit (v : ℝ) (n : ℕ) :
    (of v).partDens.get? n =
      if gaussDigit (Int.fract v) n = 0 then none else some (gaussDigit (Int.fract v) n : ℝ) := by
  -- This adapts the proof of `GenContFract.of_partDens_get?_eq_tail_euclidQuotients`.
  induction n generalizing v with
  | zero =>
    rcases eq_or_ne (Int.fract v) 0 with h | h
    · have hv : v = (⌊v⌋ : ℝ) := by
        rw [← sub_eq_zero, Int.self_sub_floor, h]
      rw [h, gaussDigit_zero_left, ite_eq_left rfl, GenContFract.partDen_none_iff_s_none, hv,
        GenContFract.of_s_of_int, Stream'.Seq.get?_nil]
    · have hd := ((gaussDigit_pos_iff (Int.fract v) 0).2
        ⟨(Int.fract_nonneg v).lt_of_ne h.symm, (Int.fract_lt_one v).le⟩).ne'
      rw [ite_eq_right hd, GenContFract.of_partDens_get?_zero h, gaussDigit_zero,
        natCast_floor_eq_intCast_floor (inv_nonneg.2 (Int.fract_nonneg v))]
  | succ n ih =>
    rw [GenContFract.of_partDens_get?_succ, ih, ← gaussMap_apply, gaussDigit_gaussMap]

/-- The partial quotient `Real.partQuot v n` is the digit `n` of `Int.fract v`. -/
theorem partQuot_eq_gaussDigit_fract (v : ℝ) (n : ℕ) :
    v.partQuot n = gaussDigit (Int.fract v) n := by
  have hn := partDens_get?_eq_ite_gaussDigit v n
  split_ifs at hn with h0
  · rw [partQuot_def, hn, Option.getD_none, Nat.floor_zero, h0]
  · rw [partQuot_def, hn, Option.getD_some, Nat.floor_natCast]

/-- If `Int.fract x` is fixed by `y ↦ (a + y)⁻¹`, then every partial quotient after the
integer part is `a`. This includes `a = 0` for integral `x`, with zero digits after termination. -/
theorem partQuot_eq_of_inv_natCast_add_fract_eq_fract {x : ℝ} {a : ℕ}
    (h : (a + Int.fract x)⁻¹ = Int.fract x) (n : ℕ) : x.partQuot n = a := by
  have hx : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hfix : gaussMap (Int.fract x) = Int.fract x := by
    simpa only [Int.cast_natCast, h] using gaussMap_inv_intCast_add a hx
  have hd := gaussDigit_iterate_gaussMap (Int.fract x) n 0
  rw [Function.iterate_fixed hfix, zero_add] at hd
  rw [partQuot_eq_gaussDigit_fract, ← hd]
  simpa only [h] using gaussDigit_inv_natCast_add_zero a hx

/-- If the continued fraction of `v` has not terminated at `n`, its partial denominator `n` is
`some` of the digit `n` of `Int.fract v`. -/
theorem partDens_get?_eq_some_gaussDigit_fract_of_not_terminatedAt {v : ℝ} {n : ℕ}
    (h : ¬ (of v).TerminatedAt n) :
    (of v).partDens.get? n = some (gaussDigit (Int.fract v) n : ℝ) := by
  rw [← partQuot_eq_gaussDigit_fract]
  exact partDens_get?_eq_some_partQuot_of_not_terminatedAt h

/-- For `x ∈ [0, 1)`, if the continued fraction of `x` has not terminated at `n`, its partial
denominator `n` is `some` of the digit `n` of `x`. -/
theorem partDens_get?_eq_some_gaussDigit_of_not_terminatedAt {x : ℝ} {n : ℕ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (h : ¬ (of x).TerminatedAt n) :
    (of x).partDens.get? n = some (gaussDigit x n : ℝ) := by
  rw [partDens_get?_eq_some_gaussDigit_fract_of_not_terminatedAt h, Int.fract_eq_self.2 hx]

/-- The continued fraction of `v` has terminated at `n` if and only if the orbit of `Int.fract v`
under the Gauss map has reached `0` at time `n`. -/
theorem terminatedAt_iff_iterate_gaussMap_fract_eq_zero (v : ℝ) (n : ℕ) :
    (of v).TerminatedAt n ↔ (gaussMap^[n]) (Int.fract v) = 0 := by
  have ht := iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩ n
  rw [← partQuot_eq_zero_iff, partQuot_eq_gaussDigit_fract, ← not_iff_not, ← ne_eq,
    ← Nat.pos_iff_ne_zero, gaussDigit_pos_iff]
  exact ⟨fun h => h.1.ne', fun h => ⟨ht.1.lt_of_ne' h, ht.2.le⟩⟩

/-- **The Gauss orbit in the continued fraction algorithm.** If the continued fraction of `v` has
not terminated at `n`, the entry `n + 1` of the stream computing it consists of the digit `n` of
`Int.fract v` and the iterate `n + 1` of the Gauss map at `Int.fract v`. The entry `0` is
`(⌊v⌋, Int.fract v)`. -/
theorem intFractPair_stream_succ_eq_some {v : ℝ} {n : ℕ} (h : ¬ (of v).TerminatedAt n) :
    IntFractPair.stream v (n + 1) =
      some ⟨gaussDigit (Int.fract v) n, (gaussMap^[n + 1]) (Int.fract v)⟩ := by
  have key (y : ℝ) (hy : 0 ≤ y) :
      IntFractPair.of y⁻¹ = ⟨(⌊y⁻¹⌋₊ : ℤ), gaussMap y⟩ := by
    rw [IntFractPair.of, gaussMap_apply, Int.natCast_floor_eq_floor (inv_nonneg.2 hy)]
  have h0 := mt (terminatedAt_iff_iterate_gaussMap_fract_eq_zero v n).2 h
  induction n with
  | zero =>
    rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero v)
      (by simpa only [IntFractPair.of, Function.iterate_zero_apply] using h0)]
    simpa [IntFractPair.of] using key _ (Int.fract_nonneg v)
  | succ n ih =>
    have hn : ¬(of v).TerminatedAt n := mt (GenContFract.terminated_stable n.le_succ) h
    rw [IntFractPair.stream_succ_of_some
      (ih hn (mt (terminatedAt_iff_iterate_gaussMap_fract_eq_zero v n).2 hn)) h0,
      key _ (iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩ _).1,
      ← gaussDigit_def, ← Function.iterate_succ_apply' gaussMap]

end Real

open Real

/-- For an irrational `v`, the partial denominator `n` of `GenContFract.of v` is `some` of the
digit `n` of `Int.fract v`. -/
theorem Irrational.partDens_get?_eq_some_gaussDigit_fract {v : ℝ} (hv : Irrational v)
    (n : ℕ) : (of v).partDens.get? n = some (gaussDigit (Int.fract v) n : ℝ) :=
  partDens_get?_eq_some_gaussDigit_fract_of_not_terminatedAt (hv.not_of_terminatedAt n)

/-- For an irrational `x ∈ [0, 1]`, the partial denominator `n` of `GenContFract.of x` is `some`
of the digit `n` of `x`. -/
theorem Irrational.partDens_get?_eq_some_gaussDigit {x : ℝ} (hx : Irrational x)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) : (of x).partDens.get? n = some (gaussDigit x n : ℝ) := by
  rw [hx.partDens_get?_eq_some_gaussDigit_fract,
    Int.fract_eq_self.2 ⟨h0, h1.lt_of_ne hx.ne_one⟩]

/-- On an irrational `x ∈ [0, 1]`, each digit is positive. -/
theorem Irrational.gaussDigit_pos {x : ℝ} (hx : Irrational x) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (n : ℕ) : 0 < gaussDigit x n := by
  have h := one_le_partQuot (hx.not_of_terminatedAt n)
  rwa [partQuot_eq_gaussDigit_fract, Int.fract_eq_self.2 ⟨h0, h1.lt_of_ne hx.ne_one⟩] at h

/-! ### Examples -/

namespace TauCeti

/-- The Gauss map sends `1 / 2` to `0`. -/
private theorem gaussMap_inv_two : gaussMap 2⁻¹ = 0 := by
  simpa using gaussMap_inv_intCast_add 2 (x := 0) (by simp)

/-- The Gauss map sends `2 / 3` to `1 / 2`. -/
private theorem gaussMap_two_div_three : gaussMap (2 / 3) = 2⁻¹ := by
  have h := gaussMap_inv_intCast_add 1 (x := 2⁻¹) ⟨by norm_num, by norm_num⟩
  norm_num at h ⊢
  exact h

/-- Digit `0` of `1 / 2` is `2`. -/
private theorem gaussDigit_inv_two_zero : gaussDigit 2⁻¹ 0 = 2 := by
  simp

example : gaussDigit 2⁻¹ 0 = 2 :=
  gaussDigit_inv_two_zero

example : gaussDigit 2⁻¹ 1 = 0 := by
  rw [← gaussDigit_gaussMap, gaussMap_inv_two]
  simp

example : gaussDigit (2 / 3) 0 = 1 := by
  rw [gaussDigit_zero, inv_div, Nat.floor_eq_iff (by norm_num)]
  norm_num

example : gaussDigit (2 / 3) 1 = 2 := by
  rw [← gaussDigit_gaussMap, gaussMap_two_div_three]
  exact gaussDigit_inv_two_zero

example : gaussDigit (2 / 3) 2 = 0 := by
  rw [← gaussDigit_gaussMap, gaussMap_two_div_three, ← gaussDigit_gaussMap, gaussMap_inv_two]
  simp

end TauCeti
