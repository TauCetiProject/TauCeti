/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.Ring.Commutator

/-!
# Normal ordering for a Weyl relation

`pow_mul_pow_eq_sum_of_commutator_eq` uses the single-power commutation rule from
`TauCeti.Algebra.Ring.Commutator` to order products of two powers when the
correction term commutes with both factors.
-/

open Finset

public section

namespace TauCeti.Associative

/-- If `d * x = x * d + c` and `c` commutes with both generators, then `d ^ n * x ^ m`
can be written with `x` before `d`. The coefficient of the term with `i` contractions
is `n.choose i * m.descFactorial i`; it vanishes for `i > m`. Taking `c` to be the
scalar `π⁻¹` gives the formula of Kedlaya, *Fourier transforms and p-adic Weil II*,
Lemma 4.1.2. -/
theorem pow_mul_pow_eq_sum_of_commutator_eq {A : Type*} [Semiring A] {d x c : A}
    (hdx : d * x = x * d + c) (hdc : Commute d c) (hxc : Commute x c) (n m : ℕ) :
    d ^ n * x ^ m =
      ∑ i ∈ range (n + 1), n.choose i •
        (m.descFactorial i • (x ^ (m - i) * d ^ (n - i) * c ^ i)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ m =>
      have hsingle : d * x ^ (m + 1) = x ^ (m + 1) * d + (m + 1) • (x ^ m * c) := by
        simpa only [Nat.add_sub_cancel] using
          TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hdx hxc (m + 1)
      have hstep : d ^ (n + 1) * x ^ (m + 1) =
          d ^ n * x ^ (m + 1) * d + (m + 1) • (d ^ n * x ^ m * c) := by
        rw [pow_succ d, mul_assoc, hsingle, mul_add, mul_smul_comm]
        simp only [mul_assoc]
      have hpascal := sum_choose_succ_nsmul
        (fun i j ↦ (m + 1).descFactorial i • (x ^ (m + 1 - i) * d ^ j * c ^ i)) n
      rw [hstep, hpascal, ih (m + 1), ih m]
      simp only [sum_mul, smul_sum, smul_mul_assoc]
      congr 1
      · refine sum_congr rfl fun i hi ↦ ?_
        have hsub : n + 1 - i = n - i + 1 := by
          have hmem : i < n + 1 := mem_range.mp hi
          omega
        simp only [hsub, pow_succ, mul_assoc, ((hdc.pow_right i).symm).eq]
      · refine sum_congr rfl fun i _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_descFactorial_succ, pow_succ c, ← mul_assoc]
        simp only [smul_smul, Nat.mul_left_comm (m + 1)]

end TauCeti.Associative
