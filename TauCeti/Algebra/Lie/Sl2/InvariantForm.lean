/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Standard
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Regular.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Invariant forms on the standard rank-one modules

An invariant bilinear form on `TauCeti.Sl2Std K n` has reflection sign `(-1)^n` when
`(n.factorial : K)` is regular. The result includes the zero form and degree zero and is stated
over an arbitrary commutative ring, without a field or algebraic-closure assumption.

`TauCeti.Sl2Std.lieInvariant_descFactorial_apply_basis` and
`TauCeti.Sl2Std.lieInvariant_factorial_apply_basis` describe the antidiagonal coefficients without
any regularity hypothesis. The lowering recurrence proves these identities even when factorials
vanish. Under factorial regularity, the Cartan equation gives vanishing away from the
antidiagonal; degree one is treated directly using the raising and lowering operators, so this
case also includes characteristic two. The cleared coefficient identity then gives
`TauCeti.Sl2Std.lieInvariant_flip_eq_pow_smul`.

The regularity hypothesis cannot be omitted in general: in characteristic three, the degree-five
module has a nonzero symmetric invariant form, which fails the negative reflection sign.

## References

* P. Etingof, *Lie Groups and Lie Algebras*, Proposition 32.14: the rank-one sign in the
  principal-`sl₂` proof of the invariant-form symmetry criterion.
-/

public section

open LieAlgebra

namespace TauCeti.Sl2Std

variable {K : Type*} [CommRing K] {n : ℕ}
  (B : LinearMap.BilinForm K (Sl2Std K n))
  (hB : B.lieInvariant (SpecialLinear.sl (Fin 2) K))

include hB

/-- The descending factorial clears the coefficients in the lowering recurrence of an
invariant form. No hypothesis on the characteristic or regularity of a scalar is needed. -/
theorem lieInvariant_descFactorial_apply_basis (i : Fin (n + 1)) :
    (n.descFactorial (i : ℕ) : K) * B (basis K n i) (basis K n i.rev) =
      (-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) *
        B (basis K n 0) (basis K n (Fin.last n)) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
      have hi : ((i.castSucc : Fin (n + 1)) : ℕ) < n := i.isLt
      have hj : ((i.succ.rev : Fin (n + 1)) : ℕ) < n := by
        simp only [Fin.val_rev, Fin.val_succ]
        omega
      have h : ((n : K) - ((i.castSucc : ℕ) : K)) *
          B (basis K n ⟨(i.castSucc : ℕ) + 1, by omega⟩) (basis K n i.succ.rev) =
          -((n : K) - ((i.succ.rev : ℕ) : K)) *
            B (basis K n i.castSucc) (basis K n ⟨(i.succ.rev : ℕ) + 1, by omega⟩) := by
        simpa only [lie_slFinTwoBasis_one, lower_basis _ hi, lower_basis _ hj,
          map_smul, LinearMap.smul_apply, smul_eq_mul, neg_mul] using
          hB (slFinTwoBasis K 1) (basis K n i.castSucc) (basis K n i.succ.rev)
      have hfirst :
          (⟨(i.castSucc : ℕ) + 1, by omega⟩ : Fin (n + 1)) = i.succ := by
        ext
        simp
      have hsecond :
          (⟨(i.succ.rev : ℕ) + 1, by omega⟩ : Fin (n + 1)) = i.castSucc.rev := by
        ext
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        omega
      have hright : (n : K) - ((i.succ.rev : ℕ) : K) = (((i : ℕ) + 1 : ℕ) : K) := by
        rw [← Nat.cast_sub (by omega : (i.succ.rev : ℕ) ≤ n)]
        congr 1
        simp only [Fin.val_rev, Fin.val_succ]
        omega
      rw [hfirst, hsecond, hright, ← Nat.cast_sub hi.le] at h
      simp only [Fin.val_castSucc] at ih h
      simp only [Fin.val_succ, Nat.descFactorial_succ, Nat.factorial_succ,
        Nat.cast_mul, pow_succ]
      linear_combination (n.descFactorial (i : ℕ) : K) * h -
        (((i : ℕ) + 1 : ℕ) : K) * ih

/-- Multiplication by `n!` gives the explicit antidiagonal coefficients of any invariant form.
The identity remains valid when the factorial vanishes or is a zero divisor. -/
theorem lieInvariant_factorial_apply_basis (i : Fin (n + 1)) :
    (n.factorial : K) * B (basis K n i) (basis K n i.rev) =
      (-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) * ((n - (i : ℕ)).factorial : K) *
        B (basis K n 0) (basis K n (Fin.last n)) := by
  have h := lieInvariant_descFactorial_apply_basis B hB i
  have hfac := congrArg (fun a : ℕ ↦ (a : K))
    (Nat.factorial_mul_descFactorial (Nat.le_of_lt_succ i.isLt))
  simp only [Nat.cast_mul] at hfac
  linear_combination ((n - (i : ℕ)).factorial : K) * h -
    B (basis K n i) (basis K n i.rev) * hfac

/-- Away from the antidiagonal, an invariant form vanishes when the factorial is regular. -/
theorem lieInvariant_apply_basis_eq_zero (hreg : IsRegular (n.factorial : K))
    (i j : Fin (n + 1)) (hij : (i : ℕ) + (j : ℕ) ≠ n) :
    B (basis K n i) (basis K n j) = 0 := by
  rcases Nat.lt_or_ge n 2 with hsmall | hlarge
  · interval_cases n
    · omega
    · have he := hB (slFinTwoBasis K 0) (basis K 1 1) (basis K 1 0)
      have hf := hB (slFinTwoBasis K 1) (basis K 1 0) (basis K 1 (Fin.last 1))
      rw [lie_slFinTwoBasis_zero, lie_slFinTwoBasis_zero, raise_basis, raise_basis_zero] at he
      rw [lie_slFinTwoBasis_one, lie_slFinTwoBasis_one,
        lower_basis (0 : Fin 2) (by decide), lower_basis_last] at hf
      simp at he hf
      fin_cases i <;> fin_cases j <;> simp_all
  · have hnat (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) : IsRegular (m : K) := by
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hm hmn
      have hprod : IsRegular ((m : K) * (k : K)) := by
        simpa only [← Nat.cast_mul, ← hk] using hreg
      exact hprod.of_mul_left
    have h := hB (slFinTwoBasis K 2) (basis K n i) (basis K n j)
    simp only [lie_slFinTwoBasis_two, diag_basis, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h
    have hz : (2 : K) * (((n : K) - (i : ℕ) - (j : ℕ)) *
        B (basis K n i) (basis K n j)) = 0 := by linear_combination h
    have hc : ((n : K) - (i : ℕ) - (j : ℕ)) * B (basis K n i) (basis K n j) = 0 :=
      (hnat 2 (by decide) hlarge).left (by simpa using hz)
    by_cases hsum : (i : ℕ) + (j : ℕ) ≤ n
    · have hd : IsRegular (((n - ((i : ℕ) + (j : ℕ))) : ℕ) : K) :=
        hnat _ (by omega) (by omega)
      apply hd.left
      simpa only [Nat.cast_sub hsum, Nat.cast_add, sub_add_eq_sub_sub, mul_zero] using hc
    · have hd : IsRegular ((((i : ℕ) + (j : ℕ) - n) : ℕ) : K) :=
        hnat _ (by omega) (by omega)
      apply hd.left
      simp only [Nat.cast_sub (by omega : n ≤ (i : ℕ) + (j : ℕ)), Nat.cast_add, mul_zero]
      linear_combination -hc

/-- An invariant bilinear form on `V(n)` has reflection sign `(-1)^n` under regularity of `n!`.
The zero form and degree zero are included, without field or algebraic-closure hypotheses. -/
theorem lieInvariant_flip_eq_pow_smul (hreg : IsRegular (n.factorial : K)) :
    B.flip = (-1 : K) ^ n • B := by
  apply (basis K n).ext
  intro i
  apply (basis K n).ext
  intro j
  simp only [LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : j = i.rev
  · subst j
    apply hreg.left
    have hi := lieInvariant_factorial_apply_basis B hB i
    have hr := lieInvariant_factorial_apply_basis B hB i.rev
    have hival : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    have hrev : (i.rev : ℕ) = n - (i : ℕ) := by simp only [Fin.val_rev]; omega
    simp only [Fin.rev_rev, hrev, Nat.sub_sub_self hival] at hr
    have hsign : (-1 : K) ^ n * (-1 : K) ^ (i : ℕ) = (-1 : K) ^ (n - (i : ℕ)) := by
      rw [← pow_add, show n + (i : ℕ) = (n - (i : ℕ)) + 2 * (i : ℕ) by omega,
        pow_add, pow_mul]
      simp
    calc
      (n.factorial : K) * B (basis K n i.rev) (basis K n i) =
          (-1 : K) ^ (n - (i : ℕ)) * ((n - (i : ℕ)).factorial : K) *
            ((i : ℕ).factorial : K) * B (basis K n 0) (basis K n (Fin.last n)) := hr
      _ = (-1 : K) ^ n * ((-1 : K) ^ (i : ℕ) * ((i : ℕ).factorial : K) *
          ((n - (i : ℕ)).factorial : K) * B (basis K n 0) (basis K n (Fin.last n))) := by
        rw [← hsign]
        ring
      _ = (-1 : K) ^ n * ((n.factorial : K) * B (basis K n i) (basis K n i.rev)) := by rw [hi]
      _ = (n.factorial : K) * ((-1 : K) ^ n * B (basis K n i) (basis K n i.rev)) := by ring
  · have hoff : (i : ℕ) + (j : ℕ) ≠ n := by
      intro h
      apply hij
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    rw [lieInvariant_apply_basis_eq_zero B hB hreg i j hoff,
      lieInvariant_apply_basis_eq_zero B hB hreg j i (by omega), mul_zero]

end TauCeti.Sl2Std
