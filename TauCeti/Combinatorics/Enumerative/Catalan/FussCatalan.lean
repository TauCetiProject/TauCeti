/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
public import TauCeti.RingTheory.PowerSeries.PowOf
import TauCeti.Data.Nat.Choose.Dvd

/-!
# Fuss–Catalan numbers and the Fuss–Catalan series

For `s n : ℕ` the Fuss–Catalan number is `C(s n + 1, n) / (s n + 1)`, an exact quotient. For
`s = 2` it is the Catalan number `catalan n`. The generating function `C_s` of these numbers, the
generalized binomial series of Graham, Knuth and Patashnik, is the only power series with
`C_s = 1 + X C_s ^ s`, over every semiring and for every `s`, including `s = 0`, where
`C_0 = 1 + X`. The coefficients of all its powers are known: `n [Xⁿ] C_s ^ r` is
`r C(s n + r - 1, n - 1)` for `n ≥ 1`, with the generalized binomial coefficient `Ring.choose`.

The functional equation and the powers come from Lagrange inversion: `C_s - 1` is the solution
`f` of `f = X (1 + f) ^ s`.

## Main definitions

* `TauCeti.fussCatalan s n`: the Fuss–Catalan number `C(s n + 1, n) / (s n + 1)`.
* `PowerSeries.fussCatalanSeries R s`: the series `∑ fussCatalan s n Xⁿ` over a semiring `R`.

## Main results

* `TauCeti.mul_fussCatalan`, `TauCeti.add_one_mul_fussCatalan_add_one`,
  `TauCeti.mul_fussCatalan_eq_choose`: the forms `(s n + 1) fussCatalan s n = C(s n + 1, n)`,
  `(n + 1) fussCatalan s (n + 1) = C(s (n + 1), n)` and, for `s ≥ 1`,
  `((s - 1) n + 1) fussCatalan s n = C(s n, n)`.
* `TauCeti.fussCatalan_two`: `fussCatalan 2 n = catalan n`.
* `PowerSeries.fussCatalanSeries_eq`, `PowerSeries.eq_fussCatalanSeries`: the functional equation
  and uniqueness of its solution.
* `PowerSeries.fussCatalanSeries_eq_one_add_lagrangeSolution`: the relation to Lagrange inversion.
* `PowerSeries.natCast_mul_coeff_binomialPow_fussCatalanSeries`,
  `PowerSeries.natCast_mul_coeff_powOf_fussCatalanSeries`,
  `PowerSeries.add_mul_coeff_powOf_fussCatalanSeries`: the coefficients of the powers.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, (5.58)–(5.60), pp. 200–201, and (7.67)–(7.69), p. 362.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, 2nd ed., Cambridge University Press, 2024,
  (5.55), p. 39.

Adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), file
`COMB/Catalan/FussCatalan.lean`.
-/

public section

namespace TauCeti

/-! ### Fuss–Catalan numbers -/

/-- The Fuss–Catalan number `C(s n + 1, n) / (s n + 1)`. The division is exact, by
`TauCeti.mul_fussCatalan`. -/
def fussCatalan (s n : ℕ) : ℕ :=
  (s * n + 1).choose n / (s * n + 1)

/-- The definition of `fussCatalan` as a quotient of natural numbers. -/
theorem fussCatalan_def (s n : ℕ) : fussCatalan s n = (s * n + 1).choose n / (s * n + 1) := (rfl)

/-- The division defining `fussCatalan` is exact. -/
theorem mul_fussCatalan (s n : ℕ) : (s * n + 1) * fussCatalan s n = (s * n + 1).choose n := by
  rw [fussCatalan_def]
  exact Nat.mul_div_cancel' (Nat.Coprime.dvd_choose_self (by simp))

/-- The form `(n + 1) fussCatalan s (n + 1) = C(s (n + 1), n)`, which arises from Lagrange
inversion. -/
theorem add_one_mul_fussCatalan_add_one (s n : ℕ) :
    (n + 1) * fussCatalan s (n + 1) = (s * (n + 1)).choose n := by
  refine Nat.eq_of_mul_eq_mul_left (Nat.add_one_pos (s * (n + 1))) ?_
  rw [Nat.add_one_mul_choose_eq, ← mul_fussCatalan]
  ring

/-- For `s ≥ 1`, `((s - 1) n + 1) fussCatalan s n = C(s n, n)`. This fails for `s = 0` and
`n = 1`. -/
theorem mul_fussCatalan_eq_choose {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    ((s - 1) * n + 1) * fussCatalan s n = (s * n).choose n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  refine Nat.eq_of_mul_eq_mul_right (Nat.add_one_pos ((t + 1) * n)) ?_
  have hsub : (t + 1) * n + 1 - n = t * n + 1 := by
    rw [add_mul, one_mul]
    omega
  rw [Nat.choose_mul_succ_eq, hsub, ← mul_fussCatalan, Nat.add_sub_cancel]
  ring

/-- The Fuss–Catalan numbers for `s = 2` are the Catalan numbers. -/
@[simp]
theorem fussCatalan_two (n : ℕ) : fussCatalan 2 n = catalan n := by
  refine Nat.eq_of_mul_eq_mul_left n.add_one_pos ?_
  rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  simpa using mul_fussCatalan_eq_choose one_le_two n

@[simp]
theorem fussCatalan_zero_right (s : ℕ) : fussCatalan s 0 = 1 := by
  simp [fussCatalan_def]

@[simp]
theorem fussCatalan_one_right (s : ℕ) : fussCatalan s 1 = 1 := by
  simpa using add_one_mul_fussCatalan_add_one s 0

/-- For `s = 0` the Fuss–Catalan numbers are `1, 1, 0, 0, …`. -/
theorem fussCatalan_zero_left (n : ℕ) : fussCatalan 0 n = Nat.choose 1 n := by
  simp [fussCatalan_def]

/-- For `s = 1` the Fuss–Catalan numbers are all `1`. -/
@[simp]
theorem fussCatalan_one_left (n : ℕ) : fussCatalan 1 n = 1 := by
  simpa using mul_fussCatalan_eq_choose le_rfl n

end TauCeti

namespace PowerSeries

open TauCeti

/-! ### The Fuss–Catalan series -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The Fuss–Catalan series `C_s = ∑ fussCatalan s n Xⁿ`. -/
def fussCatalanSeries (s : ℕ) : R⟦X⟧ :=
  mk fun n ↦ (fussCatalan s n : R)

@[simp]
theorem coeff_fussCatalanSeries (s n : ℕ) : coeff n (fussCatalanSeries R s) = fussCatalan s n :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_fussCatalanSeries (s : ℕ) : constantCoeff (fussCatalanSeries R s) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_fussCatalanSeries, fussCatalan_zero_right,
    Nat.cast_one]

variable {R} in
/-- The Fuss–Catalan series commutes with changes of coefficient ring. -/
@[simp]
theorem map_fussCatalanSeries {S : Type*} [Semiring S] (g : R →+* S) (s : ℕ) :
    map g (fussCatalanSeries R s) = fussCatalanSeries S s := by
  ext n
  simp

/-- For `s = 2` the Fuss–Catalan series is the Catalan series. -/
@[simp]
theorem fussCatalanSeries_two : fussCatalanSeries ℕ 2 = catalanSeries := by
  ext n
  simp

end Semiring

/-- If `f = X (1 + f) ^ s`, then `n [Xⁿ] (1 + f) ^ r = r C(s n + r - 1, n - 1)` for `n ≥ 1`. -/
private theorem natCast_mul_coeff_binomialPow_one_add_lagrangeSolution {R A : Type*} [CommRing R]
    [BinomialRing R] [CommRing A] [Algebra R A] (s : ℕ) (r : R) {n : ℕ} (hn : 1 ≤ n) :
    (n : A) * coeff n ((1 + lagrangeSolution ((1 + X : A⟦X⟧) ^ s)).binomialPow r) =
      algebraMap R A (r * Ring.choose ((s * n : ℕ) + r - 1) (n - 1)) := by
  rw [binomialPow_def, add_sub_cancel_left, natCast_mul_coeff_subst_lagrangeSolution _ _ hn,
    derivative_binomialSeries, ← pow_mul, ← binomialSeries_nat (R := R), smul_mul_assoc,
    ← binomialSeries_add, coeff_smul, binomialSeries_coeff, smul_smul, Algebra.smul_def, mul_one,
    add_comm, add_sub_assoc]

/-- The Fuss–Catalan series is `1 + f`, where `f` is the solution of `f = X (1 + f) ^ s`. -/
theorem fussCatalanSeries_eq_one_add_lagrangeSolution (R : Type*) [CommRing R] (s : ℕ) :
    fussCatalanSeries R s = 1 + lagrangeSolution ((1 + X) ^ s) := by
  -- It suffices to compare coefficients over `ℤ`, where one can divide by `n + 1`.
  suffices h : fussCatalanSeries ℤ s = 1 + lagrangeSolution ((1 + X) ^ s) by
    simpa [map_lagrangeSolution] using congrArg (map (Int.castRingHom R)) h
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have h := natCast_mul_coeff_binomialPow_one_add_lagrangeSolution (A := ℤ) s (1 : ℤ)
      n.succ_pos
    rw [binomialPow_one (by simp), add_sub_cancel_right, Ring.choose_natCast, Nat.succ_sub_one,
      Nat.succ_eq_add_one, ← add_one_mul_fussCatalan_add_one] at h
    refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero) ((?_ : _ = _).trans h.symm)
    simp

/-- **The functional equation of the Fuss–Catalan series** (Graham–Knuth–Patashnik, (5.59) and
(7.69)): `C_s = 1 + X C_s ^ s`, over every semiring and for every `s`. -/
theorem fussCatalanSeries_eq (R : Type*) [Semiring R] (s : ℕ) :
    fussCatalanSeries R s = 1 + X * fussCatalanSeries R s ^ s := by
  -- The identity over `ℤ` gives it over `ℕ`, and hence over every semiring.
  have hℤ : fussCatalanSeries ℤ s = 1 + X * fussCatalanSeries ℤ s ^ s := by
    have hf := HasSubst.lagrangeSolution ((1 + X : ℤ⟦X⟧) ^ s)
    rw [fussCatalanSeries_eq_one_add_lagrangeSolution]
    conv_lhs => rw [lagrangeSolution_eq, subst_pow hf, subst_add hf, subst_one, subst_X hf]
  have hℕ : fussCatalanSeries ℕ s = 1 + X * fussCatalanSeries ℕ s ^ s :=
    map_injective (Nat.castRingHom ℤ) Nat.cast_injective (by simpa using hℤ)
  simpa using congrArg (map (Nat.castRingHom R)) hℕ

/-- **Uniqueness**: over every semiring and for every `s`, every power series `C` with
`C = 1 + X C ^ s` is the Fuss–Catalan series. -/
theorem eq_fussCatalanSeries {R : Type*} [Semiring R] {s : ℕ} {C : R⟦X⟧}
    (h : C = 1 + X * C ^ s) : C = fussCatalanSeries R s := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h, fussCatalanSeries_eq]
    cases n with
    | zero => simp
    | succ n =>
      -- The coefficients up to `n` of a power depend only on those of its base.
      have hpow (j : ℕ) : ∀ k ≤ n, coeff k (C ^ j) = coeff k (fussCatalanSeries R s ^ j) := by
        induction j with
        | zero => simp
        | succ j ihj =>
          intro k hk
          rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp' := Finset.mem_antidiagonal.mp hp
          rw [ihj p.1 (by omega), ih p.2 (by omega)]
      rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, hpow s n le_rfl]

/-! ### Powers of the Fuss–Catalan series -/

/-- **The powers of the Fuss–Catalan series** (Graham–Knuth–Patashnik, (5.60)), for an exponent
`r` in a binomial ring: `n [Xⁿ] C_s ^ r = r C(s n + r - 1, n - 1)` for `n ≥ 1`. -/
theorem natCast_mul_coeff_binomialPow_fussCatalanSeries {R A : Type*} [CommRing R]
    [BinomialRing R] [CommRing A] [Algebra R A] (s : ℕ) (r : R) {n : ℕ} (hn : 1 ≤ n) :
    (n : A) * coeff n ((fussCatalanSeries A s).binomialPow r) =
      algebraMap R A (r * Ring.choose ((s * n : ℕ) + r - 1) (n - 1)) := by
  rw [fussCatalanSeries_eq_one_add_lagrangeSolution,
    natCast_mul_coeff_binomialPow_one_add_lagrangeSolution s r hn]

section RatAlgebra

variable {A : Type*} [CommRing A] [Algebra ℚ A] [BinomialRing A]

/-- **The powers of the Fuss–Catalan series** (Graham–Knuth–Patashnik, (5.60)), for an arbitrary
exponent `r` in a `ℚ`-algebra: `n [Xⁿ] C_s ^ r = r C(s n + r - 1, n - 1)` for `n ≥ 1`. -/
theorem natCast_mul_coeff_powOf_fussCatalanSeries (s : ℕ) (r : A) {n : ℕ} (hn : 1 ≤ n) :
    (n : A) * coeff n (powOf (fussCatalanSeries A s) r) =
      r * Ring.choose ((s * n : ℕ) + r - 1) (n - 1) := by
  rw [powOf_eq_binomialPow (constantCoeff_fussCatalanSeries A s),
    natCast_mul_coeff_binomialPow_fussCatalanSeries s r hn, Algebra.algebraMap_self_apply]

/-- **The powers of the Fuss–Catalan series**, second form (Graham–Knuth–Patashnik, (5.60)):
`(s n + r) [Xⁿ] C_s ^ r = r C(s n + r, n)` for every `n`. If `s n + r` is a unit, this determines
the coefficient; if `s n + r = 0`, both sides vanish. -/
theorem add_mul_coeff_powOf_fussCatalanSeries (s : ℕ) (r : A) (n : ℕ) :
    ((s * n : ℕ) + r) * coeff n (powOf (fussCatalanSeries A s) r) =
      r * Ring.choose ((s * n : ℕ) + r) n := by
  have hr := constantCoeff_powOf (constantCoeff_fussCatalanSeries A s) r
  cases n with
  | zero => simp [hr]
  | succ n =>
    have h := natCast_mul_coeff_powOf_fussCatalanSeries s r n.succ_pos
    have hc := Ring.choose_smul_choose (((s * (n + 1) : ℕ) : A) + r) (n := n + 1) (k := 1)
      (by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel,
      Nat.cast_one] at hc
    let := BinomialRing.toHasUniqueDiv (R := A)
    refine nsmul_right_injective n.add_one_ne_zero ?_
    simp only [nsmul_eq_mul, Nat.succ_eq_add_one, Nat.add_sub_cancel] at h ⊢
    linear_combination (((s * (n + 1) : ℕ) : A) + r) * h - r * hc

end RatAlgebra

end PowerSeries
