/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The discrepancy of an arithmetic function in an arithmetic progression

For an arithmetic function `f` with values in a division ring `R`, a real cutoff `x`, a modulus
`q ≥ 1` and an integer `a`, the *arithmetic progression discrepancy* is

`D_f(x; q, a) = ∑_{1 ≤ n ≤ x, n ≡ a mod q} f(n) - φ(q)⁻¹ ∑_{1 ≤ n ≤ x, (n, q) = 1} f(n)`.

When `φ(q)` is nonzero in `R`, in particular in characteristic zero, this is the difference between
the sum of `f` over the progression and the mean, over the reduced residue classes, of the sum of
`f` over the integers prime to `q`; the mean is taken over the integers prime to the modulus, not
over all integers up to `x`. When the characteristic of `R` divides `φ(q)` (for example `R = ZMod 2`
and `q = 3`) the inverse `φ(q)⁻¹` is `0` in `R` and the definition is the displayed formal
expression, which is then the sum over the progression and not a deviation from a mean. At the
modulus `q = 0` the discrepancy is defined to be `0`.

The discrepancy is linear in `f`, depends on `a` only through its class modulo `q`, vanishes at
the modulus `1` and for `x < 1`, and in characteristic zero sums to `0` over the reduced residue
classes. For complex `f` and `a` prime to `q` it is the contribution of the nonprincipal Dirichlet
characters to the sum over the progression:

`D_f(x; q, a) = φ(q)⁻¹ ∑_{χ ≠ 1} conj (χ a) ∑_{1 ≤ n ≤ x} f(n) χ(n)`.

This is the quantity whose averages over `q` the Bombieri–Vinogradov and
Barban–Davenport–Halberstam theorems bound.

## Main definitions

* `ArithmeticFunction.arithmeticDiscrepancy f x q a`: the discrepancy
  `D_f(x; q, a)`.

## Main results

* `Finset.sum_filter_coprime_sum_filter_modEq`: for `q ≠ 0` and a finite set `s` of natural
  numbers, the sums of `f` over the progressions `n ≡ a (mod q)` in `s`, summed over the reduced
  residues `0 ≤ a < q`, give the sum of `f` over the `n ∈ s` prime to `q`.
* `ArithmeticFunction.arithmeticDiscrepancy_of_ne_zero`,
  `ArithmeticFunction.arithmeticDiscrepancy_eq_sum_filter_zmod_sub`: the defining
  formula at a nonzero modulus, with the progression given by an integer congruence or by
  equality in `ZMod q`.
* `ArithmeticFunction.arithmeticDiscrepancy_add`,
  `ArithmeticFunction.arithmeticDiscrepancy_smul`: linearity in `f`.
* `ArithmeticFunction.arithmeticDiscrepancy_congr`,
  `ArithmeticFunction.arithmeticDiscrepancy_emod`: congruent residues give the
  same discrepancy.
* `ArithmeticFunction.arithmeticDiscrepancy_one_modulus`,
  `ArithmeticFunction.arithmeticDiscrepancy_eq_zero_of_lt_one`: the discrepancy vanishes
  at the modulus `1` and for `x < 1`.
* `ArithmeticFunction.sum_arithmeticDiscrepancy_eq_zero_of_totient_ne_zero`,
  `ArithmeticFunction.sum_arithmeticDiscrepancy_eq_zero`: when `φ(q) ≠ 0` in `R`, in particular
  in characteristic zero, the sum of the discrepancies over the reduced residues `0 ≤ a < q` is
  `0`.
* `ArithmeticFunction.arithmeticDiscrepancy_eq_sum_dirichletCharacter`: for
  complex `f`, the expansion over the nonprincipal characters, for `a` prime to `q`.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 18, Definition 18.1.
-/

public section

open Finset

/-- **Reduced residues partition the integers prime to the modulus.** For `q ≠ 0` and a finite
set `s` of natural numbers, summing over the residues `0 ≤ a < q` prime to `q` the sums of `f`
over the `n ∈ s` with `n ≡ a (mod q)` gives the sum of `f` over the `n ∈ s` prime to `q`: each
such `n` lies in the progression of exactly one reduced residue, `n % q`. -/
theorem Finset.sum_filter_coprime_sum_filter_modEq {M : Type*} [AddCommMonoid M] (s : Finset ℕ)
    (f : ℕ → M) {q : ℕ} (hq : q ≠ 0) :
    ∑ a ∈ (range q).filter (fun a : ℕ ↦ a.Coprime q),
        ∑ n ∈ s.filter (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD q]), f n =
      ∑ n ∈ s.filter (fun n : ℕ ↦ n.Coprime q), f n := by
  have hfib := sum_fiberwise_of_maps_to (s := s.filter fun n : ℕ ↦ n.Coprime q)
    (t := (range q).filter fun a : ℕ ↦ a.Coprime q) (g := fun n ↦ n % q) (fun n hn ↦ mem_filter.2
      ⟨mem_range.2 (Nat.mod_lt n (Nat.pos_of_ne_zero hq)),
        Nat.coprime_iff_gcd_eq_one.2 ((Nat.gcd_rec q n).symm.trans
          (Nat.coprime_iff_gcd_eq_one.1 (Nat.coprime_comm.1 (mem_filter.1 hn).2)))⟩) f
  rw [← hfib]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨haq, hacop⟩ := mem_filter.1 ha
  congr 1
  ext n
  simp only [mem_filter]
  refine ⟨fun ⟨hI, hz⟩ ↦ ?_, fun ⟨⟨hI, _⟩, hmod⟩ ↦ ⟨hI, Int.natCast_modEq_iff.2 ?_⟩⟩
  · have hna : n ≡ a [MOD q] := Int.natCast_modEq_iff.1 hz
    refine ⟨⟨hI, Nat.coprime_iff_gcd_eq_one.2
      (hna.gcd_eq.trans (Nat.coprime_iff_gcd_eq_one.1 hacop))⟩, ?_⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 haq)] at hna
  · rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt (mem_range.1 haq)]

namespace ArithmeticFunction

variable {R : Type*} [DivisionRing R] {f g : ArithmeticFunction R} {x : ℝ} {q : ℕ} {a b : ℤ}

/-- The arithmetic progression discrepancy
`D_f(x; q, a) = ∑_{1 ≤ n ≤ x, n ≡ a mod q} f(n) - φ(q)⁻¹ ∑_{1 ≤ n ≤ x, (n, q) = 1} f(n)` of an
arithmetic function `f` with values in a division ring. At the modulus `q = 0` it is `0`. -/
noncomputable def arithmeticDiscrepancy (f : ArithmeticFunction R) (x : ℝ) (q : ℕ) (a : ℤ) : R :=
  if q = 0 then 0 else
    ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), f n -
      (q.totient : R)⁻¹ * ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ n.Coprime q), f n

/-- The discrepancy at a nonzero modulus. -/
theorem arithmeticDiscrepancy_of_ne_zero (f : ArithmeticFunction R) (x : ℝ) (hq : q ≠ 0)
    (a : ℤ) :
    arithmeticDiscrepancy f x q a =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), f n -
        (q.totient : R)⁻¹ * ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ n.Coprime q), f n := by
  rw [arithmeticDiscrepancy]
  exact ite_eq_right hq

/-- The discrepancy at a nonzero modulus, with the progression written through residue classes:
`n ≡ a mod q` exactly when `n` and `a` have the same image in `ZMod q`. This is the form of the
sums `ψ(x; q, a)` and `θ(x; q, a)` of `TauCeti/NumberTheory/Chebyshev/ResidueClass.lean`. -/
theorem arithmeticDiscrepancy_eq_sum_filter_zmod_sub (f : ArithmeticFunction R) (x : ℝ)
    (hq : q ≠ 0) (a : ℤ) :
    arithmeticDiscrepancy f x q a =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ZMod q) = (a : ZMod q)), f n -
        (q.totient : R)⁻¹ * ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ n.Coprime q), f n := by
  have hiff (n : ℕ) : (n : ZMod q) = (a : ZMod q) ↔ (n : ℤ) ≡ a [ZMOD q] := by
    rw [← Int.cast_natCast (R := ZMod q) n, ZMod.intCast_eq_intCast_iff]
  rw [arithmeticDiscrepancy_of_ne_zero _ _ hq, filter_congr fun n _ ↦ hiff n]

/-- At the modulus `0` the discrepancy is `0`. -/
@[simp]
theorem arithmeticDiscrepancy_zero_modulus (f : ArithmeticFunction R) (x : ℝ) (a : ℤ) :
    arithmeticDiscrepancy f x 0 a = 0 := by
  rw [arithmeticDiscrepancy]
  exact ite_eq_left rfl

/-- The discrepancy is additive in the arithmetic function. -/
@[simp]
theorem arithmeticDiscrepancy_add (f g : ArithmeticFunction R) (x : ℝ) (q : ℕ) (a : ℤ) :
    arithmeticDiscrepancy (f + g) x q a =
      arithmeticDiscrepancy f x q a + arithmeticDiscrepancy g x q a := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · simp only [arithmeticDiscrepancy_of_ne_zero _ _ hq, add_apply, sum_add_distrib, mul_add]
    abel

/-- The discrepancy is homogeneous in the arithmetic function. -/
@[simp]
theorem arithmeticDiscrepancy_smul (c : R) (f : ArithmeticFunction R) (x : ℝ) (q : ℕ) (a : ℤ) :
    arithmeticDiscrepancy (c • f) x q a = c * arithmeticDiscrepancy f x q a := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · -- The inverse of the natural number `φ(q)` commutes with `c`.
    simp only [arithmeticDiscrepancy_of_ne_zero _ _ hq, smul_apply, smul_eq_mul, ← mul_sum]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, (q.totient.cast_commute c).inv_left₀.eq]

/-- The discrepancy of the zero function is `0`. -/
@[simp]
theorem arithmeticDiscrepancy_zero (x : ℝ) (q : ℕ) (a : ℤ) :
    arithmeticDiscrepancy (0 : ArithmeticFunction R) x q a = 0 := by
  rw [← zero_smul R (0 : ArithmeticFunction R), arithmeticDiscrepancy_smul, zero_mul]

/-- The discrepancy of `-f` is the negative of the discrepancy of `f`. -/
@[simp]
theorem arithmeticDiscrepancy_neg (f : ArithmeticFunction R) (x : ℝ) (q : ℕ) (a : ℤ) :
    arithmeticDiscrepancy (-f) x q a = -arithmeticDiscrepancy f x q a := by
  rw [← neg_one_smul R f, arithmeticDiscrepancy_smul, neg_one_mul]

/-- The discrepancy of a difference is the difference of the discrepancies. -/
@[simp]
theorem arithmeticDiscrepancy_sub (f g : ArithmeticFunction R) (x : ℝ) (q : ℕ) (a : ℤ) :
    arithmeticDiscrepancy (f - g) x q a =
      arithmeticDiscrepancy f x q a - arithmeticDiscrepancy g x q a := by
  rw [sub_eq_add_neg, arithmeticDiscrepancy_add, arithmeticDiscrepancy_neg, sub_eq_add_neg]

/-- Congruent residues give the same discrepancy. -/
theorem arithmeticDiscrepancy_congr (f : ArithmeticFunction R) (x : ℝ) (h : a ≡ b [ZMOD q]) :
    arithmeticDiscrepancy f x q a = arithmeticDiscrepancy f x q b := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [arithmeticDiscrepancy_of_ne_zero _ _ hq, arithmeticDiscrepancy_of_ne_zero _ _ hq,
      filter_congr fun n _ ↦ ⟨fun hn ↦ hn.trans h, fun hn ↦ hn.trans h.symm⟩]

/-- The discrepancy at the residue `a % q` is the discrepancy at `a`. -/
@[simp]
theorem arithmeticDiscrepancy_emod (f : ArithmeticFunction R) (x : ℝ) (q : ℕ) (a : ℤ) :
    arithmeticDiscrepancy f x q (a % q) = arithmeticDiscrepancy f x q a :=
  arithmeticDiscrepancy_congr f x (Int.mod_modEq a q)

/-- At the modulus `1` every discrepancy vanishes: the progression is all of the integers, every
integer is prime to `1`, and `φ(1) = 1`. -/
@[simp]
theorem arithmeticDiscrepancy_one_modulus (f : ArithmeticFunction R) (x : ℝ) (a : ℤ) :
    arithmeticDiscrepancy f x 1 a = 0 := by
  simp [arithmeticDiscrepancy_of_ne_zero _ _ one_ne_zero, Int.modEq_one]

/-- For `x < 1` the sums are empty and the discrepancy is `0`. -/
@[simp]
theorem arithmeticDiscrepancy_eq_zero_of_lt_one (f : ArithmeticFunction R) (hx : x < 1) (q : ℕ)
    (a : ℤ) : arithmeticDiscrepancy f x q a = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · simp [arithmeticDiscrepancy_of_ne_zero _ _ hq, Nat.floor_eq_zero.2 hx]

/-- **The discrepancies sum to zero over the reduced residues.** If `φ(q)` is nonzero in `R`, the
sum of `D_f(x; q, a)` over the residues `0 ≤ a < q` prime to `q` is `0`. -/
theorem sum_arithmeticDiscrepancy_eq_zero_of_totient_ne_zero (f : ArithmeticFunction R) (x : ℝ)
    (hφ : (q.totient : R) ≠ 0) :
    ∑ a ∈ (range q).filter (fun a : ℕ ↦ a.Coprime q), arithmeticDiscrepancy f x q a = 0 := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hφ
  have hcard : #((range q).filter fun a : ℕ ↦ a.Coprime q) = q.totient := by
    rw [Nat.totient_eq_card_coprime, filter_congr fun a _ ↦ Nat.coprime_comm]
  simp only [arithmeticDiscrepancy_of_ne_zero _ _ hq, sum_sub_distrib, sum_const, hcard,
    nsmul_eq_mul]
  rw [(Icc 1 ⌊x⌋₊).sum_filter_coprime_sum_filter_modEq (fun n ↦ f n) hq,
    mul_inv_cancel_left₀ hφ, sub_self]

/-- In characteristic zero, the sum of `D_f(x; q, a)` over the residues `0 ≤ a < q` prime to `q`
is `0`, for every modulus `q`. -/
theorem sum_arithmeticDiscrepancy_eq_zero [CharZero R] (f : ArithmeticFunction R) (x : ℝ)
    (q : ℕ) :
    ∑ a ∈ (range q).filter (fun a : ℕ ↦ a.Coprime q), arithmeticDiscrepancy f x q a = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · exact sum_arithmeticDiscrepancy_eq_zero_of_totient_ne_zero f x
      (Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hq)).ne')

open scoped Classical in
/-- **The discrepancy as a sum over the nonprincipal characters.** For `a` prime to `q`,
`D_f(x; q, a) = φ(q)⁻¹ ∑_{χ ≠ 1} conj (χ a) ∑_{1 ≤ n ≤ x} f(n) χ(n)`, the sum being over the
nonprincipal Dirichlet characters modulo `q`. At `q = 0` both sides are `0`. -/
theorem arithmeticDiscrepancy_eq_sum_dirichletCharacter (f : ArithmeticFunction ℂ) (x : ℝ)
    (ha : IsCoprime a (q : ℤ)) :
    arithmeticDiscrepancy f x q a =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q with χ ≠ 1,
        starRingEnd ℂ (χ a) * ∑ n ∈ Icc 1 ⌊x⌋₊, f n * χ n := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have : NeZero q := ⟨hq⟩
  have hφ : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hq)).ne'
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_intCast_iff_isCoprime a q).2 ha.symm
  have hstar (χ : DirichletCharacter ℂ q) : starRingEnd ℂ (χ a) = χ (a : ZMod q)⁻¹ := by
    rw [← RCLike.star_def, MulChar.star_apply', MulChar.inv_apply_eq_inv']
    exact (eq_inv_of_mul_eq_one_left (by
      rw [← map_mul, ZMod.inv_mul_of_unit _ hunit, map_one])).symm
  -- Orthogonality: the full sum over the characters is `φ(q)` times the sum over the progression.
  have hall : ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * ∑ n ∈ Icc 1 ⌊x⌋₊, f n * χ n =
      (q.totient : ℂ) *
        ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ZMod q) = (a : ZMod q)), f n := by
    simp_rw [hstar, mul_sum, mul_left_comm _ (f _)]
    rw [sum_comm]
    simp_rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit, mul_ite, mul_zero]
    rw [← sum_filter, mul_sum]
    exact sum_congr (filter_congr fun n _ ↦ eq_comm) fun _ _ ↦ mul_comm _ _
  -- The principal character contributes the sum over the integers prime to `q`.
  have hone : starRingEnd ℂ ((1 : DirichletCharacter ℂ q) a) *
      ∑ n ∈ Icc 1 ⌊x⌋₊, f n * (1 : DirichletCharacter ℂ q) n =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ n.Coprime q), f n := by
    rw [MulChar.one_apply hunit, map_one, one_mul, sum_filter]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n.Coprime q
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 hn), mul_one, ite_eq_left hn]
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).1 hn), mul_zero,
        ite_eq_right hn]
  rw [arithmeticDiscrepancy_eq_sum_filter_zmod_sub _ _ hq, filter_ne',
    sum_erase_eq_sub (mem_univ _), hall,
    hone, mul_sub, inv_mul_cancel_left₀ hφ]

/-! ### Examples -/

/-- A mass at a nonunit is omitted from the mean: at `x = 2`, `q = 2` and `a = 1` both sums are
`f(1)`, whatever the value `f(2)`, and the discrepancy is `0`. In particular it is `0` for the
indicator of `2`. -/
example (f : ArithmeticFunction R) : arithmeticDiscrepancy f 2 2 1 = 0 := by
  have h2 : ⌊(2 : ℝ)⌋₊ = 2 := Nat.floor_ofNat 2
  have h1 : (Icc 1 2).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD ((2 : ℕ) : ℤ)]) = {1} := by decide
  have h3 : (Icc 1 2).filter (fun n : ℕ ↦ n.Coprime 2) = {1} := by decide
  rw [arithmeticDiscrepancy_of_ne_zero _ _ two_ne_zero, h2, h1, h3]
  simp

/-- For the indicator of `1`, at `x = 1` and `q = 3`: the discrepancy is `1 - 1 / 2 = 1 / 2` at
`a = 1` and `0 - 1 / 2 = -1 / 2` at `a = 2`. -/
example : arithmeticDiscrepancy (1 : ArithmeticFunction ℂ) 1 3 1 = 1 / 2 ∧
    arithmeticDiscrepancy (1 : ArithmeticFunction ℂ) 1 3 2 = -1 / 2 := by
  have h1 : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
  have h31 : (Icc 1 1).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD ((3 : ℕ) : ℤ)]) = {1} := by decide
  have h32 : (Icc 1 1).filter (fun n : ℕ ↦ (n : ℤ) ≡ 2 [ZMOD ((3 : ℕ) : ℤ)]) = ∅ := by decide
  have h3 : (Icc 1 1).filter (fun n : ℕ ↦ n.Coprime 3) = {1} := by decide
  have hφ : Nat.totient 3 = 2 := by decide
  constructor
  · rw [arithmeticDiscrepancy_of_ne_zero _ _ three_ne_zero, h1, h31, h3, hφ]
    norm_num
  · rw [arithmeticDiscrepancy_of_ne_zero _ _ three_ne_zero, h1, h32, h3, hφ]
    norm_num

/-- At `x = 1 / 2` the positive-index sums are empty and every discrepancy is `0`. -/
example (f : ArithmeticFunction R) (q : ℕ) (a : ℤ) : arithmeticDiscrepancy f (1 / 2) q a = 0 :=
  arithmeticDiscrepancy_eq_zero_of_lt_one f (by norm_num) q a

/-- Linearity at a fixed modulus: `D_{2 f - g} = 2 D_f - D_g`. -/
example (f g : ArithmeticFunction R) (x : ℝ) (q : ℕ) (a : ℤ) :
    arithmeticDiscrepancy ((2 : R) • f - g) x q a =
      2 * arithmeticDiscrepancy f x q a - arithmeticDiscrepancy g x q a := by
  simp

end ArithmeticFunction
