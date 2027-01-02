/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Operations
-- Non-public: `IsCoprime.wronskian_eq_zero_iff` in the proof of
-- `Polynomial.coeff_one_mul_coeff_zero_sub_ne_zero_of_isCoprime_of_max_natDegree_eq_one` only.
import Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Coprime polynomials

Mathlib's `Polynomial.isCoprime_X_sub_C_of_isUnit_sub` says that `X - C a` and `X - C b` are
coprime when `a - b` is a unit. Substituting any polynomial `p` for `X` shows that `p - C a` and
`p - C b` are coprime as well (`Polynomial.isCoprime_sub_C_of_isUnit_sub`), for example the
binomials `X ^ n - C a` and `X ^ n - C b`. More generally, over any commutative ring, `X - C a`
is coprime to a polynomial `p` exactly when `p.eval a` is a unit
(`Polynomial.isCoprime_X_sub_C_iff_isUnit_eval`), and a product of such linear factors over a
multiset `s` is coprime to `p` exactly when `p.eval a` is a unit for every `a ∈ s`
(`Polynomial.isCoprime_multiset_prod_X_sub_C_iff`). A unit difference from a chosen root also
gives a polynomial congruent to one modulo its linear factor power and zero modulo the other
linear factor powers (`Polynomial.exists_X_sub_C_pow_dvd_sub_one_and_forall_dvd`).

Over a ring without zero divisors, if `p = a X + b` and `q = c X + d` are coprime polynomials with
`max p.natDegree q.natDegree = 1`, then the determinant `a d - b c` of their coefficient matrix is
nonzero (`Polynomial.coeff_one_mul_coeff_zero_sub_ne_zero_of_isCoprime_of_max_natDegree_eq_one`).
Over a field, this means that the coefficient matrix of a reduced non-constant rational function
`(a X + b) / (c X + d)` is invertible.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- If `a - b` is a unit, the translates `p - C a` and `p - C b` of a polynomial are coprime. -/
theorem isCoprime_sub_C_of_isUnit_sub (p : R[X]) {a b : R} (h : IsUnit (a - b)) :
    IsCoprime (p - C a) (p - C b) := by
  simpa using (isCoprime_X_sub_C_of_isUnit_sub h).map (aeval p).toRingHom

/-- Over any commutative ring, `X - C a` is coprime to `p` exactly when `p.eval a` is a unit. -/
@[simp]
theorem isCoprime_X_sub_C_iff_isUnit_eval (p : R[X]) {a : R} :
    IsCoprime (X - C a) p ↔ IsUnit (p.eval a) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [isCoprime_zero_left] using h.map (evalRingHom a)
  · rw [← modByMonic_add_div p (X - C a), IsCoprime.add_mul_left_right_iff,
      modByMonic_X_sub_C_eq_C_eval]
    exact isCoprime_one_right.of_isCoprime_of_dvd_right (isUnit_C.2 h).dvd

/-- Over any commutative ring, the product of the linear factors `X - C a` over a multiset `s` is
coprime to `p` exactly when `p.eval a` is a unit for every `a ∈ s`. -/
@[simp]
theorem isCoprime_multiset_prod_X_sub_C_iff (s : Multiset R) (p : R[X]) :
    IsCoprime (s.map (X - C ·)).prod p ↔ ∀ a ∈ s, IsUnit (p.eval a) := by
  induction s using Multiset.induction_on with
  | empty => simpa using isCoprime_one_left
  | cons a s ih => simp [IsCoprime.mul_left_iff, ih]

/-- If the chosen root differs by a unit from every other root, there is a polynomial
congruent to one modulo the chosen linear factor power and zero modulo the others.
The congruences depend only on the roots and exponents. -/
theorem exists_X_sub_C_pow_dvd_sub_one_and_forall_dvd {κ : Type*} [Finite κ]
    (a : κ → R) (N : κ → ℕ) (c : κ) (ha : ∀ d, d ≠ c → IsUnit (a d - a c)) :
    ∃ p : R[X], (X - C (a c)) ^ N c ∣ p - 1 ∧
      ∀ d, d ≠ c → (X - C (a d)) ^ N d ∣ p := by
  classical
  let := Fintype.ofFinite κ
  let J (d : κ) : Ideal R[X] := Ideal.span {(X - C (a d)) ^ N d}
  have hcop : IsCoprime (⨅ d ∈ Finset.univ.erase c, J d) (J c) :=
    (Ideal.isCoprime_biInf fun d hd ↦
      ((Ideal.isCoprime_span_singleton_iff _ _).2
        (isCoprime_X_sub_C_of_isUnit_sub (ha d (Finset.ne_of_mem_erase hd))).pow).symm).symm
  obtain ⟨p, hp, q, hq, heq⟩ := Ideal.isCoprime_iff_exists.mp hcop
  refine ⟨p, Ideal.mem_span_singleton.mp ?_, fun d hd ↦ Ideal.mem_span_singleton.mp ?_⟩
  · rw [← heq, sub_add_cancel_left]
    exact (J c).neg_mem hq
  · exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hp d) (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩)

/-- Over a ring without zero divisors, if `p` and `q` are coprime and
`max p.natDegree q.natDegree = 1`, then `p.coeff 1 * q.coeff 0 - p.coeff 0 * q.coeff 1 ≠ 0`; for
`p = a X + b` and `q = c X + d` this is `a d - b c ≠ 0`. -/
theorem coeff_one_mul_coeff_zero_sub_ne_zero_of_isCoprime_of_max_natDegree_eq_one [NoZeroDivisors R]
    {p q : R[X]} (hpq : IsCoprime p q)
    (hmax : max p.natDegree q.natDegree = 1) :
    p.coeff 1 * q.coeff 0 - p.coeff 0 * q.coeff 1 ≠ 0 := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (le_of_max_le_left hmax.le)
  obtain ⟨c, d, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (le_of_max_le_right hmax.le)
  -- the Wronskian `W(q, p) = q p' - q' p` is the constant `a d - b c`, and coprimality makes it
  -- vanish only when both derivatives `a` and `c` do
  have hw : wronskian (C c * X + C d) (C a * X + C b) = C (a * d - b * c) := by
    simp only [wronskian, derivative_add, derivative_C_mul_X, derivative_C, add_zero, map_sub,
      map_mul]
    ring
  intro hdet
  simp only [coeff_add, coeff_mul_X, coeff_C_zero, coeff_C_succ, add_zero, mul_coeff_zero,
    coeff_X_zero, mul_zero, zero_add] at hdet
  obtain ⟨hc, ha⟩ := hpq.symm.wronskian_eq_zero_iff.mp (by rw [hw, hdet, map_zero])
  simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, C_eq_zero] at hc ha
  simp [ha, hc] at hmax

/-- Polynomials with sum `1`, one for each point of a finite set with pairwise unit differences,
each vanishing to order `N` at the other points. -/
theorem _root_.Finset.Nonempty.exists_sum_eq_one_forall_pow_dvd {Z : Finset R}
    (hZ : Z.Nonempty)
    (hunit : ∀ i j : Z, i ≠ j → IsUnit (i.val - j.val)) (N : ℕ) :
    ∃ p : R → R[X], ∑ ζ ∈ Z, p ζ = 1 ∧ ∀ ζ, ∀ ζ' ∈ Z, ζ' ≠ ζ → (X - C ζ') ^ N ∣ p ζ := by
  classical
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime
    (s := fun ζ : R ↦ (X - C ζ) ^ N) hZ).2 fun i j hij ↦
      (isCoprime_X_sub_C_of_isUnit_sub (hunit i j hij)).pow
  exact ⟨_, hμ, fun ζ ζ' hζ' hne ↦ (Finset.dvd_prod_of_mem _ (by simp [hζ', hne])).mul_left _⟩

end Polynomial
