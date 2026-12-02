/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Irreducible factors of a resultant character

Resultant reciprocity separates the sign and leading coefficient from the residue-field norms.
If the polynomial is not a constant times a power of the character order, one factor multiplicity
gives a nontrivial character power. For a constant times such a power, the sum counts nonzero
evaluations with weight `χ c`.
-/

public section

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace TauCeti.Polynomial

variable {F T : Type*} [Field F] [DecidableEq F] [CommMonoidWithZero T]

/-- If every irreducible factor occurs with multiplicity divisible by `d`, the polynomial is its
leading coefficient times a `d`th power. -/
theorem exists_const_mul_pow_of_dvd_count {f : F[X]} {d : ℕ}
    (h : ∀ P ∈ normalizedFactors f, d ∣ (normalizedFactors f).count P) :
    ∃ q : F[X], f = C f.leadingCoeff * q ^ d := by
  obtain ⟨u, hu⟩ := Multiset.exists_smul_of_dvd_count (normalizedFactors f) h
  exact ⟨u.prod, by rw [← Multiset.prod_nsmul, ← hu, leadingCoeff_mul_prod_normalizedFactors]⟩

/-- A polynomial that is not a constant times a power of the character order has an irreducible
factor at whose multiplicity the character is still nontrivial. -/
theorem exists_nontrivial_pow_of_not_const_mul_pow (χ : MulChar F T) {f : F[X]}
    (h : ¬ ∃ c : F, ∃ q : F[X], f = C c * q ^ orderOf χ) :
    ∃ P ∈ normalizedFactors f, χ ^ (normalizedFactors f).count P ≠ 1 := by
  by_contra! hall
  obtain ⟨q, hq⟩ := exists_const_mul_pow_of_dvd_count fun P hP =>
    orderOf_dvd_iff_pow_eq_one.mpr (hall P hP)
  exact h ⟨f.leadingCoeff, q, hq⟩

/-- The character of the resultant is a degree-dependent scalar times the product of the norm
characters at the distinct irreducible factors, raised to their multiplicities. -/
theorem mulChar_resultant_eq_prod_norm (χ : MulChar F T) (f g : F[X]) :
    χ (g.resultant f) = χ ((-1 : F) ^ f.natDegree * f.leadingCoeff) ^ g.natDegree *
      ∏ P ∈ (normalizedFactors f).toFinset,
        χ (Algebra.norm F (AdjoinRoot.mk P g)) ^ (normalizedFactors f).count P := by
  by_cases hf : f = 0
  · simp [hf]
  let s := normalizedFactors f
  let factors := ∏ P ∈ s.toFinset, P ^ s.count P
  have hfac : C f.leadingCoeff * factors = f := by
    simpa only [factors, ← Finset.prod_multiset_count] using
      leadingCoeff_mul_prod_normalizedFactors f
  have hmonic (P : F[X]) (hP : P ∈ s.toFinset) : P.Monic :=
    ((_root_.Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hP)).2.1
  have hres : f.resultant g = f.leadingCoeff ^ g.natDegree * factors.resultant g := by
    calc
      f.resultant g = (C f.leadingCoeff * factors).resultant g :=
        congrArg (·.resultant g) hfac.symm
      _ = _ := by rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf), resultant_C_mul_left]
  have hprod : factors.resultant g =
      ∏ P ∈ s.toFinset, Algebra.norm F (AdjoinRoot.mk P g) ^ s.count P := by
    rw [show factors = ∏ P ∈ s.toFinset, P ^ s.count P from rfl,
      resultant_prod_left_of_monic _ (fun P hP => (hmonic P hP).pow _) g]
    refine Finset.prod_congr rfl fun P hP => ?_
    rw [AdjoinRoot.norm_mk_eq_resultant (hmonic P hP)]
    exact resultant_pow_left P g (s.count P) g.natDegree
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (hmonic P hP).ne_zero)) le_rfl
  rw [resultant_comm, hres, hprod, ← mul_assoc, Nat.mul_comm, pow_mul, ← mul_pow, map_mul,
    map_pow, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun P _ => map_pow χ _ _

/-- If the positive `d`th power of a character is trivial, its sum on a constant times the
`d`th power of a polynomial counts the nonzero evaluations with weight `χ c`. -/
theorem sum_mulChar_eval_C_mul_pow {F T : Type*} [Semifield F] [DecidableEq F] [CommSemiring T]
    (χ : MulChar F T) (s : Finset F) (c : F) (h : F[X]) {d : ℕ} (hd : d ≠ 0) (hχ : χ ^ d = 1) :
    ∑ x ∈ s, χ ((C c * h ^ d).eval x) = χ c * (s.filter fun x => h.eval x ≠ 0).card := by
  rw [mul_comm (χ c), ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_mul, eval_C, eval_pow, map_mul, map_pow, ← χ.pow_apply' hd, hχ]
  by_cases hx : h.eval x = 0
  · simp [hx, MulChar.map_zero]
  · simp [hx, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

end TauCeti.Polynomial
