/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.PExtension.Closed
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Irreducible polynomials over a `P`-closed field

A field is `P`-closed precisely when every monic irreducible polynomial of `P`-number degree
is linear. This test is suited to lifting polynomials from a residue field. It works even for
extensions with no primitive element, since the degree of each element divides the degree of
the extension.

In particular, for a prime `p ∈ P`, Mathlib's `irreducible_X_pow_sub_C_of_prime` gives a
`p`-th root of every element of a `P`-closed field. Iterating gives roots of all `P`-number
orders. This is the divisibility argument in M. Temkin, *Tame distillation and desingularization
by p-alterations*, Ann. of Math. 186 (2017), proof of Theorem 2.6.6.
-/

public section

open Polynomial Module

namespace TauCeti

variable {P : Set ℕ} {K : Type*} [Field K]

/-- Over a `P`-closed field, every irreducible polynomial of `P`-number degree is linear. -/
theorem IsPClosed.natDegree_eq_one (h : IsPClosed P K) {f : K[X]} (hf : Irreducible f)
    (hd : IsPNumber P f.natDegree) : f.natDegree = 1 := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have hdeg : finrank K (AdjoinRoot f) = f.natDegree := finrank_quotient_span_eq_natDegree
  rw [← hdeg] at hd ⊢
  have : FiniteDimensional K (AdjoinRoot f) := Module.finite_of_finrank_pos hd.pos
  exact h.finrank_eq_one _ hd

/-- To test `P`-closedness it suffices to test monic irreducible polynomials. -/
theorem isPClosed_iff_forall_monic_irreducible :
    IsPClosed P K ↔ ∀ f : K[X], f.Monic → Irreducible f → IsPNumber P f.natDegree →
      f.natDegree = 1 := by
  refine ⟨fun h _ _ ↦ h.natDegree_eq_one, fun h ↦ ?_⟩
  refine (isPClosed_iff_of_isAlgClosed (AlgebraicClosure K)).mpr fun E _ hE ↦ ?_
  refine IntermediateField.finrank_eq_one_iff.mp
    (Module.finrank_of_bijective_algebraMap ⟨(algebraMap K E).injective, fun x ↦ ?_⟩)
  have hx := IsIntegral.of_finite K x
  exact minpoly.natDegree_eq_one_iff.mp
    (h _ (minpoly.monic hx) (minpoly.irreducible hx) (hE.of_dvd (minpoly.degree_dvd hx)))

/-- Every element of a `P`-closed field is an `n`-th power for each `P`-number `n`. -/
theorem IsPClosed.surjective_pow (h : IsPClosed P K) {n : ℕ} (hn : IsPNumber P n) :
    Function.Surjective fun x : K ↦ x ^ n := by
  induction n using Nat.recOnMul with
  | zero => exact (not_isPNumber_zero hn).elim
  | one => exact fun x ↦ ⟨x, pow_one x⟩
  | prime p hp =>
    intro a
    by_contra! ha
    have hirr := irreducible_X_pow_sub_C_of_prime hp ha
    have hd : (X ^ p - C a).natDegree = p := natDegree_X_pow_sub_C a
    exact hp.ne_one (hd.symm.trans (h.natDegree_eq_one hirr (hd.symm ▸ hn)))
  | mul a b ha hb =>
    obtain ⟨hna, hnb⟩ := isPNumber_mul_iff.mp hn
    simpa only [Function.comp_def, pow_mul] using (hb hnb).comp (ha hna)

end TauCeti
