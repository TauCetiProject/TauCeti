/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic

/-!
# Products of minimal polynomials over a multiset

Given a multiset `M` of elements of an `R`-algebra `A`, the product `(M.map (minpoly R)).prod`
annihilates every element of `M` (`TauCeti.minpoly.aeval_multiset_prod_eq_zero`), is monic
whenever every element of `M` is integral over `R` (`TauCeti.minpoly.monic_multiset_prod`), and
has degree at most `M.card * r` when every element of `M` has minimal-polynomial degree at most
`r` (`TauCeti.minpoly.natDegree_multiset_prod_le_card_mul`). Together these produce a monic
annihilator of bounded degree for any multiset of integral elements
(`TauCeti.minpoly.exists_monic_natDegree_le_mul_aeval_eq_zero`), factoring out the
minimal-polynomial product construction used to build tame-type annihilators from multisets of
roots.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/Congruences/LocalLoss/LocalLattices.lean`: the
minimal-polynomial product construction in `New.Selmer.isTameType_of_roots`.
-/

public section

open Polynomial

namespace TauCeti.minpoly

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The product of minimal polynomials over a multiset of integral elements is monic. -/
theorem monic_multiset_prod {M : Multiset A} (hM : ∀ y ∈ M, IsIntegral R y) :
    (M.map (minpoly R)).prod.Monic :=
  Polynomial.monic_multiset_prod_of_monic _ _ fun y hy ↦ minpoly.monic (hM y hy)

/-- If every element of `M` has minimal polynomial of degree at most `r`, then the product of their
minimal polynomials has degree at most `M.card * r`. -/
theorem natDegree_multiset_prod_le_card_mul {M : Multiset A} {r : ℕ}
    (hdeg : ∀ y ∈ M, (minpoly R y).natDegree ≤ r) :
    (M.map (minpoly R)).prod.natDegree ≤ M.card * r :=
  calc
    (M.map (minpoly R)).prod.natDegree
      ≤ ((M.map (minpoly R)).map Polynomial.natDegree).sum :=
        Polynomial.natDegree_multiset_prod_le _
    _ ≤ (M.map fun _ ↦ r).sum := by
        rw [Multiset.map_map]
        exact Multiset.sum_map_le_sum_map _ _ hdeg
    _ = M.card * r := by simp

/-- The product of minimal polynomials over a multiset `M` vanishes at every `y ∈ M`. -/
@[simp]
theorem aeval_multiset_prod_eq_zero {M : Multiset A} {y : A} (hy : y ∈ M) :
    Polynomial.aeval y (M.map (minpoly R)).prod = 0 :=
  Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
    (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hy)) (minpoly.aeval R y)

/-- Given a multiset `M` of at most `N` elements of `A`, each integral over `R` with minimal
polynomial of degree at most `r`, there is a monic polynomial `q : R[X]` of degree at most `N * r`
vanishing at every element of `M`. -/
theorem exists_monic_natDegree_le_mul_aeval_eq_zero {M : Multiset A} {N r : ℕ}
    (hcard : M.card ≤ N) (hM : ∀ y ∈ M, IsIntegral R y)
    (hdeg : ∀ y ∈ M, (minpoly R y).natDegree ≤ r) :
    ∃ q : R[X], q.Monic ∧ q.natDegree ≤ N * r ∧ ∀ y ∈ M, Polynomial.aeval y q = 0 :=
  ⟨(M.map (minpoly R)).prod, monic_multiset_prod hM,
    (natDegree_multiset_prod_le_card_mul hdeg).trans (Nat.mul_le_mul_right r hcard),
    fun _ hy ↦ aeval_multiset_prod_eq_zero hy⟩

end TauCeti.minpoly
