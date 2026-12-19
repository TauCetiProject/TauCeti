/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import TauCeti.Data.Fin.Tuple.Standardize
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.Combinatorics.Words.Lyndon.GesselReutenauer
import TauCeti.FieldTheory.Finite.Irreducible.Lyndon
import TauCeti.RingTheory.Polynomial.Monic.Factorization

/-!
# Cycle lengths of standardized words and degrees of polynomial factors

Over a finite field of size `q`, `TauCeti.exists_equiv_partition_standardize_eq_factorDegrees`
proves that words on `Fin q` correspond bijectively to monic polynomials of the same degree
as the word length, with cycle lengths of the standardization matching factor degrees.
This gives the counting argument for the Diaconis–McGrath–Pitman shuffle theorem.

The Gessel–Reutenauer correspondence `TauCeti.exists_equiv_lyndonMultiset` turns cycles into
Lyndon words. By `TauCeti.Polynomial.exists_equiv_monicIrreducible_isLyndon`, we can match
each Lyndon word with a monic irreducible of the same degree as its length. Then
`TauCeti.Polynomial.monicFactorization` multiplies the factors with their multiplicities.

## References

* P. Diaconis, M. McGrath and J. Pitman, *Riffle shuffles, cycles, and descents*,
  Combinatorica 15 (1995), 11–29. The bijective argument is described in J. Fulman,
  *Applications of the Brauer complex: card shuffling, permutation statistics, and
  dynamical systems*, §1, p. 4, arXiv:math/0102105v2.
* I. M. Gessel and C. Reutenauer, *Counting permutations with given cycle structure and
  descent set*, J. Combin. Theory Ser. A 64 (1993), 189–215, for the word correspondence.
-/

open Polynomial TauCeti.Polynomial Tuple UniqueFactorizationMonoid

namespace TauCeti

/-- Over a finite field `F` of size `q`, there is a bijection from words of length `n` on
`Fin q` to the lower coefficients of monic polynomials of degree `n` over `F`. It matches
cycle lengths of the standardization, including fixed points, with irreducible factor
degrees, including multiplicities. -/
public theorem exists_equiv_partition_standardize_eq_factorDegrees (F : Type*) [Field F]
    [Finite F] [DecidableEq F] (n : ℕ) :
    ∃ e : (Fin n → Fin (Nat.card F)) ≃ (Fin n → F), ∀ i,
      (standardize i).partition.parts = (normalizedFactors (monicOfCoeff (e i))).map natDegree := by
  -- The inverse of monicFactorization uses classical decidable equality for normalization.
  cases Subsingleton.elim (Classical.typeDecidableEq F) (inferInstance : DecidableEq F)
  classical
  obtain ⟨f, hf⟩ := exists_equiv_monicIrreducible_isLyndon F
  obtain ⟨g, hg⟩ := exists_equiv_lyndonMultiset (Fin (Nat.card F)) n
  let p (i) := monicFactorization F ((g i).val.map f.symm)
  have hp (i) : (normalizedFactors (p i).val).map natDegree = (standardize i).partition.parts := by
    rw [← map_monicFactorization_symm_apply F (p i), ← (hg i).1]
    simp [p, Multiset.map_map, ← hf]
  -- Read off the lower coefficients. They determine the product, hence all its factors.
  let c (i) (j : Fin n) := (p i).val.coeff j
  have hc (i) : monicOfCoeff (c i) = (p i).val := by
    dsimp only [c]
    apply monicOfCoeff_coeff (p i).property
    rw [← sum_natDegree_normalizedFactors, hp, Nat.Partition.parts_sum, Fintype.card_fin]
  have hinj : Function.Injective c := by
    intro i j h
    have hij : p i = p j := Subtype.ext (by rw [← hc i, ← hc j, h])
    dsimp only [p] at hij
    have hmap := (monicFactorization F).injective hij
    exact g.injective (Subtype.ext (Multiset.map_injective f.symm.injective hmap))
  have hbij := hinj.bijective_of_nat_card_le (by simp [Nat.card_fun])
  refine ⟨Equiv.ofBijective c hbij, fun i ↦ ?_⟩
  rw [Equiv.coe_ofBijective, hc, hp]

end TauCeti
