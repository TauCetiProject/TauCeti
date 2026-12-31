/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
import TauCeti.Data.Sym.Sym2.Card

/-!
# Unordered pairs of objects of a combinatorial class

The class `MSET₂(A)` of a combinatorial class `A` consists of the unordered pairs of objects of `A`,
repetition allowed, the size of a pair being the sum of the sizes of its two entries. If `A` has
finite sizes, then so does `MSET₂(A)`, and its ordinary generating function is given by
`2 · MSET₂(A)(x) = A(x)² + A(x²)`: the term `A(x)²` counts ordered pairs, and `A(x²)` counts the
pairs of two equal objects. Unlike for the class of all finite multisets, objects of size `0` are
allowed.

## Main definitions

* `TauCeti.CombinatorialClass.sym2`: the class `MSET₂(A)` of unordered pairs.

## Main results

* `TauCeti.CombinatorialClass.two_mul_count_sym2`: twice the number of unordered pairs of size `n`
  is the number of ordered pairs of size `n` plus, for even `n`, the number of objects of size
  `n / 2`.
* `TauCeti.CombinatorialClass.two_mul_ogf_sym2`: `2 · MSET₂(A)(x) = A(x)² + A(x²)`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, the formula
  for `MSET₂` on p. 83, before Theorem I.3, and Note I.44, (76), p. 72.
-/

public section

open PowerSeries

universe u

namespace TauCeti

namespace CombinatorialClass

variable (A : CombinatorialClass.{u})

/-- The class `MSET₂(A)` of **unordered pairs** of objects of `A`, repetition allowed; the size of
a pair is the sum of the sizes of its entries. -/
@[expose] def sym2 : CombinatorialClass.{u} :=
  ⟨Sym2 A.Carrier, Sym2.lift ⟨fun a b => A.size a + A.size b, fun _ _ => Nat.add_comm _ _⟩⟩

/-- The size of an unordered pair is the sum of the sizes of its entries. -/
@[simp]
theorem size_sym2_mk (a b : A.Carrier) : A.sym2.size s(a, b) = A.size a + A.size b :=
  rfl

/-- An ordered pair has size `n` if and only if the unordered pair of its entries does. -/
private theorem preimage_mk_size_sym2 (n : ℕ) :
    Sym2.mk.uncurry ⁻¹' {z : Sym2 A.Carrier | A.sym2.size z = n} =
      {p : A.Carrier × A.Carrier | (A.prod A).size p = n} := by
  ext ⟨a, b⟩
  simp

variable {A}

/-- If `A` has finite sizes, there are finitely many unordered pairs of size `n`. -/
private theorem finite_setOf_size_sym2 (hA : A.FiniteSizes) (n : ℕ) :
    {z : Sym2 A.Carrier | A.sym2.size z = n}.Finite := by
  refine Set.Finite.of_preimage ?_ Sym2.mk_surjective
  rw [preimage_mk_size_sym2, ← Set.finite_coe_iff, Set.coe_ofPred]
  exact (finiteSizes_iff _).1 (hA.prod hA) n

/-- If `A` has finite sizes, then so does the class of unordered pairs of objects of `A`. -/
theorem FiniteSizes.sym2 (hA : A.FiniteSizes) : A.sym2.FiniteSizes := by
  refine (finiteSizes_iff _).2 fun n => ?_
  have h := finite_setOf_size_sym2 hA n
  rwa [← Set.finite_coe_iff, Set.coe_ofPred] at h

/-- If `A` has finite sizes, twice the number of unordered pairs of size `n` is the number of
ordered pairs of size `n` plus, for even `n`, the number of objects of size `n / 2`. -/
theorem two_mul_count_sym2 (hA : A.FiniteSizes) (n : ℕ) :
    2 * A.sym2.count n = (A.prod A).count n + if 2 ∣ n then A.count (n / 2) else 0 := by
  have hdiag : (Sym2.diag ⁻¹' {z : Sym2 A.Carrier | A.sym2.size z = n}).ncard =
      if 2 ∣ n then A.count (n / 2) else 0 := by
    have hsize (a : A.Carrier) : A.sym2.size (Sym2.diag a) = 2 * A.size a := by
      rw [Sym2.diag, size_sym2_mk, two_mul]
    simp only [Set.preimage_ofPred_eq, hsize]
    split_ifs with hn
    · obtain ⟨k, rfl⟩ := hn
      simp [count_def, Set.ncard_ofPred]
    · have : {a | 2 * A.size a = n} = ∅ :=
        Set.eq_empty_of_forall_notMem fun a ha => hn ⟨_, ha.symm⟩
      rw [this, Set.ncard_empty]
  have h := Sym2.two_mul_ncard (finite_setOf_size_sym2 hA n)
  rw [hdiag, preimage_mk_size_sym2, Set.ncard_ofPred, Set.ncard_ofPred] at h
  rw [count_def, count_def]
  -- `A.sym2.Carrier` is `Sym2 A.Carrier` and `(A.prod A).Carrier` is `A.Carrier × A.Carrier` by
  -- definition.
  exact h

/-- **Unordered pairs** (Flajolet–Sedgewick, p. 83): if `A` has finite sizes, then so does
`MSET₂(A)`, and `2 · MSET₂(A)(x) = A(x)² + A(x²)` over every commutative ring. -/
theorem two_mul_ogf_sym2 (R : Type*) [CommRing R] (hA : A.FiniteSizes) :
    A.sym2.FiniteSizes ∧
      2 * A.sym2.ogf R = A.ogf R ^ 2 + (A.ogf R).subst (X ^ 2 : PowerSeries R) := by
  refine ⟨hA.sym2, ?_⟩
  rw [sq (A.ogf R), ← ogf_prod R hA hA]
  ext n
  have h := congrArg (Nat.cast (R := R)) (two_mul_count_sym2 hA n)
  rw [two_mul, map_add, map_add, coeff_subst_X_pow two_ne_zero]
  simpa [two_mul] using h

end CombinatorialClass

end TauCeti
