/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.AbIndex
public import TauCeti.Algebra.FreeAlgebra.Grading

/-!
# Encoding flag vectors as noncommutative polynomials

The map `flagPolynomial R n` sends a function `v` on finite sets of ranks to
`∑ S ⊆ (0, n), v S • u_S`, where `u_S` has the letter `b` in the positions in `S` and
`a` elsewhere. Its coefficient on `u_S` recovers `v S` for `S ⊆ (0, n)`. Consequently this
linear map is injective on functions extended by zero outside these rank sets.

Every image is homogeneous of degree `n - 1`. Applied to the flag h-vector of a graded
poset, the map gives its ab-index. This identifies questions about dimensions of spaces
of flag vectors with questions about spaces of homogeneous noncommutative polynomials.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.17,
  the proof of Theorem 3.17.2.
-/

public section

namespace TauCeti

open Finset FreeAlgebra
open TauCeti.GradedAlgebra (wordSpan prod_mem_wordSpan_of_eq)

/-- The free-monoid word of a rank set, written as a list of letters. -/
@[simp]
theorem toList_abWord (n : ℕ) (S : Finset ℕ) :
    (abWord (FreeMonoid.of (0 : Fin 2)) (FreeMonoid.of 1) n S).toList =
      (List.Ico 1 n).map (fun i => if i ∈ S then (1 : Fin 2) else 0) := by
  simp only [abWord_def, FreeMonoid.toList_prod, List.map_map, Function.comp_def]
  generalize List.Ico 1 n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : i ∈ S <;> simp_all

/-- Distinct subsets of the interior ranks give distinct free-monoid words. -/
theorem abWord_freeMonoid_injOn (n : ℕ) :
    Set.InjOn (abWord (FreeMonoid.of (0 : Fin 2)) (FreeMonoid.of 1) n)
      {S | S ⊆ Ioo 0 n} := by
  intro S hS T hT h
  have hletters := congrArg FreeMonoid.toList h
  rw [toList_abWord, toList_abWord, List.map_inj_left] at hletters
  ext i
  by_cases hi : i ∈ Ioo 0 n
  · have he := hletters i (List.Ico.mem.2 (mem_Ioo.1 hi))
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp_all
  · exact iff_of_false (fun h => hi (hS h)) (fun h => hi (hT h))

/-- A rank-set word in the free generators is the corresponding free-monoid basis vector. -/
theorem abWord_eq_basisFreeMonoid (R : Type*) [CommSemiring R] (n : ℕ) (S : Finset ℕ) :
    abWord (ι R (0 : Fin 2)) (ι R 1) n S =
      basisFreeMonoid R (Fin 2) (abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S) := by
  rw [basisFreeMonoid_apply, toList_abWord]
  simp only [List.map_map, Function.comp_def, apply_ite, abWord_def]

/-- Rank-set words in the free generators are homogeneous of degree `n - 1`. -/
theorem abWord_mem_wordSpan (R : Type*) [CommSemiring R] (n : ℕ) (S : Finset ℕ) :
    abWord (ι R (0 : Fin 2)) (ι R 1) n S ∈ wordSpan R (ι R) (fun _ => 1) (n - 1) := by
  rw [abWord_eq_basisFreeMonoid, basisFreeMonoid_apply]
  apply prod_mem_wordSpan_of_eq
  simp [toList_abWord, Function.comp_def]

/-- The linear map encoding a function on rank sets by its noncommutative generating polynomial.
Only the values on subsets of `(0, n)` contribute. -/
noncomputable def flagPolynomial (R : Type*) [CommSemiring R] (n : ℕ) :
    (Finset ℕ → R) →ₗ[R] FreeAlgebra R (Fin 2) :=
  ∑ S ∈ (Ioo 0 n).powerset,
    (LinearMap.proj S).smulRight (abWord (ι R 0) (ι R 1) n S)

/-- The rank-set expansion of `flagPolynomial`. -/
theorem flagPolynomial_apply (R : Type*) [CommSemiring R] (n : ℕ) (v : Finset ℕ → R) :
    flagPolynomial R n v = ∑ S ∈ (Ioo 0 n).powerset,
      v S • abWord (ι R 0) (ι R 1) n S := by
  simp [flagPolynomial]

/-- The coefficient of the word of `S` recovers the value at `S` for every interior rank set. -/
@[simp]
theorem basisFreeMonoid_repr_flagPolynomial (R : Type*) [CommSemiring R] (n : ℕ)
    (v : Finset ℕ → R) {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) :
    (basisFreeMonoid R (Fin 2)).repr (flagPolynomial R n v)
      (abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S) = v S := by
  classical
  rw [flagPolynomial_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, abWord_eq_basisFreeMonoid,
    Module.Basis.repr_self_apply]
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne : abWord (FreeMonoid.of (0 : Fin 2)) (FreeMonoid.of 1) n T ≠
        abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S :=
      fun h => hTS (abWord_freeMonoid_injOn n (mem_powerset.1 hT) hS h)
    rw [ite_eq_right hne, smul_zero]
  · simp [mem_powerset.2 hS]

/-- Two generating polynomials agree precisely when their interior rank-set entries agree. -/
theorem flagPolynomial_eq_iff (R : Type*) [CommSemiring R] (n : ℕ)
    (v w : Finset ℕ → R) :
    flagPolynomial R n v = flagPolynomial R n w ↔ ∀ S ⊆ Ioo 0 n, v S = w S := by
  constructor
  · intro h S hS
    have hc := congrArg
      (fun f => (basisFreeMonoid R (Fin 2)).repr f
        (abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S)) h
    simpa only [basisFreeMonoid_repr_flagPolynomial R n v hS,
      basisFreeMonoid_repr_flagPolynomial R n w hS] using hc
  · intro h
    simp only [flagPolynomial_apply]
    exact sum_congr rfl fun S hS => by rw [h S (mem_powerset.1 hS)]

/-- Encoding is injective on functions extended by zero outside the interior rank sets. -/
theorem flagPolynomial_injOn (R : Type*) [CommSemiring R] (n : ℕ) :
    Set.InjOn (flagPolynomial R n)
      {v | ∀ S, ¬S ⊆ Ioo 0 n → v S = 0} := by
  intro v hv w hw h
  ext S
  by_cases hS : S ⊆ Ioo 0 n
  · exact (flagPolynomial_eq_iff R n v w).1 h S hS
  · rw [hv S hS, hw S hS]

/-- Every flag generating polynomial is homogeneous of degree `n - 1`. -/
theorem flagPolynomial_mem_wordSpan (R : Type*) [CommSemiring R] (n : ℕ)
    (v : Finset ℕ → R) :
    flagPolynomial R n v ∈ wordSpan R (ι R) (fun _ => 1) (n - 1) := by
  rw [flagPolynomial_apply]
  exact Submodule.sum_mem _ fun S _ =>
    Submodule.smul_mem _ _ (abWord_mem_wordSpan R n S)

/-- Encoding the flag h-vector of a graded poset gives its ab-index. -/
@[simp]
theorem flagPolynomial_flagH (P R : Type*) [PartialOrder P] [GradeOrder ℕ P]
    [OrderTop P] [CommRing R] :
    flagPolynomial R (grade ℕ (⊤ : P)) (fun S => (flagH P S : R)) = abIndex P R := by
  simp only [flagPolynomial_apply, abIndex_def, Int.cast_smul_eq_zsmul]

/-- The ab-index is homogeneous of degree one less than the rank. -/
theorem abIndex_mem_wordSpan (P R : Type*) [PartialOrder P] [GradeOrder ℕ P]
    [OrderTop P] [CommRing R] :
    abIndex P R ∈ wordSpan R (ι R) (fun _ => 1) (grade ℕ (⊤ : P) - 1) := by
  rw [← flagPolynomial_flagH]
  exact flagPolynomial_mem_wordSpan R _ _

end TauCeti
