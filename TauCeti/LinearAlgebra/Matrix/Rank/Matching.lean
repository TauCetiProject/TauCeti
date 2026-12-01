/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix rank and matchings of the nonzero pattern

A *matching* of positions of a matrix `A : Matrix m n K` is a finite set `E` of positions
`(i, j)` no two of which lie in the same row or in the same column, that is, both projections
`Prod.fst` and `Prod.snd` are injective on `E`. It is a matching of a relation `r : m → n → Prop`
when `r i j` holds at every position `(i, j) ∈ E`.

Over a field the rank of a matrix is bounded by the size of a matching of its nonzero entries
(its *term rank*): a nonzero `p × p` minor has a nonzero term in its Leibniz expansion, and the
entries of that term occupy a matching of `p` positions. Conversely, a matrix whose nonzero
entries are exactly the positions of a matching `E` has a diagonal `#E × #E` minor with nonzero
diagonal, so its rank is `#E`. Together, for a relation `r` between rows and columns, the largest
rank of a matrix with nonzero entries only in `r` is the largest size of a matching of `r`.

This computes the generic rank of a matrix whose entries are independent coordinates on a
prescribed pattern, such as the commuting operators of opposite degree between two adjacent grades
of a graded nilpotent operator: the maximal rank is the matching number of the pattern, and it is
attained by setting the coordinates of a maximum matching to `1` and all others to `0`.

## Main results

* `Matrix.exists_perm_forall_ne_zero_of_det_ne_zero`: a square matrix with nonzero determinant has
  a permutation diagonal of nonzero entries.
* `Matrix.exists_matching_card_eq_rank`: the nonzero entries of a matrix over a field contain a
  matching with as many positions as the rank.
* `Matrix.rank_eq_card_of_forall_ne_zero_iff`: a matrix whose nonzero entries are exactly the
  positions of a matching `E` has rank `#E`.
* `Matrix.exists_le_rank_iff_exists_matching`: some matrix with nonzero entries only in a relation
  `r` has rank at least `p` exactly when `r` has a matching of at least `p` positions.

## References

* J. Edmonds, *Systems of distinct representatives and linear algebra*, J. Res. Nat. Bur.
  Standards Sect. B **71B** (1967), 241–245.
* R. A. Brualdi, H. J. Ryser, *Combinatorial Matrix Theory*, Encyclopedia Math. Appl. **39**,
  Cambridge Univ. Press, 1991, §1.2.
-/

public section

open Finset

namespace Matrix

variable {m n K : Type*}

/-- **Leibniz expansion.** A square matrix with nonzero determinant has a permutation diagonal of
nonzero entries: some permutation `σ` has `A (σ i) i ≠ 0` for every `i`. -/
theorem exists_perm_forall_ne_zero_of_det_ne_zero {R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} (h : A.det ≠ 0) : ∃ σ : Equiv.Perm n, ∀ i, A (σ i) i ≠ 0 := by
  rw [det_apply] at h
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ, fun i hi => hσ (by
    rw [prod_eq_zero (f := fun i => A (σ i) i) (mem_univ i) hi, smul_zero])⟩

/-- Two positions of a matching `E` share their row exactly when they are equal, so a position
taking its row from one member of `E` and its column from another lies in `E` only when the two
members coincide. -/
private theorem eq_of_mk_mem {E : Finset (m × n)} (h₁ : Set.InjOn Prod.fst (E : Set (m × n)))
    (h₂ : Set.InjOn Prod.snd (E : Set (m × n))) {e f : m × n} (he : e ∈ E) (hf : f ∈ E)
    (hef : (e.1, f.2) ∈ E) : e = f :=
  h₁ (mem_coe.2 he) (mem_coe.2 hf) (Prod.ext_iff.1 (h₂ (mem_coe.2 hef) (mem_coe.2 hf) rfl)).1

variable [Field K] [Finite m] [Finite n]

/-- **Rank and the term rank.** The nonzero entries of a matrix over a field contain a matching
with as many positions as the rank: a set `E` of positions `(i, j)` with `A i j ≠ 0`, no two in the
same row or in the same column, with `#E = A.rank`. -/
theorem exists_matching_card_eq_rank (A : Matrix m n K) :
    ∃ E : Finset (m × n), (∀ e ∈ E, A e.1 e.2 ≠ 0) ∧ Set.InjOn Prod.fst (E : Set (m × n)) ∧
      Set.InjOn Prod.snd (E : Set (m × n)) ∧ #E = A.rank := by
  classical
  -- A nonzero minor of size `A.rank`, and a nonzero term of its Leibniz expansion.
  obtain ⟨r, c, h⟩ := le_rank_iff_exists_det_submatrix_ne_zero.1 (le_refl A.rank)
  obtain ⟨σ, hσ⟩ := exists_perm_forall_ne_zero_of_det_ne_zero h
  let f : Fin A.rank → m × n := fun k => (r (σ k), c k)
  have hf : Function.Injective f := fun k l hkl => c.injective (congrArg Prod.snd hkl)
  refine ⟨univ.image f, ?_, ?_, ?_, by rw [card_image_of_injective _ hf, card_univ,
    Fintype.card_fin]⟩
  · simp only [mem_image, mem_univ, true_and, forall_exists_index]
    rintro _ k rfl
    exact hσ k
  · rw [coe_image, coe_univ, Set.image_univ]
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hkl
    rw [σ.injective (r.injective hkl)]
  · rw [coe_image, coe_univ, Set.image_univ]
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hkl
    rw [c.injective hkl]

/-- A matrix over a field whose nonzero entries are exactly the positions of a matching `E` has
rank `#E`: the rows and columns used by `E` carry a diagonal minor with nonzero diagonal, and the
rank is at most the size of a matching of the nonzero entries. -/
theorem rank_eq_card_of_forall_ne_zero_iff {A : Matrix m n K} {E : Finset (m × n)}
    (h₁ : Set.InjOn Prod.fst (E : Set (m × n))) (h₂ : Set.InjOn Prod.snd (E : Set (m × n)))
    (hA : ∀ i j, A i j ≠ 0 ↔ (i, j) ∈ E) : A.rank = #E := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨E', hE', -, -, hcard⟩ := A.exists_matching_card_eq_rank
    exact hcard ▸ card_le_card fun e he => (hA e.1 e.2).1 (hE' e he)
  -- Enumerate `E` and take the minor on the rows and columns of its positions.
  let e : Fin #E ≃ E := E.equivFin.symm
  have he : ∀ k l, ((e k : m × n).1, (e l : m × n).2) ∈ E → k = l := fun k l hkl =>
    e.injective (Subtype.ext (eq_of_mk_mem h₁ h₂ (e k).property (e l).property hkl))
  let r : Fin #E ↪ m := ⟨fun k => (e k : m × n).1, fun k l hkl => he k l (by
    beta_reduce at hkl
    rw [hkl]
    exact (e l).property)⟩
  let c : Fin #E ↪ n := ⟨fun k => (e k : m × n).2, fun k l hkl => he k l (by
    beta_reduce at hkl
    rw [← hkl]
    exact (e k).property)⟩
  have hdiag : A.submatrix r c = diagonal fun k => A (r k) (c k) := by
    ext k l
    by_cases hkl : k = l
    · rw [hkl, diagonal_apply_eq, submatrix_apply]
    · rw [diagonal_apply_ne _ hkl, submatrix_apply]
      by_contra hne
      exact hkl (he k l ((hA _ _).1 hne))
  refine le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨r, c, ?_⟩
  rw [hdiag, det_diagonal]
  exact prod_ne_zero_iff.2 fun k _ => (hA _ _).2 (e k).property

/-- **Maximal rank on a pattern.** For a relation `r` between rows and columns, some matrix over a
field whose nonzero entries all lie in `r` has rank at least `p` exactly when `r` has a matching
of at least `p` positions. The `0`/`1` matrix of a matching attains its size. -/
theorem exists_le_rank_iff_exists_matching {r : m → n → Prop} {p : ℕ} :
    (∃ A : Matrix m n K, (∀ i j, A i j ≠ 0 → r i j) ∧ p ≤ A.rank) ↔
      ∃ E : Finset (m × n), (∀ e ∈ E, r e.1 e.2) ∧ Set.InjOn Prod.fst (E : Set (m × n)) ∧
        Set.InjOn Prod.snd (E : Set (m × n)) ∧ p ≤ #E := by
  classical
  constructor
  · rintro ⟨A, hA, hp⟩
    obtain ⟨E, hE, h₁, h₂, hcard⟩ := A.exists_matching_card_eq_rank
    exact ⟨E, fun e he => hA _ _ (hE e he), h₁, h₂, hcard ▸ hp⟩
  · rintro ⟨E, hE, h₁, h₂, hp⟩
    have hA : ∀ i j, of (fun i j => if (i, j) ∈ E then (1 : K) else 0) i j ≠ 0 ↔ (i, j) ∈ E :=
      fun i j => by simp
    refine ⟨of fun i j => if (i, j) ∈ E then 1 else 0, fun i j hij => hE _ ((hA i j).1 hij), ?_⟩
    rw [rank_eq_card_of_forall_ne_zero_iff h₁ h₂ hA]
    exact hp

end Matrix
