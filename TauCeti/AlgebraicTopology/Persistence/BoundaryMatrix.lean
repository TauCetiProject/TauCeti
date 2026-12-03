/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The boundary matrix of an ordering of faces

For an enumeration `σ : Fin m → Finset ι` of faces with linearly ordered vertices, the signed
boundary matrix `boundaryMatrix 𝕜 σ` has entry `(i, j)` equal to the incidence sign `(-1)^k` when
`σ i` is `σ j` with its `k`-th vertex (counted from `0` in increasing order) deleted, and `0`
otherwise. Over `ZMod 2` it is the boundary matrix that the persistence algorithm reduces. When the
enumeration lists every face before its cofaces, the boundary matrix is strictly upper
triangular.

## Main definitions

* `TauCeti.boundaryMatrix 𝕜 σ`: the signed boundary matrix of `σ`.

## Main results

* `TauCeti.boundaryMatrix_apply_erase`: the entry for a facet `(σ j).erase v` is
  `(-1) ^ #{w ∈ σ j | w < v}`.
* `TauCeti.boundaryMatrix_apply_ne_zero_iff`: over a nontrivial ring, the nonzero entries are
  exactly the facet incidences.
* `TauCeti.isStrictlyUpperTriangular_boundaryMatrix`: for an enumeration listing faces before
  cofaces, the boundary matrix is strictly upper triangular.

## References

* H. Edelsbrunner and J. Harer, *Computational Topology: An Introduction*, AMS, 2010, §IV.2,
  p. 102.
-/

@[expose] public section

open Finset

namespace TauCeti

variable (𝕜 : Type*) [Ring 𝕜] {ι : Type*} [LinearOrder ι] {m : ℕ}

/-- The signed boundary matrix of an enumeration `σ` of faces: the entry `(i, j)` is the incidence
sign `(-1)^k` when `σ i` is `σ j` with its `k`-th vertex deleted, and `0` otherwise. -/
def boundaryMatrix (σ : Fin m → Finset ι) : Matrix (Fin m) (Fin m) 𝕜 :=
  fun i j => if σ i ⊆ σ j ∧ (σ i).card + 1 = (σ j).card then
    ∑ v ∈ σ j \ σ i, (-1 : 𝕜) ^ ((σ j).filter (· < v)).card else 0

/-- The entries of `TauCeti.boundaryMatrix`. -/
theorem boundaryMatrix_apply (σ : Fin m → Finset ι) (i j : Fin m) :
    boundaryMatrix 𝕜 σ i j = if σ i ⊆ σ j ∧ (σ i).card + 1 = (σ j).card then
      ∑ v ∈ σ j \ σ i, (-1 : 𝕜) ^ ((σ j).filter (· < v)).card else 0 :=
  rfl

variable {𝕜}

/-- If `σ i` is `σ j` with the vertex `v` deleted, the entry `(i, j)` of the boundary matrix is
`(-1) ^ k`, where `k` is the number of vertices of `σ j` below `v`. -/
theorem boundaryMatrix_apply_erase {σ : Fin m → Finset ι} {i j : Fin m} {v : ι} (hv : v ∈ σ j)
    (h : σ i = (σ j).erase v) :
    boundaryMatrix 𝕜 σ i j = (-1 : 𝕜) ^ ((σ j).filter (· < v)).card := by
  rw [boundaryMatrix_apply, ite_eq_left ⟨h ▸ erase_subset v (σ j), by
    rw [h, card_erase_add_one hv]⟩, h, sdiff_erase_self hv, sum_singleton]

/-- Over a nontrivial ring, the entry `(i, j)` of the boundary matrix is nonzero exactly when
`σ i` is a facet of `σ j`: a subset with one vertex fewer. -/
theorem boundaryMatrix_apply_ne_zero_iff [Nontrivial 𝕜] {σ : Fin m → Finset ι} {i j : Fin m} :
    boundaryMatrix 𝕜 σ i j ≠ 0 ↔ σ i ⊆ σ j ∧ (σ i).card + 1 = (σ j).card := by
  refine ⟨fun h => by_contra fun hn => h (by rw [boundaryMatrix_apply, ite_eq_right hn]),
    fun h => ?_⟩
  have hcard : (σ j \ σ i).card = 1 := by
    rw [card_sdiff_of_subset h.1]
    omega
  obtain ⟨v, hv⟩ := card_eq_one.mp hcard
  have hvj : v ∈ σ j := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).1
  have hi : σ i = (σ j).erase v := by
    rw [← sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self h.1]
  rw [boundaryMatrix_apply_erase hvj hi]
  exact (isUnit_neg_one.pow _).ne_zero

/-- If the enumeration `σ` lists every face before its proper supersets, the boundary matrix is
strictly upper triangular. -/
theorem isStrictlyUpperTriangular_boundaryMatrix {σ : Fin m → Finset ι}
    (hface : ∀ i j, σ i ⊂ σ j → i < j) : (boundaryMatrix 𝕜 σ).IsStrictlyUpperTriangular := by
  intro i j hji
  rw [boundaryMatrix_apply, ite_eq_right]
  rintro ⟨hsub, hcard⟩
  exact absurd (hface i j (ssubset_of_subset_of_ne hsub fun heq => by
    rw [heq] at hcard
    omega)) (not_lt.mpr hji)

end TauCeti
