/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.LowDimTopology.Plumbing.DiagonalDominance

/-!
# String plumbings

A **string** (or linear chain) of spheres `C₁, …, Cₗ` with `Cᵢ² = -bᵢ`, consecutive spheres
meeting once and no other intersections, is the plumbing graph on the path graph `pathGraph ℓ`
with framings `-bᵢ`. Such strings are the exceptional configurations of the minimal resolutions
of cyclic quotient surface singularities, where `[b₁, …, bₗ]` is the Hirzebruch–Jung continued
fraction of the singularity type, and they plumb the lens spaces.

This file sets up the string attached to a digit list, proves that it is negative definite as soon
as every digit is at least `2`, computes its intersection matrix against a vector as a second
difference, and identifies the string of the reversed list with the reindexed string.

## Main definitions

* `TauCeti.stringPlumbing L`: the string of spheres with framings `-L[i]` on `pathGraph L.length`.

## Main results

* `TauCeti.isNegativeDefinite_stringPlumbing`: a string whose digits are all at least `2` is
  negative definite.
* `TauCeti.stringPlumbing_mulVec_apply`: the intersection numbers of `∑ f (i + 1) Cᵢ` with the
  spheres are the second differences `f j + f (j + 2) - L[j] * f (j + 1)` when `f` vanishes at
  both ends.
* `TauCeti.intersectionMatrix_stringPlumbing_reverse`: the string of `L.reverse` is the string of
  `L` read backwards.
* `TauCeti.eq_comp_stringReverseEquiv_of_mulVec_eq`: on the reversed string, the solution of the
  reindexed equations is the original solution read backwards.

## References

* W. Fulton, *Introduction to Toric Varieties*, Princeton Univ. Press (1993), §2.6.
* F. Hirzebruch, *Hilbert modular surfaces*, L'Enseignement Mathématique 19 (1973), §2.5.
-/

open scoped Matrix

public section

namespace TauCeti

open SimpleGraph

/-- The **string plumbing** of a digit list `L = [b₁, …, bₗ]`: the path graph on `ℓ` spheres, the
`i`-th of framing `-bᵢ`. -/
def stringPlumbing (L : List ℕ) : PlumbingGraph (Fin L.length) where
  toSimpleGraph := pathGraph L.length
  decidableAdj := inferInstance
  weight i := -(L[i] : ℤ)

@[simp]
theorem stringPlumbing_toSimpleGraph (L : List ℕ) :
    (stringPlumbing L).toSimpleGraph = pathGraph L.length := (rfl)

/-- Two spheres of a string meet exactly when they are consecutive. -/
theorem stringPlumbing_adj (L : List ℕ) (i j : Fin L.length) :
    (stringPlumbing L).toSimpleGraph.Adj i j ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i :=
  pathGraph_adj

@[simp]
theorem stringPlumbing_weight (L : List ℕ) (i : Fin L.length) :
    (stringPlumbing L).weight i = -(L[i] : ℤ) := (rfl)

/-- The entries of the intersection matrix of a string: `-bᵢ` on the diagonal, `1` between
consecutive spheres and `0` otherwise. -/
theorem stringPlumbing_intersectionMatrix_apply (L : List ℕ) (i j : Fin L.length) :
    (stringPlumbing L).intersectionMatrix i j =
      (if i = j then -(L[i] : ℤ) else 0) +
        (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0) := by
  simp only [PlumbingGraph.intersectionMatrix_apply, stringPlumbing_weight, stringPlumbing_adj]

/-- The degree of a sphere in a string: one for each of its at most two neighbours. -/
theorem stringPlumbing_degree (L : List ℕ) (i : Fin L.length) :
    (stringPlumbing L).toSimpleGraph.degree i =
      (if 0 < (i : ℕ) then 1 else 0) + (if (i : ℕ) + 1 < L.length then 1 else 0) :=
  degree_pathGraph i

/-- **A string of spheres of framing at most `-2` is negative definite.** -/
theorem isNegativeDefinite_stringPlumbing {L : List ℕ} (hL : ∀ b ∈ L, 2 ≤ b) :
    (stringPlumbing L).IsNegativeDefinite := by
  -- The path graph is connected, every framing is at most minus the degree, and an end sphere,
  -- which has at most one neighbour, satisfies this strictly.
  rcases Nat.eq_zero_or_pos L.length with hlen | hlen
  · rw [PlumbingGraph.isNegativeDefinite_iff_forall_intersectionForm_self_neg]
    intro x hx
    exact absurd (funext fun i => absurd i.isLt (by omega)) hx
  · have hdig (i : Fin L.length) : (2 : ℤ) ≤ L[i] := by exact_mod_cast hL _ (List.getElem_mem _)
    refine (stringPlumbing L).isNegativeDefinite_of_preconnected_of_weight_add_degree_nonpos
      (preconnected_pathGraph _) (fun i => ?_) (i₀ := ⟨0, hlen⟩) ?_
    · have := hdig i
      rw [stringPlumbing_weight, stringPlumbing_degree]
      split_ifs <;> push_cast <;> omega
    · have := hdig ⟨0, hlen⟩
      have h0 : ((⟨0, hlen⟩ : Fin L.length) : ℕ) = 0 := rfl
      rw [stringPlumbing_weight, stringPlumbing_degree, h0]
      split_ifs <;> push_cast <;> omega

/-- **The intersection numbers of a string as second differences.** For `f : ℕ → R` vanishing at
`0` and at `ℓ + 1`, the cycle `∑ᵢ f (i + 1) Cᵢ` meets the `j`-th sphere in
`f j + f (j + 2) - L[j] * f (j + 1)`. -/
theorem stringPlumbing_mulVec_apply {R : Type*} [CommRing R] (L : List ℕ) {f : ℕ → R}
    (h₀ : f 0 = 0) (hℓ : f (L.length + 1) = 0) (j : Fin L.length) :
    ((stringPlumbing L).intersectionMatrix.map (Int.cast : ℤ → R) *ᵥ fun i => f (i + 1)) j =
      f j + f (j + 2) - L[j] * f (j + 1) := by
  have hA : (stringPlumbing L).intersectionMatrix.map (Int.cast : ℤ → R) =
      Matrix.diagonal (fun i : Fin L.length => -(L[i] : R)) + (pathGraph L.length).adjMatrix R := by
    ext a b
    simp only [Matrix.map_apply, PlumbingGraph.intersectionMatrix_apply, Matrix.add_apply,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, stringPlumbing_weight,
      stringPlumbing_adj, pathGraph_adj]
    split_ifs <;> simp
  rw [hA, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
    SimpleGraph.adjMatrix_mulVec_apply, sum_neighborFinset_pathGraph]
  have hj := j.isLt
  split_ifs with h₁ h₂ h₂
  · rw [Nat.sub_add_cancel h₁]
    push_cast
    ring
  · have h₃ : f ((j : ℕ) + 2) = 0 := by rw [show (j : ℕ) + 2 = L.length + 1 by omega, hℓ]
    rw [Nat.sub_add_cancel h₁, h₃]
    ring
  · have h₃ : f (j : ℕ) = 0 := by rw [show (j : ℕ) = 0 by omega, h₀]
    rw [h₃]
    push_cast
    ring
  · have h₃ : f (j : ℕ) = 0 := by rw [show (j : ℕ) = 0 by omega, h₀]
    have h₄ : f ((j : ℕ) + 2) = 0 := by rw [show (j : ℕ) + 2 = L.length + 1 by omega, hℓ]
    rw [h₃, h₄]
    ring

/-- The reindexing `i ↦ ℓ - 1 - i` from the spheres of the string of `L.reverse` to those of the
string of `L`. -/
def stringReverseEquiv (L : List ℕ) : Fin L.reverse.length ≃ Fin L.length :=
  (finCongr L.length_reverse).trans Fin.revPerm

@[simp]
theorem val_stringReverseEquiv_apply (L : List ℕ) (i : Fin L.reverse.length) :
    (stringReverseEquiv L i : ℕ) = L.length - 1 - i := by
  simp [stringReverseEquiv, Fin.val_rev]
  omega

/-- The digit of `L.reverse` at a sphere is the digit of `L` at the reindexed sphere. -/
theorem getElem_reverse_stringReverseEquiv (L : List ℕ) (i : Fin L.reverse.length) :
    L.reverse[i] = L[stringReverseEquiv L i] := by
  simp only [Fin.getElem_fin, List.getElem_reverse, val_stringReverseEquiv_apply]

/-- **The string of the reversed list is the string read backwards.** -/
theorem intersectionMatrix_stringPlumbing_reverse (L : List ℕ) :
    (stringPlumbing L.reverse).intersectionMatrix =
      (stringPlumbing L).intersectionMatrix.submatrix (stringReverseEquiv L)
        (stringReverseEquiv L) := by
  ext i j
  have hi : (i : ℕ) < L.length := by simpa using i.isLt
  have hj : (j : ℕ) < L.length := by simpa using j.isLt
  simp only [Matrix.submatrix_apply, stringPlumbing_intersectionMatrix_apply,
    getElem_reverse_stringReverseEquiv, Fin.ext_iff, val_stringReverseEquiv_apply]
  congr 1 <;> split_ifs <;> first | rfl | omega

/-- **Solving on the reversed string.** On a string whose digits are all at least `2`, if `z`
solves `A z = w` on the string of `L`, then the solution of the reindexed equations on the string
of `L.reverse` is `z` read backwards. -/
theorem eq_comp_stringReverseEquiv_of_mulVec_eq {K : Type*} [Field K] [CharZero K] {L : List ℕ}
    (hL : ∀ b ∈ L, 2 ≤ b) {w z : Fin L.length → K} {z' : Fin L.reverse.length → K}
    (hz : (stringPlumbing L).intersectionMatrix.map (Int.cast : ℤ → K) *ᵥ z = w)
    (hz' : (stringPlumbing L.reverse).intersectionMatrix.map (Int.cast : ℤ → K) *ᵥ z' =
      w ∘ stringReverseEquiv L) :
    z' = z ∘ stringReverseEquiv L := by
  apply (isNegativeDefinite_stringPlumbing (L := L.reverse)
    (by simpa using hL)).mulVec_map_intCast_injective
  rw [hz', intersectionMatrix_stringPlumbing_reverse, ← Matrix.submatrix_map,
    Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, hz]

end TauCeti
