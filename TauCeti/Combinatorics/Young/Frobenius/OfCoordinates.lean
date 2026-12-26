/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Frobenius.Sets

/-!
# The Young diagram with a given list of Frobenius coordinates

Let `l = [(a₀, b₀), …, (a_(r-1), b_(r-1))]` be a list of pairs of naturals with `a₀ > ⋯ > a_(r-1)`
and `b₀ > ⋯ > b_(r-1)`. This file constructs the Young diagram `ofFrobeniusCoordinates l` whose
list of Frobenius coordinates is `l`: its diagonal cells are the `(i, i)` with `i < r`, and the
cell `(i, i)` has arm length `aᵢ` and leg length `bᵢ`. So a cell `(i, j)` with `i ≤ j` lies in it
exactly when `i < r` and `j ≤ i + aᵢ`, and a cell `(i, j)` with `j ≤ i` exactly when `j < r` and
`i ≤ j + bⱼ`. The construction and `YoungDiagram.frobeniusCoordinates` are inverse to each other.

In terms of partitions with distinct parts, this diagram merges the partition with parts `aᵢ + 1`
and the partition with parts `bᵢ + 1` into one. Merging in this way the columns of two reverse
semistandard tableaux of the same shape (rows weakly decreasing, columns strictly decreasing)
turns the pair into a plane partition.

## Main definitions

* `YoungDiagram.ofFrobeniusCoordinates`: the diagram with a given list of Frobenius coordinates.
* `YoungDiagram.frobeniusCoordinatesEquiv`: Young diagrams are equivalent to the lists of pairs of
  naturals whose first coordinates and whose second coordinates strictly decrease.

## Main results

* `YoungDiagram.frobeniusCoordinates_ofFrobeniusCoordinates`,
  `YoungDiagram.ofFrobeniusCoordinates_frobeniusCoordinates`: the two constructions are inverse to
  each other.
* `YoungDiagram.mk_mem_ofFrobeniusCoordinates_iff_of_le`,
  `YoungDiagram.mk_mem_ofFrobeniusCoordinates_iff_of_ge`, `YoungDiagram.mem_ofFrobeniusCoordinates`:
  the cells of the diagram.
* `YoungDiagram.durfeeSize_ofFrobeniusCoordinates`, `YoungDiagram.card_ofFrobeniusCoordinates`: its
  Durfee size is the length of the list, and its number of cells is the sum of the `aᵢ + bᵢ + 1`.
* `YoungDiagram.transpose_ofFrobeniusCoordinates`: transposition exchanges the two coordinates.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999,
  Section 7.20, p. 367 (the merged partition `ρ(λ, μ)`).
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 1 (Frobenius notation).
* `mergePartition`, `mem_youngDiagramOf_mergePartition_iff` and `mergePartition_bijOn` in
  `EnumerativeCombinatorics/PlanePartition/ReverseTableauPair.lean` of
  AxiomMath/EnumerativeCombinatorics (C. Defant, AxiomProver; commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0) formalize the merged partition for pairs
  of partitions with distinct parts. The statements on the cells and on the bijection here are
  their counterparts for lists of coordinates; the proofs go through
  `YoungDiagram.frobeniusSetsEquiv` instead.
-/

public section

open Finset

namespace YoungDiagram

/-- The **Young diagram with Frobenius coordinates `l`**, for a list `l` of pairs of naturals whose
first coordinates and whose second coordinates are each strictly decreasing: the `i`-th pair is
the arm length and the leg length of the diagonal cell `(i, i)`. -/
def ofFrobeniusCoordinates (l : List (ℕ × ℕ)) (h₁ : (l.map Prod.fst).SortedGT)
    (h₂ : (l.map Prod.snd).SortedGT) : YoungDiagram :=
  frobeniusSetsEquiv.symm ⟨((l.map Prod.fst).toFinset, (l.map Prod.snd).toFinset), by
    rw [List.toFinset_card_of_nodup h₁.nodup, List.toFinset_card_of_nodup h₂.nodup,
      List.length_map, List.length_map]⟩

variable {l : List (ℕ × ℕ)} {h₁ : (l.map Prod.fst).SortedGT} {h₂ : (l.map Prod.snd).SortedGT}

/-! ### The Frobenius coordinates of the diagram -/

/-- The diagonal arm lengths of `ofFrobeniusCoordinates l h₁ h₂` are the first coordinates of
`l`. -/
@[simp]
theorem frobeniusArms_ofFrobeniusCoordinates :
    (ofFrobeniusCoordinates l h₁ h₂).frobeniusArms = (l.map Prod.fst).toFinset :=
  frobeniusArms_frobeniusSetsEquiv_symm _

/-- The diagonal leg lengths of `ofFrobeniusCoordinates l h₁ h₂` are the second coordinates of
`l`. -/
@[simp]
theorem frobeniusLegs_ofFrobeniusCoordinates :
    (ofFrobeniusCoordinates l h₁ h₂).frobeniusLegs = (l.map Prod.snd).toFinset :=
  frobeniusLegs_frobeniusSetsEquiv_symm _

/-- **The diagram with Frobenius coordinates `l` has Frobenius coordinates `l`.** -/
@[simp]
theorem frobeniusCoordinates_ofFrobeniusCoordinates :
    (ofFrobeniusCoordinates l h₁ h₂).frobeniusCoordinates = l := by
  rw [frobeniusCoordinates_eq_zip, frobeniusArms_ofFrobeniusCoordinates,
    frobeniusLegs_ofFrobeniusCoordinates, h₁.sort_toFinset, h₂.sort_toFinset,
    ← List.zip_of_prod rfl rfl]

/-- **A diagram is recovered from its Frobenius coordinates.** -/
@[simp]
theorem ofFrobeniusCoordinates_frobeniusCoordinates (μ : YoungDiagram) :
    ofFrobeniusCoordinates μ.frobeniusCoordinates μ.sortedGT_map_fst_frobeniusCoordinates
      μ.sortedGT_map_snd_frobeniusCoordinates = μ :=
  frobeniusCoordinates_injective frobeniusCoordinates_ofFrobeniusCoordinates

/-- Two diagrams given by their Frobenius coordinates are equal exactly when the lists are. -/
@[simp]
theorem ofFrobeniusCoordinates_inj {l' : List (ℕ × ℕ)} {h₁' : (l'.map Prod.fst).SortedGT}
    {h₂' : (l'.map Prod.snd).SortedGT} :
    ofFrobeniusCoordinates l h₁ h₂ = ofFrobeniusCoordinates l' h₁' h₂' ↔ l = l' := by
  simp [← frobeniusCoordinates_injective.eq_iff]

/-- **Frobenius coordinates** identify Young diagrams with the lists of pairs of naturals whose
first coordinates and whose second coordinates are each strictly decreasing. -/
def frobeniusCoordinatesEquiv :
    YoungDiagram ≃
      {l : List (ℕ × ℕ) // (l.map Prod.fst).SortedGT ∧ (l.map Prod.snd).SortedGT} where
  toFun μ := ⟨μ.frobeniusCoordinates, μ.sortedGT_map_fst_frobeniusCoordinates,
    μ.sortedGT_map_snd_frobeniusCoordinates⟩
  invFun l := ofFrobeniusCoordinates l.val l.property.1 l.property.2
  left_inv := ofFrobeniusCoordinates_frobeniusCoordinates
  right_inv _ := Subtype.ext frobeniusCoordinates_ofFrobeniusCoordinates

/-- The list attached to `μ` by `frobeniusCoordinatesEquiv` is its list of Frobenius
coordinates. -/
@[simp]
theorem coe_frobeniusCoordinatesEquiv (μ : YoungDiagram) :
    (frobeniusCoordinatesEquiv μ : List (ℕ × ℕ)) = μ.frobeniusCoordinates :=
  (rfl)

/-- The diagram attached to a list `l` by `frobeniusCoordinatesEquiv.symm` is
`ofFrobeniusCoordinates l`. -/
@[simp]
theorem frobeniusCoordinatesEquiv_symm_apply
    (l : {l : List (ℕ × ℕ) // (l.map Prod.fst).SortedGT ∧ (l.map Prod.snd).SortedGT}) :
    frobeniusCoordinatesEquiv.symm l =
      ofFrobeniusCoordinates l.val l.property.1 l.property.2 :=
  (rfl)

/-- The Durfee size of `ofFrobeniusCoordinates l h₁ h₂` is the length of `l`. -/
@[simp]
theorem durfeeSize_ofFrobeniusCoordinates :
    (ofFrobeniusCoordinates l h₁ h₂).durfeeSize = l.length := by
  rw [← length_frobeniusCoordinates, frobeniusCoordinates_ofFrobeniusCoordinates]

/-- The arm and leg length of the diagonal cell `(i, i)` form the `i`-th pair. -/
private theorem armLength_legLength_ofFrobeniusCoordinates_diag {i : ℕ} (hi : i < l.length) :
    (armLength (ofFrobeniusCoordinates l h₁ h₂) (i, i),
      legLength (ofFrobeniusCoordinates l h₁ h₂) (i, i)) = l[i] := by
  rw [← getElem_frobeniusCoordinates _ i (by simpa using hi)]
  simp only [frobeniusCoordinates_ofFrobeniusCoordinates]

/-- The arm length of the diagonal cell `(i, i)` is the first coordinate of the `i`-th pair. -/
@[simp]
theorem armLength_ofFrobeniusCoordinates_diag {i : ℕ} (hi : i < l.length) :
    armLength (ofFrobeniusCoordinates l h₁ h₂) (i, i) = l[i].1 :=
  congrArg Prod.fst (armLength_legLength_ofFrobeniusCoordinates_diag hi)

/-- The leg length of the diagonal cell `(i, i)` is the second coordinate of the `i`-th pair. -/
@[simp]
theorem legLength_ofFrobeniusCoordinates_diag {i : ℕ} (hi : i < l.length) :
    legLength (ofFrobeniusCoordinates l h₁ h₂) (i, i) = l[i].2 :=
  congrArg Prod.snd (armLength_legLength_ofFrobeniusCoordinates_diag hi)

/-! ### The cells of the diagram -/

/-- A cell `(i, j)` on or above the diagonal lies in the diagram with Frobenius coordinates `l`
exactly when `l` has an `i`-th pair and `j ≤ i + a` for its first coordinate `a`. -/
theorem mk_mem_ofFrobeniusCoordinates_iff_of_le {i j : ℕ} (h : i ≤ j) :
    (i, j) ∈ ofFrobeniusCoordinates l h₁ h₂ ↔ ∃ hi : i < l.length, j ≤ i + l[i].1 := by
  rw [mk_mem_iff_of_le _ h, durfeeSize_ofFrobeniusCoordinates, ← exists_prop]
  exact exists_congr fun hi ↦ by rw [armLength_ofFrobeniusCoordinates_diag hi]

/-- A cell `(i, j)` on or below the diagonal lies in the diagram with Frobenius coordinates `l`
exactly when `l` has a `j`-th pair and `i ≤ j + b` for its second coordinate `b`. -/
theorem mk_mem_ofFrobeniusCoordinates_iff_of_ge {i j : ℕ} (h : j ≤ i) :
    (i, j) ∈ ofFrobeniusCoordinates l h₁ h₂ ↔ ∃ hj : j < l.length, i ≤ j + l[j].2 := by
  rw [mk_mem_iff_of_ge _ h, durfeeSize_ofFrobeniusCoordinates, ← exists_prop]
  exact exists_congr fun hj ↦ by rw [legLength_ofFrobeniusCoordinates_diag hj]

/-- **The cells of the diagram with Frobenius coordinates `l`**: those on or above the diagonal
within the arms given by the first coordinates, and those on or below it within the legs given by
the second coordinates. -/
theorem mem_ofFrobeniusCoordinates {c : ℕ × ℕ} :
    c ∈ ofFrobeniusCoordinates l h₁ h₂ ↔
      (c.1 ≤ c.2 ∧ ∃ h : c.1 < l.length, c.2 ≤ c.1 + l[c.1].1) ∨
        (c.2 ≤ c.1 ∧ ∃ h : c.2 < l.length, c.1 ≤ c.2 + l[c.2].2) := by
  obtain ⟨i, j⟩ := c
  have hle := mk_mem_ofFrobeniusCoordinates_iff_of_le (h₁ := h₁) (h₂ := h₂) (i := i) (j := j)
  have hge := mk_mem_ofFrobeniusCoordinates_iff_of_ge (h₁ := h₁) (h₂ := h₂) (i := i) (j := j)
  have := le_total i j
  grind

/-- The number of cells of the diagram with Frobenius coordinates `l` is the sum of the hook
lengths `a + b + 1` over the pairs `(a, b)` of `l`. -/
@[simp]
theorem card_ofFrobeniusCoordinates :
    (ofFrobeniusCoordinates l h₁ h₂).card = (l.map fun p ↦ p.1 + p.2 + 1).sum := by
  rw [card_eq_sum_map_frobeniusCoordinates, frobeniusCoordinates_ofFrobeniusCoordinates]

/-! ### Transposition and small cases -/

/-- **Transposition exchanges the two coordinates of every pair.** -/
@[simp]
theorem transpose_ofFrobeniusCoordinates :
    (ofFrobeniusCoordinates l h₁ h₂).transpose =
      ofFrobeniusCoordinates (l.map Prod.swap) (by simpa [Function.comp_def] using h₂)
        (by simpa [Function.comp_def] using h₁) :=
  frobeniusCoordinates_injective <| by simp

/-- The diagram with no Frobenius coordinates is empty. -/
@[simp]
theorem ofFrobeniusCoordinates_nil :
    ofFrobeniusCoordinates [] List.sortedGT_nil List.sortedGT_nil = ⊥ :=
  SetLike.ext fun c ↦ by simp [mem_ofFrobeniusCoordinates, notMem_bot]

/-- The diagram with the single pair of Frobenius coordinates `(a, b)` is the hook `(a | b)`. -/
@[simp]
theorem ofFrobeniusCoordinates_singleton (p : ℕ × ℕ) :
    ofFrobeniusCoordinates [p] (List.pairwise_singleton _ _).sortedGT
        (List.pairwise_singleton _ _).sortedGT =
      TauCeti.hookDiagram p.1 p.2 :=
  frobeniusCoordinates_injective <| by simp

end YoungDiagram
