/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic
public import TauCeti.Combinatorics.SimpleGraph.Cayley.Hamming

/-!
# Folded cubes

The folded `(d + 1)`-cube is the graph obtained from the hypercube `Q_{d+1}` by identifying each
vertex with its antipode, the vertex differing from it in every coordinate. Dropping the last
coordinate after adding it to all the others identifies the antipodal pairs of `F₂^{d+1}` with
`F₂^d`, so the folded `(d + 1)`-cube is the Cayley graph of `Fin d → ZMod 2` whose connection set
consists of the standard basis vectors and the all-ones vector: two words are adjacent when they
differ in exactly one coordinate or in all of them. This file defines the folded cube in that
form and proves that it is the image of the hypercube under folding.

The folded `3`-cube is `K₄`, the folded `4`-cube is `K_{4,4}` and the folded `5`-cube is the
(`5`-regular) Clebsch graph, which is strongly regular with parameters `(16, 5, 0, 2)`.
The vertex type `Fin d → ZMod 2` of the folded `(d + 1)`-cube carries the index `d`, so the
folded `5`-cube is `TauCeti.foldedCube 4`.

## Main definitions

* `TauCeti.foldedCube d`: the folded `(d + 1)`-cube, on the words `Fin d → ZMod 2`.
* `TauCeti.foldCube d`: the additive folding map `F₂^{d+1} → F₂^d`,
  `x ↦ (x i + x d)_{i < d}`.
* `TauCeti.foldedCubeHom d`: for `d ≠ 0`, folding as a graph homomorphism from the hypercube
  `Q_{d+1}` onto the folded cube.

## Main results

* `TauCeti.foldedCube_eq_addCayley`, `TauCeti.foldedCube_adj`: two words are adjacent when they
  differ by the all-ones vector or by a standard basis vector.
* `TauCeti.foldCube_eq_zero_iff`, `TauCeti.foldCube_surjective`: folding is surjective, and its
  kernel consists of the zero and the all-ones vector.
* `TauCeti.foldCube_eq_foldCube_iff`, `TauCeti.foldedCubeHom_eq_foldedCubeHom_iff`: folding
  identifies exactly the antipodal pairs.
* `TauCeti.foldedCubeHom_surjective`: every vertex of the folded cube is the image of a vertex of
  the hypercube.
* `TauCeti.foldedCube_adj_iff_exists_adj`: two vertices of the folded cube are adjacent exactly
  when they are the images of adjacent vertices of the hypercube.
* `TauCeti.foldedCube_isRegularOfDegree`: for `d ≥ 2` the folded `(d + 1)`-cube is regular of
  degree `d + 1`.

## References

* A. E. Brouwer, A. M. Cohen and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  Section 9.2 (Hamming graphs and folded cubes).
-/

public section

open SimpleGraph
open scoped Pointwise

namespace TauCeti

variable {d : ℕ}

/-- The **folded `(d + 1)`-cube**: the additive Cayley graph of `Fin d → ZMod 2` whose connection
set consists of the all-ones vector and the standard basis vectors `Pi.single i 1`. Two words are
adjacent when they differ in exactly one coordinate or in all of them (`TauCeti.foldedCube_adj`).
It is the quotient of the hypercube `Q_{d+1}` by the antipodal map
(`TauCeti.foldedCube_adj_iff_exists_adj`). -/
def foldedCube (d : ℕ) : SimpleGraph (Fin d → ZMod 2) :=
  addCayley (insert 1 (Set.range fun i : Fin d ↦ Pi.single i 1))

/-- The folded `(d + 1)`-cube is the additive Cayley graph of `Fin d → ZMod 2` for the all-ones
vector and the standard basis vectors. -/
theorem foldedCube_eq_addCayley :
    foldedCube d = addCayley (insert 1 (Set.range fun i : Fin d ↦ Pi.single i 1)) :=
  (rfl)

/-- Two words are adjacent in the folded cube when they are distinct and differ by the all-ones
vector or by a standard basis vector. -/
theorem foldedCube_adj {x y : Fin d → ZMod 2} :
    (foldedCube d).Adj x y ↔ x ≠ y ∧ (y - x = 1 ∨ ∃ i, y - x = Pi.single i 1) := by
  have h : -y + x = -x + y := by
    rw [ZModModule.neg_eq_self, ZModModule.neg_eq_self, add_comm]
  simp only [foldedCube_eq_addCayley, addCayley_adj, h, or_self, Set.mem_insert_iff, Set.mem_range,
    neg_add_eq_sub, eq_comm (a := Pi.single _ _)]

/-- Adjacency in the folded cube is decidable. -/
instance : DecidableRel (foldedCube d).Adj :=
  fun _ _ ↦ decidable_of_iff _ foldedCube_adj.symm

/-- Translations are automorphisms of the folded cube. -/
@[simp]
theorem foldedCube_adj_add_iff_right {a x y : Fin d → ZMod 2} :
    (foldedCube d).Adj (a + x) (a + y) ↔ (foldedCube d).Adj x y :=
  addCayley_adj_add_iff_right

/-- For `d ≥ 2` the folded `(d + 1)`-cube is regular of degree `d + 1`: the `d` standard basis
vectors and the all-ones vector are `d + 1` distinct nonzero vectors, each its own negative. -/
theorem foldedCube_isRegularOfDegree (hd : 2 ≤ d) : (foldedCube d).IsRegularOfDegree (d + 1) := by
  classical
  let S : Finset (Fin d → ZMod 2) := insert 1 (Finset.univ.image fun i ↦ Pi.single i 1)
  have hS : foldedCube d = addCayley (S : Set (Fin d → ZMod 2)) := by
    simp [foldedCube_eq_addCayley, S]
  -- The all-ones vector is not a standard basis vector, since it has two nonzero coordinates.
  have h1 : (1 : Fin d → ZMod 2) ∉ Finset.univ.image fun i ↦ Pi.single i 1 := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i :=
      (Fintype.exists_ne_of_one_lt_card (by simpa using hd.trans_lt' one_lt_two) i)
    simpa [hj] using congrFun hi j
  have hcard : S.card = d + 1 := by
    rw [Finset.card_insert_of_notMem h1,
      Finset.card_image_of_injective _ (Pi.single_left_injective one_ne_zero), Finset.card_univ,
      Fintype.card_fin]
  have hneg : -S = S := by simp [Finset.ext_iff, ZModModule.neg_eq_self]
  have h0 : (0 : Fin d → ZMod 2) ∉ S := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    simp [S, eq_comm (a := (0 : Fin d → ZMod 2))]
  intro v
  rw [← hcard, ← isRegularOfDegree_addCayley hneg h0 v]
  -- The two graphs agree, and so do their (subsingleton) local-finiteness instances.
  congr 1
  exact Subsingleton.helim (by rw [hS]) _ _

/-- The **folding map** `F₂^{d+1} → F₂^d`, which adds the last coordinate to each of the others
and drops it. Its kernel consists of the zero and the all-ones vector
(`TauCeti.foldCube_eq_zero_iff`). -/
def foldCube (d : ℕ) : (Fin (d + 1) → ZMod 2) →+ (Fin d → ZMod 2) where
  toFun x i := x i.castSucc + x (Fin.last d)
  map_zero' := funext fun _ ↦ by simp
  map_add' x y := funext fun i ↦ by simp only [Pi.add_apply]; ring

/-- The coordinate `i` of the folding of `x` is `x i + x d`. -/
@[simp]
theorem foldCube_apply (x : Fin (d + 1) → ZMod 2) (i : Fin d) :
    foldCube d x i = x i.castSucc + x (Fin.last d) :=
  (rfl)

/-- Folding sends the standard basis vector of a coordinate other than the last one to the
corresponding standard basis vector. -/
@[simp]
theorem foldCube_single_castSucc (i : Fin d) :
    foldCube d (Pi.single i.castSucc 1) = Pi.single i 1 := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [(Fin.castSucc_lt_last j).ne]
  · simp [hj, (Fin.castSucc_lt_last i).ne', Fin.castSucc_injective _ |>.ne hj]

/-- Folding sends the standard basis vector of the last coordinate to the all-ones vector. -/
@[simp]
theorem foldCube_single_last : foldCube d (Pi.single (Fin.last d) 1) = 1 := by
  ext j
  simp [(Fin.castSucc_lt_last j).ne]

/-- Folding is surjective: a word of length `d` is the image of itself followed by `0`. -/
theorem foldCube_surjective : Function.Surjective (foldCube d) := fun u ↦
  ⟨Fin.snoc u 0, funext fun i ↦ by simp⟩

/-- The kernel of folding consists of the zero and the all-ones vector. -/
theorem foldCube_eq_zero_iff {x : Fin (d + 1) → ZMod 2} : foldCube d x = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    -- Every coordinate equals the last one.
    have hx (i : Fin (d + 1)) : x i = x (Fin.last d) := by
      induction i using Fin.lastCases with
      | last => rfl
      | cast i =>
        have := eq_neg_of_add_eq_zero_left (by simpa using congrFun h i)
        rwa [ZMod.neg_eq_self_mod_two] at this
    rcases ZMod.eq_zero_or_eq_one (x (Fin.last d)) with h0 | h1
    · exact .inl (funext fun i ↦ (hx i).trans h0)
    · exact .inr (funext fun i ↦ (hx i).trans h1)
  · rintro (rfl | rfl)
    · exact map_zero _
    · ext i
      simp only [foldCube_apply, Pi.one_apply, Pi.zero_apply]
      decide

/-- **Folding identifies exactly the antipodal pairs**: two vectors have the same image exactly
when they are equal or differ by the all-ones vector. -/
theorem foldCube_eq_foldCube_iff {x y : Fin (d + 1) → ZMod 2} :
    foldCube d x = foldCube d y ↔ y = x ∨ y = x + 1 := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, foldCube_eq_zero_iff, sub_eq_zero, sub_eq_iff_eq_add']

/-- Folding sends every standard basis vector to the all-ones vector or to a standard basis
vector. -/
private theorem foldCube_single (i : Fin (d + 1)) :
    foldCube d (Pi.single i 1) = 1 ∨ ∃ j, foldCube d (Pi.single i 1) = Pi.single j 1 := by
  induction i using Fin.lastCases with
  | last => exact .inl foldCube_single_last
  | cast j => exact .inr ⟨j, foldCube_single_castSucc j⟩

/-- For `d ≠ 0`, folding sends the two ends of an edge of the hypercube `Q_{d+1}`, in its Cayley
form over `ZMod 2`, to adjacent vertices of the folded `(d + 1)`-cube. -/
theorem foldedCube_adj_foldCube_add_single [NeZero d] (x : Fin (d + 1) → ZMod 2)
    (i : Fin (d + 1)) : (foldedCube d).Adj (foldCube d x) (foldCube d (x + Pi.single i 1)) := by
  have hne : foldCube d (Pi.single i 1) ≠ 0 := by
    rcases foldCube_single (d := d) i with h1 | ⟨j, hj⟩
    · rw [h1]
      exact one_ne_zero
    · rw [hj]
      exact Pi.single_ne_zero_iff.2 one_ne_zero
  rw [foldedCube_adj, map_add, add_sub_cancel_left]
  exact ⟨fun h ↦ hne (by simpa using h), foldCube_single i⟩

/-- **Folding the hypercube.** For `d ≠ 0`, folding is a graph homomorphism from the hypercube
`Q_{d+1}` to the folded `(d + 1)`-cube: it reads the letters as residues modulo `2`
(`TauCeti.hypercubeIsoAddCayley`) and then applies `TauCeti.foldCube`. It identifies exactly the
antipodal pairs (`TauCeti.foldedCubeHom_eq_foldedCubeHom_iff`), and the folded cube is the image
of the hypercube under it (`TauCeti.foldedCube_adj_iff_exists_adj`). -/
def foldedCubeHom (d : ℕ) [NeZero d] : hypercube (d + 1) →g foldedCube d where
  toFun x := foldCube d (hypercubeIsoAddCayley (d + 1) x)
  map_rel' {x y} h := by
    obtain ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩ :=
      (addCayley_adj _ _ _).1 ((hypercubeIsoAddCayley (d + 1)).map_adj_iff.2 h)
    all_goals rw [eq_neg_add_iff_add_eq] at hi
    · rw [← hi]
      exact foldedCube_adj_foldCube_add_single _ i
    · rw [← hi]
      exact (foldedCube_adj_foldCube_add_single _ i).symm

/-- Folding a word of the hypercube is folding the corresponding vector over `ZMod 2`. -/
theorem foldedCubeHom_eq_foldCube [NeZero d] (x : Fin (d + 1) → Bool) :
    foldedCubeHom d x = foldCube d (hypercubeIsoAddCayley (d + 1) x) :=
  (rfl)

/-- Folding a word of the hypercube: the coordinate `i` of the image is the sum modulo `2` of
the letters at `i` and at the last position. -/
@[simp]
theorem foldedCubeHom_apply [NeZero d] (x : Fin (d + 1) → Bool) (i : Fin d) :
    foldedCubeHom d x i = ((x i.castSucc).toNat + (x (Fin.last d)).toNat : ZMod 2) := by
  simp [foldedCubeHom_eq_foldCube]

/-- Folding the hypercube is surjective on vertices. -/
theorem foldedCubeHom_surjective [NeZero d] : Function.Surjective (foldedCubeHom d) := by
  intro u
  obtain ⟨x, rfl⟩ := foldCube_surjective u
  exact ⟨(hypercubeIsoAddCayley (d + 1)).symm x, by
    rw [foldedCubeHom_eq_foldCube, RelIso.apply_symm_apply]⟩

/-- **Folding identifies exactly the antipodal pairs** of the hypercube: two words have the same
image exactly when they are equal or differ in every letter. -/
theorem foldedCubeHom_eq_foldedCubeHom_iff [NeZero d] {x y : Fin (d + 1) → Bool} :
    foldedCubeHom d x = foldedCubeHom d y ↔ y = x ∨ y = fun i ↦ !x i := by
  rw [foldedCubeHom_eq_foldCube, foldedCubeHom_eq_foldCube, foldCube_eq_foldCube_iff,
    (hypercubeIsoAddCayley (d + 1)).injective.eq_iff]
  refine or_congr_right ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have := congrFun h i
    simp only [hypercubeIsoAddCayley_apply, Pi.add_apply, Pi.one_apply] at this
    cases hx : x i <;> cases hy : y i <;> simp_all
  · simp only [hypercubeIsoAddCayley_apply, Pi.add_apply, Pi.one_apply, h]
    cases x i <;> decide

/-- **The folded cube is the quotient of the hypercube by the antipodal map**: for `d ≠ 0`, two
vertices of the folded `(d + 1)`-cube are adjacent exactly when they are the images of adjacent
vertices of the hypercube `Q_{d+1}`. -/
theorem foldedCube_adj_iff_exists_adj [NeZero d] {u v : Fin d → ZMod 2} :
    (foldedCube d).Adj u v ↔
      ∃ x y, foldedCubeHom d x = u ∧ foldedCubeHom d y = v ∧ (hypercube (d + 1)).Adj x y := by
  refine ⟨fun h ↦ ?_, fun ⟨x, y, hx, hy, h⟩ ↦ hx ▸ hy ▸ (foldedCubeHom d).map_adj h⟩
  rw [foldedCube_adj] at h
  obtain ⟨-, hvu⟩ := h
  -- Lift `u` to `x'`, and the difference `v - u` to a standard basis vector `s` of `F₂^{d+1}`.
  obtain ⟨x', rfl⟩ := foldCube_surjective (d := d) u
  obtain ⟨i, hi⟩ : ∃ i : Fin (d + 1), foldCube d (Pi.single i 1) = v - foldCube d x' := by
    rcases hvu with h | ⟨j, h⟩
    · exact ⟨Fin.last d, by rw [foldCube_single_last, h]⟩
    · exact ⟨j.castSucc, by rw [foldCube_single_castSucc, h]⟩
  let e := hypercubeIsoAddCayley (d + 1)
  refine ⟨e.symm x', e.symm (x' + Pi.single i 1), ?_, ?_, ?_⟩
  · rw [foldedCubeHom_eq_foldCube, e.apply_symm_apply]
  · rw [foldedCubeHom_eq_foldCube, e.apply_symm_apply, map_add, hi, add_sub_cancel]
  · rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply, addCayley_adj]
    exact ⟨fun h ↦ by simp at h, .inl ⟨i, by rw [neg_add_cancel_left]⟩⟩

end TauCeti
