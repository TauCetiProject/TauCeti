/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Opening.Mobile
public import TauCeti.Examples.Combinatorics.CombinatorialMap.Opening.Tree
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Examples of mobiles of labelled maps

* A planar bipartite map with two faces, of degrees `2` and `4`, pointed at a vertex of degree
  three. It is the closure of the mobile `node [leaf, node [leaf]]` with all labels `0`, and its
  mobile is this mobile. The black vertices have degrees `1` and `2`.
* The path of three edges pointed at one of its ends. It is the closure of the mobile
  `node [node [leaf, leaf]]` in which the three neighbours of the black vertex have the labels `0`,
  `2`, `1`, and its mobile is this mobile, with the three neighbours in this order.
* The path of two edges with label `1` at its middle vertex and label `0` at its ends. Its mobile is
  a cycle of two edges, which is not a tree. So one cannot drop the hypothesis that the labels have
  only one local minimum.
-/

public section

namespace TauCeti.Examples.OpeningMobile

open Equiv PlaneTree TauCeti.CombinatorialMap TauCeti.Examples.ContourMap TauCeti.Examples.SmallMaps
  TauCeti.Examples.OpeningTree

/-! ### Faces of degrees `2` and `4` -/

/-- The closure of the mobile `node [leaf, node [leaf]]` with all labels `0`. The root of the mobile
has the darts `0`, `2`, the other white vertex has the dart `4`, and the additional vertex `v` has
the darts `1`, `3`, `5`. -/
@[expose] def closedMobile : CombinatorialMap (Fin 6) where
  σ := swap 0 2 * (swap 1 3 * swap 3 5)
  α := swap 0 1 * swap 2 5 * swap 3 4
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The labels of `closedMobile`: `0` at `v`, and `1` at the two white vertices of the mobile. -/
@[expose] def closedMobileLabel : Fin 6 → ℤ := ![1, 0, 1, 0, 1, 0]

/-- The map `closedMobile` is planar. -/
theorem isPlanar_closedMobile : closedMobile.IsPlanar := by
  rw [isPlanar_iff_ofTwo]
  decide +kernel

/-- The label `closedMobileLabel` is constant under the rotation of `closedMobile`. -/
theorem closedMobileLabel_σ (x : Fin 6) :
    closedMobileLabel (closedMobile.σ x) = closedMobileLabel x := by
  decide +revert

/-- The label `closedMobileLabel` changes by `1` along the edges of `closedMobile`, in absolute
value. -/
theorem closedMobileLabel_α (x : Fin 6) :
    |closedMobileLabel (closedMobile.α x) - closedMobileLabel x| = 1 := by
  decide +revert

/-- The rotation of the mobile of `closedMobile`. The dart `1` starts at a black leaf, and the darts
`3` and `5` start at a black vertex of degree `2`. -/
theorem bdgOpening_closedMobile_σ :
    (closedMobile.bdgOpening closedMobileLabel).σ = swap 0 2 * swap 3 5 := by
  -- The numbers of steps to the next visits.
  refine (bdgOpening_σ_eq_iff _).2 ⟨fun x hx ↦ nextVisit_eq_some_iff.2 ⟨![1, 0, 1, 0, 1, 0] x, ?_⟩,
    fun x hx ↦ ⟨?_, nextVisit_eq_some_iff.2 ⟨![0, 2, 0, 2, 0, 2] x, ?_⟩⟩⟩ <;>
  · simp only [Set.mem_compl_iff, mem_openingDarts_iff, facePerm_def,
      imp.swap (a := 0 < _)] at hx ⊢
    decide +kernel +revert

/-- **The mobile of `closedMobile` is the contour map of `node [leaf, node [leaf]]`.** -/
example : (node () [leaf (), node () [leaf ()]]).IsContourMap (n := 3)
    (closedMobile.bdgOpening closedMobileLabel) where
  size_eq := by simp
  facePerm_eq := by
    rw [facePerm_def, bdgOpening_closedMobile_σ, bdgOpening_α]
    decide
  contourAddr_α i := by
    rw [bdgOpening_α, contourAddr_def, contourAddr_def]
    fin_cases i <;> simp [closedMobile, swap_apply_def]

/-- The only local minimum of the labels of `closedMobile` is `v`. -/
theorem eq_of_isLocalMinVertex_closedMobile (u : closedMobile.Vertex)
    (hu : closedMobile.IsLocalMinVertex closedMobileLabel u) : u = closedMobile.vertexOf 1 := by
  obtain ⟨x, rfl⟩ := closedMobile.vertexOf_surjective u
  have h := (mem_openingDarts_iff _ _ _).1 (hu.mem_openingDarts rfl)
  rw [vertexOf_eq_vertexOf_iff]
  clear hu
  decide +revert

/-- **The mobile of `closedMobile` is a labelled mobile with all labels `0`.** Here this comes from
the general theorem `TauCeti.CombinatorialMap.IsPlanar.isMobileMap_bdgOpening`. -/
example : (closedMobile.bdgOpening closedMobileLabel).IsMobileMap
    ![true, false, true, false, true, false] 0 0 := by
  convert isPlanar_closedMobile.isMobileMap_bdgOpening closedMobileLabel_σ closedMobileLabel_α
    eq_of_isLocalMinVertex_closedMobile (r := 0) (by rw [mem_openingDarts_iff]; decide) using 1
  · ext1 x
    rw [Bool.eq_iff_iff, bdgOpeningColor_eq_true_iff, mem_openingDarts_iff]
    decide +revert
  · ext1 x
    by_cases hx : x ∈ openingDarts closedMobile closedMobileLabel
    · rw [bdgOpeningLabel_of_mem _ hx, Pi.zero_apply]
    · rw [bdgOpeningLabel_of_notMem _ hx]
      rw [mem_openingDarts_iff] at hx
      decide +revert

/-- The black vertex in the face of the dart `1` of `closedMobile`, of degree `2`, has degree
`1`. -/
example : (closedMobile.bdgOpening closedMobileLabel).vertexDegree 1 = 1 := by
  have h := two_mul_vertexDegree_bdgOpening closedMobileLabel_σ closedMobileLabel_α (x := 1)
    (by rw [mem_openingDarts_iff]; decide)
  have hdeg : closedMobile.faceDegree 1 = 2 := by
    rw [faceDegree_def, facePerm_def, ← Perm.cycleLenOf_eq_minimalPeriod]
    decide +kernel
  omega

/-! ### One face of degree `6` -/

/-- The path of three edges. Its vertices have the darts `5`, then `0` and `3`, then `1` and `4`,
then `2`. -/
@[expose] def threePath : CombinatorialMap (Fin 6) where
  σ := swap 0 3 * swap 1 4
  α := swap 0 5 * swap 1 2 * swap 3 4
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The distances to the end of `threePath` with the dart `5`. -/
@[expose] def threePathLabel : Fin 6 → ℤ := ![1, 2, 3, 1, 2, 0]

/-- In the mobile of `threePath`, the rotation around the black vertex goes through the darts `5`,
`1`, `3` in this order. Their opposite darts `0`, `2`, `4` have the labels `1`, `3`, `2`, that is,
`0`, `2`, `1` after the shift by the label of the root dart `0`. In the other order `0`, `4`, `2`,
the label would go down by `2` from the dart `2` to the dart `0`. -/
theorem bdgOpening_threePath_σ : (threePath.bdgOpening threePathLabel).σ = swap 1 3 * swap 3 5 := by
  -- The numbers of steps to the next visits.
  refine (bdgOpening_σ_eq_iff _).2 ⟨fun x hx ↦ nextVisit_eq_some_iff.2 ⟨![2, 0, 1, 0, 2, 0] x, ?_⟩,
    fun x hx ↦ ⟨?_, nextVisit_eq_some_iff.2 ⟨![0, 1, 0, 1, 0, 4] x, ?_⟩⟩⟩ <;>
  · simp only [Set.mem_compl_iff, mem_openingDarts_iff, facePerm_def,
      imp.swap (a := 0 < _)] at hx ⊢
    decide +kernel +revert

/-- **The mobile of `threePath` is the contour map of `node [node [leaf, leaf]]`.** -/
example : (node () [node () [leaf (), leaf ()]]).IsContourMap (n := 3)
    (threePath.bdgOpening threePathLabel) where
  size_eq := by simp
  facePerm_eq := by
    rw [facePerm_def, bdgOpening_threePath_σ, bdgOpening_α]
    decide
  contourAddr_α i := by
    rw [bdgOpening_α, contourAddr_def, contourAddr_def]
    fin_cases i <;> simp [threePath, swap_apply_def]

/-! ### Two local minima -/

/-- With the smallest label at both of its ends, the mobile of the path of two edges is the cycle
of two edges. -/
theorem bdgOpening_cherry_twoMinimaLabel : cherry.bdgOpening twoMinimaLabel = digon := by
  have hα : cherry.α = digon.α := by
    rw [cherry_α]
    decide
  refine CombinatorialMap.ext ?_ ((bdgOpening_α _ _).trans hα)
  refine (bdgOpening_σ_eq_iff _).2 ⟨fun x hx ↦ nextVisit_eq_some_iff.2 ⟨![1, 0, 1, 0] x, ?_⟩,
    fun x hx ↦ ⟨?_, nextVisit_eq_some_iff.2 ⟨![0, 2, 0, 2] x, ?_⟩⟩⟩ <;>
  · simp only [Set.mem_compl_iff, mem_openingDarts_iff, facePerm_def,
      imp.swap (a := 0 < _), cherry_σ, cherry_α,
      twoMinimaLabel_def] at hx ⊢
    decide +kernel +revert

/-- The mobile of the path of two edges with two local minima is not a tree, since it has two
faces. -/
example : ¬ (cherry.bdgOpening twoMinimaLabel).IsTree := by
  rw [bdgOpening_cherry_twoMinimaLabel]
  intro h
  have hdigon := cellCounts_digon
  simp [h.faceCount_eq_one] at hdigon

end TauCeti.Examples.OpeningMobile
