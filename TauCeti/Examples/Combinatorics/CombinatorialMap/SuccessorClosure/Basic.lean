/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Examples of successor closures

* The tree with one edge, root label `0` and child label `1`, with both corners active: the closure
  is the path with two edges from the extra vertex through the root to the child, with one face of
  degree `4`.
* The cherry, a root of label `0` with two children of label `1`, with all corners active. The
  rotation of the closure at the root alternates between arcs to the extra vertex and arcs to the
  leaves, the root has degree `2 + 2`, and there are two faces of degree `4`.
* A star with four leaves, only the leaves being active, with labels `1, 3, 0, 2` in contour order.
  The unit-drop condition fails, and the arcs from the first leaf to the third one and from the
  second leaf to the fourth one cross.
* Without active corners, the closure has no dart, so it is not connected.
-/

public section

open Equiv Function Set

namespace TauCeti.Examples.SuccessorClosure

open CombinatorialMap

/-! ### General facts -/

/-- A face that runs through the darts `a`, `b`, `c`, `d` in this order and then returns to `a` has
degree `4` if `a ≠ c`. If `a = c`, its degree is `1` or `2`. -/
theorem faceDegree_eq_four {D : Type*} (M : CombinatorialMap D) {a b c d : D}
    (hab : M.facePerm a = b) (hbc : M.facePerm b = c) (hcd : M.facePerm c = d)
    (hda : M.facePerm d = a) (hac : a ≠ c) : M.faceDegree a = 4 := by
  have h2 : M.facePerm^[2] a = c := by rw [iterate_succ_apply, iterate_one, hab, hbc]
  have h4 : M.facePerm^[4] a = a := by
    rw [iterate_add_apply M.facePerm 2 2, h2, iterate_succ_apply, iterate_one, hcd, hda]
  rw [faceDegree_def]
  exact minimalPeriod_eq_prime_pow (p := 2) (k := 1) (fun h ↦ hac (h.eq.symm.trans h2)) h4

/-- Let all the corners of a map with a single face be active, the contour being the cyclic rotation
of `Fin n` with `n > 0`. Then the closure is connected, so it has a face and `V - E + F ≤ 2`. -/
theorem isConnected_closureMap_univ_of_finRotate {n : ℕ} (hn : n ≠ 0)
    {M : CombinatorialMap (Fin n)} (hM : M.facePerm = finRotate n) (ℓ : Fin n → ℤ) :
    let C := M.closureMap ℓ univ (mapsTo_univ _ _)
    C.IsConnected ∧ 0 < C.faceCount ∧ (C.vertexCount : ℤ) - C.edgeCount + C.faceCount ≤ 2 := by
  intro C
  have : Subsingleton M.Face := by
    rw [← Finite.card_le_one_iff_subsingleton, natCard_face, faceCount_def, hM,
      orbitCount_finRotate, ite_eq_right hn]
  have hconn : C.IsConnected := isConnected_closureMap _ ⟨⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _⟩
    fun _ _ _ _ ↦ Subsingleton.elim _ _
  refine ⟨hconn, ?_, ?_⟩
  · rw [faceCount_def]
    exact have := hconn.nonempty; C.facePerm.orbitCount_pos
  · rw [← eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount]
    exact hconn.eulerChar_le_two

/-- Let all the corners be active, the contour being the cyclic rotation of `Fin n`. If `i` and the
corner `i'` two steps before it have no successor, and the corner between them has one, then
`(i', false)` comes after `(i, false)` at the extra vertex. The corners `i` and `i'` may be
equal. -/
theorem closureMap_σ_false_of_two_steps {n : ℕ} {M : CombinatorialMap (Fin n)}
    (hM : M.facePerm = finRotate n) {ℓ : Fin n → ℤ} {i i' : Fin n}
    (hi : M.closureSucc ℓ univ i = none) (hi' : M.closureSucc ℓ univ i' = none)
    (h : (finRotate n).symm^[2] i = i')
    (hne : M.closureSucc ℓ univ ((finRotate n).symm i) ≠ none) :
    (M.closureMap ℓ univ (mapsTo_univ _ _)).σ (⟨i, mem_univ i⟩, false) =
      (⟨i', mem_univ i'⟩, false) := by
  refine (closureMap_σ_false_eq_iff_of_eq_none _ hi).2
    ⟨rfl, nextVisit_eq_some_iff.2 ⟨2, two_pos, ?_, ⟨mem_univ _, hi'⟩, fun k hk hk2 hx ↦ ?_⟩⟩ <;>
    rw [hM] at *
  · exact h
  · obtain rfl : k = 1 := by omega
    exact hne hx.2

/-- Let all the corners be active. If exactly one arc arrives in the corner `σ d`, that of `i`, then
`(d, true)`, `(i, false)`, `(σ d, true)` are consecutive at their vertex. -/
theorem closureMap_σ_of_unique_arrival {D : Type*} [Finite D] {M : CombinatorialMap D} {ℓ : D → ℤ}
    {d i : D} (h : ∀ i', M.closureSucc ℓ univ i' = some (M.σ d) ↔ i' = i) :
    let C := M.closureMap ℓ univ (mapsTo_univ _ _)
    C.σ (⟨d, mem_univ d⟩, true) = (⟨i, mem_univ i⟩, false) ∧
      C.σ (⟨i, mem_univ i⟩, false) = (⟨M.σ d, mem_univ _⟩, true) := by
  have hi := (h i).2 rfl
  exact ⟨(closureMap_σ_true_eq_false_iff _).2 ⟨hi, fun i' _ hi' ↦ ((h i').1 hi' ▸ le_rfl)⟩,
    (closureMap_σ_false_eq_true_iff _ hi).2 ⟨rfl, fun i' _ hi' ↦ ((h i').1 hi' ▸ le_rfl)⟩⟩

/-! ### One edge -/

/-- The single edge: the dart `0` leaves the root and the dart `1` leaves the child. -/
def edgeTree : CombinatorialMap (Fin 2) where
  σ := 1
  α := swap 0 1
  α_involutive := by unfold Involutive; decide
  α_free := by decide

/-- The face permutation of the single edge. -/
theorem facePerm_edgeTree : edgeTree.facePerm = finRotate 2 := by
  rw [facePerm_def]
  decide

/-- The labels `0` at the root and `1` at the child. -/
def edgeLabel : Fin 2 → ℤ := ![0, 1]

/-- The successor of the corner of the child is the corner of the root, which has no successor. -/
theorem closureSucc_edgeTree (d : Fin 2) :
    edgeTree.closureSucc edgeLabel univ d = ![none, some 0] d := by
  fin_cases d
  · refine closureSucc_eq_none_iff_forall_faceOf.2 fun d' _ _ ↦ ?_
    fin_cases d' <;> decide
  · exact closureSucc_eq_some_iff.2 ⟨1, one_pos, by rw [facePerm_edgeTree]; decide,
      ⟨mem_univ _, by decide⟩, by omega⟩

/-- The closure of the single edge with both corners active. -/
noncomputable def edgeClosure : CombinatorialMap (↥(univ : Set (Fin 2)) × Bool) :=
  edgeTree.closureMap edgeLabel univ (mapsTo_univ _ _)

-- The labels satisfy the unit-drop condition.
example : edgeTree.IsUnitDrop edgeLabel univ := isUnitDrop_univ_iff.2 (by decide)

/-- The closure of the single edge has three vertices. -/
theorem vertexCount_edgeClosure : edgeClosure.vertexCount = 3 := by
  have hV : edgeTree.vertexCount = 2 := by
    rw [vertexCount_def, edgeTree, orbitCount_one, Nat.card_fin]
  have hF : edgeTree.faceCount = 1 := by
    rw [faceCount_def, facePerm_edgeTree]
    simp [orbitCount_finRotate]
  rw [edgeClosure, vertexCount_closureMap_univ, hV, hF]

/-- The closure of the single edge has two edges. -/
theorem edgeCount_edgeClosure : edgeClosure.edgeCount = 2 := by
  rw [edgeClosure, edgeCount_closureMap, ncard_univ, Nat.card_fin]

-- The closure is planar with one face, of degree `4`.
example : edgeClosure.IsPlanar ∧ edgeClosure.faceCount = 1 := by
  obtain ⟨hconn, hpos, hle⟩ : edgeClosure.IsConnected ∧ 0 < edgeClosure.faceCount ∧
      (edgeClosure.vertexCount : ℤ) - edgeClosure.edgeCount + edgeClosure.faceCount ≤ 2 :=
    isConnected_closureMap_univ_of_finRotate (by decide) facePerm_edgeTree edgeLabel
  rw [isPlanar_iff, eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount]
  rw [vertexCount_edgeClosure, edgeCount_edgeClosure] at *
  exact ⟨⟨hconn, by omega⟩, by omega⟩

example : edgeClosure.faceDegree (⟨0, mem_univ _⟩, true) = 4 := by
  have harrive := closureMap_σ_of_unique_arrival (M := edgeTree) (ℓ := edgeLabel) (d := 0) (i := 1)
    (by simp only [closureSucc_edgeTree]; decide)
  refine faceDegree_eq_four edgeClosure (b := (⟨0, mem_univ _⟩, false))
    (c := (⟨1, mem_univ _⟩, false))
    (d := (⟨1, mem_univ _⟩, true)) ?_ ?_ ?_ ?_ (by simp) <;>
    rw [edgeClosure, facePerm_apply, closureMap_α_apply]
  · exact closureMap_σ_false_of_two_steps facePerm_edgeTree (closureSucc_edgeTree 0)
      (closureSucc_edgeTree 0) (by decide) (by rw [closureSucc_edgeTree]; decide)
  · exact harrive.1
  · refine (closureMap_σ_true_eq_true_iff _).2 ⟨rfl, fun i _ ↦ ?_⟩
    rw [closureSucc_edgeTree]
    revert i
    decide
  · exact harrive.2

/-! ### The cherry -/

/-- The cherry in contour order: the darts `0` and `2` leave the root, the darts `1` and `3` leave
the two children. -/
def cherry : CombinatorialMap (Fin 4) where
  σ := swap 0 2
  α := swap 0 1 * swap 2 3
  α_involutive := by unfold Involutive; decide
  α_free := by decide

/-- The contour of the cherry. -/
theorem facePerm_cherry : cherry.facePerm = finRotate 4 := by
  rw [facePerm_def]
  decide

/-- The labels `0` at the root and `1` at the two children. -/
def cherryLabel : Fin 4 → ℤ := ![0, 1, 0, 1]

/-- The successor of each leaf of the cherry is the next corner of the root, and the corners of the
root have no successor. -/
theorem closureSucc_cherry (d : Fin 4) :
    cherry.closureSucc cherryLabel univ d = ![none, some 2, none, some 0] d := by
  fin_cases d
  · refine closureSucc_eq_none_iff_forall_faceOf.2 fun d' _ _ ↦ ?_
    fin_cases d' <;> decide
  · exact closureSucc_eq_some_iff.2 ⟨1, one_pos, by rw [facePerm_cherry]; decide,
      ⟨mem_univ _, by decide⟩, by omega⟩
  · refine closureSucc_eq_none_iff_forall_faceOf.2 fun d' _ _ ↦ ?_
    fin_cases d' <;> decide
  · exact closureSucc_eq_some_iff.2 ⟨1, one_pos, by rw [facePerm_cherry]; decide,
      ⟨mem_univ _, by decide⟩, by omega⟩

/-- The closure of the cherry with all corners active. -/
noncomputable def cherryClosure : CombinatorialMap (↥(univ : Set (Fin 4)) × Bool) :=
  cherry.closureMap cherryLabel univ (mapsTo_univ _ _)

/-- An end of an arc of the closure of the cherry. -/
def cherryDart (d : Fin 4) (b : Bool) : ↥(univ : Set (Fin 4)) × Bool :=
  (⟨d, mem_univ d⟩, b)

/-- The rotation of the closure of the cherry is
`((0, true) (1, false) (2, true) (3, false)) ((0, false) (2, false))`, and it fixes `(1, true)` and
`(3, true)`: at the root, the arcs to the extra vertex and those to the leaves alternate. -/
theorem σ_cherryClosure (d : Fin 4) (b : Bool) : cherryClosure.σ (cherryDart d b) =
    bif b then ![cherryDart 1 false, cherryDart 1 true, cherryDart 3 false, cherryDart 3 true] d
    else ![cherryDart 2 false, cherryDart 2 true, cherryDart 0 false, cherryDart 0 true] d := by
  have hnone (i i' : Fin 4) (h : cherry.closureSucc cherryLabel univ i = none ∧
      cherry.closureSucc cherryLabel univ i' = none ∧ (finRotate 4).symm^[2] i = i' ∧
      cherry.closureSucc cherryLabel univ ((finRotate 4).symm i) ≠ none) :
      cherryClosure.σ (cherryDart i false) = cherryDart i' false :=
    closureMap_σ_false_of_two_steps facePerm_cherry h.1 h.2.1 h.2.2.1 h.2.2.2
  have harrive (d i : Fin 4)
      (h : ∀ i', cherry.closureSucc cherryLabel univ i' = some (cherry.σ d) ↔ i' = i) :
      cherryClosure.σ (cherryDart d true) = cherryDart i false ∧
        cherryClosure.σ (cherryDart i false) = cherryDart (cherry.σ d) true :=
    closureMap_σ_of_unique_arrival h
  have hleaf (d : Fin 4) (hd : cherry.σ d = d)
      (h : ∀ i, cherry.closureSucc cherryLabel univ i ≠ some d) :
      cherryClosure.σ (cherryDart d true) = cherryDart d true :=
    (closureMap_σ_true_eq_true_iff _).2 ⟨hd.symm, fun i _ ↦ by rw [hd]; exact h i⟩
  simp only [closureSucc_cherry] at hnone harrive hleaf
  fin_cases d <;> cases b
  · exact hnone 0 2 (by decide)
  · exact (harrive 0 1 (by decide)).1
  · exact (harrive 0 1 (by decide)).2
  · exact hleaf 1 (by decide) (by decide)
  · exact hnone 2 0 (by decide)
  · exact (harrive 2 3 (by decide)).1
  · exact (harrive 2 3 (by decide)).2
  · exact hleaf 3 (by decide) (by decide)

/-- The face permutation crosses the arc, then applies the rotation. -/
theorem facePerm_cherryClosure (d : Fin 4) (b : Bool) :
    cherryClosure.facePerm (cherryDart d b) = cherryClosure.σ (cherryDart d !b) := by
  rw [facePerm_apply]
  exact congrArg _ (closureMap_α_apply _ _ _)

/-- The closure of the cherry has four vertices. -/
theorem vertexCount_cherryClosure : cherryClosure.vertexCount = 4 := by
  have hV : 2 * cherry.vertexCount = 6 := by
    rw [vertexCount_def, Perm.mul_orbitCount_of_pow_prime_eq_one (p := 2) (by decide)]
    decide
  have hF : cherry.faceCount = 1 := by
    rw [faceCount_def, facePerm_cherry]
    simp [orbitCount_finRotate]
  rw [cherryClosure, vertexCount_closureMap_univ, hF]
  omega

/-- The closure of the cherry has four edges. -/
theorem edgeCount_cherryClosure : cherryClosure.edgeCount = 4 := by
  rw [cherryClosure, edgeCount_closureMap, ncard_univ, Nat.card_fin]

-- The closure is planar with two faces.
example : cherryClosure.IsPlanar ∧ cherryClosure.faceCount = 2 := by
  obtain ⟨hconn, hpos, hle⟩ : cherryClosure.IsConnected ∧ 0 < cherryClosure.faceCount ∧
      (cherryClosure.vertexCount : ℤ) - cherryClosure.edgeCount + cherryClosure.faceCount ≤ 2 :=
    isConnected_closureMap_univ_of_finRotate (by decide) facePerm_cherry cherryLabel
  obtain ⟨k, hk⟩ := cherryClosure.even_eulerChar
  rw [isPlanar_iff]
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount] at *
  rw [vertexCount_cherryClosure, edgeCount_cherryClosure] at *
  exact ⟨⟨hconn, by omega⟩, by omega⟩

-- Both faces have degree `4`: one goes through the leaf of the dart `3`, the other through that of
-- the dart `1`.
example : cherryClosure.faceDegree (cherryDart 0 true) = 4 := by
  refine faceDegree_eq_four cherryClosure (b := cherryDart 2 false) (c := cherryDart 3 false)
    (d := cherryDart 3 true) ?_ ?_ ?_ ?_ (by simp [cherryDart]) <;>
    rw [facePerm_cherryClosure, σ_cherryClosure] <;> rfl

example : cherryClosure.faceDegree (cherryDart 0 false) = 4 := by
  refine faceDegree_eq_four cherryClosure (b := cherryDart 1 false) (c := cherryDart 1 true)
    (d := cherryDart 2 true) ?_ ?_ ?_ ?_ (by simp [cherryDart]) <;>
    rw [facePerm_cherryClosure, σ_cherryClosure] <;> rfl

-- The root has two corners, and the arcs of the two leaves arrive there: its degree is `2 + 2`.
example : cherryClosure.vertexDegree (cherryDart 0 true) = 4 := by
  have hdeg : cherry.vertexDegree 0 = 2 := by
    rw [vertexDegree_def]
    exact minimalPeriod_eq_prime (p := 2) (by decide) (by decide)
  have harrive : {i | i ∈ univ ∧ ∃ j, cherry.closureSucc cherryLabel univ i = some j ∧
      cherry.vertexOf j = cherry.vertexOf 0} = {1, 3} := by
    ext i
    have h20 : cherry.vertexOf 2 = cherry.vertexOf 0 := cherry.vertexOf_σ 0
    rw [mem_ofPred_eq, closureSucc_cherry]
    fin_cases i <;> simp [h20]
  rw [cherryClosure, cherryDart, vertexDegree_closureMap_true, hdeg, harrive,
    ncard_pair (by decide)]

/-! ### Crossing arcs without the unit-drop condition -/

/-- The star with four leaves in contour order: the even darts leave the root, the odd darts leave
the leaves. -/
def star : CombinatorialMap (Fin 8) where
  σ := swap 0 2 * swap 2 4 * swap 4 6
  α := swap 0 1 * swap 2 3 * swap 4 5 * swap 6 7
  α_involutive := by unfold Involutive; decide
  α_free := by decide

/-- The contour of the star. -/
theorem facePerm_star : star.facePerm = finRotate 8 := by
  rw [facePerm_def]
  decide

/-- The labels `1, 3, 0, 2` of the four leaves in contour order. The root is not active and has
label `4`. -/
def starLabel : Fin 8 → ℤ := ![4, 1, 4, 3, 4, 0, 4, 2]

/-- The corners of the leaves. -/
def starLeaves : Set (Fin 8) := {1, 3, 5, 7}

-- The corners `1, 3, 5, 7` come in this order on the contour, and the arcs `1 → 5` and `3 → 7`
-- cross: the corner `3` is met before the successor of `1`, and its successor comes after.
example : star.closureSucc starLabel starLeaves 1 = some 5 := by
  refine closureSucc_eq_some_iff.2 ⟨4, by simp, by rw [facePerm_star]; decide,
    ⟨by simp [starLeaves], by decide⟩, fun i hi hi4 ⟨_, h⟩ ↦ ?_⟩
  rw [facePerm_star] at h
  interval_cases i <;> exact absurd h (by decide)

example : star.closureSucc starLabel starLeaves 3 = some 7 := by
  refine closureSucc_eq_some_iff.2 ⟨4, by simp, by rw [facePerm_star]; decide,
    ⟨by simp [starLeaves], by decide⟩, fun i hi hi4 ⟨_, h⟩ ↦ ?_⟩
  rw [facePerm_star] at h
  interval_cases i <;> exact absurd h (by decide)

-- The unit-drop condition fails between the second and the third leaf.
example : ¬ star.IsUnitDrop starLabel starLeaves := fun h ↦ by
  have hnext : nextVisit star.facePerm starLeaves 3 = some 5 := by
    refine nextVisit_eq_some_iff.2 ⟨2, two_pos, by rw [facePerm_star]; decide,
      by simp [starLeaves], fun i hi hi2 hx ↦ ?_⟩
    obtain rfl : i = 1 := by omega
    rw [facePerm_star, show (finRotate 8)^[1] 3 = 4 by decide] at hx
    simp [starLeaves] at hx
  have hle := isUnitDrop_iff.1 h 3 (by simp [starLeaves]) 5 hnext
  exact absurd hle (by decide)

/-! ### No active corner -/

-- Without active corners the unit-drop condition holds, but the closure has no dart.
example : cherry.IsUnitDrop cherryLabel ∅ ∧
    ¬ (cherry.closureMap cherryLabel ∅ (mapsTo_empty _ _)).IsConnected :=
  ⟨isUnitDrop_empty, fun h ↦ h.nonempty.elim fun x ↦ x.1.property⟩

end TauCeti.Examples.SuccessorClosure
