/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Pair.SingularCube
public import TauCeti.AlgebraicTopology.Singular.Cubical.Normalized
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The face relation for relative homotopy classes of singular cubes

Let `B` be a subspace of a space `Y` and `b ∈ B`. A singular `(n + 2)`-cube of `Y` that is
homotopic, through cubes with boundary in `B`, to a relative cube at `b` has a class in the quotient
of `π_{n+2}(Y, B, b)` by the action of `π₁(B, b)` (`TauCeti.SingularCube.relClass`). Extended by
zero to all other cubes, for instance those whose boundary does not go to `B` or goes to another
path component of `B`, these classes assemble into a homomorphism
`TauCeti.NormalizedCubicalChain.relClassHom` out of the normalized integral cubical `(n + 2)`-chains
of `Y`.

The main result is the **face relation**
(`TauCeti.NormalizedCubicalChain.relClassHom_boundary_ofCube`): if all faces of an `(n + 3)`-cube
`c` have boundary in `B`, then

`Σⱼ (-1) ^ j ([face j 0 c] - [face j 1 c]) = 0`.

This is the relation needed to invert the relative Hurewicz map. It holds in the quotient by the
action of `π₁(B, b)`, not in `π_{n+2}(Y, B, b)`, because the faces of `c` have no common base point.
For cubes whose faces are constant on their boundary the relation is
`TauCeti.NormalizedCubicalChain.basedClassHom_boundary_ofCube`, which is proved by capping faces
with constant ones; here nothing is constant on the boundary, and faces are exchanged by sweeping
squares instead.

## Proof

Precompose `c` with the sweep `TauCeti.squareSweep` of two adjacent coordinates `l` and `l + 1`.

* The faces of the new cube in the coordinate `l + 1` go to edges of `c`, hence to `B`.
* Each face in the coordinate `l` is subdivided into two faces of `c`: the face `l = 0` into the
  faces `l + 1 = 0` and `l = 1`, and the face `l = 1` into the faces `l = 0` and `l + 1 = 1`. With
  the signs, the two faces in the coordinate `l` contribute the negatives of the four faces of `c`
  in the coordinates `l` and `l + 1`.
* Every other face is a swept face of `c`, whose class is the inverse of the class of that face.

So sweeping negates the alternating sum, and makes the faces in the coordinate `l + 1` trivial.
Sweeping for `l = n + 1, n, …, 0` in turn leaves a cube whose faces outside the first coordinate go
to `B`. Such a cube is a homotopy through maps of pairs between its two faces in the first
coordinate, whose classes then agree.

## Main definitions and results

* `TauCeti.NormalizedCubicalChain.relClassHom`: the homomorphism from normalized integral cubical
  `(n + 2)`-chains of `Y` to the quotient of `π_{n+2}(Y, B, b)` by the action of `π₁(B, b)`.
* `TauCeti.NormalizedCubicalChain.relClassHom_boundary_ofCube`: **the face relation**.
* `TauCeti.NormalizedCubicalChain.relClassHom_map_eq_zero_of_range_subset`: chains of `B` have
  trivial class.

## References

* S. Eilenberg, *Singular homology theory*, Ann. of Math. (2) 45 (1944), 407–447, for the class in
  a homotopy group of a chain of singular simplices.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, Theorem 4.37.
-/

public section

noncomputable section

universe u

open Set Topology
open scoped unitInterval

namespace TauCeti

open RelHomotopyGroup

variable {Y : TopCat.{u}} {B : Set Y} {b : B} {n : ℕ}

namespace SingularCube

/-! ### Cubes whose faces have boundary in a subspace -/

/-- The cube `c` sends every point with two coordinates at an end of the interval to `B`; that is,
its faces have boundary in `B`. -/
private def EdgesMapTo (B : Set Y) {m : ℕ} (c : SingularCube Y m) : Prop :=
  ∀ ⦃z : I^Fin m⦄ ⦃i j : Fin m⦄, i ≠ j → (z i = 0 ∨ z i = 1) → (z j = 0 ∨ z j = 1) → c z ∈ B

private lemma edgesMapTo_iff {m : ℕ} {c : SingularCube Y (m + 1)} :
    EdgesMapTo B c ↔
      ∀ (j : Fin (m + 1)) (t : I), (t = 0 ∨ t = 1) →
        MapsTo (face j t c) (Cube.boundary (Fin m)) B := by
  constructor
  · rintro h j t ht y ⟨l, hl⟩
    rw [face_apply]
    exact h (Fin.succAbove_ne j l).symm (by simpa using ht) (by simpa using hl)
  · rintro h z i j hij hi hj
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have := h i (z i) hi (x := i.removeNth z) ⟨l, by simpa [Fin.removeNth_apply] using hj⟩
    rwa [face_apply, Fin.insertNth_self_removeNth] at this

section Sweep

variable {m : ℕ} {c : SingularCube Y (m + 1)}

/-- The self-map of the cube sweeping the coordinates `l` and `l + 1`. -/
private def sweepMap (l : Fin m) : C(I^Fin (m + 1), I^Fin (m + 1)) :=
  cubeOnSquare l.castSucc l.succ squareSweep

/-- The sweep collapses the faces `z (l + 1) = 0` and `z (l + 1) = 1` to edges. -/
private lemma EdgesMapTo.comp_sweepMap_mem (hc : EdgesMapTo B c) {l : Fin m} {z : I^Fin (m + 1)}
    (hz : z l.succ = 0 ∨ z l.succ = 1) : c (sweepMap l z) ∈ B := by
  refine hc l.castSucc_lt_succ.ne ?_ ?_ <;> rcases hz with hz | hz <;>
    simp [sweepMap, cubeOnSquare_apply_left l.castSucc_lt_succ.ne, hz]

private lemma sweepMap_apply_of_ne {l : Fin m} {i : Fin (m + 1)} (h : i ≠ l.castSucc)
    (h' : i ≠ l.succ) (z : I^Fin (m + 1)) : sweepMap l z i = z i :=
  cubeOnSquare_apply_of_ne h h' _ z

/-- Sweeping two coordinates of a cube whose faces have boundary in `B` gives another one. -/
private lemma EdgesMapTo.comp_sweepMap (hc : EdgesMapTo B c) (l : Fin m) :
    EdgesMapTo B (c.comp (sweepMap l)) := by
  intro z i j hij hi hj
  rw [ContinuousMap.comp_apply]
  by_cases hl : z l.succ = 0 ∨ z l.succ = 1
  · exact hc.comp_sweepMap_mem hl
  -- One of the two coordinates is not swept.
  wlog hi' : i ≠ l.castSucc generalizing i j
  · exact this hij.symm hj hi (by rintro rfl; exact hij (not_not.1 hi'))
  have hil : i ≠ l.succ := by rintro rfl; exact hl hi
  have hjl : j ≠ l.succ := by rintro rfl; exact hl hj
  have hi₂ : sweepMap l z i = 0 ∨ sweepMap l z i = 1 := by rwa [sweepMap_apply_of_ne hi' hil]
  rcases eq_or_ne j l.castSucc with rfl | hj'
  · have h := mapsTo_squareSweep (x := (z l.castSucc, z l.succ)) (by
      rw [mem_squareBoundary_iff]; tauto)
    rw [mem_squareBoundary_iff, ← or_assoc] at h
    rcases h with h | h
    · exact hc hij hi₂ (by rwa [sweepMap, cubeOnSquare_apply_left l.castSucc_lt_succ.ne])
    · exact hc hil hi₂ (by rwa [sweepMap, cubeOnSquare_apply_right])
  · exact hc hij hi₂ (by rwa [sweepMap_apply_of_ne hj' hjl])

/-- The faces of a swept cube in a coordinate that is not swept are swept faces. -/
private lemma face_comp_sweepMap_of_ne {l : Fin m} {j : Fin (m + 1)} {i i' : Fin m}
    (hi : j.succAbove i = l.castSucc) (hi' : j.succAbove i' = l.succ) (t : I) :
    face j t (c.comp (sweepMap l)) = (face j t c).comp (cubeOnSquare i i' squareSweep) := by
  ext y
  simp only [face_apply, ContinuousMap.comp_apply, sweepMap, cubeOnSquare_apply, ← hi, ← hi',
    Fin.insertNth_apply_succAbove, Fin.insertNth_update]

/-- Where the sweep runs along the face `z (l + 1) = d`, it is the inclusion of that face. -/
private lemma sweepMap_insertNth_eq_succ {l : Fin m} {e d : I} {y y' : I^Fin m}
    (h : squareSweep (e, y' l) = (y l, d)) (hy : Function.update y' l (y l) = y) :
    sweepMap l (l.castSucc.insertNth e y') = l.succ.insertNth d y := by
  rw [sweepMap, cubeOnSquare_apply, Fin.insertNth_apply_same, Fin.insertNth_castSucc_apply_succ, h,
    Fin.update_insertNth, Fin.update_insertNth_castSucc]
  conv_rhs => rw [← hy, Fin.insertNth_update, Fin.succAbove_succ_self]

/-- Where the sweep runs along the face `z l = d`, it is the inclusion of that face. -/
private lemma sweepMap_insertNth_eq_castSucc {l : Fin m} {e d : I} {y y' : I^Fin m}
    (h : squareSweep (e, y' l) = (d, y l)) (hy : Function.update y' l (y l) = y) :
    sweepMap l (l.castSucc.insertNth e y') = l.castSucc.insertNth d y := by
  rw [sweepMap, cubeOnSquare_apply, Fin.insertNth_apply_same, Fin.insertNth_castSucc_apply_succ, h,
    Fin.update_insertNth]
  conv_rhs => rw [← hy, Fin.insertNth_update, Fin.succAbove_castSucc_self]

/-! The four halves of the two faces of a swept cube in the coordinate `l`. -/

private lemma face_zero_comp_sweepMap_leftHalf (l : Fin m) :
    (face l.castSucc 0 (c.comp (sweepMap l))).comp (cubeLeftHalf l) = face l.succ 0 c := by
  ext y
  simp only [ContinuousMap.comp_apply, face_apply]
  rw [sweepMap_insertNth_eq_succ
    (squareSweep_apply_zero_left_of_half (coe_cubeLeftHalf_apply_self l y))
    (update_cubeLeftHalf_self l y)]

private lemma face_zero_comp_sweepMap_rightHalf (l : Fin m) :
    (face l.castSucc 0 (c.comp (sweepMap l))).comp (cubeRightHalf l) = face l.castSucc 1 c := by
  ext y
  simp only [ContinuousMap.comp_apply, face_apply]
  rw [sweepMap_insertNth_eq_castSucc
    (squareSweep_apply_zero_left_of_half_add (coe_cubeRightHalf_apply_self l y))
    (update_cubeRightHalf_self l y)]

private lemma face_one_comp_sweepMap_leftHalf (l : Fin m) :
    (face l.castSucc 1 (c.comp (sweepMap l))).comp (cubeLeftHalf l) = face l.castSucc 0 c := by
  ext y
  simp only [ContinuousMap.comp_apply, face_apply]
  rw [sweepMap_insertNth_eq_castSucc
    (squareSweep_apply_one_left_of_half (coe_cubeLeftHalf_apply_self l y))
    (update_cubeLeftHalf_self l y)]

private lemma face_one_comp_sweepMap_rightHalf (l : Fin m) :
    (face l.castSucc 1 (c.comp (sweepMap l))).comp (cubeRightHalf l) = face l.succ 1 c := by
  ext y
  simp only [ContinuousMap.comp_apply, face_apply]
  rw [sweepMap_insertNth_eq_succ
    (squareSweep_apply_one_left_of_half_add (coe_cubeRightHalf_apply_self l y))
    (update_cubeRightHalf_self l y)]

/-- The two faces of a swept cube in the coordinate `l` send the wall halfway along the coordinate
`l + 1`, where the sweep passes a corner of the square, to `B`. -/
private lemma EdgesMapTo.face_comp_sweepMap_mem (hc : EdgesMapTo B c) {l : Fin m} {t : I}
    (ht : t = 0 ∨ t = 1) {y : I^Fin m} (hy : (y l : ℝ) = 1 / 2) :
    face l.castSucc t (c.comp (sweepMap l)) y ∈ B := by
  have hy' : (y l : ℝ) = (1 : I) / 2 := by simpa using hy
  have hl : (l.castSucc.insertNth t y : I^Fin (m + 1)) l.succ = y l :=
    Fin.insertNth_castSucc_apply_succ l t y
  rw [face_apply, ContinuousMap.comp_apply]
  rcases ht with rfl | rfl <;> refine hc l.castSucc_lt_succ.ne ?_ ?_ <;>
    simp [sweepMap, cubeOnSquare_apply_left l.castSucc_lt_succ.ne, hl,
      squareSweep_apply_zero_left_of_half hy', squareSweep_apply_one_left_of_half hy']

end Sweep

/-! ### The alternating sum of the classes of the faces -/

section FaceSum

/-- The signed classes of the two faces of a cube in the coordinate `j`. -/
private def relFaceTerm (b : B) (c : SingularCube Y (n + 3)) (j : Fin (n + 3)) :
    Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩ ⧸
      actionSubgroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩) :=
  (-1 : ℤ) ^ (j : ℕ) • (Additive.ofMul (relClass b (face j 0 c)) -
    Additive.ofMul (relClass b (face j 1 c)))

variable {c : SingularCube Y (n + 3)}

/-- The faces in a coordinate at whose ends the cube has values in `B` do not contribute. -/
private lemma relFaceTerm_eq_zero {j : Fin (n + 3)}
    (h : ∀ z, (z j = 0 ∨ z j = 1) → c z ∈ B) : relFaceTerm b c j = 0 := by
  have hr (t : I) (ht : t = 0 ∨ t = 1) : relClass b (face j t c) = 1 :=
    relClass_eq_one_of_range_subset <| range_subset_iff.2 fun y ↦ by
      rw [face_apply]
      exact h _ (by simpa using ht)
  rw [relFaceTerm, hr 0 (.inl rfl), hr 1 (.inr rfl), sub_self, smul_zero]

/-- Sweeping two adjacent coordinates negates the alternating sum of the classes of the faces. -/
private lemma sum_relFaceTerm_comp_sweepMap (hc : EdgesMapTo B c) (l : Fin (n + 2)) :
    ∑ j, relFaceTerm b (c.comp (sweepMap l)) j = -∑ j, relFaceTerm b c j := by
  have hf' := edgesMapTo_iff.1 (hc.comp_sweepMap l)
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib,
    Fintype.sum_eq_add l.castSucc l.succ l.castSucc_lt_succ.ne]
  · rw [relFaceTerm_eq_zero (j := l.succ) fun z hz ↦ hc.comp_sweepMap_mem hz]
    simp only [relFaceTerm]
    rw [relClass_eq_mul (hf' l.castSucc 0 (.inl rfl)) l fun y hy ↦
        hc.face_comp_sweepMap_mem (.inl rfl) hy,
      relClass_eq_mul (hf' l.castSucc 1 (.inr rfl)) l fun y hy ↦
        hc.face_comp_sweepMap_mem (.inr rfl) hy,
      face_zero_comp_sweepMap_leftHalf, face_zero_comp_sweepMap_rightHalf,
      face_one_comp_sweepMap_leftHalf, face_one_comp_sweepMap_rightHalf]
    simp only [ofMul_mul, Fin.val_succ, Fin.val_castSucc, pow_succ]
    module
  · rintro j ⟨hj, hj'⟩
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj.symm
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hj'.symm
    have hii' : i ≠ i' := by
      rintro rfl
      exact l.castSucc_lt_succ.ne (hi.symm.trans hi')
    simp only [relFaceTerm, face_comp_sweepMap_of_ne hi hi',
      relClass_comp_cubeOnSquare_squareSweep _ hii', ofMul_inv]
    module

/-- If the faces of a cube in every coordinate but the first lie in `B`, then the cube is a
homotopy through maps of pairs between its two faces in the first coordinate. -/
private lemma relClass_face_zero_eq (hc : ∀ z (j : Fin (n + 3)), j ≠ 0 → (z j = 0 ∨ z j = 1) →
    c z ∈ B) : relClass b (face 0 0 c) = relClass b (face 0 1 c) :=
  relClass_congr ⟨{
    toFun := fun p ↦ c (Fin.insertNth 0 p.1 p.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun y ↦ (face_apply 0 0 c y).symm
    map_one_left := fun y ↦ (face_apply 0 1 c y).symm
    prop' := fun t y ⟨l, hl⟩ ↦ hc _ l.succ (Fin.succ_ne_zero l) (by simpa using hl) }⟩

/-- The alternating sum vanishes when the faces in every coordinate after the `k`-th go to `B`:
induction on `k`, sweeping the coordinates `k - 1` and `k`. -/
private lemma sum_relFaceTerm_eq_zero_aux (k : ℕ) (c : SingularCube Y (n + 3))
    (hc : EdgesMapTo B c)
    (h : ∀ z (j : Fin (n + 3)), k < (j : ℕ) → (z j = 0 ∨ z j = 1) → c z ∈ B) :
    ∑ j, relFaceTerm b c j = 0 := by
  induction k generalizing c with
  | zero =>
    have h' z (j : Fin (n + 3)) (hj : j ≠ 0) := h z j (Nat.pos_of_ne_zero (Fin.val_ne_iff.2 hj))
    rw [Fintype.sum_eq_single 0 fun j hj ↦ relFaceTerm_eq_zero fun z ↦ h' z j hj, relFaceTerm,
      relClass_face_zero_eq h', sub_self, smul_zero]
  | succ k ih =>
    by_cases hk : k < n + 2
    swap
    · exact ih c hc fun z j hj ↦ absurd j.isLt (by omega)
    let l : Fin (n + 2) := ⟨k, hk⟩
    rw [← neg_eq_zero, ← sum_relFaceTerm_comp_sweepMap hc l]
    refine ih _ (hc.comp_sweepMap l) fun z j hj hz ↦ ?_
    rcases (show (j : ℕ) = k + 1 ∨ k + 1 < j by omega) with hj' | hj'
    · obtain rfl : j = l.succ := Fin.ext hj'
      exact hc.comp_sweepMap_mem hz
    · refine h _ j hj' ?_
      rwa [sweepMap_apply_of_ne (Fin.ne_of_val_ne (by simp [l]; omega))
        (Fin.ne_of_val_ne (by simp [l]; omega))]

end FaceSum

end SingularCube

namespace NormalizedCubicalChain

open SingularCube

/-- The homomorphism from the normalized integral cubical `(n + 2)`-chains of `Y` to the quotient
of `π_{n+2}(Y, B, b)` by the action of `π₁(B, b)` that sends a cube to its class
`TauCeti.SingularCube.relClass`. Cubes that are not homotopic, through cubes with boundary in `B`,
to a relative cube at `b` are sent to zero; for instance those whose boundary does not go to `B`, or
goes to another path component of `B`. -/
def relClassHom (b : B) (n : ℕ) :
    NormalizedCubicalChain Y ℤ (n + 2) →ₗ[ℤ]
      Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩ ⧸
        actionSubgroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩) :=
  desc (fun c ↦ Additive.ofMul (relClass b c)) fun c hc ↦ by
    rw [relClass_eq_one_of_isDegenerate hc, ofMul_one]

@[simp]
theorem relClassHom_ofCube (c : SingularCube Y (n + 2)) :
    relClassHom b n (ofCube Y ℤ c) = Additive.ofMul (relClass b c) :=
  desc_ofCube _ _ c

/-- **The face relation.** If all faces of an `(n + 3)`-cube have boundary in `B`, then the
alternating sum of their classes vanishes in the quotient of `π_{n+2}(Y, B, b)` by the action of
`π₁(B, b)`. -/
theorem relClassHom_boundary_ofCube {c : SingularCube Y (n + 3)}
    (hc : ∀ (j : Fin (n + 3)) (t : I), (t = 0 ∨ t = 1) →
      MapsTo (face j t c) (Cube.boundary (Fin (n + 2))) B) :
    relClassHom b n (boundary Y ℤ (n + 2) (ofCube Y ℤ c)) = 0 := by
  have h := congrArg Neg.neg (sum_relFaceTerm_eq_zero_aux (b := b) (n + 2) c (edgesMapTo_iff.2 hc)
    fun _ j hj ↦ absurd j.isLt (by omega))
  simp only [relFaceTerm, ← Finset.sum_neg_distrib, ← smul_neg, neg_sub, neg_zero] at h
  rw [boundary_ofCube, map_sum]
  simpa only [map_zsmul, map_sub, relClassHom_ofCube] using h

/-- Chains pushed forward along a map with values in `B` have trivial class. -/
theorem relClassHom_map_eq_zero_of_range_subset {X : Type*} [TopologicalSpace X]
    (f : C(X, Y)) (hf : range f ⊆ B) (g : NormalizedCubicalChain X ℤ (n + 2)) :
    relClassHom b n (map ℤ f (n + 2) g) = 0 := by
  induction g using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add g g' h h' => simp [h, h']
  | smul r g h => simp [h]
  | ofCube c =>
    rw [map_ofCube, relClassHom_ofCube,
      relClass_eq_one_of_range_subset (range_subset_iff.2 fun y ↦ hf ⟨c y, rfl⟩), ofMul_one]

end NormalizedCubicalChain

end TauCeti
