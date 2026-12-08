/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.SuccPred.Int
public import TauCeti.LowDimTopology.Plumbing.BlowUp
public import TauCeti.LowDimTopology.Plumbing.Cube.Boundary
public import TauCeti.LowDimTopology.Plumbing.Cube.Option

/-!
# The cubical projection of a vertex blow-up and its homotopy inverse

The lattice of the blow-up of a plumbing graph at a vertex `v` is `Option V → ℤ`, the new vertex
being `none`, and its cubes are the plumbing cubes on `Option V`. Forgetting the coordinate at
`none` projects this cube complex onto the cube complex of `V → ℤ`. This file builds that
projection and a homotopy inverse of it on cubical chains over `𝔽₂`; with the weight bounds of
`TauCeti.LowDimTopology.Plumbing.BlowUp.Invariance` they become the homotopy equivalences of
sublevel sets in Némethi's proof of blow-up invariance.

**The projection** (`TauCeti.PlumbingCube.dropNoneChain`) sends a cube without the direction `none`
to its projection `TauCeti.PlumbingCube.dropNone`, and kills the cubes spanning the direction
`none`, which project to lower-dimensional cubes. It is a cubical chain map
(`TauCeti.PlumbingCube.dropNoneChain_comp_cubicalBoundary`): the two faces of a cube in the
direction `none` have the same projection, and cancel over `𝔽₂`.

**The section** (`TauCeti.PlumbingCube.blowUpSection v c`) lifts a lattice point `x` of `V → ℤ` to
the point `φ(x, c)` with the coordinate `x v + c` at `none` (`φ` is
`TauCeti.PlumbingGraph.blowUpVertexEquiv`). A cube `(x, I)` with `v ∉ I` lifts to the cube
`(φ(x, c), I)`. If `v ∈ I` the lifted vertices are not the vertices of a cube, since the coordinate
at `none` follows the coordinate at `v`; there the edge from `x` to `x + E_v` lifts to the path
going first along `E_v` and then along `E_none`, and the cube `(x, I)` lifts to the sum of
`(φ(x, c), I)` and the cube `(φ(x, c) + E_v, I - v + none)`. This is a cubical chain map
(`TauCeti.PlumbingCube.blowUpSection_comp_cubicalBoundary`) and a right inverse of the projection
(`TauCeti.PlumbingCube.dropNoneChain_comp_blowUpSection`).

**The homotopy** (`TauCeti.PlumbingCube.blowUpHomotopy v c`) sends a cube `C = (y, J)` without the
direction `none` to the strip of cubes `(y[none ↦ j], J + none)` for the integers `j` between the
section level `y v + c` and `y none`, and kills the other cubes. It contracts each fibre of the
projection onto the section:
`∂ H + H ∂ = id + σ π`
(`TauCeti.PlumbingCube.cubicalBoundary_blowUpHomotopy_add_blowUpHomotopy_cubicalBoundary`), the
cubical form of the statement that the projection is a homotopy equivalence. Both the section and
the homotopy depend on the integer `c`, which the weight bounds fix in terms of the value of the
characteristic covector on the exceptional class.

## Main definitions

* `TauCeti.PlumbingCube.dropNoneChain`: the cubical projection forgetting the coordinate `none`.
* `TauCeti.PlumbingCube.blowUpSection`: its cubical section through the level `x v + c`.
* `TauCeti.PlumbingCube.blowUpHomotopy`: the homotopy between the identity and section after
  projection.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), Proposition 3.4.2 (blow-up invariance, by
  projection in the direction of the exceptional class).
-/

public section

namespace TauCeti

namespace PlumbingCube

variable {V : Type*} [DecidableEq V]

/-! ### Sums over integer segments in characteristic two -/

section Segment

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

-- Moving the right end of a segment by one changes the sum over it by the term at that end.
private theorem sum_Ico_add_sum_Ico_add_one (g : ℤ → M) (a b : ℤ) :
    ∑ j ∈ Finset.Ico (min a b) (max a b), g j +
        ∑ j ∈ Finset.Ico (min a (b + 1)) (max a (b + 1)), g j = g b := by
  rcases le_or_gt a b with h | h
  · rw [min_eq_left h, max_eq_right h, min_eq_left (by omega), max_eq_right (by omega),
      ← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert Finset.right_notMem_Ico,
      add_left_comm, ZModModule.add_self, add_zero]
  · rw [min_eq_right h.le, max_eq_left h.le, min_eq_right (by omega : b + 1 ≤ a),
      max_eq_left (by omega : b + 1 ≤ a), ← Finset.insert_Ico_add_one_left_eq_Ico h,
      Finset.sum_insert (by simp), add_assoc, ZModModule.add_self, add_zero]

-- Moving the left end of a segment by one changes the sum over it by the term at that end.
private theorem sum_Ico_add_sum_Ico_add_one_left (g : ℤ → M) (a b : ℤ) :
    ∑ j ∈ Finset.Ico (min a b) (max a b), g j +
        ∑ j ∈ Finset.Ico (min (a + 1) b) (max (a + 1) b), g j = g a := by
  rw [min_comm a, max_comm a, min_comm (a + 1), max_comm (a + 1)]
  exact sum_Ico_add_sum_Ico_add_one g b a

-- Telescoping over a segment in characteristic two.
private theorem sum_Ico_add_add_one_of_le (g : ℤ → M) {a b : ℤ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (g j + g (j + 1)) = g a + g b := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  induction n with
  | zero => simp [ZModModule.add_self]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Ico_right_eq_Ico_add_one (by omega),
      Finset.sum_insert Finset.right_notMem_Ico, ih (by omega), add_comm,
      ZModModule.add_add_add_cancel]

-- Telescoping over the segment between two integers, in characteristic two.
private theorem sum_Ico_add_add_one (g : ℤ → M) (a b : ℤ) :
    ∑ j ∈ Finset.Ico (min a b) (max a b), (g j + g (j + 1)) = g a + g b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, sum_Ico_add_add_one_of_le g h]
  · rw [min_eq_right h, max_eq_left h, sum_Ico_add_add_one_of_le g h, add_comm]

end Segment

/-! ### The projection -/

-- The projection of a single cube: zero if it spans the direction `none`, its projection
-- otherwise.
private noncomputable def dropNoneCube (C : PlumbingCube (Option V)) : PlumbingCube V →₀ ZMod 2 :=
  if none ∈ C.directions then 0 else Finsupp.single C.dropNone 1

variable (V) in
/-- The **cubical projection** forgetting the coordinate `none`: it sends a cube without the
direction `none` to its projection `TauCeti.PlumbingCube.dropNone`, and a cube spanning the
direction `none`, whose projection has lower dimension, to zero. -/
noncomputable def dropNoneChain :
    (PlumbingCube (Option V) →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube V →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) dropNoneCube

/-- The projection of a cube without the direction `none` is its projected cube. -/
@[simp]
theorem dropNoneChain_single_of_none_notMem {C : PlumbingCube (Option V)}
    (h : none ∉ C.directions) (a : ZMod 2) :
    dropNoneChain V (Finsupp.single C a) = Finsupp.single C.dropNone a := by
  simp [dropNoneChain, dropNoneCube, h]

/-- The projection of a cube spanning the direction `none` vanishes. -/
@[simp]
theorem dropNoneChain_single_of_none_mem {C : PlumbingCube (Option V)}
    (h : none ∈ C.directions) (a : ZMod 2) :
    dropNoneChain V (Finsupp.single C a) = 0 := by
  simp [dropNoneChain, dropNoneCube, h]

omit [DecidableEq V] in
-- The projection of a cube given by its base point and directions.
private theorem dropNone_mk (x : Option V → ℤ) (S : Finset (Option V)) :
    dropNone ⟨x, S⟩ = ⟨fun w => x (some w), S.eraseNone⟩ :=
  PlumbingCube.ext (funext fun _ => dropNone_base _ _) (dropNone_directions _)

-- Erasing an old direction commutes with forgetting `none`.
private theorem eraseNone_erase_some (S : Finset (Option V)) (w : V) :
    (S.erase (some w)).eraseNone = S.eraseNone.erase w := by
  ext u
  simp

-- Translating along an old direction commutes with forgetting `none`.
private theorem comp_some_add_single_some (x : Option V → ℤ) (w : V) :
    (fun u => (x + Pi.single (some w) 1 : Option V → ℤ) (some u)) =
      (fun u => x (some u)) + Pi.single w 1 := by
  funext u
  simp [Pi.single_apply]

/-- **The projection is a cubical chain map.** The two faces of a cube in the direction `none`
have the same projection and cancel over `𝔽₂`; the faces in the other directions project to the
faces of the projected cube. -/
theorem dropNoneChain_comp_cubicalBoundary :
    dropNoneChain V ∘ₗ cubicalBoundary (Option V) = cubicalBoundary V ∘ₗ dropNoneChain V := by
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  obtain ⟨y, J⟩ := C
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cubicalBoundary_single, one_smul,
    faceSum_eq_sum, map_sum, map_add]
  by_cases h : none ∈ J
  · rw [dropNoneChain_single_of_none_mem h, map_zero, ← Finset.add_sum_erase _ _ h,
      Finset.sum_eq_zero fun a ha => ?_, add_zero]
    · rw [dropNoneChain_single_of_none_notMem (by simp), dropNoneChain_single_of_none_notMem
        (by simp), dropNone_mk, dropNone_mk]
      simp [ZModModule.add_self]
    · have ha' : a ≠ none := (Finset.mem_erase.mp ha).1
      rw [dropNoneChain_single_of_none_mem (Finset.mem_erase.mpr ⟨ha'.symm, h⟩),
        dropNoneChain_single_of_none_mem (Finset.mem_erase.mpr ⟨ha'.symm, h⟩), add_zero]
  · rw [dropNoneChain_single_of_none_notMem h, cubicalBoundary_single, one_smul, faceSum_eq_sum]
    have hJ : J.eraseNone.map Function.Embedding.some = J := by
      rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem h]
    refine (Finset.sum_congr hJ.symm fun _ _ => rfl).trans ?_
    rw [Finset.sum_map, dropNone_directions]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw : none ∉ J.erase (some w) := fun hn => h (Finset.mem_of_mem_erase hn)
    rw [Function.Embedding.some_apply, dropNoneChain_single_of_none_notMem hw,
      dropNoneChain_single_of_none_notMem hw, dropNone_mk, dropNone_mk, dropNone_mk,
      eraseNone_erase_some, comp_some_add_single_some]

/-- The projection preserves the dimension of cubes. -/
theorem dimension_of_mem_support_dropNoneChain_single {C : PlumbingCube (Option V)}
    {D : PlumbingCube V} (hD : D ∈ (dropNoneChain V (Finsupp.single C 1)).support) :
    D.dimension = C.dimension + 0 := by
  by_cases h : none ∈ C.directions
  · simp [dropNoneChain_single_of_none_mem h] at hD
  · rw [dropNoneChain_single_of_none_notMem h] at hD
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hD), add_zero,
      dimension_dropNone_of_none_notMem C h]

/-! ### The section -/

open PlumbingGraph (blowUpVertexEquiv)

-- The section of a single cube.
private noncomputable def blowUpSectionCube (v : V) (c : ℤ) (D : PlumbingCube V) :
    PlumbingCube (Option V) →₀ ZMod 2 :=
  Finsupp.single ⟨blowUpVertexEquiv v (D.base, c), D.directions.map Function.Embedding.some⟩ 1 +
    if v ∈ D.directions then
      Finsupp.single ⟨blowUpVertexEquiv v (D.base, c) + Pi.single (some v) 1,
        Finset.insertNone (D.directions.erase v)⟩ 1
    else 0

/-- The **cubical section** of the projection through the level `x v + c`. A cube `(x, I)` goes to
the cube `(φ(x, c), I)`, where `φ(x, c)` is `x` with the coordinate `x v + c` at `none`; if `v ∈ I`,
the cube `(φ(x, c) + E_v, I - v + none)` is added, so that the edge from `x` to `x + E_v` lifts to
the path from `φ(x, c)` along `E_v` and then along `E_none` to `φ(x + E_v, c)`. -/
noncomputable def blowUpSection (v : V) (c : ℤ) :
    (PlumbingCube V →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (blowUpSectionCube v c)

/-- The section of a single cube. -/
theorem blowUpSection_single (v : V) (c : ℤ) (D : PlumbingCube V) :
    blowUpSection v c (Finsupp.single D 1) =
      Finsupp.single ⟨blowUpVertexEquiv v (D.base, c), D.directions.map Function.Embedding.some⟩ 1 +
        if v ∈ D.directions then
          Finsupp.single ⟨blowUpVertexEquiv v (D.base, c) + Pi.single (some v) 1,
            Finset.insertNone (D.directions.erase v)⟩ 1
        else 0 := by
  rw [blowUpSection, Finsupp.linearCombination_single, one_smul, blowUpSectionCube]

/-- **The section is a right inverse of the projection.** -/
theorem dropNoneChain_comp_blowUpSection (v : V) (c : ℤ) :
    dropNoneChain V ∘ₗ blowUpSection v c = LinearMap.id := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, blowUpSection_single,
    map_add]
  rw [dropNoneChain_single_of_none_notMem (by simp), dropNone_mk, Finset.eraseNone_map_some]
  split_ifs
  · rw [dropNoneChain_single_of_none_mem (by simp), add_zero]
    congr
    funext w
    simp
  · rw [map_zero, add_zero]
    congr
    funext w
    simp

/-- The section preserves the dimension of cubes. -/
theorem dimension_of_mem_support_blowUpSection_single (v : V) (c : ℤ) {D : PlumbingCube V}
    {E : PlumbingCube (Option V)} (hE : E ∈ (blowUpSection v c (Finsupp.single D 1)).support) :
    E.dimension = D.dimension + 0 := by
  classical
  rw [blowUpSection_single] at hE
  rcases Finset.mem_union.mp (Finsupp.support_add hE) with hE | hE
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hE)]
    simp
  · split_ifs at hE with hv
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hE)]
      simp [Finset.card_erase_of_mem hv, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hv⟩)]
    · simp at hE

-- The lift of a translate along an old direction other than `v`.
private theorem blowUpVertexEquiv_add_single_of_ne {v w : V} (h : w ≠ v) (x : V → ℤ) (c : ℤ) :
    blowUpVertexEquiv v (x + Pi.single w 1, c) =
      blowUpVertexEquiv v (x, c) + Pi.single (some w) 1 := by
  funext a
  cases a with
  | none => simp [Ne.symm h]
  | some u => simp [Pi.single_apply]

-- The lift of a translate along `v` moves along both `v` and `none`.
private theorem blowUpVertexEquiv_add_single_self (v : V) (x : V → ℤ) (c : ℤ) :
    blowUpVertexEquiv v (x + Pi.single v 1, c) =
      blowUpVertexEquiv v (x, c) + Pi.single (some v) 1 + Pi.single none 1 := by
  funext a
  cases a with
  | none => simp; ring
  | some u => simp [Pi.single_apply]

-- Erasing an old direction from a lifted direction set.
private theorem insertNone_erase_some (S : Finset V) (w : V) :
    (Finset.insertNone S).erase (some w) = Finset.insertNone (S.erase w) := by
  ext (_ | u) <;> simp

-- Lifting the old directions of a direction set with `v` erased, and adding `none`.
private theorem insertNone_erase_eraseNone (S : Finset (Option V)) (v : V) :
    Finset.insertNone (S.eraseNone.erase v) = insert none (S.erase (some v)) := by
  ext (_ | u) <;> simp

-- Erasing a lifted direction from a lifted direction set.
private theorem map_some_erase_some (S : Finset V) (w : V) :
    (S.map Function.Embedding.some).erase (some w) = (S.erase w).map Function.Embedding.some :=
  (Finset.map_erase _ _ _).symm

-- Erasing the new direction from a lifted direction set.
private theorem insertNone_erase_none (S : Finset V) :
    (Finset.insertNone S).erase none = S.map Function.Embedding.some := by
  ext (_ | u) <;> simp

/-- **The section is a cubical chain map.** -/
theorem blowUpSection_comp_cubicalBoundary (v : V) (c : ℤ) :
    blowUpSection v c ∘ₗ cubicalBoundary V = cubicalBoundary (Option V) ∘ₗ blowUpSection v c := by
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  obtain ⟨x, I⟩ := D
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cubicalBoundary_single, one_smul,
    faceSum_eq_sum, map_sum, map_add, blowUpSection_single]
  set φ := blowUpVertexEquiv v (x, c)
  rw [Finset.sum_map]
  simp only [Function.Embedding.some_apply, map_some_erase_some]
  by_cases hv : v ∈ I
  · simp only [hv, ↓reduceIte, cubicalBoundary_single, one_smul, faceSum_eq_sum,
      Finset.sum_insertNone, insertNone_erase_none, insertNone_erase_some]
    rw [← Finset.add_sum_erase I _ hv, ← Finset.add_sum_erase I _ hv]
    conv_rhs => rw [add_add_add_comm, ZModModule.add_add_add_cancel, ← Finset.sum_add_distrib]
    congr 1
    · simp [blowUpVertexEquiv_add_single_self, φ]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hwv : w ≠ v := Finset.ne_of_mem_erase hw
      have hvw : v ∈ I.erase w := Finset.mem_erase.mpr ⟨hwv.symm, hv⟩
      simp only [hvw, ↓reduceIte, blowUpVertexEquiv_add_single_of_ne hwv, Finset.erase_right_comm,
        add_right_comm _ (Pi.single (some v) (1 : ℤ) : Option V → ℤ), φ]
      abel
  · simp only [Finset.mem_erase, hv, and_false, ↓reduceIte, add_zero, map_zero]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [blowUpVertexEquiv_add_single_of_ne (ne_of_mem_of_not_mem hw hv)]

/-! ### The homotopy -/

-- The homotopy on a single cube.
private noncomputable def blowUpHomotopyCube (v : V) (c : ℤ) (C : PlumbingCube (Option V)) :
    PlumbingCube (Option V) →₀ ZMod 2 :=
  if none ∈ C.directions then 0 else
    ∑ j ∈ Finset.Ico (min (C.base (some v) + c) (C.base none))
        (max (C.base (some v) + c) (C.base none)),
      Finsupp.single ⟨Function.update C.base none j, insert none C.directions⟩ 1

/-- The **cubical homotopy** contracting the fibres of the projection onto the section through the
level `x v + c`. A cube `(y, J)` without the direction `none` goes to the strip of the cubes
`(y[none ↦ j], J + none)` for the integers `j` from the section level `y v + c` to `y none`
(either way round); a cube spanning the direction `none` goes to zero. -/
noncomputable def blowUpHomotopy (v : V) (c : ℤ) :
    (PlumbingCube (Option V) →₀ ZMod 2) →ₗ[ZMod 2] PlumbingCube (Option V) →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (blowUpHomotopyCube v c)

/-- The homotopy of a cube without the direction `none` is the strip of cubes between the section
level and the cube. -/
theorem blowUpHomotopy_single_of_none_notMem (v : V) (c : ℤ) {C : PlumbingCube (Option V)}
    (h : none ∉ C.directions) :
    blowUpHomotopy v c (Finsupp.single C 1) =
      ∑ j ∈ Finset.Ico (min (C.base (some v) + c) (C.base none))
          (max (C.base (some v) + c) (C.base none)),
        Finsupp.single ⟨Function.update C.base none j, insert none C.directions⟩ 1 := by
  simp [blowUpHomotopy, blowUpHomotopyCube, h]

/-- The homotopy vanishes on a cube spanning the direction `none`. -/
theorem blowUpHomotopy_single_of_none_mem (v : V) (c : ℤ) {C : PlumbingCube (Option V)}
    (h : none ∈ C.directions) : blowUpHomotopy v c (Finsupp.single C 1) = 0 := by
  simp [blowUpHomotopy, blowUpHomotopyCube, h]

/-- The homotopy raises the dimension of cubes by one. -/
theorem dimension_of_mem_support_blowUpHomotopy_single (v : V) (c : ℤ)
    {C D : PlumbingCube (Option V)} (hD : D ∈ (blowUpHomotopy v c (Finsupp.single C 1)).support) :
    D.dimension = C.dimension + 1 := by
  by_cases h : none ∈ C.directions
  · simp [blowUpHomotopy_single_of_none_mem v c h] at hD
  · rw [blowUpHomotopy_single_of_none_notMem v c h] at hD
    obtain ⟨j, _, hj⟩ := Finsupp.mem_support_finsetSum D hD
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]
    exact Finset.card_insert_of_notMem h

-- Translating along `none` does not change the points of the fibre over the same old point.
private theorem update_add_single_none (y : Option V → ℤ) (j : ℤ) :
    Function.update (y + Pi.single none 1) none j = Function.update y none j := by
  funext a
  cases a <;> simp

-- Moving up the fibre by one.
private theorem update_none_add_single_none (y : Option V → ℤ) (j : ℤ) :
    Function.update y none j + Pi.single none 1 = Function.update y none (j + 1) := by
  funext a
  cases a <;> simp

-- Translating along an old direction commutes with moving in the fibre.
private theorem update_add_single_some (y : Option V → ℤ) (w : V) (j : ℤ) :
    Function.update (y + Pi.single (some w) 1) none j =
      Function.update y none j + Pi.single (some w) 1 := by
  funext a
  cases a <;> simp [Pi.single_apply]

-- The section point over the projection of `y` is `y` moved to the section level in its fibre.
private theorem blowUpVertexEquiv_comp_some (v : V) (y : Option V → ℤ) (c : ℤ) :
    blowUpVertexEquiv v (fun w => y (some w), c) = Function.update y none (y (some v) + c) := by
  funext a
  cases a <;> simp

-- The faces in an old direction `a` of the strip of a cube `(y, J)`, added to the strips of the
-- faces of `(y, J)` in that direction, leave only the cube at the section level when `a = v`.
private theorem sum_faces_add_blowUpHomotopy_faces (v : V) (c : ℤ) {y : Option V → ℤ}
    {J : Finset (Option V)} (h : none ∉ J) {a : Option V} (ha : a ∈ J) :
    ∑ j ∈ Finset.Ico (min (y (some v) + c) (y none)) (max (y (some v) + c) (y none)),
        (Finsupp.single ⟨Function.update y none j, (insert none J).erase a⟩ 1 +
          Finsupp.single ⟨Function.update y none j + Pi.single a 1, (insert none J).erase a⟩ 1) +
      (blowUpHomotopy v c (Finsupp.single ⟨y, J.erase a⟩ 1) +
        blowUpHomotopy v c (Finsupp.single ⟨y + Pi.single a 1, J.erase a⟩ 1)) =
      if a = some v then
        Finsupp.single ⟨Function.update y none (y (some v) + c) + Pi.single (some v) 1,
          insert none (J.erase (some v))⟩ 1
      else 0 := by
  obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.mp (ne_of_mem_of_not_mem ha h)
  have hw : none ∉ J.erase (some w) := fun hn => h (Finset.mem_of_mem_erase hn)
  rw [blowUpHomotopy_single_of_none_notMem v c hw, blowUpHomotopy_single_of_none_notMem v c hw,
    Finset.erase_insert_of_ne (Option.some_ne_none w).symm, Finset.sum_add_distrib]
  simp only [update_add_single_some]
  simp only [Pi.add_apply, Pi.single_apply, Option.some_inj, reduceCtorEq, ite_false, add_zero]
  rw [add_add_add_comm, ZModModule.add_self, zero_add]
  by_cases hwv : w = v
  · subst hwv
    simp only [↓reduceIte, add_right_comm _ (1 : ℤ) c]
    exact sum_Ico_add_sum_Ico_add_one_left (fun j => Finsupp.single
      (⟨Function.update y none j + Pi.single (some w) 1, insert none (J.erase (some w))⟩ :
        PlumbingCube (Option V)) (1 : ZMod 2)) _ _
  · simp only [hwv, Ne.symm hwv, ↓reduceIte, add_zero, ZModModule.add_self]

/-- **The homotopy contracts the fibres of the projection onto the section:**
`∂ H + H ∂ = id + σ π` over `𝔽₂`. -/
theorem cubicalBoundary_blowUpHomotopy_add_blowUpHomotopy_cubicalBoundary (v : V) (c : ℤ)
    (x : PlumbingCube (Option V) →₀ ZMod 2) :
    cubicalBoundary (Option V) (blowUpHomotopy v c x) +
        blowUpHomotopy v c (cubicalBoundary (Option V) x) =
      x + blowUpSection v c (dropNoneChain V x) := by
  suffices h : cubicalBoundary (Option V) ∘ₗ blowUpHomotopy v c +
      blowUpHomotopy v c ∘ₗ cubicalBoundary (Option V) =
        LinearMap.id + blowUpSection v c ∘ₗ dropNoneChain V from LinearMap.congr_fun h x
  refine Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_
  obtain ⟨y, J⟩ := C
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
    cubicalBoundary_single, one_smul]
  by_cases h : none ∈ J
  · rw [blowUpHomotopy_single_of_none_mem v c h, map_zero, zero_add,
      dropNoneChain_single_of_none_mem h, map_zero, add_zero, faceSum_eq_sum, map_sum,
      ← Finset.add_sum_erase _ _ h, Finset.sum_eq_zero fun a ha => ?_, add_zero]
    · rw [map_add, blowUpHomotopy_single_of_none_notMem v c (Finset.notMem_erase none J),
        blowUpHomotopy_single_of_none_notMem v c (Finset.notMem_erase none J)]
      simp only [Pi.add_apply, Pi.single_eq_same, update_add_single_none, Finset.insert_erase h]
      simp only [Pi.single_apply, reduceCtorEq, ite_false, add_zero]
      rw [sum_Ico_add_sum_Ico_add_one (fun j => Finsupp.single
        (⟨Function.update y none j, J⟩ : PlumbingCube (Option V)) (1 : ZMod 2)),
        Function.update_eq_self]
    · have hn : none ∈ J.erase a := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1.symm, h⟩
      rw [map_add, blowUpHomotopy_single_of_none_mem v c hn,
        blowUpHomotopy_single_of_none_mem v c hn, add_zero]
  · rw [blowUpHomotopy_single_of_none_notMem v c h, map_sum, dropNoneChain_single_of_none_notMem h,
      blowUpSection_single, dropNone_mk]
    simp only [cubicalBoundary_single, one_smul, faceSum_eq_sum, Finset.sum_insert h,
      Finset.erase_insert h, update_none_add_single_none]
    rw [Finset.sum_add_distrib, sum_Ico_add_add_one (fun j => Finsupp.single
        (⟨Function.update y none j, J⟩ : PlumbingCube (Option V)) (1 : ZMod 2)),
      Function.update_eq_self, Finset.sum_comm, map_sum, add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun a ha => by
        rw [map_add, sum_faces_add_blowUpHomotopy_faces v c h ha], Finset.sum_ite_eq',
      blowUpVertexEquiv_comp_some, Finset.map_some_eraseNone, Finset.erase_eq_of_notMem h]
    simp only [Finset.mem_eraseNone, insertNone_erase_eraseNone]
    abel

end PlumbingCube

end TauCeti
