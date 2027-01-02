/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Opening.Basic
public import TauCeti.Dynamics.Ergodic.InducedMap.NextVisit
import Mathlib.Data.Fintype.Lattice
import TauCeti.Combinatorics.CombinatorialMap.Connectivity
import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.Perm.Cycle.Induction

/-!
# The vertices, the faces and the genus of the opening of a labelled quadrangulation

Let `Q` be a finite quadrangulation with integer labels on its darts that are constant around each
vertex and change by exactly `1` along each edge. A vertex is a local minimum if the labels go up
along all the edges at this vertex. This file shows that the vertices of the opening
`TauCeti.CombinatorialMap.cvsOpening` of `Q` are the vertices of `Q` that are not local minima, and
that its faces correspond to the local minima. Hence the opening has the Euler characteristic of
`Q`. If the labels have only one local minimum, then the opening has one face, so it is connected.

The proof for the faces follows the darts. From an ascending dart `x` that does not start at a local
minimum, go to the dart opposite to the first descending dart after `x` around its vertex. The label
decreases by `1`, so repeating this step leads to a local minimum. This vertex is the same for all
the darts in a face of the opening. Conversely, a function that is constant on the faces of the
opening does not change along these steps, and has the same value at the darts that start at one
local minimum.

## Main definitions

* `TauCeti.CombinatorialMap.IsLocalMinVertex`: a vertex is a local minimum of the labels.
* `TauCeti.CombinatorialMap.IsDescentInvariant`: a condition on a function on the darts, under which
  its value at an ascending dart only depends on the local minimum at which the descent ends. By
  `TauCeti.CombinatorialMap.IsDescentInvariant.localMinEquiv`, the values of the universal such
  function are the local minima. This does not need a quadrangulation.
* `TauCeti.CombinatorialMap.cvsOpeningVertexEquiv`: the vertices of the opening are the vertices of
  the quadrangulation that are not local minima.
* `TauCeti.CombinatorialMap.cvsOpeningFaceEquiv`: the faces of the opening are the local minima.

## Main statements

* `TauCeti.CombinatorialMap.isConnected_of_forall_isLocalMinVertex_eq`: if the labels have only one
  local minimum, then the map is connected.
* `TauCeti.CombinatorialMap.natCard_isLocalMinVertex_eq_one`: if no vertex other than `v` is a local
  minimum of the labels, then there is exactly one local minimum.
* `TauCeti.CombinatorialMap.IsDescentInvariant.apply_eq_apply_α_of_nextVisit`,
  `TauCeti.CombinatorialMap.IsDescentInvariant.apply_eq_apply_of_isLocalMinVertex`,
  `TauCeti.CombinatorialMap.IsDescentInvariant.exists_isLocalMinVertex_apply_eq`: a descent
  invariant does not change along a step of the descent, is constant at a local minimum, and takes
  each of its values at the ascending darts at a local minimum.
* `TauCeti.CombinatorialMap.eulerChar_cvsOpening`, `TauCeti.CombinatorialMap.genus_cvsOpening`: the
  opening has the Euler characteristic and the genus of the quadrangulation.
* `TauCeti.CombinatorialMap.faceCount_cvsOpening`: if the labels have only one local minimum, then
  the opening has one face.

## References

* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian excursion*,
  Probab. Theory Related Fields 128 (2004), 161–212, §3.3 (for the mirror image of the rule used
  here).
* G. Chapuy, M. Marcus and G. Schaeffer, *A bijection for rooted maps on orientable surfaces*, SIAM
  J. Discrete Math. 23 (2009), 1587–1611 (bipartite quadrangulations of any genus and labelled maps
  with one face).
-/

public section

open Equiv Function Set

namespace TauCeti

namespace CombinatorialMap

/-! ### Local minima of the labels -/

section LocalMin

variable {D : Type*} {Q : CombinatorialMap D} {ℓ : D → ℤ}

variable (Q ℓ) in
/-- A vertex of a labelled map is a *local minimum* if all the darts that start at it are ascending:
the label goes up by `1` along each edge at this vertex. -/
def IsLocalMinVertex (u : Q.Vertex) : Prop := ∀ x, Q.vertexOf x = u → x ∈ openingDarts Q ℓ

/-- A vertex is a local minimum iff all the darts that start at it are ascending. -/
theorem isLocalMinVertex_iff {u : Q.Vertex} :
    Q.IsLocalMinVertex ℓ u ↔ ∀ x, Q.vertexOf x = u → x ∈ openingDarts Q ℓ := Iff.rfl

/-- The darts that start at a local minimum are ascending. -/
theorem IsLocalMinVertex.mem_openingDarts {u : Q.Vertex} (hu : Q.IsLocalMinVertex ℓ u) {x : D}
    (hx : Q.vertexOf x = u) : x ∈ openingDarts Q ℓ := hu x hx

/-- A vertex is not a local minimum iff some dart that starts at it is not ascending. -/
theorem not_isLocalMinVertex_iff {u : Q.Vertex} :
    ¬ Q.IsLocalMinVertex ℓ u ↔ ∃ x, Q.vertexOf x = u ∧ x ∉ openingDarts Q ℓ := by
  simp [isLocalMinVertex_iff]

/-- If a map has at least one dart and finitely many vertices, and its labels are constant around
each vertex and change by exactly `1` along each edge, then the labels have a local minimum. -/
theorem exists_isLocalMinVertex [Finite Q.Vertex] [Nonempty D] (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) : ∃ u, Q.IsLocalMinVertex ℓ u := by
  obtain ⟨c, rfl⟩ := Q.comp_σ_eq_self_iff.1 (funext hσ)
  have : Nonempty Q.Vertex := .map Q.vertexOf ‹_›
  obtain ⟨u, hu⟩ := Finite.exists_min c
  refine ⟨u, isLocalMinVertex_iff.2 fun x hx ↦ ?_⟩
  by_contra h
  rw [notMem_openingDarts_iff Q _ hα, comp_apply, comp_apply, hx] at h
  have := hu (Q.vertexOf (Q.α x))
  omega

/-- Let the labels of a map with finitely many vertices be constant around each vertex and change by
exactly `1` along each edge. If they have only one local minimum, then the map is connected. -/
theorem isConnected_of_forall_isLocalMinVertex_eq [Finite Q.Vertex] (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) {v : Q.Vertex} (hv : ∀ u, Q.IsLocalMinVertex ℓ u → u = v) :
    Q.IsConnected := by
  refine isConnected_of_forall_exists_apply_α_lt (v := v) hσ fun x hx ↦ ?_
  obtain ⟨y, hyx, hy⟩ := not_isLocalMinVertex_iff.1 (mt (hv _) hx)
  rw [notMem_openingDarts_iff Q ℓ hα] at hy
  exact ⟨y, hyx, by omega⟩

/-- Let the labels of a map with finitely many vertices be constant around each vertex and change by
exactly `1` along each edge. If no vertex other than `v` is a local minimum, then there is exactly
one local minimum. -/
theorem natCard_isLocalMinVertex_eq_one [Finite Q.Vertex] (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
    (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1) {v : Q.Vertex} (hv : ∀ u, Q.IsLocalMinVertex ℓ u → u = v) :
    Nat.card {u : Q.Vertex // Q.IsLocalMinVertex ℓ u} = 1 := by
  obtain ⟨x, -⟩ := Q.vertexOf_surjective v
  have : Nonempty D := ⟨x⟩
  obtain ⟨u, hu⟩ := exists_isLocalMinVertex hσ hα
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b ↦ Subtype.ext ((hv _ a.property).trans (hv _ b.property).symm)⟩, ⟨⟨u, hu⟩⟩⟩

end LocalMin

variable {D : Type*} [Finite D] {Q : CombinatorialMap D} {ℓ : D → ℤ}

section Invariant

/-! ### Descent invariants

A function `f` on the darts of `Q` is invariant under the face permutation of the opening iff
`f (Q.α d) = f w` whenever `y` is ascending, `w` is the next ascending dart in the face of `y`, and
`d` is the next descending dart around the upper end of `y`. This condition makes sense for every
labelled map. If the labels are constant around each vertex and change by exactly `1` along each
edge, then, on the ascending darts, its solutions are the functions of the local minimum at which
the descent ends. -/

variable {X : Type*} {f : D → X}

omit [Finite D] in
variable (Q ℓ) in
/-- A function `f` on the darts of a labelled map is a *descent invariant* if `f (Q.α d) = f w`
whenever `w` is the next ascending dart after an ascending dart `y` along the face of `y`, and `d`
is the next dart after `Q.α y` around its vertex that is not ascending. -/
def IsDescentInvariant (f : D → X) : Prop :=
  ∀ y w d, y ∈ openingDarts Q ℓ → nextVisit Q.facePerm (openingDarts Q ℓ) y = some w →
    nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some d → f (Q.α d) = f w

omit [Finite D] in
/-- The definition of a descent invariant, written out. -/
theorem isDescentInvariant_iff : Q.IsDescentInvariant ℓ f ↔
    ∀ y w d, y ∈ openingDarts Q ℓ → nextVisit Q.facePerm (openingDarts Q ℓ) y = some w →
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some d → f (Q.α d) = f w := Iff.rfl

variable (hσ : ∀ x, ℓ (Q.σ x) = ℓ x)
  (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)

/-- The functions on the darts of `Q` that are invariant under the face permutation of the opening,
in terms of the two first-return maps. -/
private theorem forall_apply_facePerm_cvsOpening_iff (hQ : Q.IsQuadrangulation) :
    (∀ x, f ((Q.cvsOpening ℓ hQ hσ hα).facePerm x) = f x) ↔
      Q.IsDescentInvariant ℓ f := by
  set T := Q.cvsOpening ℓ hQ hσ hα with hT
  -- The dart `w` is the image of `y` under the edge involution, and `Q.α d` under the rotation.
  have hw (y : {x // x ∈ openingDarts Q ℓ}) :
      nextVisit Q.facePerm (openingDarts Q ℓ) y = some (T.α y : D) := by
    rw [hT, coe_cvsOpening_α_apply]
    exact nextVisit_eq_some_inducedMap_of_mem_periodicPts
      (Q.facePerm.injective.mem_periodicPts _) y.property
  have hd (y : {x // x ∈ openingDarts Q ℓ}) :
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α y) = some (Q.α (T.σ y)) := by
    have hmem : Q.α y ∈ (openingDarts Q ℓ)ᶜ := α_notMem_openingDarts_of_mem y.property
    rw [nextVisit_eq_some_inducedMap_of_mem_periodicPts (Q.σ.injective.mem_periodicPts _) hmem,
      hT, coe_cvsOpening_σ_apply, image_α_openingDarts Q ℓ hα, Q.α_α]
  rw [isDescentInvariant_iff]
  constructor
  · intro hf y w d hy hyw hyd
    obtain rfl : (T.α ⟨y, hy⟩ : D) = w := Option.some.inj ((hw ⟨y, hy⟩).symm.trans hyw)
    obtain rfl : Q.α (T.σ ⟨y, hy⟩) = d := Option.some.inj ((hd ⟨y, hy⟩).symm.trans hyd)
    rw [Q.α_α, ← hf (T.α ⟨y, hy⟩), facePerm_apply, T.α_α]
  · intro hf x
    have h := hf _ _ _ (T.α x).property (hw (T.α x)) (hd (T.α x))
    rwa [T.α_α, Q.α_α, ← facePerm_apply] at h

/-- The face of a dart of the opening, extended to all the darts of `Q`: a dart that is not
ascending is sent to the face of the opposite dart. -/
private noncomputable def cvsOpeningFaceOf (hQ : Q.IsQuadrangulation) (x : D) :
    (Q.cvsOpening ℓ hQ hσ hα).Face :=
  open scoped Classical in
  (Q.cvsOpening ℓ hQ hσ hα).faceOf
    (if h : x ∈ openingDarts Q ℓ then ⟨x, h⟩ else ⟨Q.α x, (α_mem_openingDarts_iff Q ℓ hα x).2 h⟩)

private theorem cvsOpeningFaceOf_coe (hQ : Q.IsQuadrangulation) (x : {x // x ∈ openingDarts Q ℓ}) :
    cvsOpeningFaceOf hσ hα hQ x = (Q.cvsOpening ℓ hQ hσ hα).faceOf x := by
  rw [cvsOpeningFaceOf, dite_eq_left x.property]

private theorem isDescentInvariant_cvsOpeningFaceOf (hQ : Q.IsQuadrangulation) :
    Q.IsDescentInvariant ℓ (cvsOpeningFaceOf hσ hα hQ) :=
  (forall_apply_facePerm_cvsOpening_iff hσ hα hQ).1 fun x ↦ by
    rw [cvsOpeningFaceOf_coe, cvsOpeningFaceOf_coe, faceOf_facePerm]

omit [Finite D] in
/-- If the dart after `x` in its face is descending, then it is the first descending dart after
`α x` around its vertex. -/
private theorem nextVisit_σ_α_of_facePerm_notMem {x : D} (hx : Q.facePerm x ∉ openingDarts Q ℓ) :
    nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.α x) = some (Q.facePerm x) := by
  rw [facePerm_apply] at hx ⊢
  exact nextVisit_of_apply_mem hx

omit [Finite D] in
/-- If `σ u` is ascending, then `u` and `σ u` have the same first descending dart. -/
private theorem nextVisit_apply_σ {u : D} (hu : Q.σ u ∈ openingDarts Q ℓ) :
    nextVisit Q.σ (openingDarts Q ℓ)ᶜ (Q.σ u) = nextVisit Q.σ (openingDarts Q ℓ)ᶜ u := by
  refine nextVisit_iterate (n := 1) fun i hi hi' ↦ ?_
  rwa [Nat.le_antisymm hi' hi, iterate_one, notMem_compl_iff]

/-- Every ascending dart of a finite map is the next ascending dart after some ascending dart along
its face. -/
private theorem exists_nextVisit_facePerm_eq_some {w : D} (hw : w ∈ openingDarts Q ℓ) :
    ∃ y ∈ openingDarts Q ℓ, nextVisit Q.facePerm (openingDarts Q ℓ) y = some w := by
  obtain ⟨y, hy, rfl⟩ :=
    (Perm.bijOn_inducedMap_of_finite Q.facePerm (openingDarts Q ℓ)).surjOn hw
  exact ⟨y, hy, nextVisit_eq_some_inducedMap_of_mem_periodicPts
    (Q.facePerm.injective.mem_periodicPts y) hy⟩

omit [Finite D] in
variable (Q ℓ) in
/-- The relation between a dart `x` and the next ascending dart after `Q.α x` along its face. At an
ascending dart `x` of a local minimum, this is the dart `Q.σ x`. -/
private def FaceStep (x w : D) : Prop := nextVisit Q.facePerm (openingDarts Q ℓ) (Q.α x) = some w

omit [Finite D] in
/-- If `σ x` is ascending, then the only face step from `x` leads to `σ x`. -/
private theorem faceStep_iff_of_apply_σ_mem {x w : D} (hx : Q.σ x ∈ openingDarts Q ℓ) :
    FaceStep Q ℓ x w ↔ Q.σ x = w := by
  have h : Q.facePerm (Q.α x) = Q.σ x := by rw [facePerm_apply, Q.α_α]
  rw [FaceStep, nextVisit_of_apply_mem (h ▸ hx), h, Option.some.injEq]

include hα

omit [Finite D] in
/-- Let `z` and `σ z` be ascending, and let `σ z` be the next ascending dart after the ascending
dart `y` along its face. Suppose that `f u = f (α d)` for all ascending `u ≠ z` with a face step to
`σ z`, where `d` is the first descending dart after `u` around its vertex. Then `f z = f (σ z)`. The
map can be infinite, and the labels need not be constant around the vertices. -/
private theorem apply_eq_apply_σ
    (hf : Q.IsDescentInvariant ℓ f) {y z : D} (hy : y ∈ openingDarts Q ℓ)
    (hnext : nextVisit Q.facePerm (openingDarts Q ℓ) y = some (Q.σ z)) (hz : z ∈ openingDarts Q ℓ)
    (ih : ∀ u ∈ openingDarts Q ℓ, u ≠ z → FaceStep Q ℓ u (Q.σ z) → ∀ d,
      nextVisit Q.σ (openingDarts Q ℓ)ᶜ u = some d → f u = f (Q.α d)) :
    f z = f (Q.σ z) := by
  -- The proof goes along the face of `σ z` from `y` to `σ z`.
  obtain ⟨n, hn, hnw, hσz, hdesc⟩ := nextVisit_eq_some_iff.1 hnext
  have hlast {x : D} (hx : Q.facePerm x = Q.σ z) : Q.α x = z :=
    Q.σ.injective (by rw [← facePerm_apply, hx])
  have key (i : ℕ) (hi : i + 1 < n) : f (Q.α (Q.facePerm^[i + 1] y)) = f (Q.σ z) := by
    induction i with
    | zero =>
      exact isDescentInvariant_iff.1 hf y _ _ hy hnext
        (nextVisit_σ_α_of_facePerm_notMem (hdesc 1 one_pos hi))
    | succ i IH =>
      have hi' : Q.facePerm (Q.facePerm^[i + 1] y) ∉ openingDarts Q ℓ := by
        rw [← iterate_succ_apply' Q.facePerm]
        exact hdesc _ (by omega) hi
      rw [← IH (by omega), iterate_succ_apply' _ (i + 1)]
      refine (ih _ ((α_mem_openingDarts_iff Q ℓ hα _).2 (hdesc (i + 1) (by omega) (by omega)))
        (fun h ↦ hi' ?_) ?_ _ (nextVisit_σ_α_of_facePerm_notMem hi')).symm
      · rwa [facePerm_apply, h]
      · rw [FaceStep, Q.α_α, ← hnext]
        exact nextVisit_iterate fun j hj hji ↦ hdesc j hj (by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  obtain _ | n := n
  · -- The dart `z` would be opposite to `y`.
    rw [zero_add, iterate_one] at hnw
    exact absurd hz (hlast hnw ▸ α_notMem_openingDarts_of_mem hy)
  · rw [iterate_succ_apply'] at hnw
    rw [← key n (by omega), hlast hnw]

/-- Let `w` be an ascending dart to which no sequence of face steps from `w` returns. Then
`f w = f (α d)`, where `d` is the first descending dart after `w` around its vertex. -/
private theorem apply_eq_apply_α_of_not_transGen (hf : Q.IsDescentInvariant ℓ f) {w d : D}
    (hw : w ∈ openingDarts Q ℓ) (hww : ¬ Relation.TransGen (FaceStep Q ℓ) w w)
    (hd : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w = some d) : f w = f (Q.α d) := by
  let r (a b : {w // ¬ Relation.TransGen (FaceStep Q ℓ) w w}) : Prop :=
    Relation.TransGen (FaceStep Q ℓ) a b
  have : IsTrans _ r := ⟨fun _ _ _ ↦ .trans⟩
  have : Std.Irrefl r := ⟨fun a ↦ a.property⟩
  lift w to {w // ¬ Relation.TransGen (FaceStep Q ℓ) w w} using hww
  induction w using (Finite.wellFounded_of_trans_of_irrefl r).induction generalizing d with
  | _ w ih =>
  -- The claim holds at all the ascending darts with a face step to `w`.
  have ih' (u : D) (hu : u ∈ openingDarts Q ℓ) (huw : FaceStep Q ℓ u w) (e : D)
      (he : nextVisit Q.σ (openingDarts Q ℓ)ᶜ u = some e) : f u = f (Q.α e) := by
    refine ih ⟨u, fun h ↦ w.property ?_⟩ (.single huw) hu he
    obtain ⟨v, huv, hvu⟩ := Relation.TransGen.head'_iff.1 h
    obtain rfl : (w : D) = v := Option.some.inj (huw.symm.trans huv)
    exact .tail' hvu huw
  obtain ⟨z, hz⟩ := Q.σ.surjective (w : D)
  rw [← hz] at hw hd ih' ⊢
  have hzd := (nextVisit_apply_σ hw).symm.trans hd
  have hzw := (faceStep_iff_of_apply_σ_mem hw).2 rfl
  by_cases hzA : z ∈ openingDarts Q ℓ
  · obtain ⟨y, hy, hyz⟩ := exists_nextVisit_facePerm_eq_some hw
    rw [← apply_eq_apply_σ hα hf hy hyz hzA fun u hu _ ↦ ih' u hu]
    exact ih' z hzA hzw d hzd
  · refine (isDescentInvariant_iff.1 hf (Q.α z) _ _ ((α_mem_openingDarts_iff Q ℓ hα z).2 hzA)
      hzw ?_).symm
    rwa [Q.α_α]

/-- **A descent invariant is constant at a local minimum.** Let the labels of a finite map change by
exactly `1` along each edge. Then a descent invariant takes the same value at any two darts that
start at the same local minimum. The labels need not be constant around the other vertices. -/
theorem IsDescentInvariant.apply_eq_apply_of_isLocalMinVertex
    (hf : Q.IsDescentInvariant ℓ f)
    {a b : D} (ha : Q.IsLocalMinVertex ℓ (Q.vertexOf a)) (hab : Q.vertexOf a = Q.vertexOf b) :
    f a = f b := by
  have hmem {x : D} (hx : Q.σ.SameCycle a x) : x ∈ openingDarts Q ℓ :=
    ha.mem_openingDarts (Q.vertexOf_eq_vertexOf_iff.2 hx).symm
  -- The face steps from a dart at this vertex stay at this vertex.
  have hstep {x y : D} (hx : Q.σ.SameCycle a x)
      (hxy : Relation.ReflTransGen (FaceStep Q ℓ) x y) : Q.σ.SameCycle a y := by
    induction hxy with
    | refl => exact hx
    | tail _ h IH =>
      have hσ := Perm.sameCycle_apply_right.2 IH
      exact (faceStep_iff_of_apply_σ_mem (hmem hσ)).1 h ▸ hσ
  refine (Q.σ.isCycleOn_setOf_sameCycle a).induction (p := fun x ↦ f a = f x) (toFinite _)
    (.refl _ _) rfl (fun x hx IH ↦ ?_) (Q.vertexOf_eq_vertexOf_iff.1 hab)
  have hσx := Perm.sameCycle_apply_right.2 hx
  obtain ⟨y, hy, hyx⟩ := exists_nextVisit_facePerm_eq_some (hmem hσx)
  rw [IH]
  refine apply_eq_apply_σ hα hf hy hyx (hmem hx) fun u hu hux hu' d hd ↦
    apply_eq_apply_α_of_not_transGen hα hf hu (fun h ↦ hux ?_) hd
  -- If face steps lead from `u` back to `u`, then `u` starts at this vertex, so `σ u = σ x`.
  obtain ⟨v, huv, hvu⟩ := Relation.TransGen.head'_iff.1 h
  obtain rfl : Q.σ x = v := Option.some.inj (hu'.symm.trans huv)
  have hσu := Perm.sameCycle_apply_right.2 (hstep hσx hvu)
  exact Q.σ.injective ((faceStep_iff_of_apply_σ_mem (hmem hσu)).1 hu')

include hσ

omit [Finite D] in
/-- Let `d` be the first descending dart after `w` around its vertex. The label of `α d` is smaller
by `1` than the label of `w`. -/
private theorem apply_α_add_one_of_nextVisit {w d : D}
    (hd : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w = some d) : ℓ (Q.α d) + 1 = ℓ w := by
  rw [← (notMem_openingDarts_iff Q ℓ hα d).1 (mem_of_nextVisit_eq_some hd),
    ← inducedMap_eq_of_nextVisit_eq_some hd]
  exact apply_inducedMap_of_comp_eq hσ _ _

omit [Finite D] in
/-- The label goes down along a face step from `x`, unless the step leads to `σ x`. -/
private theorem eq_apply_σ_or_lt_of_faceStep {x w : D} (h : FaceStep Q ℓ x w) :
    w = Q.σ x ∨ ℓ w < ℓ x := by
  obtain ⟨n, hn, rfl, -, hdesc⟩ := nextVisit_eq_some_iff.1 h
  have hlabel (i : ℕ) (hi : i < n) : ℓ (Q.facePerm^[i + 1] (Q.α x)) + i = ℓ x := by
    induction i with
    | zero => simp [facePerm_apply, hσ]
    | succ i IH =>
      have h₁ := (notMem_openingDarts_iff Q ℓ hα _).1 (hdesc (i + 1) (by omega) hi)
      have h₂ := IH (by omega)
      rw [iterate_succ_apply', facePerm_apply, hσ]
      push_cast
      omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  obtain _ | n := n
  · left
    simp [facePerm_apply]
  · right
    have := hlabel (n + 1) (by omega)
    push_cast at this
    omega

omit [Finite D] in
/-- If face steps lead from `w` back to `w`, then all the darts at the vertex of `w` are
ascending. -/
private theorem iterate_σ_mem_openingDarts_of_transGen {w : D}
    (hw : Relation.TransGen (FaceStep Q ℓ) w w) (n : ℕ) : Q.σ^[n] w ∈ openingDarts Q ℓ := by
  have hle {x y : D} (h : Relation.ReflTransGen (FaceStep Q ℓ) x y) : ℓ y ≤ ℓ x := by
    induction h with
    | refl => rfl
    | tail _ h IH =>
      refine le_trans ?_ IH
      obtain rfl | hlt := eq_apply_σ_or_lt_of_faceStep hσ hα h
      exacts [(hσ _).le, hlt.le]
  suffices h : Relation.TransGen (FaceStep Q ℓ) (Q.σ^[n] w) (Q.σ^[n] w) by
    obtain ⟨_, -, h⟩ := Relation.TransGen.tail'_iff.1 h
    exact mem_of_nextVisit_eq_some h
  induction n with
  | zero => exact hw
  | succ n IH =>
    obtain ⟨v, hv, hvn⟩ := Relation.TransGen.head'_iff.1 IH
    rw [iterate_succ_apply']
    obtain rfl | hlt := eq_apply_σ_or_lt_of_faceStep hσ hα hv
    · exact .tail' hvn hv
    · exact absurd (hle hvn) hlt.not_ge

/-- **A descent invariant does not change along a step of the descent.** Let the labels of a finite
map be constant around each vertex and change by exactly `1` along each edge. If `w` is ascending
and `d` is the next dart after `w` around its vertex that is not ascending, then a descent invariant
takes the same value at `w` and at the dart `Q.α d`, whose label is smaller by `1`. -/
theorem IsDescentInvariant.apply_eq_apply_α_of_nextVisit
    (hf : Q.IsDescentInvariant ℓ f) {w d : D} (hw : w ∈ openingDarts Q ℓ)
    (hd : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w = some d) :
    f w = f (Q.α d) := by
  refine apply_eq_apply_α_of_not_transGen hα hf hw (fun h ↦ ?_) hd
  obtain ⟨n, -, rfl, hdA, -⟩ := nextVisit_eq_some_iff.1 hd
  exact hdA (iterate_σ_mem_openingDarts_of_transGen hσ hα h n)

/-- **A descent invariant takes its values at the local minima.** Let the labels of a finite map be
constant around each vertex and change by exactly `1` along each edge. Then every value of a descent
invariant at an ascending dart is also its value at a dart that starts at a local minimum. -/
theorem IsDescentInvariant.exists_isLocalMinVertex_apply_eq
    (hf : Q.IsDescentInvariant ℓ f)
    {w : D} (hw : w ∈ openingDarts Q ℓ) :
    ∃ z, Q.IsLocalMinVertex ℓ (Q.vertexOf z) ∧ f z = f w := by
  induction w using (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) ℓ)).induction with
  | _ w ih =>
  cases hd : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w with
  | none =>
    refine ⟨w, fun x hx ↦ ?_, rfl⟩
    obtain ⟨n, hn, -, rfl⟩ := (Q.vertexOf_eq_vertexOf_iff.1 hx).symm.exists_pow_eq''
    rw [Perm.coe_pow]
    exact notMem_compl_iff.1 (nextVisit_eq_none_iff.1 hd n hn)
  | some d =>
    have hlt : ℓ (Q.α d) < ℓ w := by
      have := apply_α_add_one_of_nextVisit hσ hα hd
      omega
    obtain ⟨z, hz, hzd⟩ := ih (Q.α d) hlt
      ((α_mem_openingDarts_iff Q ℓ hα d).2 (mem_of_nextVisit_eq_some hd))
    exact ⟨z, hz, hzd.trans (hf.apply_eq_apply_α_of_nextVisit hσ hα hw hd).symm⟩

omit hσ hα in
variable (Q ℓ) in
/-- The vertex at which the descent from the dart `w` ends. The descent goes from `w` to `α d`,
where `d` is the first descending dart after `w` around its vertex, until there is none. -/
private noncomputable def descentVertex : D → Q.Vertex :=
  (Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) ℓ)).fix fun w ih ↦
    (nextVisit Q.σ (openingDarts Q ℓ)ᶜ w).elim (Q.vertexOf w) fun d ↦
      open scoped Classical in
      if h : ℓ (Q.α d) < ℓ w then ih (Q.α d) h else Q.vertexOf w

omit hσ hα in
/-- The descent ends at `w` if no descending dart starts at the vertex of `w`. -/
private theorem descentVertex_of_eq_none {w : D}
    (hw : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w = none) :
    descentVertex Q ℓ w = Q.vertexOf w := by
  rw [descentVertex, WellFounded.fix_eq, hw, Option.elim_none]

/-- The first step of the descent. -/
private theorem descentVertex_of_eq_some {w d : D}
    (hw : nextVisit Q.σ (openingDarts Q ℓ)ᶜ w = some d) :
    descentVertex Q ℓ w = descentVertex Q ℓ (Q.α d) := by
  have hlt : ℓ (Q.α d) < ℓ w := by
    have := apply_α_add_one_of_nextVisit hσ hα hw
    omega
  rw [descentVertex, WellFounded.fix_eq, hw, Option.elim_some, dite_eq_left hlt]

omit hα in
/-- If `σ u` is ascending, then the descents from `u` and `σ u` end at the same vertex. -/
private theorem descentVertex_apply_σ {u : D} (hu : Q.σ u ∈ openingDarts Q ℓ) :
    descentVertex Q ℓ (Q.σ u) = descentVertex Q ℓ u := by
  rw [descentVertex, WellFounded.fix_eq, WellFounded.fix_eq _ _ u]
  simp only [nextVisit_apply_σ hu, hσ, vertexOf_σ]

/-- The end of the descent is a descent invariant. -/
private theorem isDescentInvariant_descentVertex :
    Q.IsDescentInvariant ℓ (descentVertex Q ℓ) := by
  refine isDescentInvariant_iff.2 fun y w d _ hw hd ↦ ?_
  obtain ⟨n, hn, rfl, hwA, hdesc⟩ := nextVisit_eq_some_iff.1 hw
  rw [← descentVertex_of_eq_some hσ hα hd]
  -- Going along the face of `y`, the end of the descent from the opposite darts does not change.
  have key (i : ℕ) (hi : i < n) : descentVertex Q ℓ (Q.α (Q.facePerm^[i] y)) =
      descentVertex Q ℓ (Q.α y) := by
    induction i with
    | zero => rfl
    | succ i IH =>
      rw [← IH (by omega)]
      rw [iterate_succ_apply']
      refine (descentVertex_of_eq_some hσ hα (nextVisit_σ_α_of_facePerm_notMem ?_)).symm
      rw [← iterate_succ_apply' Q.facePerm]
      exact hdesc _ (by omega) hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [iterate_succ_apply', facePerm_apply] at hwA ⊢
  rw [descentVertex_apply_σ hσ hwA, key n (by omega)]

/-- Let `f` be a descent invariant that takes all its values on the ascending darts, and that only
identifies ascending darts which every descent invariant with values in `Q.Vertex` identifies. Then
sending a local minimum to the value of `f` at the darts that start at it is a bijection. -/
private theorem IsDescentInvariant.bijective_apply_out (hf : Q.IsDescentInvariant ℓ f)
    (hsurj : ∀ c, ∃ x ∈ openingDarts Q ℓ, f x = c)
    (huniv : ∀ g : D → Q.Vertex, Q.IsDescentInvariant ℓ g →
      ∀ x ∈ openingDarts Q ℓ, ∀ y ∈ openingDarts Q ℓ, f x = f y → g x = g y) :
    Bijective fun u : {u : Q.Vertex // Q.IsLocalMinVertex ℓ u} ↦ f u.val.out := by
  refine ⟨fun u w h ↦ ?_, fun c ↦ ?_⟩
  · -- The end of the descent recovers the local minimum from the value of `f`.
    have hmin (u : {u : Q.Vertex // Q.IsLocalMinVertex ℓ u}) :
        descentVertex Q ℓ u.val.out = u := by
      rw [descentVertex_of_eq_none, vertexOf_out]
      refine nextVisit_eq_none_iff.2 fun n _ ↦ notMem_compl_iff.2 (u.property.mem_openingDarts ?_)
      exact (congrFun (iterate_invariant (funext Q.vertexOf_σ) n) _).trans (Q.vertexOf_out _)
    have hmem (u : {u : Q.Vertex // Q.IsLocalMinVertex ℓ u}) : u.val.out ∈ openingDarts Q ℓ :=
      u.property.mem_openingDarts (Q.vertexOf_out _)
    have := huniv _ (isDescentInvariant_descentVertex hσ hα) _ (hmem u) _ (hmem w) h
    exact Subtype.ext ((hmin u).symm.trans (this.trans (hmin w)))
  · obtain ⟨x, hx, rfl⟩ := hsurj c
    obtain ⟨z, hz, hzx⟩ := hf.exists_isLocalMinVertex_apply_eq hσ hα hx
    refine ⟨⟨_, hz⟩, .trans ?_ hzx⟩
    exact hf.apply_eq_apply_of_isLocalMinVertex hα
      ((Q.vertexOf_out _).symm ▸ hz) (Q.vertexOf_out _)

/-- **The universal descent invariant is the local minimum.** Let the labels of a finite map be
constant around each vertex and change by exactly `1` along each edge. Let `f` be a descent
invariant that takes all its values on the ascending darts, and that only identifies ascending darts
which every descent invariant with values in `Q.Vertex` identifies. Then the values of `f`
correspond to the local minima of the labels: a local minimum corresponds to the value of `f` at the
darts that start at it. -/
noncomputable def IsDescentInvariant.localMinEquiv (hf : Q.IsDescentInvariant ℓ f)
    (hsurj : ∀ c, ∃ x ∈ openingDarts Q ℓ, f x = c)
    (huniv : ∀ g : D → Q.Vertex, Q.IsDescentInvariant ℓ g →
      ∀ x ∈ openingDarts Q ℓ, ∀ y ∈ openingDarts Q ℓ, f x = f y → g x = g y) :
    {u : Q.Vertex // Q.IsLocalMinVertex ℓ u} ≃ X :=
  Equiv.ofBijective _ (hf.bijective_apply_out hσ hα hsurj huniv)

/-- The local minimum at which the dart `x` starts corresponds to the value of `f` at `x`. -/
@[simp]
theorem IsDescentInvariant.localMinEquiv_vertexOf (hf : Q.IsDescentInvariant ℓ f)
    (hsurj : ∀ c, ∃ x ∈ openingDarts Q ℓ, f x = c)
    (huniv : ∀ g : D → Q.Vertex, Q.IsDescentInvariant ℓ g →
      ∀ x ∈ openingDarts Q ℓ, ∀ y ∈ openingDarts Q ℓ, f x = f y → g x = g y)
    (x : D) (hx : Q.IsLocalMinVertex ℓ (Q.vertexOf x)) :
    hf.localMinEquiv hσ hα hsurj huniv ⟨Q.vertexOf x, hx⟩ = f x := by
  rw [localMinEquiv, Equiv.ofBijective_apply]
  exact hf.apply_eq_apply_of_isLocalMinVertex hα ((Q.vertexOf_out _).symm ▸ hx)
    (Q.vertexOf_out _)

end Invariant

variable (hQ : Q.IsQuadrangulation) (hσ : ∀ x, ℓ (Q.σ x) = ℓ x) (hα : ∀ x, |ℓ (Q.α x) - ℓ x| = 1)

/-! ### The faces of the opening -/

/-- **The faces of the opening are the local minima of the labels.** The face that corresponds to a
local minimum is the face of the darts that start at it in `Q`. -/
noncomputable def cvsOpeningFaceEquiv :
    {u : Q.Vertex // Q.IsLocalMinVertex ℓ u} ≃ (Q.cvsOpening ℓ hQ hσ hα).Face :=
  (isDescentInvariant_cvsOpeningFaceOf hσ hα hQ).localMinEquiv hσ hα
    ((faceOf_surjective _).forall.2 fun x ↦ ⟨x, x.property, cvsOpeningFaceOf_coe hσ hα hQ x⟩)
    fun g hg x hx y hy h ↦ by
      rw [cvsOpeningFaceOf_coe hσ hα hQ ⟨x, hx⟩, cvsOpeningFaceOf_coe hσ hα hQ ⟨y, hy⟩,
        faceOf_eq_faceOf_iff] at h
      exact Perm.SameCycle.apply_eq_of_apply_eq (f := fun x : {x // x ∈ openingDarts Q ℓ} ↦ g x) h
        ((forall_apply_facePerm_cvsOpening_iff hσ hα hQ).2 hg)

/-- The local minimum at which `x` starts in `Q` corresponds to the face of `x` in the opening. -/
@[simp]
theorem cvsOpeningFaceEquiv_vertexOf (x : {x // x ∈ openingDarts Q ℓ})
    (hx : Q.IsLocalMinVertex ℓ (Q.vertexOf x)) :
    cvsOpeningFaceEquiv hQ hσ hα ⟨Q.vertexOf x, hx⟩ = (Q.cvsOpening ℓ hQ hσ hα).faceOf x := by
  rw [cvsOpeningFaceEquiv, IsDescentInvariant.localMinEquiv_vertexOf, cvsOpeningFaceOf_coe]

/-- Two darts of the opening that start in `Q` at one local minimum lie in the same face. -/
theorem faceOf_cvsOpening_eq_of_isLocalMinVertex {x y : {x // x ∈ openingDarts Q ℓ}}
    (hx : Q.IsLocalMinVertex ℓ (Q.vertexOf x)) (hxy : Q.vertexOf x = Q.vertexOf y) :
    (Q.cvsOpening ℓ hQ hσ hα).faceOf x = (Q.cvsOpening ℓ hQ hσ hα).faceOf y := by
  rw [← cvsOpeningFaceEquiv_vertexOf hQ hσ hα x hx,
    ← cvsOpeningFaceEquiv_vertexOf hQ hσ hα y (hxy ▸ hx)]
  simp only [hxy]

/-! ### The vertices of the opening -/

include hα in
omit [Finite D] in
/-- A vertex is the upper end of an ascending dart iff it is not a local minimum. -/
private theorem exists_vertexOf_α_eq_iff {u : Q.Vertex} :
    (∃ x : {x // x ∈ openingDarts Q ℓ}, Q.vertexOf (Q.α x) = u) ↔ ¬ Q.IsLocalMinVertex ℓ u := by
  rw [not_isLocalMinVertex_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Q.α x, rfl, α_notMem_openingDarts_of_mem x.property⟩
  · rintro ⟨y, rfl, hy⟩
    exact ⟨⟨Q.α y, (α_mem_openingDarts_iff Q ℓ hα y).2 hy⟩, by rw [Q.α_α]⟩

/-- **The vertices of the opening are the vertices of `Q` that are not local minima.** The vertex of
the opening at which the dart `x` starts is the upper end `Q.vertexOf (Q.α x)` of `x`. -/
noncomputable def cvsOpeningVertexEquiv :
    (Q.cvsOpening ℓ hQ hσ hα).Vertex ≃ {u : Q.Vertex // ¬ Q.IsLocalMinVertex ℓ u} :=
  Setoid.surjectiveKerEqEquiv _
    ⟨fun x ↦ ⟨Q.vertexOf (Q.α x), (exists_vertexOf_α_eq_iff hα).1 ⟨x, rfl⟩⟩,
      fun ⟨_, hu⟩ ↦ ((exists_vertexOf_α_eq_iff hα).2 hu).imp fun _ ↦ Subtype.ext,
      Setoid.ext fun x y ↦ by
        rw [Setoid.ker_def, Subtype.mk.injEq, ← vertexOf_cvsOpening_eq_iff Q ℓ hQ hσ hα,
          vertexOf_def, vertexOf_def, Quotient.eq]⟩

/-- The vertex of the opening at which `x` starts corresponds to the upper end of `x`. -/
@[simp]
theorem coe_cvsOpeningVertexEquiv_vertexOf (x : {x // x ∈ openingDarts Q ℓ}) :
    (cvsOpeningVertexEquiv hQ hσ hα ((Q.cvsOpening ℓ hQ hσ hα).vertexOf x) : Q.Vertex) =
      Q.vertexOf (Q.α x) := by
  rw [cvsOpeningVertexEquiv, vertexOf_def, Setoid.surjectiveKerEqEquiv_apply_mk]

/-! ### The genus of the opening -/

/-- The vertices and the faces of the opening are together as many as the vertices of `Q`. -/
theorem vertexCount_cvsOpening_add_faceCount :
    (Q.cvsOpening ℓ hQ hσ hα).vertexCount + (Q.cvsOpening ℓ hQ hσ hα).faceCount =
      Q.vertexCount := by
  rw [← natCard_vertex, ← natCard_face, ← natCard_vertex,
    Nat.card_congr (cvsOpeningVertexEquiv hQ hσ hα),
    ← Nat.card_congr (cvsOpeningFaceEquiv hQ hσ hα)]
  simpa only [← Nat.card_coe_set_eq, coe_eq_subtype, mem_compl_iff, mem_ofPred_eq] using
    ncard_compl_add_ncard {u | Q.IsLocalMinVertex ℓ u}

/-- **The opening of a labelled quadrangulation has the Euler characteristic of the
quadrangulation.** -/
@[simp]
theorem eulerChar_cvsOpening : (Q.cvsOpening ℓ hQ hσ hα).eulerChar = Q.eulerChar := by
  have hV := vertexCount_cvsOpening_add_faceCount hQ hσ hα
  have hE := hQ.edgeCount_eq
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, edgeCount_cvsOpening,
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount]
  omega

/-- The opening of a labelled quadrangulation has the genus of the quadrangulation. If one of the
two maps is not connected, then this is the value `(2 - χ) / 2`, truncated to a natural number. -/
@[simp]
theorem genus_cvsOpening : (Q.cvsOpening ℓ hQ hσ hα).genus = Q.genus := by
  rw [genus_eq_toNat, genus_eq_toNat, eulerChar_cvsOpening]

/-! ### Labels with one local minimum -/

section Pointed

variable {v : Q.Vertex} (hv : ∀ u, Q.IsLocalMinVertex ℓ u → u = v)

include hv

/-- **The opening of a pointed quadrangulation has one face**, if `v` is the only local minimum of
the labels. The quadrangulation can have any genus. -/
theorem faceCount_cvsOpening : (Q.cvsOpening ℓ hQ hσ hα).faceCount = 1 := by
  rw [← natCard_face, ← Nat.card_congr (cvsOpeningFaceEquiv hQ hσ hα),
    natCard_isLocalMinVertex_eq_one hσ hα hv]

/-- If `v` is the only local minimum of the labels, then the opening is connected. -/
theorem isConnected_cvsOpening : (Q.cvsOpening ℓ hQ hσ hα).IsConnected :=
  isConnected_of_faceCount_eq_one (faceCount_cvsOpening hQ hσ hα hv)

end Pointed

end CombinatorialMap

end TauCeti
