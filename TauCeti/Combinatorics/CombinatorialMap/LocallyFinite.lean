/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Component
public import TauCeti.Combinatorics.CombinatorialMap.Relabelling
public import TauCeti.Dynamics.Ergodic.InducedMap.PeriodicPts
import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.Dynamics.Ergodic.InducedMap.Perm
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.Logic.Equiv.Set

/-!
# Locally finite maps and their submaps

A *locally finite map* `TauCeti.LocallyFiniteMap D` is a combinatorial map on an arbitrary type `D`
of darts all of whose vertices have finitely many darts: every dart is a periodic point of the
rotation `σ`. Faces may be infinite. Infinite maps of this kind are the objects of the local
topology of rooted maps; a map on a finite type of darts is locally finite
(`TauCeti.CombinatorialMap.toLocallyFiniteMap`).

In a locally finite map the graph has finite neighbourhoods, so every ball of finite radius of the
graph is finite: finitely many darts start at distance `< r` from a root
(`TauCeti.LocallyFiniteMap.finite_setOf_rootDist_lt`), and the set `M.ballDarts ρ r` of darts of the
edges meeting the ball is finite (`TauCeti.LocallyFiniteMap.finite_ballDarts`).

A set `S` of darts closed under the edge involution `α` carries a *submap*: its edges are the
edges of `M` with darts in `S`, and the rotation of a dart of `S` is the first return of `σ` to
`S`, the next dart of `S` around the same vertex (`TauCeti.inducedMap`). The predicate
`TauCeti.CombinatorialMap.IsSubmapOn S N e` says that `e` presents the map `N` as this submap:
`e` is a bijection from the darts of `N` onto `S` commuting with the edge involutions and carrying
the rotation of `N` to the first return. In a locally finite map, the first return of `σ` to `S`
is a permutation of `S` with finite cycles, so `S` carries a locally finite map
`TauCeti.LocallyFiniteMap.submap`, which the inclusion presents
(`TauCeti.LocallyFiniteMap.isSubmapOn_submap`). Two presentations of submaps on the same set
differ by an isomorphism over `S` (`TauCeti.CombinatorialMap.IsSubmapOn.exists_equiv`), and a
presentation transported along an isomorphism of maps is again one
(`TauCeti.CombinatorialMap.IsSubmapOn.comp_equiv`). The vertices and the edges of a submap are those
of `M` that meet `S`, and a boundary walk of `M` that stays in `S` is a boundary walk of the submap.

## Main definitions

* `TauCeti.LocallyFiniteMap`: a combinatorial map whose vertices have finite degree.
* `TauCeti.CombinatorialMap.toLocallyFiniteMap`: a map on a finite type of darts.
* `TauCeti.CombinatorialMap.IsSubmapOn`: a presentation of the submap on a set of darts.
* `TauCeti.LocallyFiniteMap.submap`: the submap on a set of darts closed under `α`.

## Main statements

* `TauCeti.LocallyFiniteMap.finite_preimage_vertexOf`: a vertex has finitely many darts.
* `TauCeti.LocallyFiniteMap.finite_neighborSet_graph`: a vertex has finitely many neighbours.
* `TauCeti.LocallyFiniteMap.finite_setOf_rootDist_lt`: finitely many darts start at distance `< r`
  from a root.
* `TauCeti.LocallyFiniteMap.finite_ballDarts`: the ball darts of every radius are finite.
* `TauCeti.LocallyFiniteMap.isSubmapOn_submap`, `TauCeti.CombinatorialMap.IsSubmapOn.exists_equiv`:
  the submap exists and is unique up to isomorphism over `S`.
* `TauCeti.CombinatorialMap.IsSubmapOn.vertexOf_eq_iff`,
  `TauCeti.CombinatorialMap.IsSubmapOn.edgeOf_eq_iff`: two darts of a submap start at the same
  vertex, or lie on the same edge, iff they do in the map.
* `TauCeti.CombinatorialMap.IsSubmapOn.componentOf_eq`: a submap never joins distinct components.
* `TauCeti.CombinatorialMap.IsSubmapOn.vertexCount_eq`: a submap that meets every vertex has as many
  vertices as the map.
* `TauCeti.CombinatorialMap.IsSubmapOn.eq_of_apply_eq`: a presentation of a connected submap is
  determined by its value at one dart.
* `TauCeti.CombinatorialMap.isSubmapOn_transport_iff`,
  `TauCeti.CombinatorialMap.isSubmapOn_transport_right_iff`: the submaps of a transported map, and
  the presentations of a submap by a transported map.

## References

* N. Curien, *Peeling random planar maps*, École d'Été de Probabilités de Saint-Flour XLIX (2019),
  Lecture Notes in Math. 2335, Springer, 2023, §2.1.2, pp. 31–33 (locally finite maps, their balls
  and the induced rotation).
-/

open Equiv Function Set

public section

namespace TauCeti

/-- A *locally finite map* on a type `D` of darts: a combinatorial map all of whose vertices have
finitely many darts, that is, every dart returns to itself under some positive power of the
rotation. Its faces may be infinite. -/
@[ext]
structure LocallyFiniteMap (D : Type*) extends CombinatorialMap D where
  /-- Every vertex has finitely many darts: every dart is a periodic point of the rotation. -/
  σ_periodic : ∀ d, d ∈ periodicPts σ

namespace CombinatorialMap

variable {D : Type*}

/-- A map on a finite type of darts is locally finite. -/
def toLocallyFiniteMap [Finite D] (M : CombinatorialMap D) : LocallyFiniteMap D where
  toCombinatorialMap := M
  σ_periodic := M.σ.injective.mem_periodicPts

/-- The underlying map of `M.toLocallyFiniteMap` is `M`. -/
@[simp]
theorem toCombinatorialMap_toLocallyFiniteMap [Finite D] (M : CombinatorialMap D) :
    M.toLocallyFiniteMap.toCombinatorialMap = M :=
  (rfl)

/-! ### Submaps -/

variable {E E' : Type*}

/-- `e` presents the map `N` as the submap of `M` on the set `S` of darts: `e` is a bijection from
the darts of `N` onto `S`, commutes with the edge involutions, and carries the rotation of `N` to
the first return of the rotation of `M` to `S`. -/
def IsSubmapOn (M : CombinatorialMap D) (S : Set D) (N : CombinatorialMap E) (e : E → D) : Prop :=
  Injective e ∧ range e = S ∧ ∀ x, e (N.α x) = M.α (e x) ∧ e (N.σ x) = inducedMap M.σ S (e x)

variable {M : CombinatorialMap D} {S : Set D} {N : CombinatorialMap E} {e : E → D}

/-- Unfolding formula for `TauCeti.CombinatorialMap.IsSubmapOn`. -/
theorem isSubmapOn_iff : M.IsSubmapOn S N e ↔ Injective e ∧ range e = S ∧
    ∀ x, e (N.α x) = M.α (e x) ∧ e (N.σ x) = inducedMap M.σ S (e x) :=
  Iff.rfl

namespace IsSubmapOn

/-- The presentation of a submap is injective. -/
theorem injective (h : M.IsSubmapOn S N e) : Injective e := h.1

/-- The presentation of a submap on `S` has range `S`. -/
theorem range_eq (h : M.IsSubmapOn S N e) : range e = S := h.2.1

/-- The presentation of a submap commutes with the edge involutions. -/
theorem apply_α (h : M.IsSubmapOn S N e) (x : E) : e (N.α x) = M.α (e x) := (h.2.2 x).1

/-- The presentation of a submap carries the rotation to the first return of the rotation. -/
theorem apply_σ (h : M.IsSubmapOn S N e) (x : E) : e (N.σ x) = inducedMap M.σ S (e x) :=
  (h.2.2 x).2

/-- A set of darts carrying a submap is closed under the edge involution. -/
theorem mapsTo_α (h : M.IsSubmapOn S N e) : MapsTo M.α S S := by
  rintro _ hd
  rw [← h.range_eq] at hd ⊢
  obtain ⟨x, rfl⟩ := hd
  exact ⟨N.α x, h.apply_α x⟩

/-- The rotation of a submap on `S` agrees with the rotation of the map at a dart whose image under
the latter lies in `S`. -/
theorem apply_σ_of_mem (h : M.IsSubmapOn S N e) {x : E} (hx : M.σ (e x) ∈ S) :
    e (N.σ x) = M.σ (e x) := by
  rw [h.apply_σ, inducedMap_of_apply_mem hx]

/-- The face permutation of a submap on `S` agrees with the face permutation of the map at a dart
whose image under the latter lies in `S`. -/
theorem apply_facePerm_of_mem (h : M.IsSubmapOn S N e) {x : E} (hx : M.facePerm (e x) ∈ S) :
    e (N.facePerm x) = M.facePerm (e x) := by
  rw [facePerm_apply, ← h.apply_α] at hx
  rw [facePerm_apply, h.apply_σ_of_mem hx, h.apply_α, facePerm_apply]

/-- As long as a boundary walk of the map from a dart of a submap on `S` stays in `S`, it is a
boundary walk of the submap. -/
theorem apply_facePerm_iterate (h : M.IsSubmapOn S N e) {x : E} {n : ℕ}
    (hx : ∀ i, 0 < i → i ≤ n → M.facePerm^[i] (e x) ∈ S) :
    e (N.facePerm^[n] x) = M.facePerm^[n] (e x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih := ih fun i hi hin ↦ hx i hi (by omega)
    have hn := hx (n + 1) n.succ_pos le_rfl
    rw [iterate_succ_apply', ← ih] at hn
    rw [iterate_succ_apply', h.apply_facePerm_of_mem hn, ih, iterate_succ_apply']

/-- Two darts of a submap start at the same vertex iff they do in the map. -/
theorem vertexOf_eq_iff (h : M.IsSubmapOn S N e) {x y : E} :
    N.vertexOf x = N.vertexOf y ↔ M.vertexOf (e x) = M.vertexOf (e y) := by
  rw [vertexOf_eq_vertexOf_iff, vertexOf_eq_vertexOf_iff]
  exact Function.Semiconj.sameCycle_iff_of_inducedMap h.apply_σ h.injective h.range_eq

/-- Two darts of a submap lie on the same edge iff they do in the map. -/
theorem edgeOf_eq_iff (h : M.IsSubmapOn S N e) {x y : E} :
    N.edgeOf x = N.edgeOf y ↔ M.edgeOf (e x) = M.edgeOf (e y) := by
  rw [edgeOf_eq_edgeOf_iff, edgeOf_eq_edgeOf_iff, ← h.apply_α, h.injective.eq_iff,
    h.injective.eq_iff]

/-- Darts in the same component of a submap lie in the same component of the original map. -/
theorem componentOf_eq (h : M.IsSubmapOn S N e) {x y : E}
    (hxy : N.componentOf x = N.componentOf y) : M.componentOf (e x) = M.componentOf (e y) := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := N.componentOf_eq_componentOf_iff.mp hxy
  rw [← closure_pair_eq_cartographicGroup] at hg
  refine apply_eq_of_mem_closure (f := fun z ↦ M.componentOf (e z)) ?_ hg y
  rintro _ (rfl | rfl) z
  · exact M.componentOf_eq_of_vertexOf_eq (h.vertexOf_eq_iff.mp (N.vertexOf_σ z))
  · simp only [Perm.smul_def, h.apply_α, componentOf_α]

/-- If `S` contains a dart of every vertex of the map, then a submap on `S` has as many vertices as
the map. When the map has infinitely many vertices, both numbers are `0`. -/
theorem vertexCount_eq (h : M.IsSubmapOn S N e)
    (hmeet : ∀ d, ∃ s ∈ S, M.vertexOf s = M.vertexOf d) : N.vertexCount = M.vertexCount := by
  rw [vertexCount_def, vertexCount_def]
  refine Function.Semiconj.orbitCount_eq_of_inducedMap h.apply_σ h.injective h.range_eq ?_
  simpa only [vertexOf_eq_vertexOf_iff] using hmeet

/-- **Submaps are unique up to isomorphism over `S`.** Two presentations of submaps on the same
set of darts differ by an isomorphism of maps. -/
theorem exists_equiv {N' : CombinatorialMap E'} {e' : E' → D} (h : M.IsSubmapOn S N e)
    (h' : M.IsSubmapOn S N' e') :
    ∃ g : E ≃ E', (∀ x, e' (g x) = e x) ∧ ∀ x, g (N.σ x) = N'.σ (g x) ∧ g (N.α x) = N'.α (g x) := by
  let g : E ≃ E' := (Equiv.ofInjective e h.injective).trans
    ((Set.equivOfEq (h.range_eq.trans h'.range_eq.symm)).trans
      (Equiv.ofInjective e' h'.injective).symm)
  have hg (x : E) : e' (g x) = e x := by
    simp [g, Equiv.apply_ofInjective_symm]
  refine ⟨g, hg, fun x ↦ ⟨h'.injective ?_, h'.injective ?_⟩⟩
  · rw [hg, h.apply_σ, h'.apply_σ, hg]
  · rw [hg, h.apply_α, h'.apply_α, hg]

/-- A presentation of a submap transported along an isomorphism of maps is again a presentation of
the submap. Together with `TauCeti.CombinatorialMap.IsSubmapOn.exists_equiv`, the presentations of
the submap on `S` are exactly the isomorphic copies of one of them. -/
theorem comp_equiv {N' : CombinatorialMap E'} (h : M.IsSubmapOn S N e) (g : E' ≃ E)
    (hσ : ∀ x, g (N'.σ x) = N.σ (g x)) (hα : ∀ x, g (N'.α x) = N.α (g x)) :
    M.IsSubmapOn S N' (e ∘ g) :=
  ⟨h.injective.comp g.injective, by rw [range_comp, g.range_eq_univ, image_univ, h.range_eq],
    fun x ↦ ⟨by simp [hα, h.apply_α], by simp [hσ, h.apply_σ]⟩⟩

/-- **A presentation of a connected submap is determined by one dart.** Two presentations of the
submap on `S` by the same connected map that agree at one dart are equal. -/
theorem eq_of_apply_eq {e' : E → D} (h : M.IsSubmapOn S N e) (h' : M.IsSubmapOn S N e')
    (hN : N.IsConnected) {x : E} (hx : e x = e' x) : e = e' := by
  obtain ⟨g, hg, hgN⟩ := h.exists_equiv h'
  have hfix : g • N = N := by
    rwa [smul_eq_transport, transport_eq_iff]
  have hg1 : g = 1 := hN.eq_one_of_smul_eq_of_apply_eq hfix (h'.injective ((hg x).trans hx))
  exact funext fun y ↦ by rw [← hg y, hg1, Perm.one_apply]

end IsSubmapOn

variable (M) in
/-- The submap on the set of all darts is the map itself. -/
theorem isSubmapOn_univ : M.IsSubmapOn univ M id :=
  isSubmapOn_iff.2 ⟨injective_id, range_id, fun x ↦ by simp [inducedMap_of_apply_mem]⟩

/-- A submap of a transported map is a submap of the original map, on the preimage of the set of
darts. -/
@[simp]
theorem isSubmapOn_transport_iff {D' : Type*} (g : D ≃ D') {S : Set D'} {e : E → D'} :
    (M.transport g).IsSubmapOn S N e ↔ M.IsSubmapOn (g ⁻¹' S) N (g.symm ∘ e) := by
  have hσ : Function.Semiconj g M.σ (g.permCongr M.σ) := g.semiconj_conj M.σ
  have hind (x : E) : inducedMap (g.permCongr M.σ) S (e x) =
      g (inducedMap M.σ (g ⁻¹' S) (g.symm (e x))) := by
    rw [(hσ.semiconj_inducedMap S).eq, g.apply_symm_apply]
  simp only [isSubmapOn_iff, transport_σ, transport_α, permCongr_apply, comp_apply, hind,
    g.symm_apply_eq, g.symm.injective.of_comp_iff, range_comp, g.symm.image_eq_preimage_symm,
    symm_symm, g.surjective.preimage_injective.eq_iff]

/-- The presentations of a submap by a transported map are those by the original map, composed with
the bijection of the darts. -/
@[simp]
theorem isSubmapOn_transport_right_iff (g : E ≃ E') {e : E' → D} :
    M.IsSubmapOn S (N.transport g) e ↔ M.IsSubmapOn S N (e ∘ g) := by
  refine ⟨fun h ↦ h.comp_equiv g (by simp) (by simp), fun h ↦ ?_⟩
  simpa [comp_assoc] using
    h.comp_equiv (N' := N.transport g) g.symm (by simp) (by simp)

end CombinatorialMap

namespace LocallyFiniteMap

variable {D : Type*} (M : LocallyFiniteMap D)

/-! ### Finiteness of vertices and balls -/

/-- **A vertex of a locally finite map has finitely many darts.** -/
theorem finite_preimage_vertexOf (v : M.Vertex) : (M.vertexOf ⁻¹' {v}).Finite := by
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  refine (Perm.finite_setOf_sameCycle_of_mem_periodicPts (M.σ_periodic d)).subset fun d' hd' ↦ ?_
  exact (M.vertexOf_eq_vertexOf_iff.1 hd').symm

/-- A vertex of a locally finite map has finitely many neighbours in its graph. -/
theorem finite_neighborSet_graph (v : M.Vertex) : (M.graph.neighborSet v).Finite :=
  ((M.finite_preimage_vertexOf v).image _).subset (M.neighborSet_graph_subset v)

/-- In a locally finite map, finitely many darts start at distance `< r` from the vertex of `ρ`. -/
theorem finite_setOf_rootDist_lt (ρ : D) (r : ℕ) : {d | M.rootDist ρ d < r}.Finite := by
  have hB : (M.graph.ball (M.vertexOf ρ) r).Finite :=
    SimpleGraph.finite_ball M.finite_neighborSet_graph _ r
  refine (hB.preimage' fun v _ ↦ M.finite_preimage_vertexOf v).subset fun d hd ↦ ?_
  rwa [Set.mem_preimage, SimpleGraph.mem_ball, ← CombinatorialMap.rootDist_def,
    CombinatorialMap.rootDist_comm]

/-- **The balls of a locally finite map are finite**: the darts of the edges meeting the ball of
radius `r` around the vertex of `ρ` form a finite set. -/
theorem finite_ballDarts (ρ : D) (r : ℕ) : (M.ballDarts ρ r).Finite := by
  have h := M.finite_setOf_rootDist_lt ρ r
  exact (h.union (h.preimage M.α.injective.injOn)).subset fun _ hd ↦
    CombinatorialMap.mem_ballDarts_iff_rootDist_lt.1 hd

/-! ### The submap on a set of darts -/

variable (S : Set D) (hS : MapsTo M.α S S)

/-- The first return of the rotation of a locally finite map to a set of darts is a bijection of
the set. -/
theorem bijOn_inducedMap_σ : BijOn (inducedMap M.σ S) S S :=
  bijOn_inducedMap_of_subset_periodicPts fun _ _ ↦ M.σ_periodic _

/-- The submap of a locally finite map on a set `S` of darts closed under the edge involution: the
edge involution restricted to `S`, and the first return of the rotation to `S`. -/
noncomputable def submap : LocallyFiniteMap S where
  σ := (M.bijOn_inducedMap_σ S).equiv _
  α := M.α.subtypePerm fun d ↦ ⟨fun h ↦ by simpa using hS h, fun h ↦ hS h⟩
  α_involutive d := Subtype.ext (M.α_α d)
  α_free d h := M.α_free d (congrArg Subtype.val h)
  σ_periodic d := by
    obtain ⟨n, hn, hd⟩ :=
      mem_periodicPts.1 (mem_periodicPts_inducedMap (M.σ_periodic d) d.property)
    refine mk_mem_periodicPts hn (Subtype.val_injective ?_)
    exact (Semiconj.iterate_right (M.bijOn_inducedMap_σ S).equiv_apply n d).trans hd

variable {M S}

/-- The rotation of the submap is the first return of the rotation. -/
@[simp]
theorem coe_submap_σ_apply (d : S) : ((M.submap S hS).σ d : D) = inducedMap M.σ S d :=
  (M.bijOn_inducedMap_σ S).equiv_apply d

/-- The edge involution of the submap is the edge involution of the map. -/
@[simp]
theorem coe_submap_α_apply (d : S) : ((M.submap S hS).α d : D) = M.α d :=
  (rfl)

/-- **The submap on `S` is presented by the inclusion of `S`.** -/
theorem isSubmapOn_submap :
    M.IsSubmapOn S (M.submap S hS).toCombinatorialMap Subtype.val :=
  ⟨Subtype.val_injective, Subtype.range_val, fun d ↦
    ⟨coe_submap_α_apply hS d, coe_submap_σ_apply hS d⟩⟩

end LocallyFiniteMap

end TauCeti
