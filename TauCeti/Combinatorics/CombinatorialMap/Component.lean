/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.GroupTheory.GroupAction.Closure

/-!
# The connected components of a combinatorial map

The connected components of a combinatorial map `M` are the orbits of its cartographic group on the
darts. Each component `c` is a map on its own: the rotation and the edge involution of `M` send
the darts of `c` to darts of `c`, and `M.component c` is their restriction. It is connected, and
its vertices, edges and faces are those of `M` that lie in `c`, with the same degrees.

If a map has finitely many vertices, then their number is the sum of those of the components, and
likewise for the edges and for the faces. For a map on finitely many darts, the Euler
characteristic is also the sum of those of the components. Since a connected map has Euler
characteristic at most `2`, a map with `c` components has Euler characteristic `2 c` exactly when
all its components are planar.

## Main definitions

* `TauCeti.CombinatorialMap.componentOf`: the connected component that contains a dart.
* `TauCeti.CombinatorialMap.component`: the map on the darts of a connected component.
* `TauCeti.CombinatorialMap.IsConnectedAt`: every dart lies in the component of a given dart, or
  there is no dart.

## Main statements

* `TauCeti.CombinatorialMap.totalGenus_eq_sum_genus_component`: total genus is the sum of
  component genera, including the empty sum for a map without darts.
* `TauCeti.CombinatorialMap.totalGenus_eq_zero_iff`: it vanishes iff every component is planar.
* `TauCeti.CombinatorialMap.isConnected_component`: a component is a connected map.
* `TauCeti.CombinatorialMap.IsConnectedAt.eulerChar_add_le_two`,
  `TauCeti.CombinatorialMap.IsConnectedAt.eulerChar_add_eq_two_iff`: the bound on the Euler
  characteristic and the criterion for planarity for a map with an optional root.
* `TauCeti.CombinatorialMap.vertexOf_component_eq_iff`,
  `TauCeti.CombinatorialMap.edgeOf_component_eq_iff`,
  `TauCeti.CombinatorialMap.faceOf_component_eq_iff`: two darts of a component lie in the same cell
  of the component iff they lie in the same cell of the map.
* `TauCeti.CombinatorialMap.eulerChar_eq_sum_component`: the Euler characteristic is the sum of
  those of the components.
* `TauCeti.CombinatorialMap.eulerChar_eq_two_mul_card_connectedComponent_iff`: a map with `c`
  components has Euler characteristic `2 c` iff all its components are planar.

The files `Basic.lean` and `Invariants.lean` in
`TauCeti/Combinatorics/PermutationTriple/OrbitDecomposition` contain the same decomposition for
permutation triples of a finite set `Fin n`; there, each component is relabelled by some `Fin m`.

## References

* S. K. Lando, A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of
  Mathematical Sciences 141, Springer 2004, §1.5.
-/

open Equiv Function

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-! ### The component of a dart -/

/-- The connected component that contains a dart. -/
def componentOf (d : D) : M.ConnectedComponent := Quotient.mk'' d

theorem componentOf_def (d : D) : M.componentOf d = Quotient.mk'' d := (rfl)

/-- Two darts lie in the same component iff they lie in one orbit of the cartographic group. -/
theorem componentOf_eq_componentOf_iff {d d' : D} :
    M.componentOf d = M.componentOf d' ↔ d ∈ MulAction.orbit M.cartographicGroup d' :=
  Quotient.eq''

/-- Every component contains a dart. -/
theorem componentOf_surjective : Surjective M.componentOf := Quotient.mk''_surjective

/-- The representative of a component lies in this component. -/
@[simp]
theorem componentOf_out (c : M.ConnectedComponent) : M.componentOf c.out = c := Quotient.out_eq' c

/-- Two darts at the same vertex lie in the same component. -/
theorem componentOf_eq_of_vertexOf_eq {d d' : D} (h : M.vertexOf d = M.vertexOf d') :
    M.componentOf d = M.componentOf d' :=
  M.componentOf_eq_componentOf_iff.2 (M.mem_orbit_cartographicGroup_of_vertexOf_eq h.symm)

/-- Two darts in the same face lie in the same component. -/
theorem componentOf_eq_of_faceOf_eq {d d' : D} (h : M.faceOf d = M.faceOf d') :
    M.componentOf d = M.componentOf d' :=
  M.componentOf_eq_componentOf_iff.2 (M.mem_orbit_cartographicGroup_of_faceOf_eq h.symm)

/-- The rotation does not change the component of a dart. -/
@[simp]
theorem componentOf_σ (d : D) : M.componentOf (M.σ d) = M.componentOf d :=
  M.componentOf_eq_of_vertexOf_eq (M.vertexOf_σ d)

/-- The two darts of an edge lie in the same component. -/
@[simp]
theorem componentOf_α (d : D) : M.componentOf (M.α d) = M.componentOf d :=
  M.componentOf_eq_componentOf_iff.2 ⟨⟨M.α, M.α_mem_cartographicGroup⟩, rfl⟩

/-- Two darts on the same edge lie in the same component. -/
theorem componentOf_eq_of_edgeOf_eq {d d' : D} (h : M.edgeOf d = M.edgeOf d') :
    M.componentOf d = M.componentOf d' := by
  obtain rfl | rfl := M.edgeOf_eq_edgeOf_iff.1 h
  · rfl
  · simp

variable {M} in
/-- A function on the darts that is constant along the rotation and along the edge involution is
constant on the connected components. -/
theorem apply_eq_of_componentOf_eq {β : Sort*} {f : D → β} (hσ : ∀ d, f (M.σ d) = f d)
    (hα : ∀ d, f (M.α d) = f d) {d d' : D} (h : M.componentOf d = M.componentOf d') :
    f d = f d' := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := M.componentOf_eq_componentOf_iff.1 h
  rw [← closure_pair_eq_cartographicGroup] at hg
  exact apply_eq_of_mem_closure (f := f) (by rintro _ (rfl | rfl) z; exacts [hσ z, hα z]) hg d'

/-- A map is connected iff it has a dart and all its darts lie in the same component. -/
theorem isConnected_iff_componentOf_eq :
    M.IsConnected ↔ Nonempty D ∧ ∀ d d', M.componentOf d = M.componentOf d' := by
  simp only [isConnected_iff, componentOf_eq_componentOf_iff, MulAction.mem_orbit_iff,
    MulAction.isPretransitive_iff]
  rw [forall_comm]

variable {M} in
/-- All darts of a connected map lie in the same component. -/
theorem IsConnected.componentOf_eq (hM : M.IsConnected) (d d' : D) :
    M.componentOf d = M.componentOf d' :=
  (M.isConnected_iff_componentOf_eq.1 hM).2 d d'

/-- The map is *connected at* `a`, where `a` is a dart or `none`, if every dart lies in the
component of a dart in `a`. For a dart `r`, the map is connected at `some r` iff it is connected; it
is connected at `none` iff it has no dart. In this way the map without darts, which stands for a
single vertex, can be treated as a connected map without a root. -/
def IsConnectedAt (a : Option D) : Prop := ∀ d, ∃ r ∈ a, M.componentOf d = M.componentOf r

variable {M} in
/-- Unfolding formula for `TauCeti.CombinatorialMap.IsConnectedAt`. -/
theorem isConnectedAt_iff {a : Option D} :
    M.IsConnectedAt a ↔ ∀ d, ∃ r ∈ a, M.componentOf d = M.componentOf r := Iff.rfl

variable {M} in
/-- A map is connected at `none` iff it has no dart. -/
@[simp]
theorem isConnectedAt_none_iff : M.IsConnectedAt none ↔ IsEmpty D := by
  simp [isConnectedAt_iff, isEmpty_iff]

variable {M} in
/-- A map is connected at a dart iff it is connected. -/
@[simp]
theorem isConnectedAt_some_iff {r : D} : M.IsConnectedAt (some r) ↔ M.IsConnected := by
  simp only [isConnectedAt_iff, Option.mem_some_iff, exists_eq_left',
    isConnected_iff_componentOf_eq]
  exact ⟨fun h ↦ ⟨⟨r⟩, fun d d' ↦ (h d).trans (h d').symm⟩, fun h d ↦ h.2 d r⟩

/-- On finitely many darts, the Euler characteristic of a map that is connected at `a` is at most
`2`. If `a = none`, then the map has no dart, and the value `2` of a single vertex on the sphere is
used instead of `0`. -/
theorem IsConnectedAt.eulerChar_add_le_two [Finite D] {M : CombinatorialMap D} {a : Option D}
    (hM : M.IsConnectedAt a) : (M.eulerChar + if a.isNone then 2 else 0) ≤ 2 := by
  rcases a with _ | r
  · have := isConnectedAt_none_iff.1 hM
    simp
  · simpa using (isConnectedAt_some_iff.1 hM).eulerChar_le_two

/-- On finitely many darts, a map that is connected at `a` has the largest possible Euler
characteristic `2` iff it is planar or `a = none`. If `a = none`, then the map has no dart, and the
value `2` of a single vertex on the sphere is used instead of `0`. -/
theorem IsConnectedAt.eulerChar_add_eq_two_iff [Finite D] {M : CombinatorialMap D} {a : Option D}
    (hM : M.IsConnectedAt a) :
    (M.eulerChar + if a.isNone then 2 else 0) = 2 ↔ ∀ r ∈ a, M.IsPlanar := by
  rcases a with _ | r
  · have := isConnectedAt_none_iff.1 hM
    simp
  · simp [isPlanar_iff, isConnectedAt_some_iff.1 hM]

/-! ### The map on a component -/

section Component

variable (c : M.ConnectedComponent)

/-- The map on the darts of a connected component: the restriction of the rotation and of the edge
involution. -/
def component : CombinatorialMap {d // M.componentOf d = c} where
  σ := M.σ.subtypePerm fun d ↦ by rw [componentOf_σ]
  α := M.α.subtypePerm fun d ↦ by rw [componentOf_α]
  α_involutive d := Subtype.ext (M.α_α d)
  α_free d h := M.α_free d (congrArg Subtype.val h)

variable {M c}

/-- The rotation of a component is the restriction of the rotation. -/
@[simp]
theorem coe_component_σ_apply (d : {d // M.componentOf d = c}) :
    ((M.component c).σ d : D) = M.σ d := (rfl)

/-- The edge involution of a component is the restriction of the edge involution. -/
@[simp]
theorem coe_component_α_apply (d : {d // M.componentOf d = c}) :
    ((M.component c).α d : D) = M.α d := (rfl)

/-- The inclusion of a component carries the face permutation to the face permutation. -/
theorem coe_component_facePerm_apply (d : {d // M.componentOf d = c}) :
    ((M.component c).facePerm d : D) = M.facePerm d := by
  simp

/-- The rotation of a component as a restricted permutation. -/
theorem component_σ : (M.component c).σ = M.σ.subtypePerm fun d ↦ by simp := (rfl)

/-- The edge involution of a component as a restricted permutation. -/
theorem component_α : (M.component c).α = M.α.subtypePerm fun d ↦ by simp := (rfl)

/-- Two darts of a component start at the same vertex of the component iff they start at the same
vertex of the map. -/
@[simp]
theorem vertexOf_component_eq_iff {d d' : {d // M.componentOf d = c}} :
    (M.component c).vertexOf d = (M.component c).vertexOf d' ↔ M.vertexOf d = M.vertexOf d' := by
  rw [vertexOf_eq_vertexOf_iff, vertexOf_eq_vertexOf_iff, component_σ, Perm.sameCycle_subtypePerm]

/-- Two darts of a component lie on the same edge of the component iff they lie on the same edge of
the map. -/
@[simp]
theorem edgeOf_component_eq_iff {d d' : {d // M.componentOf d = c}} :
    (M.component c).edgeOf d = (M.component c).edgeOf d' ↔ M.edgeOf d = M.edgeOf d' := by
  simp only [edgeOf_eq_edgeOf_iff, Subtype.ext_iff, coe_component_α_apply]

/-- The face permutation of a component is the restriction of the face permutation. -/
theorem facePerm_component : (M.component c).facePerm =
    M.facePerm.subtypePerm fun d ↦ by simp :=
  Equiv.ext fun d ↦ Subtype.ext (coe_component_facePerm_apply d)

/-- Two darts of a component lie in the same face of the component iff they lie in the same face of
the map. -/
@[simp]
theorem faceOf_component_eq_iff {d d' : {d // M.componentOf d = c}} :
    (M.component c).faceOf d = (M.component c).faceOf d' ↔ M.faceOf d = M.faceOf d' := by
  rw [faceOf_eq_faceOf_iff, faceOf_eq_faceOf_iff, facePerm_component, Perm.sameCycle_subtypePerm]

/-- The degree of a vertex of a component is its degree in the map. -/
@[simp]
theorem vertexDegree_component (d : {d // M.componentOf d = c}) :
    (M.component c).vertexDegree d = M.vertexDegree d := by
  rw [vertexDegree_def, vertexDegree_def]
  exact (Semiconj.minimalPeriod_eq_of_injective (f := Subtype.val) coe_component_σ_apply
    Subtype.val_injective d).symm

/-- The degree of a face of a component is its degree in the map. -/
@[simp]
theorem faceDegree_component (d : {d // M.componentOf d = c}) :
    (M.component c).faceDegree d = M.faceDegree d := by
  rw [faceDegree_def, faceDegree_def]
  exact (Semiconj.minimalPeriod_eq_of_injective (f := Subtype.val) coe_component_facePerm_apply
    Subtype.val_injective d).symm

variable (M c)

/-- **A connected component is a connected map.** -/
@[simp]
theorem isConnected_component : (M.component c).IsConnected := by
  obtain ⟨d₀, rfl⟩ := M.componentOf_surjective c
  refine (isConnected_iff_forall_invariant _).2 ⟨⟨d₀, rfl⟩, fun p hσ hα ⟨d, hd⟩ ⟨d', hd'⟩ hp ↦ ?_⟩
  -- Extended by `False` to the darts of the map, the property `p` is still invariant.
  have hinv {τ : Perm D} {τ' : Perm {d // M.componentOf d = M.componentOf d₀}}
      (hτ : ∀ d, (τ' d : D) = τ d) (hc : ∀ x, M.componentOf (τ x) = M.componentOf x)
      (hp : ∀ d, p (τ' d) ↔ p d) (x : D) : (∃ h, p ⟨τ x, h⟩) = ∃ h, p ⟨x, h⟩ := by
    have hx (h) : p ⟨τ x, (hc x).trans h⟩ ↔ p ⟨x, h⟩ := by
      rw [← hp ⟨x, h⟩, (Subtype.ext (hτ ⟨x, h⟩) : τ' ⟨x, h⟩ = ⟨τ x, (hc x).trans h⟩)]
    exact propext ⟨fun ⟨h, hpx⟩ ↦ ⟨(hc x).symm.trans h, (hx _).1 hpx⟩,
      fun ⟨h, hpx⟩ ↦ ⟨_, (hx h).2 hpx⟩⟩
  have key := apply_eq_of_componentOf_eq
    (f := fun x ↦ ∃ h : M.componentOf x = M.componentOf d₀, p ⟨x, h⟩)
    (hinv coe_component_σ_apply M.componentOf_σ hσ)
    (hinv coe_component_α_apply M.componentOf_α hα) (hd.trans hd'.symm)
  exact (key.mp ⟨hd, hp⟩).elim fun _ h ↦ h

end Component

/-! ### Counts -/

section Counts

variable [Fintype M.ConnectedComponent]

/-- If a map has finitely many vertices, then their number is the sum of the numbers of vertices of
its components. -/
theorem vertexCount_eq_sum_component [Finite M.Vertex] :
    M.vertexCount = ∑ c, (M.component c).vertexCount := by
  simp only [vertexCount_def, component_σ]
  exact Perm.orbitCount_eq_sum_subtypePerm _ _ M.componentOf_σ

/-- If a map has finitely many edges, then their number is the sum of the numbers of edges of its
components. -/
theorem edgeCount_eq_sum_component [Finite M.Edge] :
    M.edgeCount = ∑ c, (M.component c).edgeCount := by
  simp only [edgeCount_def, component_α]
  exact Perm.orbitCount_eq_sum_subtypePerm _ _ M.componentOf_α

/-- If a map has finitely many faces, then their number is the sum of the numbers of faces of its
components. -/
theorem faceCount_eq_sum_component [Finite M.Face] :
    M.faceCount = ∑ c, (M.component c).faceCount := by
  simp only [faceCount_def, facePerm_component]
  exact Perm.orbitCount_eq_sum_subtypePerm _ _ fun d ↦ by simp

variable [Finite D]

/-- **The Euler characteristic of a map is the sum of those of its components.** -/
theorem eulerChar_eq_sum_component : M.eulerChar = ∑ c, (M.component c).eulerChar := by
  simp only [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, M.vertexCount_eq_sum_component,
    M.edgeCount_eq_sum_component, M.faceCount_eq_sum_component, Nat.cast_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

omit [Fintype M.ConnectedComponent] in
/-- **The Euler characteristic detects planarity of the components.** A map with `c` connected
components has Euler characteristic `2 c` iff all its components are planar. By
`TauCeti.CombinatorialMap.eulerChar_le_two_mul_card_connectedComponent`, it is at most `2 c` for
every map. -/
theorem eulerChar_eq_two_mul_card_connectedComponent_iff :
    M.eulerChar = 2 * Nat.card M.ConnectedComponent ↔ ∀ c, (M.component c).IsPlanar := by
  have := Fintype.ofFinite M.ConnectedComponent
  have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (g := fun _ ↦ (2 : ℤ))
    fun c _ ↦ (M.isConnected_component c).eulerChar_le_two
  rw [← M.eulerChar_eq_sum_component] at h
  simpa [isPlanar_iff, mul_comm] using h

end Counts

variable [Finite D]

/-- Total genus is additive over the connected components of a map. -/
theorem totalGenus_eq_sum_genus_component [Fintype M.ConnectedComponent] :
    M.totalGenus = ∑ c, (M.component c).genus := by
  have h := M.two_mul_totalGenus
  rw [M.eulerChar_eq_sum_component] at h
  simp only [← fun c ↦ (M.isConnected_component c).two_sub_two_mul_genus,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Nat.cast_sum, Nat.card_eq_fintype_card] at h
  omega

/-- Total genus vanishes exactly when every component is planar. -/
theorem totalGenus_eq_zero_iff :
    M.totalGenus = 0 ↔ ∀ c, (M.component c).IsPlanar := by
  rw [← M.eulerChar_eq_two_mul_card_connectedComponent_iff]
  have := M.two_mul_totalGenus
  omega

end CombinatorialMap

end TauCeti
