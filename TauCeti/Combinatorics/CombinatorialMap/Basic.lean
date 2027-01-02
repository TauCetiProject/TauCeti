/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.Combinatorics.PermutationTriple.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit

/-!
# Combinatorial maps and their cells

A *combinatorial map* on a type `D` of darts is a pair of permutations of `D`: the rotation `σ`,
which sends a dart to the next dart clockwise around its vertex, and the edge involution `α`, a
fixed-point-free involution, which sends a dart to the opposite dart of its edge. The face
permutation is `φ = σ * α`: from `d`, cross the edge of `d`, then turn around the vertex reached.

The vertices, edges and faces are the cycles of `σ`, `α` and `φ`, fixed points included, as
quotients by `Equiv.Perm.SameCycle.setoid`. Their numbers are the orbit counts
`TauCeti.orbitCount`, and the degree of the vertex or the face of a dart is the length of its
cycle, `Function.minimalPeriod`. Loops and multiple edges are allowed. The type `D` can be
infinite. The counts are natural cardinalities: a count is `0` when there are infinitely many
cells of its kind. A degree is `0` when the cycle of the dart is infinite.

When the face of `d` is finite (for instance when `D` is finite), it is a closed walk in the
underlying multigraph: the periodic orbit `d, φ d, φ² d, ...` of `d` under `φ` goes along the edge
of each dart from its vertex to the vertex of the next dart, and the last dart goes back to the
vertex of `d`. For an infinite face the periodic orbit of `d` is empty.

A numbering `e : D ≃ Fin n` of the darts turns a map into a permutation triple
`(σ, α, (α σ)⁻¹)` of degree `n` whose second component is a fixed-point-free involution. Since
`(α σ)⁻¹ = α φ⁻¹ α⁻¹`, the face of `d` corresponds to the cycle of the third component through
`e (α d)`, with the same length.

## Main definitions

* `TauCeti.PermutationTriple.IsMapTriple`: a permutation triple whose second component is a
  perfect matching.
* `TauCeti.CombinatorialMap`: a map on a type of darts, with `facePerm`, the cell types `Vertex`,
  `Edge`, `Face`, the projections `vertexOf`, `edgeOf`, `faceOf`, the counts `vertexCount`,
  `edgeCount`, `faceCount` and the degrees `vertexDegree`, `faceDegree`.
* `TauCeti.CombinatorialMap.ofFacePerm`: the map with a given face permutation and edge involution.
* `TauCeti.CombinatorialMap.multigraph`: the underlying multigraph on the vertices and edges.
* `TauCeti.CombinatorialMap.toPermutationTriple`: the permutation triple of a map through a
  numbering of its darts, and `TauCeti.CombinatorialMap.equivMapTriple`, the equivalence between
  maps on `D` and map triples of degree `n` for a numbering `D ≃ Fin n`.

## Main statements

* `TauCeti.CombinatorialMap.ext_facePerm`: a map is determined by `φ` and `α`.
* `TauCeti.CombinatorialMap.two_mul_edgeCount`: every edge has two darts.
* `TauCeti.CombinatorialMap.natCard_faceDegree_eq_inner_add` separates the root face from
  the count of faces of a given degree.
* `TauCeti.CombinatorialMap.sum_vertexDegree`, `TauCeti.CombinatorialMap.sum_faceDegree`: the
  vertex degrees and the face degrees both sum to the number of darts.
* `TauCeti.CombinatorialMap.birkhoffSum_σ_vertexDegree`: the sum of a function along the rotation at
  a vertex is its sum over the darts of this vertex.
* `TauCeti.CombinatorialMap.mul_faceCount_eq_two_mul_edgeCount`: if every face has degree `k`, then
  `k` times the number of faces is twice the number of edges;
  `TauCeti.CombinatorialMap.mul_faceCount_le_two_mul_edgeCount` is the inequality for faces of
  degree at least `k`;
  `TauCeti.CombinatorialMap.faceDegree_add_mul_faceCount` is the version in which one face can have
  another degree.
* `TauCeti.CombinatorialMap.edgeOf_eq_edgeOf_iff`: two darts give the same edge iff they agree or
  are opposite; `TauCeti.CombinatorialMap.isLink_edgeOf` and
  `TauCeti.CombinatorialMap.isLoopAt_edgeOf_iff` describe the multigraph, and
  `TauCeti.CombinatorialMap.simple_multigraph_iff` says when it has no loops and multiple edges;
  `TauCeti.CombinatorialMap.simple_iff_injOn` is the version for its subgraphs.
* `TauCeti.CombinatorialMap.isLink_edgeOf_facePerm`,
  `TauCeti.CombinatorialMap.chain_periodicOrbit_facePerm`: the edge of `d` links the vertex of `d`
  to the vertex of `φ d`, so for a finite face the periodic orbit of `d` under `φ` is the boundary
  walk of the face.
* `TauCeti.CombinatorialMap.orbitCount_toPermutationTriple_σ0`,
  `TauCeti.CombinatorialMap.orbitCount_toPermutationTriple_σ1`,
  `TauCeti.CombinatorialMap.orbitCount_toPermutationTriple_σinf`: the vertices, edges and faces
  are counted by the orbit counts of the three components of the triple.
* `TauCeti.CombinatorialMap.sameCycle_facePerm_iff`,
  `TauCeti.CombinatorialMap.vertexDegree_eq_minimalPeriod`,
  `TauCeti.CombinatorialMap.faceDegree_eq_minimalPeriod`: the face of `d` is the cycle of the third
  component through `e (α d)`, and the degrees are the cycle lengths in the triple.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §2 (vertices,
  edges and incidences) and §3 (the dual rotation, here `φ = σ α`).
-/

open Equiv Function

public section

namespace TauCeti

namespace PermutationTriple

/-- A permutation triple is a *map triple* when its second component is a perfect matching, that
is, a fixed-point-free involution. Then the first component is the rotation of a map on the `n`
darts and the second component is its edge involution. -/
def IsMapTriple {n : ℕ} (t : PermutationTriple n) : Prop :=
  IsPerfectMatching t.σ1

/-- A triple is a map triple exactly when its second component is a perfect matching. -/
theorem isMapTriple_iff {n : ℕ} {t : PermutationTriple n} :
    t.IsMapTriple ↔ IsPerfectMatching t.σ1 := Iff.rfl

end PermutationTriple

/-- A *combinatorial map* on a type `D` of darts: the rotation `σ` around the vertices and the
edge involution `α`, an involution without fixed points. -/
@[ext]
structure CombinatorialMap (D : Type*) where
  /-- The rotation: the next dart clockwise around the vertex of a dart. -/
  σ : Perm D
  /-- The edge involution: the opposite dart of the edge of a dart. -/
  α : Perm D
  /-- Crossing an edge twice returns to the dart. -/
  α_involutive : Involutive α
  /-- Every edge has two darts. -/
  α_free : ∀ d, α d ≠ d

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-- The edge involution of a map is a perfect matching of the darts. -/
theorem isPerfectMatching_α : IsPerfectMatching M.α :=
  isPerfectMatching_iff.2 ⟨M.α_involutive, M.α_free⟩

/-- Crossing the edge of a dart twice returns to the dart. -/
@[simp]
theorem α_α (d : D) : M.α (M.α d) = d := M.α_involutive d

/-- The edge involution is its own inverse. -/
@[simp]
theorem α_symm : M.α.symm = M.α := M.α_involutive.symm_eq_self_of_involutive

/-- The edge involution is its own inverse in the group of permutations of the darts. -/
@[simp]
theorem α_inv : M.α⁻¹ = M.α := by rw [Perm.inv_def, α_symm]

/-- There are finitely many maps on a finite type of darts. -/
instance [Finite D] : Finite (CombinatorialMap D) :=
  Finite.of_injective (fun M ↦ (M.σ, M.α)) fun _ _ h ↦
    CombinatorialMap.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! ### Faces and cells -/

/-- The face permutation `φ = σ * α`: from `d`, cross the edge of `d`, then turn around the
vertex reached. -/
def facePerm : Perm D := M.σ * M.α

/-- The face permutation is the product `σ * α`. -/
theorem facePerm_def : M.facePerm = M.σ * M.α := (rfl)

/-- The face permutation sends `d` to `σ (α d)`. -/
@[simp]
theorem facePerm_apply (d : D) : M.facePerm d = M.σ (M.α d) := (rfl)

/-- The rotation is the product `φ * α` of the face permutation and the edge involution. -/
@[simp]
theorem facePerm_mul_α : M.facePerm * M.α = M.σ := by
  ext d
  simp

variable {M} in
/-- A map is determined by its face permutation and its edge involution. -/
theorem ext_facePerm {M' : CombinatorialMap D} (hφ : M.facePerm = M'.facePerm)
    (hα : M.α = M'.α) : M = M' :=
  CombinatorialMap.ext (by rw [← M.facePerm_mul_α, hφ, hα, M'.facePerm_mul_α]) hα

/-- The map with face permutation `φ` and edge involution `α`, for a perfect matching `α` of the
darts: its rotation is `φ * α`. -/
def ofFacePerm (φ α : Perm D) (hα : IsPerfectMatching α) : CombinatorialMap D where
  σ := φ * α
  α := α
  α_involutive := hα.involutive
  α_free := (isPerfectMatching_iff.1 hα).2

/-- The rotation of the map with face permutation `φ` and edge involution `α` is `φ * α`. -/
@[simp]
theorem ofFacePerm_σ (φ : Perm D) {α : Perm D} (hα : IsPerfectMatching α) :
    (ofFacePerm φ α hα).σ = φ * α := (rfl)

/-- The edge involution of the map with face permutation `φ` and edge involution `α` is `α`. -/
@[simp]
theorem ofFacePerm_α (φ : Perm D) {α : Perm D} (hα : IsPerfectMatching α) :
    (ofFacePerm φ α hα).α = α := (rfl)

/-- The face permutation of the map with face permutation `φ` and edge involution `α` is `φ`. -/
@[simp]
theorem facePerm_ofFacePerm (φ : Perm D) {α : Perm D} (hα : IsPerfectMatching α) :
    (ofFacePerm φ α hα).facePerm = φ := by
  ext d
  simp [hα.involutive d]

/-- The vertices: the cycles of the rotation `σ`, fixed points included. -/
abbrev Vertex : Type _ := Quotient (Perm.SameCycle.setoid M.σ)

/-- The edges: the cycles of the edge involution `α`, each of two darts. -/
abbrev Edge : Type _ := Quotient (Perm.SameCycle.setoid M.α)

/-- The faces: the cycles of the face permutation `φ`, fixed points included. -/
abbrev Face : Type _ := Quotient (Perm.SameCycle.setoid M.facePerm)

/-- The vertex at which a dart starts. -/
def vertexOf (d : D) : M.Vertex := Quotient.mk _ d

/-- The edge that contains a dart. -/
def edgeOf (d : D) : M.Edge := Quotient.mk _ d

/-- The face in which a dart lies. -/
def faceOf (d : D) : M.Face := Quotient.mk _ d

/-- The vertex of a dart is its class in the quotient by the cycles of the rotation. -/
theorem vertexOf_def (d : D) : M.vertexOf d = Quotient.mk _ d := (rfl)

/-- The edge of a dart is its class in the quotient by the cycles of the edge involution. -/
theorem edgeOf_def (d : D) : M.edgeOf d = Quotient.mk _ d := (rfl)

/-- The face of a dart is its class in the quotient by the cycles of the face permutation. -/
theorem faceOf_def (d : D) : M.faceOf d = Quotient.mk _ d := (rfl)

/-- Two darts start at the same vertex iff they lie in one cycle of the rotation. -/
theorem vertexOf_eq_vertexOf_iff {d d' : D} :
    M.vertexOf d = M.vertexOf d' ↔ M.σ.SameCycle d d' :=
  Quotient.eq

/-- Two darts lie in the same face iff they lie in one cycle of the face permutation. -/
theorem faceOf_eq_faceOf_iff {d d' : D} :
    M.faceOf d = M.faceOf d' ↔ M.facePerm.SameCycle d d' :=
  Quotient.eq

/-- The darts of the face of `d` are those on the cycle of `d` under the face permutation. -/
theorem preimage_faceOf_singleton (d : D) :
    M.faceOf ⁻¹' {M.faceOf d} = {d' | M.facePerm.SameCycle d d'} := by
  ext d'
  rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, faceOf_eq_faceOf_iff, Set.mem_ofPred_eq]

/-- The darts outside the face of `r`, whether that face is finite or infinite. -/
def offFace (r : D) : Set D := {d | ¬ M.facePerm.SameCycle r d}

/-- The surviving darts are the complement of the marked face, even when that face is infinite. -/
theorem offFace_def (r : D) : M.offFace r = {d | M.facePerm.SameCycle r d}ᶜ := (rfl)

/-- A dart outside the face of `r` lies in a different cycle of the face permutation. -/
theorem mem_offFace {r d : D} : d ∈ M.offFace r ↔ ¬ M.facePerm.SameCycle r d := Iff.rfl

/-- A dart survives the removal of the face of `r` exactly when it is on a different face. -/
@[simp]
theorem mem_offFace_iff_faceOf_ne {r d : D} : d ∈ M.offFace r ↔ M.faceOf d ≠ M.faceOf r := by
  rw [mem_offFace, ← M.faceOf_eq_faceOf_iff, ne_comm]

/-- Taking the next dart of a face preserves membership in the complement of any face. -/
theorem facePerm_mem_offFace_iff {r d : D} :
    M.facePerm d ∈ M.offFace r ↔ d ∈ M.offFace r := by
  simpa only [mem_offFace] using not_congr (Perm.sameCycle_apply_right (f := M.facePerm))

/-- Two darts give the same edge iff they agree or are opposite. -/
theorem edgeOf_eq_edgeOf_iff {d d' : D} : M.edgeOf d = M.edgeOf d' ↔ d' = d ∨ d' = M.α d :=
  Quotient.eq.trans (Perm.sameCycle_comm.trans (M.α_involutive.sameCycle_iff d' d))

/-- Every vertex is the vertex of a dart. -/
theorem vertexOf_surjective : Surjective M.vertexOf := Quotient.mk_surjective

/-- Every edge is the edge of a dart. -/
theorem edgeOf_surjective : Surjective M.edgeOf := Quotient.mk_surjective

/-- Every face is the face of a dart. -/
theorem faceOf_surjective : Surjective M.faceOf := Quotient.mk_surjective

/-- The representative `v.out` of a vertex `v` starts at `v`. -/
@[simp]
theorem vertexOf_out (v : M.Vertex) : M.vertexOf v.out = v := Quotient.out_eq v

/-- The representative `e.out` of an edge `e` lies in `e`. -/
@[simp]
theorem edgeOf_out (e : M.Edge) : M.edgeOf e.out = e := Quotient.out_eq e

/-- The representative `f.out` of a face `f` lies in `f`. -/
@[simp]
theorem faceOf_out (f : M.Face) : M.faceOf f.out = f := Quotient.out_eq f

/-- The rotation does not change the vertex of a dart. -/
@[simp]
theorem vertexOf_σ (d : D) : M.vertexOf (M.σ d) = M.vertexOf d :=
  M.vertexOf_eq_vertexOf_iff.2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))

/-- The inverse rotation does not change the vertex of a dart. -/
@[simp]
theorem vertexOf_σ_symm (d : D) : M.vertexOf (M.σ.symm d) = M.vertexOf d :=
  M.vertexOf_eq_vertexOf_iff.2 (Perm.sameCycle_symm_apply_left.2 (Perm.SameCycle.refl _ _))

/-- A function on the darts is invariant under the rotation iff it is the composition of a function
on the vertices with the projection from the darts to the vertices. -/
theorem comp_σ_eq_self_iff {β : Type*} {a : D → β} :
    a ∘ M.σ = a ↔ ∃ c : M.Vertex → β, c ∘ M.vertexOf = a := by
  constructor
  · intro ha
    refine ⟨(invariantColouringEquiv M.σ).symm ⟨a, ha⟩, funext fun d ↦ ?_⟩
    exact invariantColouringEquiv_symm_apply M.σ ⟨a, ha⟩ d
  · rintro ⟨c, rfl⟩
    exact funext fun d ↦ congrArg c (M.vertexOf_σ d)

/-- The opposite dart lies in the same edge. -/
@[simp]
theorem edgeOf_α (d : D) : M.edgeOf (M.α d) = M.edgeOf d :=
  M.edgeOf_eq_edgeOf_iff.2 (Or.inr (M.α_α d).symm)

/-- The face permutation does not change the face of a dart. -/
theorem faceOf_facePerm (d : D) : M.faceOf (M.facePerm d) = M.faceOf d :=
  M.faceOf_eq_faceOf_iff.2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))

/-- The dart `σ (α d)`, the next dart of the face of `d`, lies in the face of `d`. -/
@[simp]
theorem faceOf_σ_α (d : D) : M.faceOf (M.σ (M.α d)) = M.faceOf d := M.faceOf_facePerm d

/-- The dart `σ d` lies in the face of the opposite dart `α d`: it is the next dart of this face. -/
theorem faceOf_σ (d : D) : M.faceOf (M.σ d) = M.faceOf (M.α d) := by
  simpa using M.faceOf_σ_α (M.α d)

/-- If `d` is the only dart at its vertex, then the two darts of its edge lie in the same face. -/
theorem faceOf_α_of_σ_eq {d : D} (h : M.σ d = d) : M.faceOf (M.α d) = M.faceOf d := by
  rw [← faceOf_σ, h]

/-- The inverse face permutation does not change the face of a dart. -/
@[simp]
theorem faceOf_facePerm_symm (d : D) : M.faceOf (M.facePerm.symm d) = M.faceOf d :=
  M.faceOf_eq_faceOf_iff.2 (Perm.sameCycle_symm_apply_left.2 (Perm.SameCycle.refl _ _))

/-- The iterates of the face permutation do not change the face of a dart. -/
@[simp]
theorem faceOf_iterate_facePerm (n : ℕ) (d : D) : M.faceOf (M.facePerm^[n] d) = M.faceOf d :=
  congrFun (iterate_invariant (funext M.faceOf_facePerm) n) d

/-- If the face of `d` is finite, that is, if `d` is a periodic point of the face permutation, then
`d'` lies in this face iff the face permutation leads from `d` to `d'` in a positive number of
steps. On finitely many darts every dart is periodic, by `Function.Injective.mem_periodicPts`. -/
theorem faceOf_eq_faceOf_iff_exists_iterate {d d' : D} (hdφ : d ∈ periodicPts M.facePerm) :
    M.faceOf d' = M.faceOf d ↔ ∃ n, 0 < n ∧ M.facePerm^[n] d = d' := by
  refine ⟨fun h ↦ ?_, fun ⟨n, _, hn⟩ ↦ hn ▸ M.faceOf_iterate_facePerm n d⟩
  simpa only [Perm.coe_pow] using
    (M.faceOf_eq_faceOf_iff.1 h.symm).exists_pos_pow_eq_of_mem_periodicPts hdφ

/-- The darts of the face of `d` are the points of the periodic orbit `d, φ d, φ² d, ...` of `d`
under the face permutation `φ`. -/
theorem faceOf_eq_faceOf_iff_mem_periodicOrbit [Finite D] {d d' : D} :
    M.faceOf d' = M.faceOf d ↔ d' ∈ periodicOrbit M.facePerm d := by
  rw [Perm.mem_periodicOrbit_iff_sameCycle (M.facePerm.injective.mem_periodicPts d),
    faceOf_eq_faceOf_iff, Perm.sameCycle_comm]

/-! ### Counts and degrees -/

/-- The number of vertices: the number of cycles of `σ`, fixed points included. This is a natural
cardinality: it is `0` when there are infinitely many vertices. -/
noncomputable def vertexCount : ℕ := orbitCount M.σ

/-- The number of edges: the number of cycles of `α`. This is a natural cardinality: it is `0`
when there are infinitely many edges. -/
noncomputable def edgeCount : ℕ := orbitCount M.α

/-- The number of faces: the number of cycles of `φ`, fixed points included. This is a natural
cardinality: it is `0` when there are infinitely many faces. -/
noncomputable def faceCount : ℕ := orbitCount M.facePerm

/-- The number of vertices is the orbit count of `σ`. -/
theorem vertexCount_def : M.vertexCount = orbitCount M.σ := (rfl)

/-- The number of edges is the orbit count of `α`. -/
theorem edgeCount_def : M.edgeCount = orbitCount M.α := (rfl)

/-- The number of faces is the orbit count of `φ`. -/
theorem faceCount_def : M.faceCount = orbitCount M.facePerm := (rfl)

/-- The number of vertices is the natural cardinality of the type of vertices, `0` when this type
is infinite. -/
theorem natCard_vertex : Nat.card M.Vertex = M.vertexCount := by
  rw [vertexCount_def, orbitCount_def]

/-- The number of edges is the natural cardinality of the type of edges, `0` when this type is
infinite. -/
theorem natCard_edge : Nat.card M.Edge = M.edgeCount := by
  rw [edgeCount_def, orbitCount_def]

/-- The number of faces is the natural cardinality of the type of faces, `0` when this type is
infinite. -/
theorem natCard_face : Nat.card M.Face = M.faceCount := by
  rw [faceCount_def, orbitCount_def]

/-- A map with at least one dart and finitely many faces has at least one face. -/
theorem faceCount_pos [Nonempty D] [Finite M.Face] : 0 < M.faceCount := by
  have : Nonempty M.Face := .map M.faceOf inferInstance
  rw [← M.natCard_face]
  exact Nat.card_pos

variable {M} in
/-- All darts of a map with one face lie in this face. -/
theorem faceOf_eq_of_faceCount_eq_one (h : M.faceCount = 1) (d d' : D) :
    M.faceOf d = M.faceOf d' :=
  have := (Nat.card_eq_one_iff_unique.1 (M.natCard_face.trans h)).1
  Subsingleton.elim _ _

/-- **Every edge has two darts.** If `D` is infinite, then both sides are `0`. -/
theorem two_mul_edgeCount : 2 * M.edgeCount = Nat.card D := by
  rw [edgeCount_def]
  exact M.isPerfectMatching_α.two_mul_orbitCount

/-- A map on `2 * n` darts has `n` edges. -/
@[simp]
theorem edgeCount_fin {n : ℕ} (M : CombinatorialMap (Fin (2 * n))) : M.edgeCount = n := by
  have := M.two_mul_edgeCount
  rw [Nat.card_fin] at this
  omega

/-- The degree of the vertex of a dart: the length of its cycle under `σ`. It is `0` when this
cycle is infinite. -/
noncomputable def vertexDegree (d : D) : ℕ := minimalPeriod M.σ d

/-- The degree of the face of a dart: the length of its cycle under `φ`. It is `0` when this cycle
is infinite. -/
noncomputable def faceDegree (d : D) : ℕ := minimalPeriod M.facePerm d

/-- The vertex degree of `d` is the minimal period of `d` under `σ`. -/
theorem vertexDegree_def (d : D) : M.vertexDegree d = minimalPeriod M.σ d := (rfl)

/-- The face degree of `d` is the minimal period of `d` under `φ`. -/
theorem faceDegree_def (d : D) : M.faceDegree d = minimalPeriod M.facePerm d := (rfl)

/-- The face of `d` has positive degree iff it is finite, that is, iff `d` is a periodic point of
the face permutation. -/
theorem faceDegree_pos_iff {d : D} : 0 < M.faceDegree d ↔ d ∈ periodicPts M.facePerm := by
  rw [faceDegree_def, minimalPeriod_pos_iff_mem_periodicPts]

/-- Two darts at the same vertex give the same vertex degree. -/
theorem vertexDegree_eq_of_vertexOf_eq {d d' : D} (h : M.vertexOf d = M.vertexOf d') :
    M.vertexDegree d = M.vertexDegree d' :=
  (M.vertexOf_eq_vertexOf_iff.1 h).minimalPeriod_eq

/-- The walk along the face of `d` returns to `d` after as many steps as the degree of the face. If
the face is infinite, then its degree is `0` and the statement is trivial. -/
@[simp]
theorem iterate_facePerm_faceDegree (d : D) : M.facePerm^[M.faceDegree d] d = d := by
  rw [faceDegree_def, iterate_minimalPeriod]

/-- The walk along the face of `d` does not visit a dart twice during its first `M.faceDegree d`
steps. -/
theorem iterate_facePerm_eq_iterate_iff {d : D} {i j : ℕ} (hi : i < M.faceDegree d)
    (hj : j < M.faceDegree d) : M.facePerm^[i] d = M.facePerm^[j] d ↔ i = j :=
  iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj

/-- The walk along the face of `d` does not return to `d` before `M.faceDegree d` steps. -/
theorem iterate_facePerm_eq_self_iff {d : D} {i : ℕ} (hi : i < M.faceDegree d) :
    M.facePerm^[i] d = d ↔ i = 0 :=
  M.iterate_facePerm_eq_iterate_iff (j := 0) hi (by omega)

/-- Two darts in the same face give the same face degree. -/
theorem faceDegree_eq_of_faceOf_eq {d d' : D} (h : M.faceOf d = M.faceOf d') :
    M.faceDegree d = M.faceDegree d' :=
  (M.faceOf_eq_faceOf_iff.1 h).minimalPeriod_eq

/-- The representative of the vertex of `d` has the vertex degree of `d`. -/
@[simp]
theorem vertexDegree_out_vertexOf (d : D) : M.vertexDegree (M.vertexOf d).out = M.vertexDegree d :=
  M.vertexDegree_eq_of_vertexOf_eq (M.vertexOf_out (M.vertexOf d))

/-- The representative of the face of `d` has the face degree of `d`. -/
@[simp]
theorem faceDegree_out_faceOf (d : D) : M.faceDegree (M.faceOf d).out = M.faceDegree d :=
  M.faceDegree_eq_of_faceOf_eq (M.faceOf_out (M.faceOf d))

/-- The number of darts of the face of `d` is the degree of this face. If the face is infinite, then
both sides are `0`. -/
theorem ncard_preimage_faceOf (d : D) :
    (M.faceOf ⁻¹' {M.faceOf d}).ncard = M.faceDegree d := by
  rw [preimage_faceOf_singleton, faceDegree_def, Perm.ncard_setOf_sameCycle]

/-- If `d` is a periodic point of the face permutation, then the face of `d` has finitely many
darts. -/
theorem finite_preimage_faceOf {d : D} (hd : d ∈ periodicPts M.facePerm) :
    (M.faceOf ⁻¹' {M.faceOf d}).Finite := by
  rw [preimage_faceOf_singleton]
  exact Perm.finite_setOf_sameCycle_of_mem_periodicPts hd

/-- The rotation does not change the vertex degree of a dart. -/
@[simp]
theorem vertexDegree_σ (d : D) : M.vertexDegree (M.σ d) = M.vertexDegree d :=
  M.vertexDegree_eq_of_vertexOf_eq (M.vertexOf_σ d)

/-- The face permutation does not change the face degree of a dart. -/
theorem faceDegree_facePerm (d : D) : M.faceDegree (M.facePerm d) = M.faceDegree d :=
  M.faceDegree_eq_of_faceOf_eq (M.faceOf_facePerm d)

/-- The dart `σ (α d)`, the next dart of the face of `d`, has the face degree of `d`. -/
@[simp]
theorem faceDegree_σ_α (d : D) : M.faceDegree (M.σ (M.α d)) = M.faceDegree d :=
  M.faceDegree_facePerm d

/-- The vertex degrees sum to the number of darts. -/
theorem sum_vertexDegree [Fintype D] [Fintype M.Vertex] :
    ∑ v : M.Vertex, M.vertexDegree v.out = Fintype.card D := by
  simpa [vertexDegree_def] using M.σ.sum_quotient_sameCycle_sum_range fun _ ↦ (1 : ℕ)

/-- The sum of a function on the darts along the rotation at a vertex, from one dart of this vertex
until the rotation comes back to it, is the sum over the darts of this vertex. -/
theorem birkhoffSum_σ_vertexDegree [Fintype D] [DecidableEq M.Vertex] {K : Type*}
    [AddCommMonoid K] (w : D → K) (d : D) :
    birkhoffSum M.σ w (M.vertexDegree d) d = ∑ x with M.vertexOf x = M.vertexOf d, w x := by
  classical
  simp only [birkhoffSum, vertexDegree_def, ← Equiv.Perm.coe_pow]
  rw [Equiv.Perm.sum_range_minimalPeriod]
  simp only [← vertexOf_eq_vertexOf_iff, eq_comm]

/-- The face degrees sum to the number of darts. -/
theorem sum_faceDegree [Fintype D] [Fintype M.Face] :
    ∑ f : M.Face, M.faceDegree f.out = Fintype.card D := by
  simpa [faceDegree_def] using M.facePerm.sum_quotient_sameCycle_sum_range fun _ ↦ (1 : ℕ)

variable {M} in
/-- If every face of a map has degree `k`, then `k` times the number of faces is twice the number
of edges. If there are infinitely many darts, then both sides are `0`. -/
theorem mul_faceCount_eq_two_mul_edgeCount {k : ℕ} (h : ∀ d, M.faceDegree d = k) :
    k * M.faceCount = 2 * M.edgeCount := by
  rw [two_mul_edgeCount, faceCount_def]
  exact M.facePerm.mul_orbitCount_of_forall_minimalPeriod_eq fun d ↦
    (M.faceDegree_def d).symm.trans (h d)

variable {M} in
/-- If every face of a map has degree at least `k`, then `k` times the number of faces is at most
twice the number of edges. If there are infinitely many darts, then both sides are `0`. -/
theorem mul_faceCount_le_two_mul_edgeCount {k : ℕ} (h : ∀ d, k ≤ M.faceDegree d) :
    k * M.faceCount ≤ 2 * M.edgeCount := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simp
  obtain _ | hD := finite_or_infinite D
  swap
  · -- All the faces are finite, so there are infinitely many of them.
    have hfiber (f : M.Face) : (M.faceOf ⁻¹' {f}).Finite := by
      obtain ⟨d, rfl⟩ := M.faceOf_surjective f
      exact M.finite_preimage_faceOf (M.faceDegree_pos_iff.1 (hk.trans_le (h d)))
    have : Infinite M.Face := not_finite_iff_infinite.1 fun _ ↦
      not_finite_iff_infinite.2 hD <| Set.finite_univ_iff.1 <|
        (Set.toFinite Set.univ).preimage' (f := M.faceOf) fun f _ ↦ hfiber f
    simp [← natCard_face]
  have := Fintype.ofFinite D
  have := Fintype.ofFinite M.Face
  have hsum : Fintype.card M.Face • k ≤ ∑ f : M.Face, M.faceDegree f.out :=
    Finset.card_nsmul_le_sum _ _ _ fun f _ ↦ h f.out
  rw [sum_faceDegree, smul_eq_mul, mul_comm] at hsum
  rwa [two_mul_edgeCount, ← natCard_face, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

variable {M} in
/-- If all the faces of a finite map other than the face of `r` have degree `k`, then the degree of
the face of `r` plus `k` times the number of the other faces is twice the number of edges. The
number of the other faces is `M.faceCount - 1`; the subtraction is avoided by adding `k` to both
sides. -/
theorem faceDegree_add_mul_faceCount [Finite D] {k : ℕ} {r : D}
    (h : ∀ d, M.faceOf d ≠ M.faceOf r → M.faceDegree d = k) :
    M.faceDegree r + k * M.faceCount = 2 * M.edgeCount + k := by
  rw [two_mul_edgeCount, faceCount_def, faceDegree_def]
  exact Perm.minimalPeriod_add_mul_orbitCount fun d hd ↦
    (M.faceDegree_def d).symm.trans (h d (mt M.faceOf_eq_faceOf_iff.1 hd))

/-- Splitting off the root face from the number of faces of degree `j`. -/
theorem natCard_faceDegree_eq_inner_add [Finite M.Face] (r : D) (j : ℕ) :
    Nat.card {f : M.Face // M.faceDegree f.out = j} =
      Nat.card {f : M.Face // M.faceDegree f.out = j ∧ f ≠ M.faceOf r} +
        if M.faceDegree r = j then 1 else 0 := by
  let s := {f : M.Face | M.faceDegree f.out = j}
  have hm : M.faceOf r ∈ s ↔ M.faceDegree r = j := by
    simp only [s, Set.mem_ofPred_eq, faceDegree_out_faceOf]
  have hi : (s ∩ {M.faceOf r}).ncard = if M.faceDegree r = j then 1 else 0 := by
    split
    next h => rw [Set.inter_singleton_of_mem (hm.mpr h), Set.ncard_singleton]
    next h => rw [Set.inter_singleton_eq_empty.mpr (mt hm.mp h), Set.ncard_empty]
  -- Membership in the set difference is precisely the conjunction in the inner subtype.
  have hall : Nat.card {f : M.Face // M.faceDegree f.out = j} = s.ncard :=
    Nat.card_coe_set_eq s
  have hinner : Nat.card {f : M.Face // M.faceDegree f.out = j ∧ f ≠ M.faceOf r} =
      (s \ {M.faceOf r}).ncard := Nat.card_coe_set_eq (s \ {M.faceOf r})
  rw [hall, hinner, ← hi, add_comm]
  exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard s {M.faceOf r}).symm

/-! ### The underlying multigraph -/

/-- The underlying multigraph of a map: all vertices and edges, and the edge of a dart `d` links
the vertex of `d` to the vertex of the opposite dart `α d`. -/
def multigraph : Graph M.Vertex M.Edge where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := ∃ d : D, M.edgeOf d = e ∧ M.vertexOf d = x ∧ M.vertexOf (M.α d) = y
  isLink_symm _ _ := ⟨by
    rintro x y ⟨d, rfl, rfl, rfl⟩
    exact ⟨M.α d, (M.edgeOf_eq_edgeOf_iff.2 (Or.inr rfl)).symm, rfl,
      congrArg M.vertexOf (M.α_involutive d)⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ ⟨d, rfl, rfl, rfl⟩ ⟨d', he, rfl, rfl⟩
    rcases M.edgeOf_eq_edgeOf_iff.1 he with h | h
    · exact Or.inl (congrArg M.vertexOf h)
    · exact Or.inr (congrArg M.vertexOf h)
  edge_mem_iff_exists_isLink e := by
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    exact ⟨fun _ ↦ ⟨_, _, d, rfl, rfl, rfl⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The multigraph has every vertex. -/
@[simp]
theorem vertexSet_multigraph : M.multigraph.vertexSet = Set.univ := (rfl)

/-- The multigraph has every edge. -/
@[simp]
theorem edgeSet_multigraph : M.multigraph.edgeSet = Set.univ := (rfl)

/-- Every link of the multigraph is witnessed by a dart with the given edge and ends. -/
theorem multigraph_isLink_iff {e : M.Edge} {x y : M.Vertex} :
    M.multigraph.IsLink e x y ↔
      ∃ d : D, M.edgeOf d = e ∧ M.vertexOf d = x ∧ M.vertexOf (M.α d) = y := Iff.rfl

/-- The edge of a dart `d` links the vertex of `d` to the vertex of `α d`. -/
theorem isLink_edgeOf (d : D) :
    M.multigraph.IsLink (M.edgeOf d) (M.vertexOf d) (M.vertexOf (M.α d)) :=
  M.multigraph_isLink_iff.2 ⟨d, rfl, rfl, rfl⟩

/-- The edge of a dart is a loop at its vertex iff the opposite dart starts at the same vertex. -/
theorem isLoopAt_edgeOf_iff (d : D) :
    M.multigraph.IsLoopAt (M.edgeOf d) (M.vertexOf d) ↔ M.vertexOf (M.α d) = M.vertexOf d :=
  ⟨fun h ↦ (M.isLink_edgeOf d).right_unique h,
    fun h ↦ by simpa only [Graph.IsLoopAt, h] using M.isLink_edgeOf d⟩

/-- A subgraph of the multigraph of a map is simple iff the darts of its edges are determined by
their start vertex and their end vertex. This excludes loops, because the two darts of a loop have
the same start vertex and the same end vertex. -/
theorem simple_iff_injOn {H : Graph M.Vertex M.Edge} (hH : H ≤ M.multigraph) :
    H.Simple ↔
      Set.InjOn (fun d ↦ (M.vertexOf d, M.vertexOf (M.α d))) (M.edgeOf ⁻¹' H.edgeSet) := by
  refine ⟨fun h d hd d' hd' hdd' ↦ ?_, fun h ↦ { not_isLoopAt := ?_, eq_of_isLink := ?_ }⟩
  · obtain ⟨hv, hv'⟩ := Prod.mk.inj hdd'
    have hlink := (hH.isLink_iff hd).2 (M.isLink_edgeOf d)
    have hlink' := (hH.isLink_iff hd').2 (M.isLink_edgeOf d')
    rw [← hv, ← hv'] at hlink'
    refine ((M.edgeOf_eq_edgeOf_iff.1 (hlink.eq hlink')).resolve_right ?_).symm
    rintro rfl
    exact hlink.ne hv
  · intro e x he
    rw [← Graph.isLink_self_iff] at he
    obtain ⟨d, rfl, hd, hd'⟩ := M.multigraph_isLink_iff.1 (he.mono hH)
    refine M.α_free d (h ?_ he.edge_mem ?_)
    · rw [Set.mem_preimage, M.edgeOf_α]
      exact he.edge_mem
    · simp [hd, hd']
  · intro e f x y he hf
    obtain ⟨d, rfl, hd, hd'⟩ := M.multigraph_isLink_iff.1 (he.mono hH)
    obtain ⟨d', rfl, hv, hv'⟩ := M.multigraph_isLink_iff.1 (hf.mono hH)
    rw [h he.edge_mem hf.edge_mem (by simp [hd, hd', hv, hv'])]

/-- The multigraph of a map is simple iff two darts with the same start vertex and the same end
vertex are equal. This excludes loops, see `TauCeti.CombinatorialMap.simple_iff_injOn`, which is the
version for subgraphs. -/
theorem simple_multigraph_iff :
    M.multigraph.Simple ↔
      ∀ d d', M.vertexOf d = M.vertexOf d' → M.vertexOf (M.α d) = M.vertexOf (M.α d') → d = d' := by
  simp [M.simple_iff_injOn le_rfl, Set.InjOn]

/-- The edge of a dart `d` links the vertex of `d` to the vertex of the next dart `φ d` of its
face. -/
theorem isLink_edgeOf_facePerm (d : D) :
    M.multigraph.IsLink (M.edgeOf d) (M.vertexOf d) (M.vertexOf (M.facePerm d)) := by
  have h : M.vertexOf (M.facePerm d) = M.vertexOf (M.α d) := M.vertexOf_σ (M.α d)
  exact h ▸ M.isLink_edgeOf d

/-- **The boundary walk of a finite face.** Along the periodic orbit `d, φ d, φ² d, ...` of `d`
under `φ`, each dart is followed by its image under `φ`, and its edge links its vertex to the
vertex of the next dart. The chain condition of a cycle includes the pair of the last dart and `d`.
When the cycle of `d` under `φ` is infinite, the list is empty and the statement is vacuous. -/
theorem chain_periodicOrbit_facePerm (d : D) :
    (periodicOrbit M.facePerm d).Chain fun d₁ d₂ ↦ d₂ = M.facePerm d₁ ∧
      M.multigraph.IsLink (M.edgeOf d₁) (M.vertexOf d₁) (M.vertexOf d₂) :=
  (periodicOrbit_chain _).2 fun _ _ ↦ by
    rw [iterate_succ_apply']
    exact ⟨rfl, M.isLink_edgeOf_facePerm _⟩

/-! ### The permutation triple of a map -/

variable {n : ℕ} (e : D ≃ Fin n)

/-- The permutation triple `(σ, α, (α σ)⁻¹)` of a map, read through a numbering `e` of the darts.
-/
def toPermutationTriple : PermutationTriple n :=
  PermutationTriple.ofTwo (e.permCongr M.σ) (e.permCongr M.α)

/-- The first component of the triple is the transported rotation. -/
@[simp]
theorem toPermutationTriple_σ0 : (M.toPermutationTriple e).σ0 = e.permCongr M.σ :=
  PermutationTriple.ofTwo_σ0 _ _

/-- The second component of the triple is the transported edge involution. -/
@[simp]
theorem toPermutationTriple_σ1 : (M.toPermutationTriple e).σ1 = e.permCongr M.α :=
  PermutationTriple.ofTwo_σ1 _ _

/-- The triple of a map is the triple of the transported rotation and edge involution. -/
theorem toPermutationTriple_eq_ofTwo :
    M.toPermutationTriple e = PermutationTriple.ofTwo (e.permCongr M.σ) (e.permCongr M.α) :=
  (rfl)

/-- Through the identity numbering, the triple of a map on `Fin n` is `(σ, α, (α σ)⁻¹)`. -/
theorem toPermutationTriple_refl (M : CombinatorialMap (Fin n)) :
    M.toPermutationTriple (Equiv.refl _) = PermutationTriple.ofTwo M.σ M.α := by
  simp [toPermutationTriple_eq_ofTwo, ← Perm.one_def]

/-- The third component of the triple of a map is the transport of `α φ⁻¹ α⁻¹ = (α σ)⁻¹`. -/
theorem toPermutationTriple_σinf :
    (M.toPermutationTriple e).σinf = e.permCongr (M.α * M.facePerm⁻¹ * M.α⁻¹) := by
  rw [toPermutationTriple, PermutationTriple.ofTwo_σinf, ← permCongrHom_coe, ← map_mul,
    ← map_inv, facePerm_def]
  congr 1
  group

/-- The triple of a map is a map triple. -/
theorem isMapTriple_toPermutationTriple : (M.toPermutationTriple e).IsMapTriple := by
  rw [PermutationTriple.isMapTriple_iff, toPermutationTriple_σ1]
  exact PerfectMatching.isPerfectMatching_permCongr e M.isPerfectMatching_α

/-- The vertices of a map are counted by the orbit count of the first component of its triple. -/
theorem orbitCount_toPermutationTriple_σ0 :
    orbitCount (M.toPermutationTriple e).σ0 = M.vertexCount := by
  rw [toPermutationTriple_σ0, orbitCount_permCongr, vertexCount_def]

/-- The edges of a map are counted by the orbit count of the second component of its triple. -/
theorem orbitCount_toPermutationTriple_σ1 :
    orbitCount (M.toPermutationTriple e).σ1 = M.edgeCount := by
  rw [toPermutationTriple_σ1, orbitCount_permCongr, edgeCount_def]

/-- The faces of a map are counted by the orbit count of the third component of its triple. -/
theorem orbitCount_toPermutationTriple_σinf :
    orbitCount (M.toPermutationTriple e).σinf = M.faceCount := by
  rw [toPermutationTriple_σinf, orbitCount_permCongr, orbitCount_conj, Perm.orbitCount_inv,
    faceCount_def]

/-- The face of `d` is the cycle of the third component of the triple through `e (α d)`: two
darts lie in one face iff the images of their opposite darts lie in one cycle of `σinf`. -/
theorem sameCycle_facePerm_iff {d d' : D} :
    M.facePerm.SameCycle d d' ↔
      (M.toPermutationTriple e).σinf.SameCycle (e (M.α d)) (e (M.α d')) := by
  rw [toPermutationTriple_σinf, Perm.sameCycle_permCongr, Perm.sameCycle_conj,
    Perm.sameCycle_inv]
  simp only [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]

/-- The degree of the vertex of `d` is the length of the cycle of `e d` under the first component
of the triple. -/
theorem vertexDegree_eq_minimalPeriod (d : D) :
    M.vertexDegree d = minimalPeriod (M.toPermutationTriple e).σ0 (e d) := by
  rw [vertexDegree_def, toPermutationTriple_σ0]
  exact Perm.minimalPeriod_eq_of_forall_sameCycle_iff e fun _ ↦
    (Perm.sameCycle_permCongr _ e).symm

/-- The degree of the face of `d` is the length of the cycle of `e (α d)` under the third
component of the triple. -/
theorem faceDegree_eq_minimalPeriod (d : D) :
    M.faceDegree d = minimalPeriod (M.toPermutationTriple e).σinf (e (M.α d)) := by
  rw [faceDegree_def]
  simpa only [Equiv.trans_apply] using Perm.minimalPeriod_eq_of_forall_sameCycle_iff
    (M.α.trans e) fun _ ↦ by simpa only [Equiv.trans_apply] using M.sameCycle_facePerm_iff e

/-- **Maps on `D` are the map triples of degree `n`**, through a numbering `e : D ≃ Fin n` of the
darts. -/
def equivMapTriple : CombinatorialMap D ≃ {t : PermutationTriple n // t.IsMapTriple} where
  toFun M := ⟨M.toPermutationTriple e, M.isMapTriple_toPermutationTriple e⟩
  invFun t :=
    { σ := e.symm.permCongr t.val.σ0
      α := e.symm.permCongr t.val.σ1
      α_involutive := (PerfectMatching.isPerfectMatching_permCongr e.symm t.property).involutive
      α_free := (PerfectMatching.isPerfectMatching_permCongr e.symm t.property).apply_ne }
  left_inv M := by ext <;> simp
  right_inv t := Subtype.ext (PermutationTriple.ext_of_two (by ext; simp) (by ext; simp))

/-- The equivalence sends a map to its permutation triple. -/
@[simp]
theorem equivMapTriple_apply_coe : (equivMapTriple e M : PermutationTriple n) =
    M.toPermutationTriple e := (rfl)

/-- The inverse equivalence reads the rotation off the first component of the triple. -/
@[simp]
theorem equivMapTriple_symm_apply_σ (t : {t : PermutationTriple n // t.IsMapTriple}) :
    ((equivMapTriple e).symm t).σ = e.symm.permCongr t.val.σ0 := (rfl)

/-- The inverse equivalence reads the edge involution off the second component of the triple. -/
@[simp]
theorem equivMapTriple_symm_apply_α (t : {t : PermutationTriple n // t.IsMapTriple}) :
    ((equivMapTriple e).symm t).α = e.symm.permCongr t.val.σ1 := (rfl)

end CombinatorialMap

end TauCeti
