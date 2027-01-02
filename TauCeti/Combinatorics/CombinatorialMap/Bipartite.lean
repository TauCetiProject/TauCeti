/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import TauCeti.Combinatorics.CombinatorialMap.Mirror
public import TauCeti.Combinatorics.CombinatorialMap.Relabelling
import Mathlib.Algebra.Field.ZMod
import TauCeti.Data.ZMod.Two
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.Dynamics.PeriodicPts.Bool
import TauCeti.LinearAlgebra.FixedSubmodule.CycleSum

/-!
# Bipartite maps and quadrangulations

A combinatorial map is *bipartite* when its vertices can be coloured with two colours so that
every edge joins two vertices of different colours. In particular a bipartite map has no loop. A
map is a *quadrangulation* when all its faces have degree `4`.

Going around a face of a bipartite map changes the colour at every step, so all faces have even
degree. The main result is the converse for planar maps. It fails on the torus: the map with one
vertex, two loops and one face of degree `4` is not bipartite.

The converse is a case of the following discrete form of the vanishing of the first cohomology of
the sphere, for functions on the darts with values in a field. On a planar map, a function `w` is
the difference `w d = c (vertexOf d) - c (vertexOf (α d))` of a function `c` on the vertices if and
only if it is antisymmetric, `w (α d) = - w d`, and its sum along the boundary of every face is
zero. For the constant function `1` with values in `ZMod 2`, the function `c` is a two-colouring,
and the sum along the boundary of a face is the degree of the face modulo `2`.

## Main definitions

* `TauCeti.CombinatorialMap.IsBipartite`: the map has a two-colouring of its vertices.
* `TauCeti.CombinatorialMap.IsQuadrangulation`: every face has degree `4`.

## Main statements

* `TauCeti.CombinatorialMap.IsPlanar.exists_vertex_potential_iff`: the functions on the darts of a
  planar map that are differences of a function on the vertices.
* `TauCeti.CombinatorialMap.IsPlanar.isBipartite_iff`: a planar map is bipartite if and only if
  all its faces have even degree.
* `TauCeti.CombinatorialMap.isBipartite_iff_forall_vertexOf_α_ne_and_isBipartite_graph`: a
  map is bipartite if and only if it has no loop and its simple graph is bipartite.
* `TauCeti.CombinatorialMap.image_faceOf_setOf_color`,
  `TauCeti.CombinatorialMap.ncard_image_vertexOf_add_ncard_image_vertexOf`,
  `TauCeti.CombinatorialMap.ncard_setOf_color_eq_edgeCount`: for a two-colouring of the vertices,
  every face has a dart of colour `true`, the numbers of vertices of the two colours add up to the
  number of vertices, and the number of darts of colour `true` is the number of edges.
* `TauCeti.CombinatorialMap.IsPlanar.isBipartite_of_isQuadrangulation`,
  `TauCeti.CombinatorialMap.IsQuadrangulation.edgeCount_eq`,
  `TauCeti.CombinatorialMap.IsPlanar.vertexCount_eq_of_isQuadrangulation`: a planar quadrangulation
  with `n` faces is bipartite and has `2 n` edges and `n + 2` vertices.
* `TauCeti.CombinatorialMap.IsQuadrangulation.facePerm_iterate_four`,
  `TauCeti.CombinatorialMap.IsQuadrangulation.facePerm_iterate_ne_self`: the face permutation of a
  quadrangulation has period `4` on every dart.
* `TauCeti.CombinatorialMap.isBipartite_mirror_iff`,
  `TauCeti.CombinatorialMap.isQuadrangulation_mirror_iff`: the mirror image of a map is bipartite,
  or a quadrangulation, if and only if the map is.
* `TauCeti.CombinatorialMap.isBipartite_transport_iff`,
  `TauCeti.CombinatorialMap.isQuadrangulation_transport_iff`: transport along a bijection of the
  darts preserves being bipartite, or a quadrangulation.

## References

* J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*, in *Probability and
  Statistical Physics in Two and More Dimensions*, Clay Math. Proc. 15, 2012, §5, Proposition 5.2.
-/

open Function

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-! ### Differences of functions on the vertices -/

variable {M} in
/-- **Vertex potentials on a planar map.** A function `w` on the darts of a planar map, with values
in a field, is the difference of a function on the vertices along each edge if and only if it is
antisymmetric under the edge involution and its sum along the boundary of every face is zero. -/
theorem IsPlanar.exists_vertex_potential_iff [Finite D] {K : Type*} [Field K] (hM : M.IsPlanar)
    {w : D → K} :
    (∃ c : M.Vertex → K, ∀ d, w d = c (M.vertexOf d) - c (M.vertexOf (M.α d))) ↔
      (∀ d, w (M.α d) = -w d) ∧ ∀ d, birkhoffSum M.facePerm w (M.faceDegree d) d = 0 := by
  have hcard : orbitCount M.σ + orbitCount M.α + orbitCount (M.σ * M.α) = Nat.card D +
      2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {M.σ, M.α}) D) := by
    have hχ := hM.vertexCount_sub_edgeCount_add_faceCount
    have hE := M.two_mul_edgeCount
    have hc := M.isConnected_iff_card_connectedComponent_eq_one.1 hM.isConnected
    rw [vertexCount_def, edgeCount_def, faceCount_def, facePerm_def] at hχ
    rw [edgeCount_def] at hE
    rw [closure_pair_eq_cartographicGroup, hc]
    omega
  have hpot : (∃ c : M.Vertex → K, ∀ d, w d = c (M.vertexOf d) - c (M.vertexOf (M.α d))) ↔
      ∃ a : D → K, a ∘ M.σ = a ∧ w = a - a ∘ M.α := by
    simp only [comp_σ_eq_self_iff, exists_exists_eq_and]
    exact exists_congr fun _ ↦ funext_iff.symm
  simp only [hpot, Equiv.Perm.exists_eq_sub_comp_iff hcard, ← facePerm_def, ← faceDegree_def]
  refine and_congr_left' (forall_congr' fun d ↦ ?_)
  simp [M.isPerfectMatching_α, birkhoffSum_succ_apply, eq_neg_iff_add_eq_zero, add_comm]

/-! ### Bipartite maps -/

/-- A map is *bipartite* when its darts can be coloured with two colours so that the darts of a
vertex have the same colour and the two darts of an edge have different colours. This is a
two-colouring of the vertices for which every edge joins two colours; in particular there is no
loop. See `TauCeti.CombinatorialMap.isBipartite_iff_exists_vertex_coloring`. -/
def IsBipartite : Prop :=
  ∃ c : D → Bool, (∀ d, c (M.σ d) = c d) ∧ ∀ d, c (M.α d) ≠ c d

/-- A map is bipartite iff its darts have a two-colouring that is constant around each vertex and
changes along each edge. -/
theorem isBipartite_iff_exists_dart_coloring :
    M.IsBipartite ↔ ∃ c : D → Bool, (∀ d, c (M.σ d) = c d) ∧ ∀ d, c (M.α d) ≠ c d := Iff.rfl

/-- A map is bipartite iff its vertices have a two-colouring for which the two ends of every edge
have different colours. -/
theorem isBipartite_iff_exists_vertex_coloring :
    M.IsBipartite ↔ ∃ c : M.Vertex → Bool, ∀ d, c (M.vertexOf (M.α d)) ≠ c (M.vertexOf d) := by
  rw [isBipartite_iff_exists_dart_coloring]
  constructor
  · rintro ⟨a, hσ, hα⟩
    obtain ⟨c, rfl⟩ := M.comp_σ_eq_self_iff.1 (funext hσ)
    exact ⟨c, hα⟩
  · rintro ⟨c, hc⟩
    exact ⟨c ∘ M.vertexOf, congrFun (M.comp_σ_eq_self_iff.2 ⟨c, rfl⟩), hc⟩

/-- A map is bipartite iff it has no loop and its simple graph is bipartite. The simple graph
forgets loops, so the first condition is needed. -/
theorem isBipartite_iff_forall_vertexOf_α_ne_and_isBipartite_graph :
    M.IsBipartite ↔ (∀ d, M.vertexOf (M.α d) ≠ M.vertexOf d) ∧ M.graph.IsBipartite := by
  rw [isBipartite_iff_exists_vertex_coloring]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun d h ↦ hc d (congrArg c h), ?_⟩
    refine (SimpleGraph.Coloring.mk c fun {x y} hxy ↦ ?_ : M.graph.Coloring Bool).colorable
    obtain ⟨-, d, rfl, rfl⟩ := M.graph_adj_iff_exists_dart.1 hxy
    exact (hc d).symm
  · rintro ⟨hloop, hM⟩
    refine ⟨hM.toColoring (α := Bool) (by simp), fun d ↦ ?_⟩
    exact ((hM.toColoring _).valid
      (M.graph_adj_iff_exists_dart.2 ⟨(hloop d).symm, d, rfl, rfl⟩)).symm

variable {M}

/-- A bipartite map has no loop: the two darts of an edge start at different vertices. -/
theorem IsBipartite.vertexOf_α_ne (hM : M.IsBipartite) (d : D) :
    M.vertexOf (M.α d) ≠ M.vertexOf d :=
  (M.isBipartite_iff_forall_vertexOf_α_ne_and_isBipartite_graph.1 hM).1 d

/-- The simple graph of a bipartite map is bipartite. -/
theorem IsBipartite.isBipartite_graph (hM : M.IsBipartite) : M.graph.IsBipartite :=
  (M.isBipartite_iff_forall_vertexOf_α_ne_and_isBipartite_graph.1 hM).2

/-- If a colouring of the darts is constant around each vertex and changes along every edge, then
the face permutation changes the colour. -/
theorem color_facePerm (M : CombinatorialMap D) {c : D → Bool}
    (hσ : ∀ d, c (M.σ d) = c d) (hα : ∀ d, c (M.α d) ≠ c d) (d : D) :
    c (M.facePerm d) = !c d := by
  rw [facePerm_apply, hσ, Bool.eq_not]
  exact hα d

/-- If a colouring of the darts is constant around each vertex and changes along every edge, then
every face has a dart of colour `true`. -/
theorem image_faceOf_setOf_color (M : CombinatorialMap D) {c : D → Bool}
    (hσ : ∀ d, c (M.σ d) = c d) (hα : ∀ d, c (M.α d) ≠ c d) :
    M.faceOf '' {d | c d = true} = Set.univ :=
  Set.eq_univ_of_forall fun f ↦ by
    obtain ⟨d, rfl⟩ := M.faceOf_surjective f
    cases hd : c d with
    | true => exact ⟨d, hd, rfl⟩
    | false =>
      exact ⟨M.facePerm d, (color_facePerm M hσ hα d).trans (by simp [hd]), M.faceOf_facePerm d⟩

/-- If a colouring of the darts of a map on finitely many darts is constant around each vertex, then
the numbers of vertices of the two colours add up to the number of vertices. -/
theorem ncard_image_vertexOf_add_ncard_image_vertexOf [Finite D] (M : CombinatorialMap D)
    {c : D → Bool} (hσ : ∀ d, c (M.σ d) = c d) :
    (M.vertexOf '' {d | c d = true}).ncard + (M.vertexOf '' {d | c d = false}).ncard =
      M.vertexCount := by
  obtain ⟨c, rfl⟩ := M.comp_σ_eq_self_iff.1 (funext hσ)
  have h (b : Bool) : M.vertexOf '' {d | (c ∘ M.vertexOf) d = b} = {v | c v = b} :=
    Set.image_preimage_eq {v | c v = b} M.vertexOf_surjective
  have hcompl : {v | c v = false} = {v | c v = true}ᶜ := by
    ext v
    simp
  rw [h, h, hcompl, Set.ncard_add_ncard_compl, natCard_vertex]

/-- If a colouring of the darts changes along every edge, then the map has as many edges as darts of
colour `true`, since every edge has one such dart. If there are infinitely many darts, then both
numbers are `0`. -/
theorem ncard_setOf_color_eq_edgeCount (M : CombinatorialMap D) {c : D → Bool}
    (hα : ∀ d, c (M.α d) ≠ c d) : {d | c d = true}.ncard = M.edgeCount := by
  rw [← natCard_edge, ← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun d ↦ M.edgeOf d) ⟨fun d d' hdd' ↦ ?_, fun e ↦ ?_⟩
  · obtain hd | hd := M.edgeOf_eq_edgeOf_iff.1 hdd'
    · exact Subtype.ext hd.symm
    · exact absurd ((hd ▸ d'.property).trans d.property.symm) (hα d)
  · obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    cases hd : c d with
    | true => exact ⟨⟨d, hd⟩, rfl⟩
    | false => exact ⟨⟨M.α d, by simpa [hd] using hα d⟩, M.edgeOf_α d⟩

/-- **The faces of a bipartite map have even degree.** The map need not be planar or finite; an
infinite face has degree `0`. -/
theorem IsBipartite.even_faceDegree (hM : M.IsBipartite) (d : D) : Even (M.faceDegree d) := by
  -- The colour changes at every step of the boundary walk of a face.
  obtain ⟨c, hσ, hα⟩ := hM
  have hc : Semiconj c M.facePerm Bool.not := color_facePerm M hσ hα
  rw [even_iff_two_dvd, faceDegree_def, ← Bool.minimalPeriod_not (c d)]
  exact hc.minimalPeriod_dvd d

/-- **A planar map is bipartite iff all its faces have even degree.** -/
theorem IsPlanar.isBipartite_iff [Finite D] (hM : M.IsPlanar) :
    M.IsBipartite ↔ ∀ d, Even (M.faceDegree d) := by
  refine ⟨IsBipartite.even_faceDegree, fun h ↦ ?_⟩
  -- The constant function `1` with values in `ZMod 2` is a difference of a function `c` on the
  -- vertices, so `c` takes different values at the two ends of every edge.
  obtain ⟨c, hc⟩ := (hM.exists_vertex_potential_iff (K := ZMod 2) (w := fun _ ↦ 1)).2
    ⟨fun _ ↦ by decide, fun d ↦ by
      rw [birkhoffSum_const, Pi.smul_apply, nsmul_one, ZMod.natCast_eq_zero_iff_even]
      exact h d⟩
  refine M.isBipartite_iff_exists_vertex_coloring.2 ⟨boolEquivZModTwo.symm ∘ c, fun d hd ↦ ?_⟩
  exact one_ne_zero ((hc d).trans (sub_eq_zero.mpr (boolEquivZModTwo.symm.injective hd).symm))

variable (M) in
/-- **The mirror image of a map is bipartite iff the map is.** -/
@[simp]
theorem isBipartite_mirror_iff : M.mirror.IsBipartite ↔ M.IsBipartite := by
  simp only [isBipartite_iff_exists_dart_coloring, mirror_σ, mirror_α]
  refine exists_congr fun c ↦ and_congr_left' ?_
  -- A colouring is constant along `σ⁻¹` iff it is constant along `σ`.
  exact M.σ.symm.forall_congr fun d ↦ by simp [eq_comm]

variable (M) in
/-- The transport of a map along a bijection of the darts is bipartite iff the map is. -/
@[simp]
theorem isBipartite_transport_iff {D' : Type*} (e : D ≃ D') :
    (M.transport e).IsBipartite ↔ M.IsBipartite := by
  rw [isBipartite_iff_exists_dart_coloring, isBipartite_iff_exists_dart_coloring]
  refine ⟨fun ⟨c, hσ, hα⟩ ↦ ⟨c ∘ e, fun d ↦ ?_, fun d ↦ ?_⟩,
    fun ⟨c, hσ, hα⟩ ↦ ⟨c ∘ e.symm, fun d ↦ ?_, fun d ↦ ?_⟩⟩
  · simpa [transport_σ, Equiv.permCongr_apply] using hσ (e d)
  · simpa [transport_α, Equiv.permCongr_apply] using hα (e d)
  · simpa [transport_σ, Equiv.permCongr_apply] using hσ (e.symm d)
  · simpa [transport_α, Equiv.permCongr_apply] using hα (e.symm d)

/-! ### Quadrangulations -/

variable (M) in
/-- A map is a *quadrangulation* when every face has degree `4`. -/
def IsQuadrangulation : Prop :=
  ∀ d, M.faceDegree d = 4

/-- A map is a quadrangulation iff every face has degree `4`. -/
theorem isQuadrangulation_iff : M.IsQuadrangulation ↔ ∀ d, M.faceDegree d = 4 := Iff.rfl

/-- If two steps of the face permutation lead from the dart `x` to another dart `y`, and two more
steps lead back to `x`, then the face of `x` has degree `4`. -/
theorem faceDegree_eq_four {x y : D} (hxy : M.facePerm^[2] x = y) (hyx : M.facePerm^[2] y = x)
    (hne : y ≠ x) : M.faceDegree x = 4 := by
  have h4 : M.facePerm^[2 + 2] x = x := by rw [iterate_add_apply, hxy, hyx]
  rw [faceDegree_def]
  refine minimalPeriod_eq_prime_pow (p := 2) (k := 1) ?_ h4
  rwa [pow_one, IsPeriodicPt, IsFixedPt, hxy]

/-- The faces of a quadrangulation have degree `4`. -/
theorem IsQuadrangulation.faceDegree_eq (hM : M.IsQuadrangulation) (d : D) :
    M.faceDegree d = 4 := hM d

/-- The face permutation of a quadrangulation returns to its starting dart after four steps. -/
theorem IsQuadrangulation.facePerm_iterate_four (hM : M.IsQuadrangulation) (d : D) :
    M.facePerm^[4] d = d := by
  simpa only [hM.faceDegree_eq d] using M.iterate_facePerm_faceDegree d

/-- The first three iterates of the face permutation of a quadrangulation differ from the
starting dart. -/
theorem IsQuadrangulation.facePerm_iterate_ne_self (hM : M.IsQuadrangulation) (d : D) {k : ℕ}
    (hk1 : 0 < k) (hk4 : k < 4) : M.facePerm^[k] d ≠ d :=
  mt (M.iterate_facePerm_eq_self_iff (hk4.trans_eq (hM.faceDegree_eq d).symm)).1 hk1.ne'

variable (M) in
/-- The mirror image of a map is a quadrangulation iff the map is. -/
@[simp]
theorem isQuadrangulation_mirror_iff : M.mirror.IsQuadrangulation ↔ M.IsQuadrangulation := by
  simp only [isQuadrangulation_iff, faceDegree_mirror]
  exact M.α.forall_congr_right (q := fun d ↦ M.faceDegree d = 4)

variable (M) in
/-- The transport of a map along a bijection of the darts is a quadrangulation iff the map is. -/
@[simp]
theorem isQuadrangulation_transport_iff {D' : Type*} (e : D ≃ D') :
    (M.transport e).IsQuadrangulation ↔ M.IsQuadrangulation := by
  simp only [isQuadrangulation_iff, faceDegree_transport]
  exact Iff.symm (Equiv.forall_congr_left e)

/-- A quadrangulation has twice as many edges as faces. If there are infinitely many darts, then
both counts are `0`. -/
theorem IsQuadrangulation.edgeCount_eq (hM : M.IsQuadrangulation) :
    M.edgeCount = 2 * M.faceCount := by
  have := mul_faceCount_eq_two_mul_edgeCount hM
  omega

/-- A planar quadrangulation with `n` faces has `n + 2` vertices. -/
theorem IsPlanar.vertexCount_eq_of_isQuadrangulation [Finite D] (hM : M.IsPlanar)
    (hQ : M.IsQuadrangulation) : M.vertexCount = M.faceCount + 2 := by
  have h₁ := hM.vertexCount_sub_edgeCount_add_faceCount
  have h₂ := hQ.edgeCount_eq
  omega

/-- A planar quadrangulation is bipartite. -/
theorem IsPlanar.isBipartite_of_isQuadrangulation [Finite D] (hM : M.IsPlanar)
    (hQ : M.IsQuadrangulation) : M.IsBipartite :=
  hM.isBipartite_iff.2 fun d ↦ by rw [hQ.faceDegree_eq d]; decide

end CombinatorialMap

end TauCeti
