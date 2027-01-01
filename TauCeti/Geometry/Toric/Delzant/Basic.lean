/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Analysis.Convex.Recession.Basic
import TauCeti.Analysis.LocallyConvex.SeparatingDual

/-!
# Delzant polytopes

Let `i : N →+ V` be an integral lattice (`TauCeti.Toric.IsIntegralLattice`) in a real normed
space `V`, the Lie algebra of a torus with integral cocharacters `N`. A finite family of
*inward facet normals* `u : ι → N` and *support constants* `c : ι → ℝ` cut out the polyhedron

`Δ = {x ∈ V* | c j ≤ ⟨x, u j⟩ for every j}`

(`TauCeti.Toric.facetPolyhedron i u c`) in the dual space `V*`, where the moment map of a
Hamiltonian torus action takes its values. A constraint `j` is *active* at `x` when
`⟨x, u j⟩ = c j`; the active constraints at `x` are
`TauCeti.activeSet (TauCeti.Toric.facetPairing i u) c x`.

A point `x` is a *smooth vertex* (`TauCeti.Toric.IsSmoothVertex`) when the normals of the
constraints active at `x` form a basis of the lattice `N`. The presentation is *Delzant*
(`TauCeti.Toric.IsDelzant`) when `Δ` is bounded, each of its vertices (extreme points) is smooth,
and it is irredundant: for each `j` some point of `Δ` has `j` as its only active constraint, so
that `j` contributes a facet of `Δ`, the facets are listed without repetition, and `u j` is the
inward normal of that facet. These are the moment polytopes of compact symplectic toric
manifolds. Smoothness at a vertex includes simplicity: exactly `rank N` facets meet at each
vertex (`TauCeti.Toric.IsSmoothVertex.ncard_activeSet`), and `rank N = dim V` for an integral
lattice (`TauCeti.Toric.IsIntegralLattice.finrank_eq`). Conversely, active normals that generate
`N` and number at most `rank N` form a basis, since `ℤ` has the Orzech property
(`TauCeti.Toric.isSmoothVertex_iff_span_eq_top`). This reduces smoothness of a vertex to a
spanning condition on its active normals.

The vertices of `Δ` are the points where the active normals span `V`, by the description of the
extreme points of a polyhedron (`TauCeti.mem_extremePoints_polyhedron_iff`). The face of a
compact facet polyhedron, such as a Delzant polytope, cut out by the constraints active at any of
its points is nonempty and compact, so it contains a vertex, at which all those constraints are
active (`TauCeti.Toric.exists_mem_extremePoints_activeSet_subset`). In particular each
facet contains a vertex; at that vertex its normal belongs to a lattice basis. Hence every facet
normal is primitive (`TauCeti.Toric.IsDelzant.isPrimitive`): the facet normals are the primitive
inward normals.
A polyhedron with nonzero facet pairings in which each constraint is the only active one at some
point also has a point on none of its facets
(`TauCeti.Toric.exists_activeSet_eq_empty_of_irredundant`): with at least two facets, the midpoint
of the points lying only on one facet each, for two different facets; with a single facet, such a
point pushed off it. This applies to a Delzant polytope when the lattice map is injective
(`TauCeti.Toric.IsDelzant.exists_activeSet_eq_empty`).

Translating the polytope by `y ∈ V*` changes the support constants to `c j + ⟨y, u j⟩` and keeps
the normals (`TauCeti.Toric.facetPolyhedron_add`). It preserves the active constraints, hence
smoothness of vertices and the Delzant property (`TauCeti.Toric.isDelzant_add_iff`). This is the
freedom of shifting a moment map by a constant.

Labelling the facets by nonzero natural numbers `m j`, that is, replacing the normals by
`m j • u j` and the support constants by `m j * c j`, keeps the polyhedron and the active
constraints (`TauCeti.Toric.facetPolyhedron_nsmul`, `TauCeti.Toric.activeSet_nsmul`). These are the
labelled polytopes of Lerman and Tolman, whose labels record the finite isotropy along the facets
of a toric orbifold. A point is a smooth vertex of the labelled presentation exactly when it is
one of `(u, c)` and every constraint active there has label one
(`TauCeti.Toric.isSmoothVertex_nsmul_iff`), because a member of a lattice basis is primitive. So
the labelled presentation is Delzant exactly when `(u, c)` is Delzant and every label is one
(`TauCeti.Toric.isDelzant_nsmul_iff`).

## Main definitions

* `TauCeti.Toric.facetPairing i u j`: the linear functional `x ↦ ⟨x, u j⟩` on `V*`.
* `TauCeti.Toric.facetPolyhedron i u c`: the polyhedron `{x | ∀ j, c j ≤ ⟨x, u j⟩}`.
* `TauCeti.Toric.IsSmoothVertex i u c x`: the active normals at `x` form a basis of `N`.
* `TauCeti.Toric.IsDelzant i u c`: the presentation describes a Delzant polytope.

## Main results

* `TauCeti.Toric.eq_zero_of_isBounded_facetPolyhedron`,
  `TauCeti.Toric.finiteDimensional_of_isBounded_facetPolyhedron`: a nonempty bounded facet
  polyhedron contains no half-line, and with finitely many normals it lives in a finite-dimensional
  space.
* `TauCeti.Toric.IsDelzant.isCompact`: a Delzant polytope is compact.
* `TauCeti.Toric.IsDelzant.extremePoints_nonempty`: a Delzant polytope has a vertex.
* `TauCeti.Toric.mem_extremePoints_facetPolyhedron_iff_span_eq_top`: in finite dimension, the
  vertices are the points of the polyhedron at which the active normals span `V`.
* `TauCeti.Toric.mem_extremePoints_of_span_eq_top`: a point at which valid inequalities with
  spanning normals are active is a vertex.
* `TauCeti.Toric.injOn_activeSet_extremePoints_facetPolyhedron`,
  `TauCeti.Toric.finite_extremePoints_facetPolyhedron`: a vertex is determined by its active
  constraints, so a facet polyhedron has finitely many vertices.
* `TauCeti.Toric.exists_mem_extremePoints_activeSet_subset`: the constraints active at a point of
  a compact facet polyhedron are active at some vertex.
* `TauCeti.Toric.surjective_linearCombination_real_of_isBounded`: the real normals of a nonempty
  bounded facet polyhedron span `V`.
* `TauCeti.Toric.isSmoothVertex_iff_linearIndepOn`: a smooth vertex is a point whose active
  normals are linearly independent and generate the lattice.
* `TauCeti.Toric.IsSmoothVertex.ncard_activeSet`: exactly `rank N` facets meet at a smooth vertex.
* `TauCeti.Toric.IsSmoothVertex.length_eq_finrank`: a list enumerating the facets through a smooth
  vertex once each has length `rank N`.
* `TauCeti.Toric.IsSmoothVertex.exists_ne_mem_activeSet`: in rank at least two, every facet is
  distinct from some facet through a smooth vertex.
* `TauCeti.Toric.IsSmoothVertex.activeSet_eq_pair`,
  `TauCeti.Toric.IsSmoothVertex.activeSet_sdiff_singleton_eq`: in rank two, exactly two facets pass
  through a smooth vertex.
* `TauCeti.Toric.isSmoothVertex_iff_span_eq_top`: a smooth vertex is a point whose active normals
  generate the lattice and number at most `rank N`.
* `TauCeti.Toric.isSmoothVertex_of_forall_apply_eq`: when the normals form a lattice basis, a
  point at which every constraint is active is a smooth vertex.
* `TauCeti.Toric.IsDelzant.isPrimitive`: the facet normals of a Delzant polytope are primitive.
* `TauCeti.Toric.IsDelzant.injective`: distinct facets of a Delzant polytope have distinct
  normals.
* `TauCeti.Toric.IsDelzant.exists_basis_apply_zero`: every facet normal of a Delzant polytope is
  the first vector of a lattice basis.
* `TauCeti.Toric.IsDelzant.facetPairing_ne_zero`: for an injective lattice map, the facet
  pairings of a Delzant polytope are nonzero.
* `TauCeti.Toric.exists_activeSet_eq_empty_of_irredundant`: an irredundant facet polyhedron with
  nonzero facet pairings has a point on none of its facets;
  `TauCeti.Toric.IsDelzant.exists_activeSet_eq_empty`: so does a Delzant polytope, for an injective
  lattice map.
* `TauCeti.Toric.facetPolyhedron_add`, `TauCeti.Toric.isBounded_facetPolyhedron_add`,
  `TauCeti.Toric.exists_activeSet_facetPairing_add_eq_singleton`,
  `TauCeti.Toric.isDelzant_add_iff`: translations.
* `TauCeti.Toric.facetPolyhedron_nsmul`, `TauCeti.Toric.isSmoothVertex_nsmul_iff`,
  `TauCeti.Toric.isDelzant_nsmul_iff`: labels.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 28.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
* E. Lerman, S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric varieties*,
  Trans. Amer. Math. Soc. 349 (1997), 4201–4230.
-/

public section

noncomputable section

open Set Pointwise

namespace TauCeti.Toric

variable {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (i : N →+ V) (u : ι → N) (c : ι → ℝ)

/-- The pairing `x ↦ ⟨x, u j⟩` of a point of the dual space `V*` with the `j`-th facet normal. -/
def facetPairing (j : ι) : Module.Dual ℝ (StrongDual ℝ V) :=
  (ContinuousLinearMap.apply ℝ ℝ (i (u j)) : StrongDual ℝ V →ₗ[ℝ] ℝ)

@[simp]
theorem facetPairing_apply (j : ι) (x : StrongDual ℝ V) : facetPairing i u j x = x (i (u j)) :=
  (rfl)

/-- Evaluation on a facet normal is continuous on the dual space. -/
theorem continuous_facetPairing (j : ι) : Continuous (facetPairing i u j) :=
  (ContinuousLinearMap.apply ℝ ℝ (i (u j))).continuous

/-- The polyhedron `{x ∈ V* | ∀ j, c j ≤ ⟨x, u j⟩}` cut out by the half-spaces with inward
normals `u j` and support constants `c j`. -/
def facetPolyhedron : Set (StrongDual ℝ V) :=
  polyhedron (facetPairing i u) c

/-- A facet polyhedron is the polyhedron of its facet pairings and support constants. -/
theorem facetPolyhedron_eq_polyhedron :
    facetPolyhedron i u c = polyhedron (facetPairing i u) c :=
  (rfl)

/-- A point `x` of `V*` is a *smooth vertex* of the facet presentation when the normals of the
constraints active at `x` form a basis of the lattice `N`. -/
def IsSmoothVertex (x : StrongDual ℝ V) : Prop :=
  ∃ b : Module.Basis (activeSet (facetPairing i u) c x) ℤ N, ∀ j, b j = u j

/-- The facet presentation `(u, c)` in the integral lattice `i : N →+ V` describes a *Delzant
polytope*: the polyhedron is bounded, the active normals at each vertex form a basis of `N`, and
each constraint is the only active one at some point of the polyhedron, so that it contributes a
facet.

The predicate does not include `IsIntegralLattice i`: results that need the lattice assume it
separately. Without it a presentation can satisfy the predicate while the rank of `N` differs from
the dimension of `V` (for example `i = 0 : ℤ →+ 0` with `u = 1`, `c = 0`), or describe a polytope
that is not simple (the octahedron, via a non-injective map `ℤ⁴ →+ ℝ³`). -/
structure IsDelzant : Prop where
  /-- The polyhedron is bounded, hence a polytope. -/
  isBounded : Bornology.IsBounded (facetPolyhedron i u c)
  /-- At each vertex, the active normals form a basis of the lattice. -/
  isSmoothVertex : ∀ x ∈ (facetPolyhedron i u c).extremePoints ℝ, IsSmoothVertex i u c x
  /-- Each constraint is the only active one at some point of the polyhedron. -/
  irredundant : ∀ j, ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = {j}

variable {i u c}

@[simp]
theorem mem_facetPolyhedron {x : StrongDual ℝ V} :
    x ∈ facetPolyhedron i u c ↔ ∀ j, c j ≤ x (i (u j)) := by
  simp [facetPolyhedron]

/-- The point `x` lies on the facet `j` exactly when `⟨x, u j⟩ = c j`. -/
theorem mem_activeSet_facetPairing {x : StrongDual ℝ V} {j : ι} :
    j ∈ activeSet (facetPairing i u) c x ↔ x (i (u j)) = c j := by
  rw [mem_activeSet, facetPairing_apply]

/-- The pairing with the `j`-th facet normal vanishes exactly when that normal maps to zero in
`V`. -/
@[simp]
theorem facetPairing_eq_zero_iff {j : ι} : facetPairing i u j = 0 ↔ i (u j) = 0 := by
  refine ⟨fun h ↦ SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun x ↦ ?_, fun h ↦ ?_⟩
  · simpa using LinearMap.congr_fun h x
  · ext x
    simp [h]

/-- The facets in `s`, active at `v`, pass through `v`. -/
theorem apply_eq_of_coe_eq_activeSet {s : Finset ι} {v : StrongDual ℝ V}
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v) : ∀ j ∈ s, v (i (u j)) = c j :=
  fun j hj ↦ by rwa [← Finset.mem_coe, hs, mem_activeSet, facetPairing_apply] at hj

/-- If all the coordinates `⟨x, u j⟩ - c j`, `j ∈ s`, of `x` relative to the facets but the
`j₀`-th vanish, their sum is the `j₀`-th. -/
theorem sum_apply_sub_eq_single_of_mem {s : Finset ι} {x : StrongDual ℝ V} {j₀ : ι}
    (hj₀ : j₀ ∈ s) (h : ∀ j ∈ s, j ≠ j₀ → x (i (u j)) = c j) :
    ∑ j ∈ s, (x (i (u j)) - c j) = x (i (u j₀)) - c j₀ :=
  Finset.sum_eq_single_of_mem j₀ hj₀ fun k hk hkj ↦ by rw [h k hk hkj, sub_self]

theorem isSmoothVertex_def {x : StrongDual ℝ V} :
    IsSmoothVertex i u c x ↔
      ∃ b : Module.Basis (activeSet (facetPairing i u) c x) ℤ N, ∀ j, b j = u j :=
  Iff.rfl

/-- The basis of the lattice `N` formed by the normals of the facets active at a smooth vertex. -/
def IsSmoothVertex.basis {x : StrongDual ℝ V} (hx : IsSmoothVertex i u c x) :
    Module.Basis (activeSet (facetPairing i u) c x) ℤ N :=
  Classical.choose (isSmoothVertex_def.1 hx)

@[simp]
theorem IsSmoothVertex.basis_apply {x : StrongDual ℝ V} (hx : IsSmoothVertex i u c x)
    (j : activeSet (facetPairing i u) c x) : hx.basis j = u j :=
  Classical.choose_spec (isSmoothVertex_def.1 hx) j

/-- In the basis of active normals at a smooth vertex, an active normal has a single coordinate,
equal to `1`. -/
@[simp]
theorem IsSmoothVertex.basis_repr_self {x : StrongDual ℝ V} (hx : IsSmoothVertex i u c x)
    (j : activeSet (facetPairing i u) c x) : hx.basis.repr (u j) = Finsupp.single j 1 := by
  rw [← hx.basis_apply, Module.Basis.repr_self]

/-- A point is a smooth vertex exactly when the active normals are linearly independent and
generate the lattice. -/
theorem isSmoothVertex_iff_linearIndepOn {x : StrongDual ℝ V} :
    IsSmoothVertex i u c x ↔ LinearIndepOn ℤ u (activeSet (facetPairing i u) c x) ∧
      Submodule.span ℤ (u '' activeSet (facetPairing i u) c x) = ⊤ := by
  rw [isSmoothVertex_def, Set.image_eq_range]
  constructor
  · rintro ⟨b, hb⟩
    have hbu : (⇑b : activeSet (facetPairing i u) c x → N) =
        fun j : activeSet (facetPairing i u) c x ↦ u j := funext hb
    refine ⟨?_, hbu ▸ b.span_eq⟩
    rw [LinearIndepOn, ← hbu]
    exact b.linearIndependent
  · rintro ⟨hli, hsp⟩
    exact ⟨Module.Basis.mk hli hsp.ge, Module.Basis.mk_apply hli hsp.ge⟩

theorem convex_facetPolyhedron : Convex ℝ (facetPolyhedron i u c) :=
  convex_polyhedron

theorem isClosed_facetPolyhedron : IsClosed (facetPolyhedron i u c) := by
  have : facetPolyhedron i u c = ⋂ j, {x : StrongDual ℝ V | c j ≤ x (i (u j))} := by
    ext; simp
  rw [this]
  exact isClosed_iInter fun j ↦
    isClosed_le continuous_const (continuous_facetPairing i u j)

/-- **Vertices of a facet polyhedron.** A point `x` of the polyhedron is a vertex exactly when
no nonzero point of `V*` vanishes on all the normals active at `x`. -/
theorem mem_extremePoints_facetPolyhedron_iff [Finite ι] {x : StrongDual ℝ V} :
    x ∈ (facetPolyhedron i u c).extremePoints ℝ ↔ x ∈ facetPolyhedron i u c ∧
      ∀ w : StrongDual ℝ V, (∀ j ∈ activeSet (facetPairing i u) c x, w (i (u j)) = 0) → w = 0 := by
  unfold facetPolyhedron
  exact mem_extremePoints_polyhedron_iff

/-- **A vertex of a facet polyhedron is determined by its facets.** Two vertices at which the
same constraints are active are equal. -/
theorem injOn_activeSet_extremePoints_facetPolyhedron [Finite ι] :
    InjOn (activeSet (facetPairing i u) c) ((facetPolyhedron i u c).extremePoints ℝ) := by
  unfold facetPolyhedron
  exact injOn_activeSet_extremePoints_polyhedron

/-- A facet polyhedron with finitely many facets has finitely many vertices. -/
theorem finite_extremePoints_facetPolyhedron [Finite ι] :
    ((facetPolyhedron i u c).extremePoints ℝ).Finite := by
  unfold facetPolyhedron
  exact finite_extremePoints_polyhedron

/-- **Vertices of a facet polyhedron, by spanning.** In finite dimension, a point `x` of the
polyhedron is a vertex exactly when the normals active at `x` span `V`. -/
theorem mem_extremePoints_facetPolyhedron_iff_span_eq_top [Finite ι] [FiniteDimensional ℝ V]
    {x : StrongDual ℝ V} :
    x ∈ (facetPolyhedron i u c).extremePoints ℝ ↔ x ∈ facetPolyhedron i u c ∧
      Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet (facetPairing i u) c x) = ⊤ := by
  rw [mem_extremePoints_facetPolyhedron_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
  · -- A proper subspace is annihilated by a nonzero functional, which is continuous.
    by_contra hne
    obtain ⟨f, hf, hfW⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    exact hf (LinearMap.toContinuousLinearMap.map_eq_zero_iff.1 (h _ fun j hj ↦
      LinearMap.le_ker_iff_map.2 hfW (Submodule.subset_span ⟨j, hj, rfl⟩)))
  · have hle : Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet (facetPairing i u) c x) ≤
        LinearMap.ker (w : V →ₗ[ℝ] ℝ) :=
      Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact hw j hj)
    rw [h, top_le_iff, LinearMap.ker_eq_top] at hle
    exact ContinuousLinearMap.coe_injective hle

/-- **A point at which valid inequalities with spanning normals are active is a vertex.** If `v ∈ Δ`
satisfies `⟨v, i(n)⟩ ≤ ⟨y, i(n)⟩` for all `y ∈ Δ` and all `n` in a set `s` whose image spans `V`,
then `v` is an extreme point of `Δ`. -/
theorem mem_extremePoints_of_span_eq_top {s : Set N} {Δ : Set (StrongDual ℝ V)}
    {v : StrongDual ℝ V} (hv : v ∈ Δ) (hsp : Submodule.span ℝ (i '' s) = ⊤)
    (hle : ∀ y ∈ Δ, ∀ n ∈ s, v (i n) ≤ y (i n)) : v ∈ Δ.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨hv, fun y hy z hz ⟨a, b, ha, hb, hab, hv'⟩ ↦ ?_⟩
  refine ContinuousLinearMap.coe_injective (LinearMap.ext_on hsp ?_)
  rintro _ ⟨n, hn, rfl⟩
  have h : a * y (i n) + b * z (i n) = v (i n) := congrArg (fun w : StrongDual ℝ V ↦ w (i n)) hv'
  have hz' := mul_le_mul_of_nonneg_left (hle z hz n hn) hb.le
  refine le_antisymm (le_of_mul_le_mul_left ?_ ha) (hle y hy n hn)
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  linear_combination h + hz' - v (i n) * hab

/-- At a vertex `x`, the active constraints do not all lie in a set `s` of constraints whose
normals are killed by a nonzero `w ∈ V*`. -/
theorem not_activeSet_subset_of_mem_extremePoints [Finite ι] {x : StrongDual ℝ V}
    (hx : x ∈ (facetPolyhedron i u c).extremePoints ℝ) {s : Set ι} {w : StrongDual ℝ V}
    (hw : w ≠ 0) (hws : ∀ j ∈ s, facetPairing i u j w = 0) :
    ¬activeSet (facetPairing i u) c x ⊆ s :=
  fun hsub ↦ hw ((mem_extremePoints_facetPolyhedron_iff.1 hx).2 w fun j hj ↦ hws j (hsub hj))

/-- Exactly `rank N` facets meet at a smooth vertex. -/
theorem IsSmoothVertex.ncard_activeSet {x : StrongDual ℝ V} (hx : IsSmoothVertex i u c x) :
    (activeSet (facetPairing i u) c x).ncard = Module.finrank ℤ N := by
  obtain ⟨b, -⟩ := hx
  rw [Module.finrank_eq_nat_card_basis b, Nat.card_coe_set_eq]

/-- A list enumerating the facets through a smooth vertex once each has length `rank N`. -/
theorem IsSmoothVertex.length_eq_finrank {x : StrongDual ℝ V} (hx : IsSmoothVertex i u c x)
    {l : List ι} (hl : ∀ j, j ∈ l ↔ j ∈ activeSet (facetPairing i u) c x) (hnd : l.Nodup) :
    l.length = Module.finrank ℤ N := by
  classical
  rw [← hx.ncard_activeSet, ← List.toFinset_card_of_nodup hnd, ← ncard_coe_finset]
  congr 1
  ext j
  simp [hl]

/-- In a lattice of rank at least two, every facet `j` is distinct from some facet through a smooth
vertex `x`. -/
theorem IsSmoothVertex.exists_ne_mem_activeSet {x : StrongDual ℝ V} (hx : IsSmoothVertex i u c x)
    (hn : 1 < Module.finrank ℤ N) (j : ι) : ∃ m ∈ activeSet (facetPairing i u) c x, m ≠ j :=
  exists_ne_of_one_lt_ncard (hx.ncard_activeSet ▸ hn) j

/-- At a smooth vertex `x` in a lattice of rank two, the facets through `x` are exactly two: any
two distinct facets `j` and `m` through `x`. -/
theorem IsSmoothVertex.activeSet_eq_pair {x : StrongDual ℝ V} (hx : IsSmoothVertex i u c x)
    (hn : Module.finrank ℤ N = 2) {j m : ι} (hj : j ∈ activeSet (facetPairing i u) c x)
    (hm : m ∈ activeSet (facetPairing i u) c x) (hjm : j ≠ m) :
    activeSet (facetPairing i u) c x = {j, m} :=
  (eq_of_subset_of_ncard_le (insert_subset hj (singleton_subset_iff.2 hm))
    (by rw [hx.ncard_activeSet, hn, ncard_pair hjm])
    (finite_of_ncard_ne_zero (by rw [hx.ncard_activeSet, hn]; norm_num))).symm

/-- At a smooth vertex `x` in a lattice of rank two, removing one facet `m` through `x` leaves
exactly the other one `j`. -/
theorem IsSmoothVertex.activeSet_sdiff_singleton_eq {x : StrongDual ℝ V}
    (hx : IsSmoothVertex i u c x) (hn : Module.finrank ℤ N = 2) {j m : ι}
    (hj : j ∈ activeSet (facetPairing i u) c x) (hm : m ∈ activeSet (facetPairing i u) c x)
    (hjm : j ≠ m) : activeSet (facetPairing i u) c x \ {m} = {j} :=
  (congrArg (· \ {m}) (hx.activeSet_eq_pair hn hj hm hjm)).trans (pair_sdiff_right hjm)

/-- A point is a smooth vertex exactly when the active normals generate the lattice and at most
`rank N` constraints are active there. No linear independence of the active normals has to be
checked. -/
theorem isSmoothVertex_iff_span_eq_top [Finite ι] {x : StrongDual ℝ V} :
    IsSmoothVertex i u c x ↔
      Submodule.span ℤ (u '' activeSet (facetPairing i u) c x) = ⊤ ∧
        (activeSet (facetPairing i u) c x).ncard ≤ Module.finrank ℤ N := by
  refine ⟨fun hx ↦ ⟨(isSmoothVertex_iff_linearIndepOn.1 hx).2, hx.ncard_activeSet.le⟩, ?_⟩
  rintro ⟨hspan, hcard⟩
  have := Fintype.ofFinite (activeSet (facetPairing i u) c x)
  refine isSmoothVertex_iff_linearIndepOn.2 ⟨?_, hspan⟩
  refine linearIndependent_of_top_le_span_of_card_le_finrank ?_ ?_
  · rw [← Set.image_eq_range, hspan]
  · rwa [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]

/-- A point at which every constraint is active is a smooth vertex when the normals form a basis
of the lattice. This is the apex of the moment cone of the local model of a symplectic toric
manifold at a fixed point. -/
theorem isSmoothVertex_of_forall_apply_eq (b : Module.Basis ι ℤ N) (hb : ∀ j, b j = u j)
    {x : StrongDual ℝ V} (hx : ∀ j, x (i (u j)) = c j) : IsSmoothVertex i u c x :=
  ⟨b.reindex (Equiv.subtypeUnivEquiv fun j ↦ mem_activeSet.2 (hx j)).symm, fun j ↦ by simp [hb]⟩

/-- A bounded facet polyhedron is compact. -/
theorem isCompact_facetPolyhedron_of_isBounded [FiniteDimensional ℝ V]
    (hb : Bornology.IsBounded (facetPolyhedron i u c)) : IsCompact (facetPolyhedron i u c) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_facetPolyhedron hb

/-- **A bounded facet polyhedron contains no half-line.** A functional which is nonnegative on
every facet normal vanishes, as soon as the polyhedron is bounded and nonempty. -/
theorem eq_zero_of_isBounded_facetPolyhedron
    (hb : Bornology.IsBounded (facetPolyhedron i u c)) {x : StrongDual ℝ V}
    (hx : x ∈ facetPolyhedron i u c) {f : StrongDual ℝ V} (hf : ∀ j, 0 ≤ f (i (u j))) :
    f = 0 := by
  have h : f ∈ Set.recessionCone ℝ (facetPolyhedron i u c) :=
    Set.mem_recessionCone.2 fun y hy t ht ↦ mem_facetPolyhedron.2 fun j ↦ by
      simpa using le_add_of_le_of_nonneg (mem_facetPolyhedron.1 hy j) (mul_nonneg ht (hf j))
  rw [(NormedSpace.isVonNBounded_of_isBounded ℝ hb).recessionCone_eq_bot ⟨x, hx⟩] at h
  simpa using h

/-- A nonempty bounded polyhedron cut out by finitely many facet normals lives in a
finite-dimensional space. -/
theorem finiteDimensional_of_isBounded_facetPolyhedron [Finite ι]
    (hb : Bornology.IsBounded (facetPolyhedron i u c)) (hne : (facetPolyhedron i u c).Nonempty) :
    FiniteDimensional ℝ V := by
  obtain ⟨x, hx⟩ := hne
  -- A functional annihilating every normal vanishes, so `V*` embeds into `ℝ^ι`.
  have hinj : Function.Injective (LinearMap.pi (facetPairing i u)) :=
    LinearMap.ker_eq_bot.1 <| (Submodule.eq_bot_iff _).2 fun f hf ↦
      eq_zero_of_isBounded_facetPolyhedron hb hx fun j ↦ (congrFun hf j).ge
  exact SeparatingDual.finiteDimensional_strongDual_iff.1 (FiniteDimensional.of_injective _ hinj)

/-- A facet polyhedron is nonempty as soon as it is nonempty whenever there is a constraint,
since with no constraints it is all of `V*`. -/
theorem nonempty_facetPolyhedron_of_nonempty_imp
    (h : Nonempty ι → (facetPolyhedron i u c).Nonempty) : (facetPolyhedron i u c).Nonempty := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, mem_facetPolyhedron.2 fun j ↦ isEmptyElim j⟩
  · exact h hι

/-- **The real normals of a nonempty bounded facet polyhedron span `V`**: `β_ℝ : ℝ^ι → V`,
`t ↦ Σ_j t_j i(u_j)`, is surjective, since the polyhedron is compact and so has a vertex, at
which the active normals already span `V`. -/
theorem surjective_linearCombination_real_of_isBounded [Fintype ι] [FiniteDimensional ℝ V]
    (hb : Bornology.IsBounded (facetPolyhedron i u c)) (hne : (facetPolyhedron i u c).Nonempty) :
    Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)) := by
  obtain ⟨v, hv⟩ := (isCompact_facetPolyhedron_of_isBounded hb).extremePoints_nonempty hne
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff,
    ← (mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hv).2]
  exact Submodule.span_mono (image_subset_range _ _)

/-- Every point `x` of a compact facet polyhedron lies on the face cut out by its active
constraints, and this face contains a vertex: the constraints active at `x` are active at some
vertex. -/
theorem exists_mem_extremePoints_activeSet_subset (hc : IsCompact (facetPolyhedron i u c))
    {x : StrongDual ℝ V} (hx : x ∈ facetPolyhedron i u c) :
    ∃ v ∈ (facetPolyhedron i u c).extremePoints ℝ,
      activeSet (facetPairing i u) c x ⊆ activeSet (facetPairing i u) c v := by
  set s := activeSet (facetPairing i u) c x
  have hF := isExtreme_polyhedron_inter_setOf_subset_activeSet (f := facetPairing i u) (c := c) s
  have hclosed : IsClosed {y : StrongDual ℝ V | s ⊆ activeSet (facetPairing i u) c y} := by
    simp only [Set.subset_def, mem_activeSet, ofPred_forall]
    exact isClosed_biInter fun j _ ↦
      isClosed_eq (continuous_facetPairing i u j) continuous_const
  obtain ⟨v, hv⟩ := (hc.inter_right hclosed).extremePoints_nonempty ⟨x, hx, Set.Subset.rfl⟩
  exact ⟨v, hF.extremePoints_subset_extremePoints hv, (extremePoints_subset hv).2⟩

/-- A constraint active at a point of a compact facet polyhedron is active at some vertex. -/
theorem exists_mem_extremePoints_mem_activeSet (hc : IsCompact (facetPolyhedron i u c))
    {x : StrongDual ℝ V} (hx : x ∈ facetPolyhedron i u c) {j : ι}
    (hj : j ∈ activeSet (facetPairing i u) c x) :
    ∃ v ∈ (facetPolyhedron i u c).extremePoints ℝ, j ∈ activeSet (facetPairing i u) c v := by
  obtain ⟨v, hv, hsub⟩ := exists_mem_extremePoints_activeSet_subset hc hx
  exact ⟨v, hv, hsub hj⟩

/-- **An irredundant polyhedron has a point on none of its facets.** If each constraint is the only
active one at some point of a facet polyhedron and no facet pairing vanishes, then some point of the
polyhedron lies on none of its facets (no facet inequality is an equality there). -/
theorem exists_activeSet_eq_empty_of_irredundant
    (hirr : ∀ j, ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = {j})
    (hu : ∀ j, facetPairing i u j ≠ 0) :
    ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = ∅ := by
  choose x hx hxj using hirr
  have hslack : ∀ j k, j ≠ k → c j < x k (i (u j)) := fun j k hjk ↦
    (mem_facetPolyhedron.1 (hx k) j).lt_of_ne fun h ↦ hjk <| by
      simpa [hxj k] using (mem_activeSet.2 h.symm : j ∈ activeSet (facetPairing i u) c (x k))
  rcases subsingleton_or_nontrivial ι with hι | hι
  · obtain hι' | ⟨⟨j⟩⟩ := isEmpty_or_nonempty ι
    · exact ⟨0, mem_facetPolyhedron.2 isEmptyElim, eq_empty_of_isEmpty _⟩
    -- With a single facet `j`, move off it in a direction `w` with `⟨w, u j⟩ = 1`.
    obtain ⟨w, hw⟩ := LinearMap.surjective_iff_ne_zero.2 (hu j) 1
    rw [facetPairing_apply] at hw
    have hlt : ∀ k, c k < (x j + w) (i (u k)) := fun k ↦ by
      obtain rfl := Subsingleton.elim k j
      have := mem_facetPolyhedron.1 (hx k) k
      simp only [add_apply, hw]
      linarith
    exact ⟨x j + w, mem_facetPolyhedron.2 fun k ↦ (hlt k).le,
      eq_empty_of_forall_notMem fun k hk ↦ (hlt k).ne' (mem_activeSet.1 hk)⟩
  -- With at least two facets `a ≠ b`, the midpoint of `x a` and `x b` lies on no facet.
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  have hlt : ∀ j, c j < ((2 : ℝ)⁻¹ • (x a + x b)) (i (u j)) := fun j ↦ by
    have h1 := mem_facetPolyhedron.1 (hx a) j
    have h2 := mem_facetPolyhedron.1 (hx b) j
    have h3 : c j < x a (i (u j)) ∨ c j < x b (i (u j)) := by
      by_cases hja : j = a
      · exact Or.inr (hslack j b (by rw [hja]; exact hab))
      · exact Or.inl (hslack j a hja)
    simp only [smul_apply, add_apply, smul_eq_mul]
    rcases h3 with h3 | h3 <;> linarith
  exact ⟨_, mem_facetPolyhedron.2 fun j ↦ (hlt j).le,
    eq_empty_of_forall_notMem fun j hj ↦ (hlt j).ne' (mem_activeSet.1 hj)⟩

namespace IsDelzant

variable (hΔ : IsDelzant i u c)
include hΔ

/-- A Delzant polytope is nonempty. -/
theorem nonempty : (facetPolyhedron i u c).Nonempty :=
  nonempty_facetPolyhedron_of_nonempty_imp fun ⟨j⟩ ↦
    let ⟨x, hx, _⟩ := hΔ.irredundant j; ⟨x, hx⟩

/-- **The facet normals of a Delzant polytope are nonzero.** This holds without assuming that `V` is
finite-dimensional; for finite-dimensional `V`, `IsDelzant.isPrimitive` gives more. -/
theorem ne_zero (j : ι) : u j ≠ 0 := fun h0 ↦ by
  obtain ⟨x, -, hxj⟩ := hΔ.irredundant j
  have hcj : c j = 0 := by
    have := (mem_activeSet.1 (hxj ▸ mem_singleton j) : facetPairing i u j x = c j)
    simpa [h0] using this.symm
  -- If `u j = 0`, the constraint `j` is active everywhere, so by irredundancy `j` is the only
  -- facet.
  have hall : ∀ k, k = j := fun k ↦ by
    obtain ⟨y, -, hyk⟩ := hΔ.irredundant k
    have hjy : j ∈ activeSet (facetPairing i u) c y := by simp [mem_activeSet, h0, hcj]
    rw [hyk] at hjy
    exact (mem_singleton_iff.1 hjy).symm
  have : Subsingleton ι := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  -- Then the polyhedron is all of `V*`, which is bounded only if `V* = 0`.
  have hP : facetPolyhedron i u c = univ := eq_univ_of_forall fun y ↦
    mem_facetPolyhedron.2 fun k ↦ by simp [Subsingleton.elim k j, h0, hcj]
  have hbd : Bornology.IsBounded (univ : Set (StrongDual ℝ V)) := hP ▸ hΔ.isBounded
  have hsub : Subsingleton (StrongDual ℝ V) := by
    classical
    by_contra! h
    exact NormedSpace.unbounded_univ ℝ (StrongDual ℝ V) hbd
  -- The vertex `0` then has the active normal `u j = 0` in a basis of `N`, which is absurd.
  have hext : (0 : StrongDual ℝ V) ∈ (facetPolyhedron i u c).extremePoints ℝ :=
    mem_extremePoints.2
      ⟨hP ▸ mem_univ _, fun _ _ _ _ _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  obtain ⟨b, hb⟩ := hΔ.isSmoothVertex 0 hext
  have hj : j ∈ activeSet (facetPairing i u) c 0 := by simp [mem_activeSet, hcj]
  exact b.ne_zero ⟨j, hj⟩ ((hb ⟨j, hj⟩).trans h0)

/-- **Distinct facets of a Delzant polytope have distinct normals.** If two facets had the same
normal, each would be active wherever the other is, contradicting irredundancy. -/
theorem injective : Function.Injective u := by
  intro j k hjk
  obtain ⟨x, hx, hxj⟩ := hΔ.irredundant j
  obtain ⟨y, hy, hyk⟩ := hΔ.irredundant k
  have hcj : x (i (u j)) = c j := mem_activeSet.1 (hxj ▸ mem_singleton j)
  have hck : y (i (u k)) = c k := mem_activeSet.1 (hyk ▸ mem_singleton k)
  have hle₁ := mem_facetPolyhedron.1 hx k
  have hle₂ := mem_facetPolyhedron.1 hy j
  rw [← hjk, hcj] at hle₁
  rw [hjk, hck] at hle₂
  have hk : k ∈ activeSet (facetPairing i u) c x :=
    mem_activeSet.2 (by rw [facetPairing_apply, ← hjk, hcj]; exact le_antisymm hle₂ hle₁)
  rw [hxj] at hk
  exact (mem_singleton_iff.1 hk).symm

/-- For an injective lattice map, the facet pairings of a Delzant polytope are nonzero. -/
theorem facetPairing_ne_zero (hi : Function.Injective i) (j : ι) : facetPairing i u j ≠ 0 :=
  facetPairing_eq_zero_iff.not.2 ((map_ne_zero_iff i hi).2 (hΔ.ne_zero j))

/-- **A Delzant polytope has a point on none of its facets.** For an injective lattice map, some
point of a Delzant polytope lies on none of its facets (no facet inequality is an equality
there). -/
theorem exists_activeSet_eq_empty (hi : Function.Injective i) :
    ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = ∅ :=
  exists_activeSet_eq_empty_of_irredundant hΔ.irredundant (hΔ.facetPairing_ne_zero hi)

variable [FiniteDimensional ℝ V]

/-- A Delzant polytope is compact. -/
theorem isCompact : IsCompact (facetPolyhedron i u c) :=
  isCompact_facetPolyhedron_of_isBounded hΔ.isBounded

/-- A Delzant polytope has a vertex. -/
theorem extremePoints_nonempty : ((facetPolyhedron i u c).extremePoints ℝ).Nonempty :=
  hΔ.isCompact.extremePoints_nonempty hΔ.nonempty

/-- Every facet of a Delzant polytope contains a vertex. -/
theorem exists_mem_extremePoints_mem_activeSet (j : ι) :
    ∃ x ∈ (facetPolyhedron i u c).extremePoints ℝ, j ∈ activeSet (facetPairing i u) c x := by
  obtain ⟨x, hx, hxj⟩ := hΔ.irredundant j
  exact Toric.exists_mem_extremePoints_mem_activeSet hΔ.isCompact hx (hxj ▸ mem_singleton j)

/-- The facets through a point of a Delzant polytope pass through a smooth vertex. In particular
the active normals at every point are part of a lattice basis. -/
theorem exists_isSmoothVertex_activeSet_subset {x : StrongDual ℝ V}
    (hx : x ∈ facetPolyhedron i u c) :
    ∃ v, IsSmoothVertex i u c v ∧
      activeSet (facetPairing i u) c x ⊆ activeSet (facetPairing i u) c v := by
  obtain ⟨v, hv, hsub⟩ := exists_mem_extremePoints_activeSet_subset hΔ.isCompact hx
  exact ⟨v, hΔ.isSmoothVertex v hv, hsub⟩

/-- The facet normals of a Delzant polytope are primitive lattice vectors. -/
theorem isPrimitive (j : ι) : IsPrimitive (u j) := by
  obtain ⟨x, hx, hj⟩ := hΔ.exists_mem_extremePoints_mem_activeSet j
  obtain ⟨b, hb⟩ := hΔ.isSmoothVertex x hx
  simpa only [hb] using b.isPrimitive ⟨j, hj⟩

/-- Every facet normal of a Delzant polytope in a lattice of rank `n + 1` is the first vector of a
lattice basis indexed by `Fin (n + 1)`: the normals of the facets through a vertex on that facet,
reordered. -/
theorem exists_basis_apply_zero {n : ℕ} (hn : Module.finrank ℤ N = n + 1) (j : ι) :
    ∃ b : Module.Basis (Fin (n + 1)) ℤ N, b 0 = u j := by
  classical
  obtain ⟨v, hv, hjv⟩ := hΔ.exists_mem_extremePoints_mem_activeSet j
  set hb := hΔ.isSmoothVertex v hv
  have := Module.Free.of_basis hb.basis
  have : Module.Finite ℤ N := Module.finite_of_finrank_pos (by omega)
  have := Module.Finite.finite_basis hb.basis
  have := Fintype.ofFinite (activeSet (facetPairing i u) c v)
  have hcard : Fintype.card (activeSet (facetPairing i u) c v) = n + 1 := by
    rw [← Module.finrank_eq_card_basis hb.basis, hn]
  set e₀ := Fintype.equivFinOfCardEq hcard
  set e := e₀.trans (Equiv.swap (e₀ ⟨j, hjv⟩) 0)
  have he : e ⟨j, hjv⟩ = 0 := by simp [e]
  refine ⟨hb.basis.reindex e, ?_⟩
  rw [Module.Basis.reindex_apply, ← he, Equiv.symm_apply_apply, hb.basis_apply]

end IsDelzant

/-! ### Translations -/

section Translation

variable (y : StrongDual ℝ V)

/-- Translating a facet polyhedron by `y` changes the support constants by `⟨y, u j⟩`. -/
theorem facetPolyhedron_add :
    facetPolyhedron i u (fun j ↦ c j + y (i (u j))) = y +ᵥ facetPolyhedron i u c := by
  ext x
  simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]

/-- Translation preserves the active constraints. -/
@[simp]
theorem activeSet_add (x : StrongDual ℝ V) :
    activeSet (facetPairing i u) (fun j ↦ c j + y (i (u j))) (y + x) =
      activeSet (facetPairing i u) c x := by
  ext j
  simp only [mem_activeSet, facetPairing_apply, add_apply]
  constructor <;> intro h <;> linarith

@[simp]
theorem isSmoothVertex_add_iff (x : StrongDual ℝ V) :
    IsSmoothVertex i u (fun j ↦ c j + y (i (u j))) (y + x) ↔ IsSmoothVertex i u c x := by
  rw [isSmoothVertex_def, isSmoothVertex_def, activeSet_add]

theorem add_mem_extremePoints_facetPolyhedron_iff (x : StrongDual ℝ V) :
    y + x ∈ (facetPolyhedron i u (fun j ↦ c j + y (i (u j)))).extremePoints ℝ ↔
      x ∈ (facetPolyhedron i u c).extremePoints ℝ := by
  rw [facetPolyhedron_add, ← image_vadd]
  simp only [mem_extremePoints, forall_mem_image, vadd_eq_add,
    (add_right_injective y).mem_set_image, mem_openSegment_translate, add_right_inj]

/-- Translating a bounded facet polyhedron by `y` gives a bounded polyhedron. -/
theorem isBounded_facetPolyhedron_add (h : Bornology.IsBounded (facetPolyhedron i u c)) :
    Bornology.IsBounded (facetPolyhedron i u (fun k ↦ c k + y (i (u k)))) := by
  rw [facetPolyhedron_add]
  exact h.vadd y

/-- A constraint that is the only active one at some point of the polyhedron is the only active
one at some point of the polyhedron translated by `y`. -/
theorem exists_activeSet_facetPairing_add_eq_singleton {j : ι}
    (h : ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = {j}) :
    ∃ x ∈ facetPolyhedron i u (fun k ↦ c k + y (i (u k))),
      activeSet (facetPairing i u) (fun k ↦ c k + y (i (u k))) x = {j} := by
  obtain ⟨x, hx, hxj⟩ := h
  refine ⟨y + x, ?_, by rw [activeSet_add, hxj]⟩
  rw [facetPolyhedron_add]
  exact vadd_mem_vadd_set hx

/-- Translating a facet presentation preserves the Delzant property. -/
theorem isDelzant_add_iff :
    IsDelzant i u (fun j ↦ c j + y (i (u j))) ↔ IsDelzant i u c := by
  constructor
  · intro h
    refine ⟨?_, fun x hx ↦ ?_, fun j ↦ ?_⟩
    · simpa [facetPolyhedron_add] using h.isBounded.vadd (-y)
    · exact (isSmoothVertex_add_iff y x).1
        (h.isSmoothVertex _ ((add_mem_extremePoints_facetPolyhedron_iff y x).2 hx))
    · obtain ⟨x, hx, hxj⟩ := h.irredundant j
      refine ⟨-y + x, ?_, ?_⟩
      · rwa [facetPolyhedron_add, mem_vadd_set_iff_neg_vadd_mem] at hx
      · rw [← activeSet_add y, add_neg_cancel_left, hxj]
  · intro h
    refine ⟨isBounded_facetPolyhedron_add y h.isBounded, fun x hx ↦ ?_,
      fun j ↦ exists_activeSet_facetPairing_add_eq_singleton y (h.irredundant j)⟩
    rw [← add_neg_cancel_left y x] at hx ⊢
    exact (isSmoothVertex_add_iff y _).2
      (h.isSmoothVertex _ ((add_mem_extremePoints_facetPolyhedron_iff y _).1 hx))

end Translation

/-! ### Labels -/

section Label

variable (m : ι → ℕ)

/-- The pairing with a labelled normal `m j • u j` is `m j` times the pairing with `u j`. -/
@[simp]
theorem facetPairing_nsmul (j : ι) :
    facetPairing i (fun j ↦ m j • u j) j = (m j : ℝ) • facetPairing i u j := by
  ext y
  simp [nsmul_eq_mul]

variable {m}

/-- Labelling the normals by nonzero `m j` and scaling the support constants accordingly does not
change the active facets. -/
@[simp]
theorem activeSet_nsmul (hm : ∀ j, m j ≠ 0) (y : StrongDual ℝ V) :
    activeSet (facetPairing i (fun j ↦ m j • u j)) (fun j ↦ m j * c j) y =
      activeSet (facetPairing i u) c y := by
  ext j
  simp only [mem_activeSet, facetPairing_nsmul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_right_inj' (Nat.cast_ne_zero.2 (hm j))

/-- Labelling the normals by nonzero `m j` and scaling the support constants accordingly does not
change the polyhedron. -/
theorem facetPolyhedron_nsmul (hm : ∀ j, m j ≠ 0) :
    facetPolyhedron i (fun j ↦ m j • u j) (fun j ↦ m j * c j) = facetPolyhedron i u c := by
  ext y
  simp only [mem_facetPolyhedron, map_nsmul, nsmul_eq_mul]
  exact forall_congr' fun j ↦ mul_le_mul_iff_right₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero (hm j)))

/-- **Smooth vertices of a labelled presentation.** A point is a smooth vertex for the labelled
normals `m j • u j` exactly when it is a smooth vertex for `u` and every facet active there has
label one. -/
@[simp]
theorem isSmoothVertex_nsmul_iff (hm : ∀ j, m j ≠ 0) {y : StrongDual ℝ V} :
    IsSmoothVertex i (fun j ↦ m j • u j) (fun j ↦ m j * c j) y ↔
      (∀ j ∈ activeSet (facetPairing i u) c y, m j = 1) ∧ IsSmoothVertex i u c y := by
  rw [isSmoothVertex_def, isSmoothVertex_def, activeSet_nsmul hm]
  constructor
  · rintro ⟨b, hb⟩
    -- A member of a lattice basis is primitive, so it is not a proper multiple.
    have h1 (j : ι) (hj : j ∈ activeSet (facetPairing i u) c y) : m j = 1 :=
      (b.isPrimitive ⟨j, hj⟩).eq_one_of_eq_nsmul (hb ⟨j, hj⟩)
    exact ⟨h1, b, fun j ↦ by rw [hb, h1 j j.property, one_smul]⟩
  · rintro ⟨h1, b, hb⟩
    exact ⟨b, fun j ↦ by rw [hb, h1 j j.property, one_smul]⟩

/-- **Labelled Delzant presentations.** The labelled presentation with normals `m j • u j` and
support constants `m j * c j` is Delzant exactly when every label is one and `(u, c)` is Delzant:
each facet of a Delzant polytope contains a vertex, where its label must be one. -/
theorem isDelzant_nsmul_iff [FiniteDimensional ℝ V] (hm : ∀ j, m j ≠ 0) :
    IsDelzant i (fun j ↦ m j • u j) (fun j ↦ m j * c j) ↔ (∀ j, m j = 1) ∧ IsDelzant i u c := by
  have hP := facetPolyhedron_nsmul (i := i) (u := u) (c := c) hm
  have hirr : (∀ j, ∃ y ∈ facetPolyhedron i (fun j ↦ m j • u j) (fun j ↦ m j * c j),
      activeSet (facetPairing i (fun j ↦ m j • u j)) (fun j ↦ m j * c j) y = {j}) ↔
      ∀ j, ∃ y ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c y = {j} := by
    simp only [hP, activeSet_nsmul hm]
  constructor
  · rintro ⟨hb, hv, hj⟩
    rw [hP] at hb hv
    have hm1 (j : ι) : m j = 1 := by
      -- The facet `j` is the only constraint active at some point, hence active at some vertex.
      obtain ⟨y, hy, hjy⟩ := hirr.1 hj j
      obtain ⟨v, hv', hjv⟩ := exists_mem_extremePoints_mem_activeSet
        (isCompact_facetPolyhedron_of_isBounded hb) hy (hjy ▸ mem_singleton j)
      exact ((isSmoothVertex_nsmul_iff hm).1 (hv v hv')).1 j hjv
    exact ⟨hm1, hb, fun y hy ↦ ((isSmoothVertex_nsmul_iff hm).1 (hv y hy)).2, hirr.1 hj⟩
  · rintro ⟨h1, hb, hv, hj⟩
    exact ⟨hP ▸ hb, fun y hy ↦ (isSmoothVertex_nsmul_iff hm).2 ⟨fun j _ ↦ h1 j, hv y (hP ▸ hy)⟩,
      hirr.2 hj⟩

end Label

end TauCeti.Toric
