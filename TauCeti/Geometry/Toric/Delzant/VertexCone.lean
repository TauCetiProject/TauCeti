/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Irredundant

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.Geometry.Toric.Delzant.TangentCone

/-!
# Polytopes from their vertex cones

Let `i : N →+ V` be an integral lattice and let `Δ` be a nonempty compact convex subset of the
dual space `V*` with finitely many extreme points. Suppose that `Δ` has a *simplicial rational
corner* at each of its vertices `v`: some set `s ⊆ N` of primitive lattice vectors, which form a
basis of the real vector space `V`, cuts out `Δ` near `v`,

`y ∈ Δ ↔ ⟨v, n⟩ ≤ ⟨y, n⟩ for every n ∈ s`, for `y` near `v`.

Then `Δ` is a rational simple polytope: it is cut out by the finitely many inequalities
`⟨v, n⟩ ≤ ⟨y, n⟩` for the vertices `v` and the `n ∈ s_v`, and this presentation is rational simple
(`TauCeti.Toric.existsUnique_isRationalSimple_facetPolyhedron_eq`). The presentation is recorded as
the finite set `F ⊆ N × ℝ` of pairs (inward normal, support constant), indexed by itself. This set
is unique: a rational simple polytope determines its facets
(`TauCeti.Toric.eq_of_isRationalSimple_of_facetPolyhedron_eq`). Conversely, every rational simple
polytope is nonempty, compact and convex with finitely many vertices, and has a simplicial rational
corner at each of them, so these conditions characterize rational simple polytopes among subsets of
`V*` (`TauCeti.Toric.exists_isRationalSimple_facetPolyhedron_eq_iff`).

If the corner at each vertex is *smooth*, that is, if `s` is a `ℤ`-basis of `N`, then `Δ` is a
Delzant polytope (`TauCeti.Toric.existsUnique_isDelzant_facetPolyhedron_eq`), and this
characterizes Delzant polytopes (`TauCeti.Toric.exists_isDelzant_facetPolyhedron_eq_iff`).

This is the polytope half of the theorems that the moment image of a symplectic toric manifold is
a Delzant polytope and that of a symplectic toric orbifold is a rational simple polytope: by
convexity the image is the convex hull of the finitely many images of the fixed points, and the
local normal form at a fixed point makes the image a smooth, respectively a simplicial rational,
corner there.

The proof has three steps.

* Convexity spreads the local inequalities at a vertex `v` to all of `Δ`: the segment from `v` to
  a point of `Δ` starts in the neighbourhood of `v` where the inequalities hold. Conversely, a
  point satisfying the inequalities at `v` is reached from `v` by a short segment inside `Δ`. So
  `Δ` lies in the polyhedron `P` cut out by all these inequalities, and if some `x ∈ P` were not in
  `Δ`, a functional separating `x` from `Δ` would attain its minimum on `Δ` at a vertex `v`, from
  which the segment towards `x` enters `Δ` and decreases the functional. Hence `P = Δ`. This
  step does not use that the normals of a corner form a basis: a compact convex set is cut
  out by valid inequalities at its vertices as soon as every direction satisfying those at a
  vertex `v` enters the set from `v` (`TauCeti.Toric.facetPolyhedron_eq_of_extremePoints`), and
  with finitely many vertices and finitely many lattice normals at each, it is the facet
  polyhedron of a finite set of pairs (`TauCeti.Toric.exists_finite_facetPolyhedron_eq`).
* An inequality `⟨v', n⟩ ≤ ⟨y, n⟩` coming from a vertex `v'` and active at another vertex `v` has
  `n ∈ s_v`. Write `n` in the real basis `s_v`, with coefficients `t_m ≥ 0`, the values of `n` on
  the edge directions at `v`. The face of `n` contains `v'` and the points `v' + ε e'_l` along the
  edge directions at `v'` other than the one dual to `n`, and on this face every basis vector
  `m ∈ s_v` with `t_m > 0` is constant. So such an `m` is killed by all those edge directions,
  hence is a real multiple of `n`; both are primitive, so `n = m`.
* So the inequalities active at a vertex `v` are exactly those of `s_v`, which are `rank N` in
  number. A point `v + ε Σ_{m ≠ k} e_m` near `v`, with `e_m` the edge directions at `v`, lies on the
  facet of the `k`-th normal and on no other, which proves irredundancy.

## Main results

* `TauCeti.Toric.mem_extremePoints_of_span_eq_top`: a point at which valid inequalities with
  spanning normals are active is a vertex.
* `TauCeti.Toric.facetPolyhedron_eq_of_extremePoints`,
  `TauCeti.Toric.exists_finite_facetPolyhedron_eq`: a nonempty compact convex set with valid
  inequalities at its vertices which describe the directions entering it there is cut out by
  them.
* `TauCeti.Toric.existsUnique_isRationalSimple_facetPolyhedron_eq`: a nonempty compact convex set
  with finitely many extreme points and a simplicial rational corner at each of them is a rational
  simple polytope, with a unique facet set.
* `TauCeti.Toric.exists_isRationalSimple_facetPolyhedron_eq_iff`: these conditions characterize
  rational simple polytopes.
* `TauCeti.Toric.existsUnique_isDelzant_facetPolyhedron_eq`: a nonempty compact convex set with
  finitely many extreme points and a smooth corner at each of them is a Delzant polytope, with a
  unique facet set.
* `TauCeti.Toric.exists_isDelzant_facetPolyhedron_eq_iff`: these conditions characterize Delzant
  polytopes.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric varieties*,
  Transactions of the American Mathematical Society 349 (1997), 4201–4230.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 28.2 and Section 29.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
  {Δ : Set (StrongDual ℝ V)}

/-! ### Corners of a convex set -/

section Corner

variable {s : Set N} {v : StrongDual ℝ V}

/-- The inequalities of a corner `v` of a convex set `Δ` hold on all of `Δ`: a local minimum of
the linear function `y ↦ ⟨y, n⟩` on `Δ` is a global one. -/
private theorem apply_le_apply_of_corner (hΔ : Convex ℝ Δ) (hv : v ∈ Δ)
    (hloc : ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s, v (i n) ≤ y (i n)) {y : StrongDual ℝ V}
    (hy : y ∈ Δ) {n : N} (hn : n ∈ s) : v (i n) ≤ y (i n) :=
  isMinOn_iff.1 (IsMinOn.of_isLocalMinOn_of_convexOn (f := fun y : StrongDual ℝ V ↦ y (i n)) hv
    (eventually_nhdsWithin_iff.2 (hloc.mono fun _ h hy ↦ h.1 hy n hn))
    ((ContinuousLinearMap.apply ℝ ℝ (i n)).toLinearMap.convexOn hΔ)) y hy

/-- **A point at which valid inequalities with spanning normals are active is a vertex.** If `v ∈ Δ`
satisfies `⟨v, i(n)⟩ ≤ ⟨y, i(n)⟩` for all `y ∈ Δ` and all `n` in a set `s` whose image spans `V`,
then `v` is an extreme point of `Δ`. -/
theorem mem_extremePoints_of_span_eq_top (hv : v ∈ Δ) (hsp : Submodule.span ℝ (i '' s) = ⊤)
    (hle : ∀ y ∈ Δ, ∀ n ∈ s, v (i n) ≤ y (i n)) : v ∈ Δ.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨hv, fun y hy z hz ⟨a, b, ha, hb, hab, hv'⟩ ↦ ?_⟩
  refine ContinuousLinearMap.coe_injective (LinearMap.ext_on hsp ?_)
  rintro _ ⟨n, hn, rfl⟩
  have h : a * y (i n) + b * z (i n) = v (i n) := congrArg (fun w : StrongDual ℝ V ↦ w (i n)) hv'
  have hz' := mul_le_mul_of_nonneg_left (hle z hz n hn) hb.le
  refine le_antisymm (le_of_mul_le_mul_left ?_ ha) (hle y hy n hn)
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  linear_combination h + hz' - v (i n) * hab

/-- From a corner `v` of `Δ`, a short segment in any direction `w` that is nonnegative on the
normals of the corner stays in `Δ`. -/
private theorem eventually_add_smul_mem
    (hloc : ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s, v (i n) ≤ y (i n)) {w : StrongDual ℝ V}
    (hw : ∀ n ∈ s, 0 ≤ w (i n)) : ∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • w ∈ Δ := by
  have h : Tendsto (fun t : ℝ ↦ v + t • w) (𝓝[>] 0) (𝓝 v) :=
    (Continuous.tendsto' (by fun_prop) 0 v (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [h.eventually hloc, self_mem_nhdsWithin] with t ht ht0
  refine ht.2 fun n hn ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  nlinarith [hw n hn, mem_Ioi.1 ht0]

/-- From a corner `v` of `Δ`, the segment in any direction `w` that is nonnegative on the normals
of the corner stays in `Δ` for some positive time. -/
private theorem exists_pos_add_smul_mem
    (hloc : ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s, v (i n) ≤ y (i n)) {w : StrongDual ℝ V}
    (hw : ∀ n ∈ s, 0 ≤ w (i n)) : ∃ t : ℝ, 0 < t ∧ v + t • w ∈ Δ := by
  obtain ⟨t, htΔ, ht0⟩ := ((eventually_add_smul_mem hloc hw).and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, htΔ⟩

/-- The normals of a corner, whose images form a basis of `V`, are finitely many and index a basis
of `V`. -/
private theorem finite_and_exists_basis [FiniteDimensional ℝ V] (hli : LinearIndepOn ℝ i s)
    (hsp : Submodule.span ℝ (i '' s) = ⊤) :
    Finite s ∧ ∃ b : Module.Basis s ℝ V, ∀ k, b k = i k := by
  let b := Module.Basis.mk hli (by rw [← image_eq_range, hsp])
  exact ⟨Module.Finite.finite_basis b, b, fun _ ↦ Module.Basis.mk_apply ..⟩

variable [FiniteDimensional ℝ V] {b : Module.Basis s ℝ V} (hb : ∀ k, b k = i k)
include hb

omit [FiniteDimensional ℝ V] in
/-- The coordinates of the normals of a corner in the basis which they form. -/
private theorem repr_apply_of_basis [DecidableEq s] (m k : s) :
    b.repr (i k) m = if k = m then 1 else 0 := by
  rw [← hb, b.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

variable (hΔ : Convex ℝ Δ) (hv : v ∈ Δ) (hloc : ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s, v (i n) ≤ y (i n))
include hloc

/-- **Edges at a corner.** The edge directions at a corner are the coordinates in the basis of its
normals. A short segment in each of them stays in `Δ`. -/
private theorem exists_pos_add_smul_coord_mem (m : s) :
    ∃ t : ℝ, 0 < t ∧ v + t • LinearMap.toContinuousLinearMap (b.coord m) ∈ Δ := by
  classical
  refine exists_pos_add_smul_mem hloc fun k hk ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    repr_apply_of_basis hb m ⟨k, hk⟩]
  split_ifs <;> norm_num

variable {n : N} (hn : ∀ y ∈ Δ, v (i n) ≤ y (i n))
include hn

/-- **Valid inequalities at a corner.** If the inequality `⟨v, n⟩ ≤ ⟨y, n⟩` holds on `Δ`, then
`n` lies in the cone of the normals of the corner at `v`: its coordinates in the basis of the
normals are nonnegative, since the edges stay in `Δ` near `v`. -/
private theorem repr_nonneg_of_forall_le (m : s) : 0 ≤ b.repr (i n) m := by
  obtain ⟨t, ht0, htΔ⟩ := exists_pos_add_smul_coord_mem hb hloc m
  have h := hn _ htΔ
  simp only [add_apply, smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply] at h
  nlinarith

include hΔ hv in
/-- **Faces of a valid inequality at a corner.** On the face where a valid inequality
`⟨v, n⟩ ≤ ⟨y, n⟩` at the corner `v` is active, each normal `m` of the corner along which `n` has a
positive coordinate is constant. -/
private theorem apply_eq_of_repr_pos {p : StrongDual ℝ V} (hp : p ∈ Δ)
    (hpn : p (i n) = v (i n)) (m : s) (hm : 0 < b.repr (i n) m) : p (i m) = v (i m) := by
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite s
  -- `⟨p - v, n⟩ = Σ_k n_k ⟨p - v, k⟩` is a sum of nonnegative terms which vanishes.
  have hsum : ∑ k, b.repr (i n) k * (p - v) (i k) = 0 := by
    have h := congrArg (p - v) (b.sum_repr (i n))
    simpa only [map_sum, map_smul, smul_eq_mul, hb, sub_apply _ _ (i n), hpn, sub_self] using h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg
    (repr_nonneg_of_forall_le hb hloc hn k) (by
      rw [sub_apply, sub_nonneg]
      exact apply_le_apply_of_corner hΔ hv hloc hp k.property)] at hsum
  have h := hsum m (Finset.mem_univ m)
  rw [sub_apply, mul_eq_zero, sub_eq_zero] at h
  exact h.resolve_left hm.ne'

end Corner

/-! ### Polytopes cut out by their vertex inequalities -/

section VertexInequalities

variable {s : StrongDual ℝ V → Set N}

/-- **A compact convex set is cut out by valid inequalities at its vertices.** Let `Δ ⊆ V*` be
nonempty, compact and convex. Suppose that at each extreme point `v` of `Δ` a set `s v ⊆ N` of
lattice vectors gives valid inequalities `⟨v, n⟩ ≤ ⟨y, n⟩` on all of `Δ`, and that these cut out
the directions of `Δ` at `v`: every direction `w` nonnegative on `s v` enters `Δ` from `v`. Then
`Δ` is the polyhedron cut out by all these inequalities, listed by any family `(u j, c j)`.

If some `x` satisfying the inequalities were not in `Δ`, a functional separating `x` from `Δ` would
attain its minimum on `Δ` at a vertex `v`; the segment from `v` towards `x` enters `Δ` and decreases
the functional. -/
theorem facetPolyhedron_eq_of_extremePoints (hΔ : Convex ℝ Δ) (hne : Δ.Nonempty)
    (hc : IsCompact Δ) (hle : ∀ v ∈ Δ.extremePoints ℝ, ∀ n ∈ s v, ∀ y ∈ Δ, v (i n) ≤ y (i n))
    (hray : ∀ v ∈ Δ.extremePoints ℝ, ∀ w : StrongDual ℝ V, (∀ n ∈ s v, 0 ≤ w (i n)) →
      ∃ t : ℝ, 0 < t ∧ v + t • w ∈ Δ)
    {ι : Type*} {u : ι → N} {c : ι → ℝ}
    (hu : ∀ j, ∃ v ∈ Δ.extremePoints ℝ, u j ∈ s v ∧ c j = v (i (u j)))
    (hsurj : ∀ v ∈ Δ.extremePoints ℝ, ∀ n ∈ s v, ∃ j, u j = n ∧ c j = v (i n)) :
    facetPolyhedron i u c = Δ := by
  refine Subset.antisymm (fun x hx ↦ ?_) fun y hy ↦ mem_facetPolyhedron.2 fun j ↦ ?_
  · by_contra hxΔ
    obtain ⟨f, r, hfx, hfΔ⟩ := geometric_hahn_banach_point_closed hΔ hc.isClosed hxΔ
    obtain ⟨v, hv, hmin⟩ := hc.exists_mem_extremePoints_isMinOn hne f
    obtain ⟨t, ht0, htΔ⟩ := hray v hv (x - v) fun n hn ↦ by
      obtain ⟨j, rfl, hcj⟩ := hsurj v hv n hn
      rw [sub_apply, sub_nonneg, ← hcj]
      exact mem_facetPolyhedron.1 hx j
    have h := isMinOn_iff.1 hmin _ htΔ
    have hfv := hfΔ v (extremePoints_subset hv)
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h
    nlinarith
  · obtain ⟨v, hv, hn, hcj⟩ := hu j
    rw [hcj]
    exact hle v hv _ hn y hy

/-- **Polytopes with finitely many vertex inequalities are facet polyhedra.** Let `Δ ⊆ V*` be a
nonempty compact convex set with finitely many extreme points. Suppose that at each extreme point
`v` a finite set `s v ⊆ N` of lattice vectors gives valid inequalities `⟨v, n⟩ ≤ ⟨y, n⟩` on `Δ`,
and that every direction `w` nonnegative on `s v` enters `Δ` from `v`. Then `Δ` is cut out by
finitely many inequalities with inward normals in the lattice: it is the facet polyhedron of a
finite set `F` of pairs (inward normal, support constant). The support constants are arbitrary
real numbers. -/
theorem exists_finite_facetPolyhedron_eq (hΔ : Convex ℝ Δ) (hne : Δ.Nonempty) (hc : IsCompact Δ)
    (hfin : (Δ.extremePoints ℝ).Finite) (hs : ∀ v ∈ Δ.extremePoints ℝ, (s v).Finite)
    (hle : ∀ v ∈ Δ.extremePoints ℝ, ∀ n ∈ s v, ∀ y ∈ Δ, v (i n) ≤ y (i n))
    (hray : ∀ v ∈ Δ.extremePoints ℝ, ∀ w : StrongDual ℝ V, (∀ n ∈ s v, 0 ≤ w (i n)) →
      ∃ t : ℝ, 0 < t ∧ v + t • w ∈ Δ) :
    ∃ F : Set (N × ℝ), F.Finite ∧
      facetPolyhedron i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) = Δ := by
  set F : Set (N × ℝ) := ⋃ v ∈ Δ.extremePoints ℝ, (fun n ↦ (n, v (i n))) '' s v
  refine ⟨F, hfin.biUnion fun v hv ↦ (hs v hv).image _,
    facetPolyhedron_eq_of_extremePoints hΔ hne hc hle hray (fun j ↦ ?_) fun v hv n hn ↦
      ⟨⟨(n, v (i n)), mem_biUnion hv ⟨n, hn, rfl⟩⟩, rfl, rfl⟩⟩
  obtain ⟨v, hv, n, hn, hj⟩ := mem_iUnion₂.1 j.property
  exact ⟨v, hv, by rw [← hj]; exact hn, by rw [← hj]⟩

end VertexInequalities

/-! ### The facets of a convex set with simplicial rational corners -/

section Facets

variable (hi : IsIntegralLattice i) (hΔ : Convex ℝ Δ) {s : StrongDual ℝ V → Set N}
  (hs : ∀ v ∈ Δ.extremePoints ℝ, (∀ n ∈ s v, IsPrimitive n) ∧ LinearIndepOn ℝ i (s v) ∧
    Submodule.span ℝ (i '' s v) = ⊤ ∧
    ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s v, v (i n) ≤ y (i n))
include hi hΔ hs

/-- **Facets at a vertex.** If the inequality of a normal `n` of the corner at a vertex `v'` is
active at another vertex `v`, then `n` is a normal of the corner at `v`. -/
private theorem mem_of_apply_eq {v v' : StrongDual ℝ V} (hv : v ∈ Δ.extremePoints ℝ)
    (hv' : v' ∈ Δ.extremePoints ℝ) {n : N} (hn : n ∈ s v') (hvn : v (i n) = v' (i n)) :
    n ∈ s v := by
  classical
  have := hi.finiteDimensional
  obtain ⟨hprim, hli, hsp, hloc⟩ := hs v hv
  obtain ⟨hprim', hli', hsp', hloc'⟩ := hs v' hv'
  have hvΔ : v ∈ Δ := extremePoints_subset hv
  have hv'Δ : v' ∈ Δ := extremePoints_subset hv'
  obtain ⟨_, b, hb⟩ := finite_and_exists_basis hli hsp
  obtain ⟨_, b', hb'⟩ := finite_and_exists_basis hli' hsp'
  have := Fintype.ofFinite (s v)
  have := Fintype.ofFinite (s v')
  -- The inequality of `n` holds on `Δ` and is active at `v`.
  have hle (y : StrongDual ℝ V) (hy : y ∈ Δ) : v (i n) ≤ y (i n) :=
    hvn ▸ apply_le_apply_of_corner hΔ hv'Δ hloc' hy hn
  have ht := repr_nonneg_of_forall_le hb hloc hle
  -- A normal `m` at `v` along which `n` has a positive coordinate is killed by every edge
  -- direction at `v'` other than the one dual to `n`: the edge from `v'` lies in the face of `n`.
  have hedge (m : s v) (hm : 0 < b.repr (i n) m) (l : s v') (hl : l ≠ ⟨n, hn⟩) :
      b'.repr (i m) l = 0 := by
    obtain ⟨ε, hε0, hεΔ⟩ := exists_pos_add_smul_coord_mem hb' hloc' l
    have hεn : (v' + ε • LinearMap.toContinuousLinearMap (b'.coord l)) (i n) = v (i n) := by
      have h : b'.repr (i n) l = 0 :=
        (repr_apply_of_basis hb' l ⟨n, hn⟩).trans (by simp [Ne.symm hl])
      simp [h, hvn]
    have h₁ := apply_eq_of_repr_pos hb hΔ hvΔ hloc hle hεΔ hεn m hm
    have h₂ := apply_eq_of_repr_pos hb hΔ hvΔ hloc hle hv'Δ hvn.symm m hm
    simp only [add_apply, smul_apply, smul_eq_mul, h₂, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply] at h₁
    exact (mul_eq_zero.1 (by linarith)).resolve_left hε0.ne'
  -- Some coordinate of `n` is positive, since `n ≠ 0`.
  obtain ⟨m, hm⟩ : ∃ m, 0 < b.repr (i n) m := by
    by_contra! h
    refine (map_ne_zero_iff i hi.injective).2 (hprim' n hn).ne_zero
      (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun m ↦ (h m).antisymm (ht m)))
  -- So `m` is a multiple of `n`, by a nonnegative factor, and both are primitive.
  have hmn : i m = b'.repr (i m) ⟨n, hn⟩ • i n := by
    conv_lhs => rw [← b'.sum_repr (i m)]
    rw [Finset.sum_eq_single ⟨n, hn⟩ (fun l _ hl ↦ by rw [hedge m hm l hl, zero_smul]) (by simp),
      hb']
  have h1 : b'.repr (i m) ⟨n, hn⟩ * b.repr (i n) m = 1 := by
    have h := congrArg (b.repr · m) hmn
    simpa [repr_apply_of_basis hb m m] using h.symm
  rw [← hi.eq_of_isPrimitive_of_eq_smul (hprim' n hn) (hprim m m.property)
    (pos_of_mul_pos_left (h1 ▸ one_pos) hm.le).le hmn]
  exact m.property

variable {ι : Type*} {u : ι → N} {c : ι → ℝ}
  (hu : ∀ j, ∃ v ∈ Δ.extremePoints ℝ, u j ∈ s v ∧ c j = v (i (u j)))
  (hsurj : ∀ v ∈ Δ.extremePoints ℝ, ∀ n ∈ s v, ∃ j, u j = n ∧ c j = v (i n))
include hu

omit hi in
include hsurj in
/-- **The corner inequalities cut out `Δ`.** -/
private theorem facetPolyhedron_eq (hne : Δ.Nonempty) (hc : IsCompact Δ) :
    facetPolyhedron i u c = Δ :=
  facetPolyhedron_eq_of_extremePoints hΔ hne hc
    (fun v hv _ hn _ hy ↦
      apply_le_apply_of_corner hΔ (extremePoints_subset hv) (hs v hv).2.2.2 hy hn)
    (fun v hv _ hw ↦ exists_pos_add_smul_mem (hs v hv).2.2.2 hw) hu hsurj

omit hsurj in
/-- The inequalities active at a vertex `v` are those of the corner at `v`. -/
private theorem mem_activeSet_iff {v : StrongDual ℝ V} (hv : v ∈ Δ.extremePoints ℝ) (j : ι) :
    j ∈ activeSet (facetPairing i u) c v ↔ u j ∈ s v ∧ c j = v (i (u j)) := by
  rw [mem_activeSet, facetPairing_apply]
  refine ⟨fun h ↦ ⟨?_, h.symm⟩, fun h ↦ h.2.symm⟩
  obtain ⟨v', hv', hn, hcj⟩ := hu j
  exact mem_of_apply_eq hi hΔ hs hv hv' hn (h.trans hcj)

include hsurj in
/-- **Simplicity.** At a vertex, the active normals are those of the corner. -/
private theorem image_activeSet_eq {v : StrongDual ℝ V} (hv : v ∈ Δ.extremePoints ℝ) :
    u '' activeSet (facetPairing i u) c v = s v := by
  ext n
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ((mem_activeSet_iff hi hΔ hs hu hv j).1 hj).1
  · intro hn
    obtain ⟨j, rfl, hcj⟩ := hsurj v hv n hn
    exact ⟨j, (mem_activeSet_iff hi hΔ hs hu hv j).2 ⟨hn, hcj⟩, rfl⟩

omit hsurj in
/-- **Irredundancy.** Pushing the vertex `v` of the facet `j` into the facet, along the edge
directions at `v` other than the one leaving the facet, gives a point on that facet only. -/
private theorem exists_activeSet_eq_singleton [Finite ι]
    (hinj : ∀ j j', u j = u j' → c j = c j' → j = j') (hP : facetPolyhedron i u c = Δ) (j : ι) :
    ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = {j} := by
  classical
  have := hi.finiteDimensional
  obtain ⟨v, hv, hn, hcj⟩ := hu j
  obtain ⟨-, hli, hsp, hloc⟩ := hs v hv
  obtain ⟨_, b, hb⟩ := finite_and_exists_basis hli hsp
  let k : s v := ⟨u j, hn⟩
  -- The direction `σ` pairs to `0` with `u j` and to `1` with the other normals at `v`.
  let σ := LinearMap.toContinuousLinearMap (b.constr ℝ fun m ↦ if m = k then (0 : ℝ) else 1)
  have hσ (m : s v) : σ (i m) = if m = k then 0 else 1 := by
    rw [← hb m, LinearMap.coe_toContinuousLinearMap', b.constr_basis]
  have hvP : v ∈ facetPolyhedron i u c := hP ▸ extremePoints_subset hv
  -- For small `t`, the point `v + t σ` lies in `Δ` and strictly inside every facet inactive at `v`.
  have hslack : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j' : ι, j' ∉ activeSet (facetPairing i u) c v →
      c j' < v (i (u j')) + t * σ (i (u j')) := by
    rw [eventually_all]
    intro j'
    by_cases hj' : j' ∈ activeSet (facetPairing i u) c v
    · exact Eventually.of_forall fun _ h ↦ (h hj').elim
    have hlt : c j' < v (i (u j')) := (mem_facetPolyhedron.1 hvP j').lt_of_ne fun h ↦
      hj' (by rw [mem_activeSet, facetPairing_apply]; exact h.symm)
    have hcont : Tendsto (fun t : ℝ ↦ v (i (u j')) + t * σ (i (u j'))) (𝓝[>] 0)
        (𝓝 (v (i (u j')))) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    exact (hcont.eventually (lt_mem_nhds hlt)).mono fun _ h _ ↦ h
  obtain ⟨t, ⟨htΔ, hts⟩, ht0⟩ := (((eventually_add_smul_mem hloc (w := σ) fun n hn ↦ by
    rw [hσ ⟨n, hn⟩]; split_ifs <;> norm_num).and hslack).and self_mem_nhdsWithin).exists
  refine ⟨v + t • σ, hP ▸ htΔ, ?_⟩
  ext j'
  rw [mem_singleton_iff, mem_activeSet, facetPairing_apply, add_apply, smul_apply, smul_eq_mul]
  constructor
  · intro h
    by_cases hj' : j' ∈ activeSet (facetPairing i u) c v
    · obtain ⟨hn', hc'⟩ := (mem_activeSet_iff hi hΔ hs hu hv j').1 hj'
      have hσ' : σ (i (u j')) = if (⟨u j', hn'⟩ : s v) = k then 0 else 1 := hσ ⟨u j', hn'⟩
      rw [hσ', ← hc'] at h
      split_ifs at h with hk
      · have hu : u j' = u j := congrArg Subtype.val hk
        exact hinj j' j hu (by rw [hc', hcj, hu])
      · exact absurd h (by linarith [mem_Ioi.1 ht0])
    · exact absurd h (hts j' hj').ne'
  · rintro rfl
    have hσk : σ (i (u j')) = 0 := by simpa using hσ k
    rw [hσk, mul_zero, add_zero, hcj]

include hsurj in
/-- **The presentation by the corner inequalities is rational simple.** A finite family `(u j, c j)`
listing each inequality `⟨v, n⟩ ≤ ⟨y, n⟩` of the corners of `Δ` exactly once is a rational simple
presentation of `Δ`. -/
private theorem isRationalSimple_and_facetPolyhedron_eq [Finite ι] (hne : Δ.Nonempty)
    (hc : IsCompact Δ) (hinj : ∀ j j', u j = u j' → c j = c j' → j = j') :
    IsRationalSimple i u c ∧ facetPolyhedron i u c = Δ := by
  have := hi.finiteDimensional
  have hP := facetPolyhedron_eq hΔ hs hu hsurj hne hc
  refine ⟨⟨hP ▸ hc.isBounded, fun x hx ↦ ?_, exists_activeSet_eq_singleton hi hΔ hs hu hinj hP,
    fun j ↦ ?_⟩, hP⟩
  · rw [hP] at hx
    have hinjOn : InjOn u (activeSet (facetPairing i u) c x) := fun j hj j' hj' h ↦
      hinj j j' h (by rw [((mem_activeSet_iff hi hΔ hs hu hx j).1 hj).2,
        ((mem_activeSet_iff hi hΔ hs hu hx j').1 hj').2, h])
    obtain ⟨-, hli, hsp, -⟩ := hs x hx
    obtain ⟨_, b, -⟩ := finite_and_exists_basis hli hsp
    rw [← hinjOn.ncard_image, image_activeSet_eq hi hΔ hs hu hsurj hx, hi.finrank_eq,
      Module.finrank_eq_nat_card_basis b, Nat.card_coe_set_eq]
  · obtain ⟨v, hv, hn, -⟩ := hu j
    exact (hs v hv).1 _ hn

end Facets

/-! ### Rational simple polytopes from simplicial rational corners -/

/-- **The facets of a polytope with simplicial rational corners.** The facet set `F` of
`TauCeti.Toric.existsUnique_isRationalSimple_facetPolyhedron_eq`, together with the normals active
at each vertex: they are those of the given corner. -/
private theorem exists_isRationalSimple_facetPolyhedron_eq (hi : IsIntegralLattice i)
    (hne : Δ.Nonempty) (hc : IsCompact Δ) (hΔ : Convex ℝ Δ) (hfin : (Δ.extremePoints ℝ).Finite)
    {s : StrongDual ℝ V → Set N}
    (hs : ∀ v ∈ Δ.extremePoints ℝ, (∀ n ∈ s v, IsPrimitive n) ∧ LinearIndepOn ℝ i (s v) ∧
      Submodule.span ℝ (i '' s v) = ⊤ ∧
      ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s v, v (i n) ≤ y (i n)) :
    ∃ F : Set (N × ℝ), F.Finite ∧
      IsRationalSimple i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) ∧
      facetPolyhedron i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) = Δ ∧
      ∀ v ∈ Δ.extremePoints ℝ, (fun j : F ↦ (j : N × ℝ).1) ''
        activeSet (facetPairing i fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) v =
          s v := by
  have := hi.finiteDimensional
  -- The facet set: the inequalities of all corners.
  let F : Set (N × ℝ) := {p | ∃ v ∈ Δ.extremePoints ℝ, p.1 ∈ s v ∧ p.2 = v (i p.1)}
  have hF : F.Finite := by
    refine Set.Finite.subset (s := ⋃ v ∈ Δ.extremePoints ℝ, (fun n ↦ (n, v (i n))) '' s v)
      (hfin.biUnion fun v hv ↦ ?_) ?_
    · obtain ⟨-, hli, hsp, -⟩ := hs v hv
      have := (finite_and_exists_basis hli hsp).1
      exact (Set.toFinite (s v)).image _
    · rintro ⟨n, a⟩ ⟨v, hv, hn, ha⟩
      dsimp only at hn ha
      subst ha
      exact mem_biUnion hv ⟨n, hn, rfl⟩
  have := hF.to_subtype
  have hsurj : ∀ v ∈ Δ.extremePoints ℝ, ∀ n ∈ s v,
      ∃ j : F, (j : N × ℝ).1 = n ∧ (j : N × ℝ).2 = v (i n) :=
    fun v hv n hn ↦ ⟨⟨(n, v (i n)), v, hv, hn, rfl⟩, rfl, rfl⟩
  obtain ⟨hD, hP⟩ := isRationalSimple_and_facetPolyhedron_eq hi hΔ hs (fun j : F ↦ j.property)
    hsurj hne hc fun j j' h h' ↦ Subtype.ext (Prod.ext h h')
  exact ⟨F, hF, hD, hP, fun v hv ↦
    image_activeSet_eq hi hΔ hs (fun j : F ↦ j.property) hsurj hv⟩

/-- **Polytopes with simplicial rational vertex cones are rational simple.** Let `Δ ⊆ V*` be a
nonempty compact convex set with finitely many extreme points, such that near each extreme point
`v` it is cut out by the inequalities `⟨v, n⟩ ≤ ⟨y, n⟩` for the members `n` of a set of primitive
lattice vectors which form a basis of `V`. Then `Δ` is a rational simple polytope: there is a unique
finite set `F` of pairs (inward normal, support constant) whose presentation is rational simple and
cuts out `Δ`. -/
theorem existsUnique_isRationalSimple_facetPolyhedron_eq (hi : IsIntegralLattice i)
    (hne : Δ.Nonempty) (hc : IsCompact Δ) (hΔ : Convex ℝ Δ) (hfin : (Δ.extremePoints ℝ).Finite)
    (hs : ∀ v ∈ Δ.extremePoints ℝ, ∃ s : Set N, (∀ n ∈ s, IsPrimitive n) ∧ LinearIndepOn ℝ i s ∧
      Submodule.span ℝ (i '' s) = ⊤ ∧ ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s, v (i n) ≤ y (i n)) :
    ∃! F : Set (N × ℝ), F.Finite ∧
      IsRationalSimple i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) ∧
      facetPolyhedron i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) = Δ := by
  choose! s hs using hs
  obtain ⟨F, hF, hFΔ, hFP, -⟩ :=
    exists_isRationalSimple_facetPolyhedron_eq hi hne hc hΔ hfin hs
  exact ⟨F, ⟨hF, hFΔ, hFP⟩, fun F' ⟨hF', hFΔ', hFP'⟩ ↦
    eq_of_isRationalSimple_of_facetPolyhedron_eq hi hF' hF hFΔ' hFΔ (hFP'.trans hFP.symm)⟩

/-- **Rational simple polytopes, characterized by their vertex cones.** A subset `Δ` of `V*` is cut
out by the rational simple presentation of a finite set of pairs (inward normal, support constant)
exactly when it is nonempty, compact and convex with finitely many extreme points, and near each
extreme point `v` it is cut out by the inequalities `⟨v, n⟩ ≤ ⟨y, n⟩` for the members `n` of a set
of primitive lattice vectors which form a basis of `V`. -/
theorem exists_isRationalSimple_facetPolyhedron_eq_iff (hi : IsIntegralLattice i) :
    (∃ F : Set (N × ℝ), F.Finite ∧
      IsRationalSimple i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) ∧
      facetPolyhedron i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) = Δ) ↔
    Δ.Nonempty ∧ IsCompact Δ ∧ Convex ℝ Δ ∧ (Δ.extremePoints ℝ).Finite ∧
      ∀ v ∈ Δ.extremePoints ℝ, ∃ s : Set N, (∀ n ∈ s, IsPrimitive n) ∧ LinearIndepOn ℝ i s ∧
        Submodule.span ℝ (i '' s) = ⊤ ∧ ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s, v (i n) ≤ y (i n) := by
  refine ⟨?_, fun ⟨hne, hc, hΔ, hfin, hs⟩ ↦
    (existsUnique_isRationalSimple_facetPolyhedron_eq hi hne hc hΔ hfin hs).exists⟩
  rintro ⟨F, hF, hFΔ, rfl⟩
  have := hF.to_subtype
  have := hi.finiteDimensional
  refine ⟨hFΔ.nonempty, isCompact_facetPolyhedron_of_isBounded hFΔ.isBounded,
    convex_facetPolyhedron, finite_extremePoints_facetPolyhedron, fun v hv ↦ ?_⟩
  have hvP := extremePoints_subset hv
  -- The corner at a vertex is cut out by its active facets, whose normals form a basis of `V`.
  have hli := hFΔ.linearIndepOn_real_activeSet hi hvP
  refine ⟨_, forall_mem_image.2 fun j _ ↦ hFΔ.isPrimitive j, ?_, ?_,
    eventually_mem_facetPolyhedron_iff hvP⟩
  · exact LinearIndepOn.image_of_comp _ i hli
  · rw [image_image]
    exact (mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hv).2

/-! ### Delzant polytopes from smooth corners -/

/-- **Polytopes with smooth vertex cones are Delzant.** Let `Δ ⊆ V*` be a nonempty compact convex
set with finitely many extreme points, such that near each extreme point `v` it is cut out by the
inequalities `⟨v, n⟩ ≤ ⟨y, n⟩` for the members `n` of a `ℤ`-basis of the lattice. Then `Δ` is a
Delzant polytope: there is a unique finite set `F` of pairs (inward normal, support constant)
whose Delzant presentation cuts out `Δ`. -/
theorem existsUnique_isDelzant_facetPolyhedron_eq (hi : IsIntegralLattice i) (hne : Δ.Nonempty)
    (hc : IsCompact Δ) (hΔ : Convex ℝ Δ) (hfin : (Δ.extremePoints ℝ).Finite)
    (hs : ∀ v ∈ Δ.extremePoints ℝ, ∃ s : Set N, LinearIndepOn ℤ id s ∧
      Submodule.span ℤ s = ⊤ ∧ ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s, v (i n) ≤ y (i n)) :
    ∃! F : Set (N × ℝ), F.Finite ∧
      IsDelzant i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) ∧
      facetPolyhedron i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) = Δ := by
  have := hi.finiteDimensional
  choose! s hs using hs
  -- A `ℤ`-basis of the lattice consists of primitive vectors and is a basis of `V`.
  obtain ⟨F, hF, hFΔ, hFP, hact⟩ := exists_isRationalSimple_facetPolyhedron_eq hi hne hc hΔ hfin
    (s := s) fun v hv ↦ by
      obtain ⟨hli, hsp, hloc⟩ := hs v hv
      let b := Module.Basis.mk hli (by simp [hsp])
      have hb (k : s v) : b k = k := Module.Basis.mk_apply ..
      let b' := hi.isBaseChange.basis b
      have hb' : ⇑b' = fun k : s v ↦ i k := funext fun k ↦ by
        simp [b', IsBaseChange.basis_apply, hb]
      refine ⟨fun n hn ↦ by simpa [hb] using b.isPrimitive ⟨n, hn⟩, ?_, ?_, hloc⟩
      · have h := b'.linearIndependent
        rwa [hb'] at h
      · rw [image_eq_range, ← hb', b'.span_eq]
  have := hF.to_subtype
  refine ⟨F, ⟨hF, isDelzant_iff_isRationalSimple.2 ⟨hFΔ, fun x hx ↦ ?_⟩, hFP⟩,
    fun F' ⟨hF', hFΔ', hFP'⟩ ↦ eq_of_isRationalSimple_of_facetPolyhedron_eq hi hF' hF
      hFΔ'.isRationalSimple hFΔ (hFP'.trans hFP.symm)⟩
  rw [hFP] at hx
  rw [hact x hx]
  exact (hs x hx).2.1

/-- **Delzant polytopes, characterized by their vertex cones.** A subset `Δ` of `V*` is cut out
by the Delzant presentation of a finite set of pairs (inward normal, support constant) exactly when
it is nonempty, compact and convex with finitely many extreme points, and near each extreme point
`v` it is cut out by the inequalities `⟨v, n⟩ ≤ ⟨y, n⟩` for the members `n` of a `ℤ`-basis of the
lattice. -/
theorem exists_isDelzant_facetPolyhedron_eq_iff (hi : IsIntegralLattice i) :
    (∃ F : Set (N × ℝ), F.Finite ∧
      IsDelzant i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) ∧
      facetPolyhedron i (fun j : F ↦ (j : N × ℝ).1) (fun j : F ↦ (j : N × ℝ).2) = Δ) ↔
    Δ.Nonempty ∧ IsCompact Δ ∧ Convex ℝ Δ ∧ (Δ.extremePoints ℝ).Finite ∧
      ∀ v ∈ Δ.extremePoints ℝ, ∃ s : Set N, LinearIndepOn ℤ id s ∧
        Submodule.span ℤ s = ⊤ ∧ ∀ᶠ y in 𝓝 v, y ∈ Δ ↔ ∀ n ∈ s, v (i n) ≤ y (i n) := by
  refine ⟨?_, fun ⟨hne, hc, hΔ, hfin, hs⟩ ↦
    (existsUnique_isDelzant_facetPolyhedron_eq hi hne hc hΔ hfin hs).exists⟩
  rintro ⟨F, hF, hFΔ, rfl⟩
  have := hF.to_subtype
  have := hi.finiteDimensional
  refine ⟨hFΔ.nonempty, hFΔ.isCompact, convex_facetPolyhedron,
    finite_extremePoints_facetPolyhedron, fun v hv ↦ ?_⟩
  -- The corner at a vertex is cut out by its active facets, whose normals form a basis.
  obtain ⟨hli, hsp⟩ := isSmoothVertex_iff_linearIndepOn.1 (hFΔ.isSmoothVertex v hv)
  exact ⟨_, (linearIndepOn_iff_image hli.injOn).1 hli, hsp,
    eventually_mem_facetPolyhedron_iff (extremePoints_subset hv)⟩

end TauCeti.Toric
