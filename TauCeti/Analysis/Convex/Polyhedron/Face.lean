/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.ZeroLocus
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Exposed.Face
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Faces of polyhedra are determined by active inequalities

A *face* of a convex polyhedron `P` is a nonempty exposed subset: the set of maximizers on `P` of
a continuous linear functional which is bounded above on `P` and attains its supremum. A nonempty
convex extreme subset of `P = {x | ∀ j, g j x ≤ 0}` is obtained by turning some of the defining
inequalities into equalities (`IsExtreme.eq_setOf_active`). Consequently the convex extreme
subsets of `P` coincide with its exposed subsets (`IsExtreme.isExposed_of_isConvexPolyhedron`),
they are again convex polyhedra, exposed subsets of exposed subsets are exposed
(`IsExposed.trans_of_isConvexPolyhedron`), and there are only finitely many of them
(`TauCeti.IsConvexPolyhedron.finite_setOf_isExposed`).

The arguments allow unbounded polyhedra, lineality and redundant inequalities. Mathlib's
convention that the empty set is exposed is kept: faces in the sense of the previous paragraph
are the nonempty exposed subsets.

## Main results

* `IsExtreme.eq_setOf_active`: a nonempty convex extreme subset of a polyhedron is cut out by
  making finitely many of the defining inequalities equalities.
* `TauCeti.isExposed_setOf_active`: conversely, every such set is exposed.
* `IsExtreme.isExposed_of_isConvexPolyhedron`: convex extreme subsets of a polyhedron are
  exposed.
* `TauCeti.IsConvexPolyhedron.exposedPoints_eq_extremePoints`: the exposed points of a polyhedron
  are its extreme points.
* `IsExtreme.isConvexPolyhedron`: convex extreme subsets of a polyhedron are polyhedra.
* `IsExposed.trans_of_isConvexPolyhedron`: faces of faces of a polyhedron are faces.
* `TauCeti.IsConvexPolyhedron.finite_setOf_isExposed`: a polyhedron has finitely many faces.

Adapted from `Mei/Geometry/Convex/Polyhedron/Face.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0).
The active-inequality separation lemma is adapted from
`Mei/Geometry/Convex/Polyhedron/Face/Ridge.lean`, and the first segment parameter lemma from
`Mei/Geometry/Convex/PolyhedralCochain/Stokes/Endpoint.lean`, both at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0, author Codex,
copyright 2026 Mei contributors).

In a real topological module with continuous addition and scalar multiplication, the
relative interiors of the exposed faces partition the polyhedron
(`TauCeti.IsConvexPolyhedron.existsUnique_isExposed_and_mem_intrinsicInterior`).
-/

public section

open Set Filter Topology

variable {V ι : Type*}

section Algebra

variable [AddCommGroup V] [Module ℝ V]

namespace TauCeti

/-- A direction satisfying the active inequalities of a finite half-space
presentation is realized by a positive step inside the polyhedron. -/
theorem exists_pos_smul_add_forall_le [Finite ι] (g : ι → (V →ᵃ[ℝ] ℝ))
    {x v : V} (hx : ∀ j, g j x ≤ 0)
    (hv : ∀ j, g j x = 0 → (g j).linear v ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, g j (ε • v + x) ≤ 0 := by
  have heach (j : ι) : ∀ᶠ ε : ℝ in 𝓝 0,
      0 ≤ ε → g j (ε • v + x) ≤ 0 := by
    have hval (ε : ℝ) : g j (ε • v + x) = ε * (g j).linear v + g j x := by
      rw [add_comm, (g j).map_add_smul, smul_eq_mul, add_comm]
    by_cases hj : g j x = 0
    · exact Eventually.of_forall fun ε hε => by
        rw [hval, hj, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hε (hv j hj)
    · have hc : Continuous (fun ε : ℝ => ε * (g j).linear v + g j x) := by
        fun_prop
      have ht : Tendsto (fun ε : ℝ => ε * (g j).linear v + g j x)
          (𝓝 0) (𝓝 (g j x)) := by simpa using hc.tendsto 0
      have he := ht.eventually (gt_mem_nhds (lt_of_le_of_ne (hx j) hj))
      exact he.mono fun ε hε _ => by rw [hval]; exact hε.le
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr heach)
  refine ⟨δ / 2, by positivity, fun j => hball ?_ j (by positivity)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- Matching the active inequalities at a point permits a small extrapolation
away from the matching point while preserving every defining inequality. -/
theorem exists_pos_lineMap_neg_forall_le [Finite ι] (g : ι → (V →ᵃ[ℝ] ℝ))
    {p x : V} (hp : ∀ j, g j p ≤ 0) (hx : ∀ j, g j p = 0 → g j x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, g j (AffineMap.lineMap p x (-ε)) ≤ 0 := by
  have hv (j : ι) (hj : g j p = 0) : (g j).linear (p - x) ≤ 0 := by
    simpa only [vsub_eq_sub, hj, hx j hj, sub_self] using
      ((g j).linear_apply_vsub p x).le
  obtain ⟨ε, hε, he⟩ := exists_pos_smul_add_forall_le g hp hv
  have heq : AffineMap.lineMap p x (-ε) = ε • (p - x) + p := by
    rw [AffineMap.lineMap_apply_module]
    module
  exact ⟨ε, hε, by simpa only [heq] using he⟩

/-- At the first feasible parameter of a segment starting outside a finite intersection of
affine halfspaces, some inequality violated at the source is an equality. -/
theorem exists_active_of_isLeast_lineMap [Finite ι] {Q : Type*} [AddTorsor V Q]
    (g : ι → Q →ᵃ[ℝ] ℝ)
    {P : Set Q} {x y : Q}
    (hmem : ∀ z, z ∈ P ↔ ∀ j, g j z ≤ 0) (hx : x ∉ P)
    {t : ℝ} (ht : IsLeast (Icc (0 : ℝ) 1 ∩ (AffineMap.lineMap x y) ⁻¹' P) t) :
    ∃ j, 0 < g j x ∧ g j (AffineMap.lineMap x y t) = 0 := by
  let φ := AffineMap.lineMap (k := ℝ) x y
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht.1.1.1 fun heq => hx ?_
    simpa only [← heq, mem_preimage, AffineMap.lineMap_apply_zero] using ht.1.2
  by_contra hnot
  let G : Option ι → ℝ →ᵃ[ℝ] ℝ
    | none => -AffineMap.id ℝ ℝ
    | some j => (g j).comp φ
  have hG : ∀ j, G j t ≤ 0
    | none => neg_nonpos.mpr htpos.le
    | some j => (hmem _).mp ht.1.2 j
  have hv : ∀ j, G j t = 0 → (G j).linear (0 - t) ≤ 0 := by
    rintro (_ | j) hj
    · exact (htpos.ne (neg_eq_zero.mp hj).symm).elim
    · have hzero : G (some j) 0 ≤ 0 := by
        simpa [G, φ] using (le_of_not_gt fun h => hnot ⟨j, h, hj⟩ : g j x ≤ 0)
      rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub, hj, sub_zero]
      exact hzero
  obtain ⟨ε, hε, he⟩ := exists_pos_smul_add_forall_le G hG hv
  have hlt : ε • (0 - t) + t < t :=
    add_lt_of_neg_left t (smul_neg_of_pos_of_neg hε (sub_neg.mpr htpos))
  exact hlt.not_ge (ht.2 ⟨⟨neg_nonpos.mp (he none), hlt.le.trans ht.1.1.2⟩,
    (hmem _).mpr fun j => he (some j)⟩)

end TauCeti

/-- A nonempty convex extreme subset of a finite intersection of affine
halfspaces is obtained by imposing equality in some of the defining rows. -/
theorem IsExtreme.eq_setOf_active [Finite ι] (g : ι → (V →ᵃ[ℝ] ℝ)) {F : Set V}
    (hF : IsExtreme ℝ {x | ∀ j, g j x ≤ 0} F) (hconv : Convex ℝ F)
    (hne : F.Nonempty) :
    ∃ I : Finset ι, F = {x | (∀ j, g j x ≤ 0) ∧ ∀ j ∈ I, g j x = 0} := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨p, hp, hpoint⟩ := hconv.exists_mem_zero_iff_forall hne g
  let I := Finset.univ.filter (fun j => g j p = 0)
  refine ⟨I, Set.ext fun x => ⟨?_, ?_⟩⟩
  · intro hx
    refine ⟨hF.subset hx, ?_⟩
    intro j hj
    exact (hpoint j).mp (Finset.mem_filter.mp hj).2 x hx
  · rintro ⟨hx, hxI⟩
    obtain ⟨ε, hε, he⟩ := TauCeti.exists_pos_lineMap_neg_forall_le g
      (hF.subset hp) (fun j hj => hxI j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    apply hF.left_mem_of_mem_openSegment hx he hp
    have hden : 0 < 1 + ε := by linarith
    refine ⟨ε / (1 + ε), 1 / (1 + ε), div_pos hε hden, div_pos zero_lt_one hden, ?_, ?_⟩
    · field_simp
      ring
    · rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul]
      have hpcoef : (1 / (1 + ε)) * (1 - -ε) = 1 := by
        field_simp
        ring
      have hxcoef : ε / (1 + ε) + (1 / (1 + ε)) * -ε = 0 := by ring
      calc
        _ = ((1 / (1 + ε)) * (1 - -ε)) • p +
            (ε / (1 + ε) + (1 / (1 + ε)) * -ε) • x := by module
        _ = p := by rw [hpcoef, hxcoef]; simp

end Algebra

section Topology

variable [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A nonempty exposed subset of a polyhedron is obtained by imposing equality in some of the
defining rows. -/
theorem IsExposed.eq_setOf_active [Finite ι] (g : ι → (V →ᴬ[ℝ] ℝ)) {F : Set V}
    (hF : IsExposed ℝ {x | ∀ j, g j x ≤ 0} F) (hne : F.Nonempty) :
    ∃ I : Finset ι, F = {x | (∀ j, g j x ≤ 0) ∧ ∀ j ∈ I, g j x = 0} :=
  hF.isExtreme.eq_setOf_active (fun j => (g j).toAffineMap)
    (hF.convex (TauCeti.isConvexPolyhedron_setOf_forall g).convex) hne

/-- In a finite half-space presentation relative to the affine span, some defining inequality
is active at a given point of an exposed face and strict at a given point outside the face. -/
theorem IsExposed.exists_active_ne_zero_of_notMem {P F : Set V} [Finite ι]
    (hF : IsExposed ℝ P F) (g : ι → V →ᴬ[ℝ] ℝ)
    (hpres : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j, g j x ≤ 0})
    {x y : V} (hx : x ∈ F) (hy : y ∈ P) (hyF : y ∉ F) :
    ∃ j, g j x = 0 ∧ g j y ≠ 0 := by
  by_contra! h
  have hxP := hF.subset hx
  have hxrows := (hpres ▸ hxP).2
  have hv (j : ι) (hj : g j x = 0) : (g j).toAffineMap.linear (x - y) ≤ 0 := by
    rw [← vsub_eq_sub, AffineMap.linear_apply_vsub]
    simp [hj, h j hj]
  -- A short step from x away from y stays in the polyhedron and exceeds the exposing value.
  obtain ⟨ε, hε, hrows⟩ := TauCeti.exists_pos_smul_add_forall_le
    (fun j => (g j).toAffineMap) hxrows hv
  have hdir := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ P hxP) (subset_affineSpan ℝ P hy)
  have hz : ε • (x - y) + x ∈ P := by
    rw [hpres]
    exact ⟨(affineSpan ℝ P).vadd_mem_of_mem_direction
      (Submodule.smul_mem _ ε hdir) (subset_affineSpan ℝ P hxP), hrows⟩
  obtain ⟨l, hl⟩ : ∃ l : V →L[ℝ] ℝ, F = l.toExposed P := hF ⟨x, hx⟩
  have hpos := l.apply_sub_pos_of_notMem_toExposed hy (hl ▸ hyF) (hl ▸ hx)
  have hle := (hl ▸ hx).2 _ hz
  rw [map_add, map_smul, smul_eq_mul] at hle
  linarith [mul_pos hε hpos]

/-- Making a finite set of the defining inequalities equalities cuts out a polyhedron: each
equality is imposed by the original row together with its negative. -/
theorem TauCeti.isConvexPolyhedron_setOf_active [Finite ι] (g : ι → (V →ᴬ[ℝ] ℝ))
    (I : Finset ι) :
    TauCeti.IsConvexPolyhedron {x | (∀ j, g j x ≤ 0) ∧ ∀ j ∈ I, g j x = 0} := by
  have h := (TauCeti.isConvexPolyhedron_setOf_forall g).inter
    (TauCeti.isConvexPolyhedron_setOf_forall (fun j : I => -g j.val))
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hxI⟩
    exact ⟨hx, fun j => by simp [hxI j.val j.property]⟩
  · rintro ⟨hx, hxI⟩
    refine ⟨hx, fun j hj => le_antisymm (hx j) ?_⟩
    simpa using hxI ⟨j, hj⟩

/-- Every convex extreme subset of a polyhedron is itself a polyhedron. -/
theorem IsExtreme.isConvexPolyhedron {P F : Set V} (hF : IsExtreme ℝ P F)
    (hP : TauCeti.IsConvexPolyhedron P) (hconv : Convex ℝ F) :
    TauCeti.IsConvexPolyhedron F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact TauCeti.isConvexPolyhedron_iff.mpr
      ⟨1, fun _ => ContinuousAffineMap.const ℝ V 1, by ext; simp⟩
  obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  obtain ⟨I, rfl⟩ := hF.eq_setOf_active (fun j => (g j).toAffineMap) hconv hne
  exact TauCeti.isConvexPolyhedron_setOf_active g I

/-- A convex polyhedron has finitely many convex extreme subsets, including the empty one. -/
theorem TauCeti.IsConvexPolyhedron.finite_setOf_convex_isExtreme {P : Set V}
    (hP : TauCeti.IsConvexPolyhedron P) :
    {F : Set V | Convex ℝ F ∧ IsExtreme ℝ P F}.Finite := by
  obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  refine ((Set.finite_range fun I : Finset (Fin m) =>
    {x | (∀ j, g j x ≤ 0) ∧ ∀ j ∈ I, g j x = 0}).insert ∅).subset ?_
  rintro F ⟨hconv, hF⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact Set.mem_insert _ _
  · obtain ⟨I, hI⟩ := hF.eq_setOf_active (fun j => (g j).toAffineMap) hconv hne
    exact Set.mem_insert_of_mem _ ⟨I, hI.symm⟩

/-- A convex polyhedron has finitely many exposed subsets, hence finitely many faces. -/
theorem TauCeti.IsConvexPolyhedron.finite_setOf_isExposed {P : Set V}
    (hP : TauCeti.IsConvexPolyhedron P) : {F : Set V | IsExposed ℝ P F}.Finite :=
  hP.finite_setOf_convex_isExtreme.subset fun _ hF => ⟨hF.convex hP.convex, hF.isExtreme⟩

/-- Making a finite set of the defining inequalities equalities exposes a subset. When the locus
where every selected row vanishes is nonempty, the sum of the selected affine functions is
maximized exactly there; when it is empty, the subset is the empty set, which satisfies
`IsExposed` vacuously. -/
theorem TauCeti.isExposed_setOf_active (g : ι → (V →ᴬ[ℝ] ℝ)) (I : Finset ι) :
    IsExposed ℝ {x | ∀ j, g j x ≤ 0}
      {x | (∀ j, g j x ≤ 0) ∧ ∀ j ∈ I, g j x = 0} := by
  have hsum (x : V) : (∑ j ∈ I, g j) x = ∑ j ∈ I, g j x := by
    let ev : (V →ᴬ[ℝ] ℝ) →+ ℝ :=
      { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_sum ev g I
  convert (∑ j ∈ I, g j).isExposed_setOf_eq_of_le (c := 0)
    (P := {x | ∀ j, g j x ≤ 0}) (fun x hx => by
      rw [hsum]
      exact Finset.sum_nonpos fun j _ => hx j) using 1
  ext x
  simp only [Set.mem_ofPred_eq, hsum]
  exact and_congr_right fun hx =>
    (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hx j)).symm

/-- Every convex extreme subset of a polyhedron is exposed, including the empty subset. -/
theorem IsExtreme.isExposed_of_isConvexPolyhedron {P F : Set V} (hF : IsExtreme ℝ P F)
    (hP : TauCeti.IsConvexPolyhedron P) (hconv : Convex ℝ F) : IsExposed ℝ P F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact isExposed_empty
  obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  obtain ⟨I, rfl⟩ := hF.eq_setOf_active (fun j => (g j).toAffineMap) hconv hne
  exact TauCeti.isExposed_setOf_active g I

/-- Every extreme point of a polyhedron forms a face by itself. -/
theorem TauCeti.IsConvexPolyhedron.isExposed_singleton {P : Set V}
    (hP : TauCeti.IsConvexPolyhedron P) {v : V} (hv : v ∈ P.extremePoints ℝ) :
    IsExposed ℝ P {v} :=
  (isExtreme_singleton.mpr hv).isExposed_of_isConvexPolyhedron hP (convex_singleton v)

/-- The exposed points of a polyhedron are its extreme points. -/
theorem TauCeti.IsConvexPolyhedron.exposedPoints_eq_extremePoints {P : Set V}
    (hP : TauCeti.IsConvexPolyhedron P) : P.exposedPoints ℝ = P.extremePoints ℝ :=
  exposedPoints_subset_extremePoints.antisymm fun _ hv =>
    mem_exposedPoints_iff_exposed_singleton.mpr (hP.isExposed_singleton hv)

/-- Exposed faces of a polyhedron are closed under taking exposed subfaces.
The polyhedral hypothesis supplies transitivity, which fails for arbitrary convex sets. -/
theorem IsExposed.trans_of_isConvexPolyhedron {P F G : Set V}
    (hF : IsExposed ℝ P F) (hG : IsExposed ℝ F G)
    (hP : TauCeti.IsConvexPolyhedron P) : IsExposed ℝ P G :=
  (hF.isExtreme.trans hG.isExtreme).isExposed_of_isConvexPolyhedron hP
    (hG.convex (hF.convex hP.convex))

end Topology

namespace TauCeti.IsConvexPolyhedron

open Set Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P : Set E}

/-- The minimal exposed face at a point `x` of a convex polyhedron is exposed. -/
theorem isExposed_minExposedFace (hP : IsConvexPolyhedron P) {x : E} (hx : x ∈ P) :
    IsExposed ℝ P (P.minExposedFace ℝ x) := by
  have hfin : {F | IsExposed ℝ P F ∧ x ∈ F}.Finite :=
    hP.finite_setOf_isExposed.subset fun _ h => h.1
  exact hfin.isExposed_minExposedFace hx

/-- A point lies in the relative interior of its minimal exposed face of a convex polyhedron.
For a point outside the polyhedron, the family in the defining intersection is empty,
so the intersection is the whole space. -/
theorem mem_intrinsicInterior_minExposedFace
    (hP : IsConvexPolyhedron P) (x : E) :
    x ∈ intrinsicInterior ℝ (P.minExposedFace ℝ x) := by
  by_cases hx : x ∈ P
  · have hF := hP.isExposed_minExposedFace hx
    have hxF := P.mem_minExposedFace_self ℝ x
    have hpoly := hF.isExtreme.isConvexPolyhedron hP (hF.convex hP.convex)
    by_contra hxi
    have hfr : x ∈ intrinsicFrontier ℝ (P.minExposedFace ℝ x) := by
      rw [← intrinsicClosure_sdiff_intrinsicInterior]
      exact ⟨subset_intrinsicClosure hxF, hxi⟩
    obtain ⟨G, hG, hxG, hne⟩ := hpoly.exists_isExposed_ne_of_mem_intrinsicFrontier hfr
    exact hne (hG.subset.antisymm
      ((hF.trans_of_isConvexPolyhedron hG hP).minExposedFace_subset hxG))
  · simp [Set.minExposedFace_eq_univ_of_notMem ℝ hx]

variable [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- In a convex polyhedron with continuous addition and real scalar multiplication, a set
`F` is exposed in the polyhedron and contains its point `x` in its relative interior exactly
when `F` is the minimal exposed face at `x`. -/
theorem isExposed_and_mem_intrinsicInterior_iff_eq_minExposedFace
    (hP : IsConvexPolyhedron P) {F : Set E} {x : E} (hx : x ∈ P) :
    IsExposed ℝ P F ∧ x ∈ intrinsicInterior ℝ F ↔ F = P.minExposedFace ℝ x := by
  have hF := hP.isExposed_minExposedFace hx
  constructor
  · rintro ⟨hG, hxG⟩
    have hFG := hG.minExposedFace_subset (intrinsicInterior_subset hxG)
    exact ((hF.mono hG.subset hFG).eq_of_mem_intrinsicInterior
      (P.mem_minExposedFace_self ℝ x) hxG).symm
  · rintro rfl
    exact ⟨hF, hP.mem_intrinsicInterior_minExposedFace x⟩

/-- Every point of a convex polyhedron lies in the relative interior of exactly one exposed face
when addition and real scalar multiplication are continuous. -/
theorem existsUnique_isExposed_and_mem_intrinsicInterior
    (hP : IsConvexPolyhedron P) {x : E} (hx : x ∈ P) :
    ∃! F, IsExposed ℝ P F ∧ x ∈ intrinsicInterior ℝ F :=
  ⟨P.minExposedFace ℝ x,
    (hP.isExposed_and_mem_intrinsicInterior_iff_eq_minExposedFace hx).2 rfl,
    fun _ hF => (hP.isExposed_and_mem_intrinsicInterior_iff_eq_minExposedFace hx).1 hF⟩

end TauCeti.IsConvexPolyhedron
