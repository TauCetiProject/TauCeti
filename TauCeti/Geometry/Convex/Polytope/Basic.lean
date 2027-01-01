/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Convex.Polytope.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Geometry.Convex.Polytope.Defs
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
import TauCeti.Geometry.Convex.ConvexSpace.Module
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.MinkowskiCaratheodory

/-!
# Convex polytopes and their vertices

A *convex polytope* in a real vector space is the convex hull of a finite set of points
(`Set.IsConvexPolytope`, defined in `TauCeti.Geometry.Convex.Polytope.Defs`). The empty set is
a polytope. The *vertices* of a polytope are its extreme points, and its *faces* are its exposed
subsets, the empty set and the polytope itself included.

This file connects convex hulls of finite sets with extreme points and with the face theory of
convex polyhedra. A polytope has finitely many vertices and is their convex hull. Every convex
extreme subset, in particular every face, is the polytope spanned by the vertices it contains. In
a finite-dimensional space the polytopes are the bounded convex polyhedra, so the face theory of
polyhedra applies to them; in particular a vertex is the same thing as a face with one point
(`TauCeti.IsConvexPolyhedron.exposedPoints_eq_extremePoints`).

Mathlib's `Convexity.IsPolytope` is the corresponding notion in an abstract convex space. A module
does not carry a canonical convex-space structure as an instance, and Mathlib's theory of extreme
and exposed sets is stated for the hull `convexHull ℝ` of a module, which is why the predicate here
is stated with the latter. `Set.isPolytope_iff_isConvexPolytope` says that the two agree.

## Main results

* `Set.IsConvexPolytope.finite_extremePoints` and
  `Set.IsConvexPolytope.convexHull_extremePoints`: a polytope has finitely many vertices and is
  their convex hull.
* `Set.IsConvexPolytope.convexHull_inter_extremePoints`: a convex extreme subset is the convex
  hull of the vertices it contains.
* `Set.IsConvexPolytope.finite_setOf_convex_isExtreme`: a polytope has finitely many convex
  extreme subsets, in particular finitely many faces.
* `Set.IsConvexPolytope.ncard_extremePoints_eq_two`: a polytope of dimension one has exactly
  two vertices.
* `Set.IsConvexPolytope.isConvexPolyhedron` and
  `Set.isConvexPolytope_iff_isConvexPolyhedron_and_isBounded`: in finite dimension the polytopes
  are the bounded convex polyhedra.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Section 2.1.
-/

public section

open Module TauCeti

namespace Set

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P F : Set E}

/-- When the convex-space structure of a real vector space is the one given by weighted sums,
Mathlib's polytopes of the convex space are the convex polytopes. -/
theorem isPolytope_iff_isConvexPolytope [Convexity.ConvexSpace ℝ E]
    [Convexity.IsModuleConvexSpace ℝ E] : Convexity.IsPolytope ℝ P ↔ IsConvexPolytope P := by
  constructor
  · intro hP
    obtain ⟨S, hS, rfl⟩ := hP.exists_finite_convexHull
    exact isConvexPolytope_iff.mpr ⟨S, hS, (Convexity.convexHull_eq_convexHull ℝ S).symm⟩
  · intro hP
    obtain ⟨S, hS, rfl⟩ := isConvexPolytope_iff.mp hP
    exact Convexity.convexHull_eq_convexHull ℝ S ▸ Convexity.IsPolytope.convexHull_of_finite hS

/-- The empty set is a convex polytope. -/
@[simp]
theorem isConvexPolytope_empty : IsConvexPolytope (∅ : Set E) :=
  isConvexPolytope_iff.mpr ⟨∅, finite_empty, convexHull_empty⟩

/-- A point is a convex polytope. -/
@[simp]
theorem isConvexPolytope_singleton (x : E) : IsConvexPolytope {x} :=
  isConvexPolytope_iff.mpr ⟨{x}, finite_singleton x, convexHull_singleton x⟩

namespace IsConvexPolytope

/-- A convex polytope is convex. -/
theorem convex (hP : IsConvexPolytope P) : Convex ℝ P := by
  obtain ⟨S, -, rfl⟩ := isConvexPolytope_iff.mp hP
  exact convex_convexHull ℝ S

/-- The image of a convex polytope under an affine map is a convex polytope. -/
theorem image {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (hP : IsConvexPolytope P)
    (f : E →ᵃ[ℝ] E') : IsConvexPolytope (f '' P) := by
  obtain ⟨S, hS, rfl⟩ := isConvexPolytope_iff.mp hP
  exact isConvexPolytope_iff.mpr ⟨f '' S, hS.image f, (f.image_convexHull S).symm⟩

/-- The affine hull of a convex polytope is finite-dimensional. -/
theorem finiteDimensional_vectorSpan (hP : IsConvexPolytope P) :
    FiniteDimensional ℝ (vectorSpan ℝ P) := by
  obtain ⟨S, hS, rfl⟩ := isConvexPolytope_iff.mp hP
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  exact finite_vectorSpan_of_finite ℝ hS

/-- A convex polytope has finitely many vertices. -/
theorem finite_extremePoints (hP : IsConvexPolytope P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨S, hS, rfl⟩ := isConvexPolytope_iff.mp hP
  exact hS.subset extremePoints_convexHull_subset

/-- A convex polytope is the convex hull of its vertices. -/
theorem convexHull_extremePoints (hP : IsConvexPolytope P) :
    convexHull ℝ (P.extremePoints ℝ) = P := by
  obtain ⟨S, hS, rfl⟩ := isConvexPolytope_iff.mp hP
  exact hS.convexHull_extremePoints_convexHull

/-- A nonempty convex polytope has a vertex. -/
theorem extremePoints_nonempty (hP : IsConvexPolytope P) (hne : P.Nonempty) :
    (P.extremePoints ℝ).Nonempty := by
  rwa [← convexHull_nonempty_iff (𝕜 := ℝ), hP.convexHull_extremePoints]

/-- A convex extreme subset of a convex polytope, for instance a face, is the convex hull of the
vertices of the polytope which it contains. -/
theorem convexHull_inter_extremePoints (hP : IsConvexPolytope P) (hF : IsExtreme ℝ P F)
    (hconv : Convex ℝ F) : convexHull ℝ (F ∩ P.extremePoints ℝ) = F := by
  refine (convexHull_min inter_subset_left hconv).antisymm fun x hx => ?_
  rw [inter_comm]
  exact hF.convexHull_inter_subset hP.convexHull_extremePoints.subset
    ⟨hP.convexHull_extremePoints.symm ▸ hF.subset hx, hx⟩

/-- A convex extreme subset of a convex polytope is a convex polytope. -/
theorem of_isExtreme (hP : IsConvexPolytope P) (hF : IsExtreme ℝ P F) (hconv : Convex ℝ F) :
    IsConvexPolytope F :=
  isConvexPolytope_iff.mpr ⟨F ∩ P.extremePoints ℝ,
    hP.finite_extremePoints.subset inter_subset_right, hP.convexHull_inter_extremePoints hF hconv⟩

/-- A convex polytope has finitely many convex extreme subsets. -/
theorem finite_setOf_convex_isExtreme (hP : IsConvexPolytope P) :
    {F | Convex ℝ F ∧ IsExtreme ℝ P F}.Finite :=
  (hP.finite_extremePoints.finite_subsets.image (convexHull ℝ)).subset fun F hF =>
    ⟨F ∩ P.extremePoints ℝ, inter_subset_right, hP.convexHull_inter_extremePoints hF.2 hF.1⟩

/-- A convex polytope of dimension one has exactly two vertices. -/
theorem ncard_extremePoints_eq_two (hP : IsConvexPolytope P)
    (hd : finrank ℝ (vectorSpan ℝ P) = 1) : (P.extremePoints ℝ).ncard = 2 := by
  have : FiniteDimensional ℝ (vectorSpan ℝ P) := hP.finiteDimensional_vectorSpan
  -- A single vertex would span only a point.
  have hnt : (P.extremePoints ℝ).Nontrivial := by
    by_contra h
    rw [not_nontrivial_iff] at h
    have hsub : P.Subsingleton := by
      rw [← hP.convexHull_extremePoints]
      obtain h | ⟨x, h⟩ := h.eq_empty_or_singleton <;> simp [h]
    rw [vectorSpan_of_subsingleton ℝ hsub, finrank_bot] at hd
    exact zero_ne_one hd
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  refine ncard_eq_two.mpr ⟨x, y, hxy, Subset.antisymm (fun z hz => ?_)
    (insert_subset hx (singleton_subset_iff.mpr hy))⟩
  -- Of three points on a line, one lies between the other two.
  have hcol : Collinear ℝ {x, y, z} := (collinear_iff_finrank_le_one.mpr hd.le).subset
    (by simp [insert_subset_iff, hx.1, hy.1, hz.1])
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h <;> rw [← mem_segment_iff_wbtw] at h
  · grind [eq_or_eq_of_mem_extremePoints_of_mem_segment hy hx.1 hz.1 h]
  · grind [eq_or_eq_of_mem_extremePoints_of_mem_segment hz hy.1 hx.1 h]
  · grind [eq_or_eq_of_mem_extremePoints_of_mem_segment hx hz.1 hy.1 h]

end IsConvexPolytope

end Module

namespace IsConvexPolytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P F : Set E}

/-- A face of a convex polytope is a convex polytope. -/
theorem of_isExposed (hP : IsConvexPolytope P) (hF : IsExposed ℝ P F) : IsConvexPolytope F :=
  hP.of_isExtreme hF.isExtreme (hF.convex hP.convex)

/-- A convex polytope has finitely many faces. -/
theorem finite_setOf_isExposed (hP : IsConvexPolytope P) : {F | IsExposed ℝ P F}.Finite :=
  hP.finite_setOf_convex_isExtreme.subset fun _ hF => ⟨hF.convex hP.convex, hF.isExtreme⟩

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- A convex polytope is compact. -/
theorem isCompact (hP : IsConvexPolytope P) : IsCompact P := by
  obtain ⟨S, hS, rfl⟩ := isConvexPolytope_iff.mp hP
  exact hS.isCompact_convexHull ℝ

variable [T2Space E] [FiniteDimensional ℝ E]

/-- A convex polytope in a finite-dimensional space is a convex polyhedron. -/
theorem isConvexPolyhedron (hP : IsConvexPolytope P) : IsConvexPolyhedron P := by
  obtain ⟨S, hS, rfl⟩ := isConvexPolytope_iff.mp hP
  exact hS.isConvexPolyhedron_convexHull

end IsConvexPolytope

/-- In a finite-dimensional real normed space the convex polytopes are the bounded convex
polyhedra. -/
theorem isConvexPolytope_iff_isConvexPolyhedron_and_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} :
    IsConvexPolytope P ↔ IsConvexPolyhedron P ∧ Bornology.IsBounded P := by
  refine ⟨fun hP => ⟨hP.isConvexPolyhedron, hP.isCompact.isBounded⟩, fun hP => ?_⟩
  obtain ⟨S, rfl⟩ := isConvexPolyhedron_and_isBounded_iff_convexHull.mp hP
  exact S.finite_toSet.isConvexPolytope_convexHull

section ExposedFace

/-- The *minimal exposed face* of `K` at `x`: the intersection of all exposed subsets of `K`
that contain `x`. For a point of a convex polytope it is the unique exposed face whose
relative interior contains the point
(`Set.IsConvexPolytope.existsUnique_mem_intrinsicInterior_isExposed`). -/
def minExposedFace {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (K : Set X) (x : X) : Set X :=
  ⋂ F ∈ {F | IsExposed ℝ K F ∧ x ∈ F}, F

@[simp]
theorem mem_minExposedFace {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (K : Set X) (x : X) : x ∈ K.minExposedFace x :=
  mem_iInter₂.2 fun _ hF => hF.2

/-- A point lies in the minimal exposed face of `K` at `x` iff it lies in every exposed
subset of `K` containing `x`. -/
theorem mem_minExposedFace_iff {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {K : Set X} {x y : X} :
    y ∈ K.minExposedFace x ↔ ∀ F, IsExposed ℝ K F → x ∈ F → y ∈ F := by
  rw [minExposedFace, mem_iInter₂]
  exact ⟨fun h F hF hx => h F ⟨hF, hx⟩, fun h F hF => h F hF.1 hF.2⟩

theorem minExposedFace_subset {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {K F : Set X} {x : X} (hF : IsExposed ℝ K F) (hxF : x ∈ F) : K.minExposedFace x ⊆ F :=
  fun _ hy => mem_iInter₂.1 hy F ⟨hF, hxF⟩

/-- The minimal exposed face of a polytope at one of its points is exposed. -/
theorem IsConvexPolytope.isExposed_minExposedFace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K : Set X} (hK : IsConvexPolytope K) {x : X} (hx : x ∈ K) :
    IsExposed ℝ K (K.minExposedFace x) := by
  have hSfin : {F | IsExposed ℝ K F ∧ x ∈ F}.Finite :=
    hK.finite_setOf_isExposed.subset fun _ h => h.1
  rw [minExposedFace, ← hSfin.coe_toFinset, ← sInter_eq_biInter]
  exact IsExposed.sInter ⟨K, hSfin.mem_toFinset.2 ⟨IsExposed.refl _, hx⟩⟩
    fun F hF => (hSfin.mem_toFinset.1 hF).1

/-- A point of a polytope lies in the relative interior of its minimal exposed face. -/
theorem IsConvexPolytope.mem_intrinsicInterior_minExposedFace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : Set X}
    (hK : IsConvexPolytope K) {x : X} (hx : x ∈ K) :
    x ∈ intrinsicInterior ℝ (K.minExposedFace x) := by
  have hF := hK.isExposed_minExposedFace hx
  have hxF := K.mem_minExposedFace x
  by_contra hxi
  obtain ⟨G, hG, hxG, hlt⟩ :=
    (hF.convex hK.convex).exists_isExposed_mem_finrank_vectorSpan_lt hxF hxi
  exact hlt.not_ge (Submodule.finrank_mono (vectorSpan_mono ℝ
    (minExposedFace_subset (hF.trans_of_isConvexPolyhedron hG hK.isConvexPolyhedron) hxG)))

/-- Every point of a polytope lies in the relative interior of exactly one exposed face. -/
theorem IsConvexPolytope.existsUnique_mem_intrinsicInterior_isExposed {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : Set X}
    (hK : IsConvexPolytope K) {x : X} (hx : x ∈ K) :
    ∃! F, IsExposed ℝ K F ∧ x ∈ intrinsicInterior ℝ F := by
  have hF := hK.isExposed_minExposedFace hx
  refine ⟨K.minExposedFace x, ⟨hF, hK.mem_intrinsicInterior_minExposedFace hx⟩, ?_⟩
  rintro G ⟨hG, hxG⟩
  have hxGF : x ∈ G := intrinsicInterior_subset hxG
  have hFG : K.minExposedFace x ⊆ G := minExposedFace_subset hG hxGF
  have hGFK : IsExposed ℝ K (G ∩ K.minExposedFace x) := by
    simpa using IsExposed.inter_inter hG hF
  have hinter : IsExposed ℝ G (G ∩ K.minExposedFace x) := by
    simpa using hGFK.inter_of_subset hG.subset
  have heq : G ∩ K.minExposedFace x = G :=
    hinter.eq_of_mem_intrinsicInterior ⟨hxGF, K.mem_minExposedFace x⟩ hxG
  exact Subset.antisymm (heq ▸ inter_subset_right) hFG

end ExposedFace

end Set
