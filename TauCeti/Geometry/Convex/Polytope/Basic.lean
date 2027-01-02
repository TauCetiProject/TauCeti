/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Convex.Polytope.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Geometry.Convex.Polytope.Defs
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
import TauCeti.Geometry.Convex.ConvexSpace.Module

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
(`TauCeti.IsConvexPolyhedron.exposedPoints_eq_extremePoints`). Convex polytopes are closed
under intersection with convex polyhedra; in particular, the intersection of a convex polytope
with a hyperplane is again a convex polytope.

Mathlib's `Convexity.IsPolytope` is the corresponding notion in an abstract convex space. A module
does not carry a canonical convex-space structure as an instance, and Mathlib's theory of extreme
and exposed sets is stated for the hull `convexHull ℝ` of a module, which is why the predicate here
is stated with the latter. `Set.isPolytope_iff_isConvexPolytope` says that the two agree.

## Main results

* `Set.IsConvexPolytope.finite_extremePoints` and
  `Set.IsConvexPolytope.convexHull_extremePoints`: a polytope has finitely many vertices and is
  their convex hull.
* `Set.exists_finset_subset_convexHull_eq_iff`: the polytopes with vertices in `T` are the convex
  hulls of the finite subsets of `T`.
* `Set.IsConvexPolytope.convexHull_inter_extremePoints`: a convex extreme subset is the convex
  hull of the vertices it contains.
* `Set.IsConvexPolytope.finite_setOf_convex_isExtreme`: a polytope has finitely many convex
  extreme subsets, in particular finitely many faces.
* `Set.IsConvexPolytope.mem_toExposed_of_forall_extremePoints_le`: a functional maximal at a
  point among all vertices is maximal there on the whole polytope.
* `Set.IsConvexPolytope.inter_isConvexPolyhedron`: the intersection of a convex polytope with a
  convex polyhedron is a convex polytope.
* `Set.IsConvexPolytope.inter_hyperplane`: the intersection of a convex polytope with a hyperplane
  is a convex polytope.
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

/-- A set is the convex hull of a finite subset of `T` exactly when it is a convex polytope whose
vertices lie in `T`. -/
theorem _root_.Set.exists_finset_subset_convexHull_eq_iff {T : Set E} :
    (∃ S : Finset E, (S : Set E) ⊆ T ∧ convexHull ℝ (S : Set E) = P) ↔
      IsConvexPolytope P ∧ P.extremePoints ℝ ⊆ T := by
  constructor
  · rintro ⟨S, hST, rfl⟩
    exact ⟨S.finite_toSet.isConvexPolytope_convexHull, extremePoints_convexHull_subset.trans hST⟩
  · rintro ⟨hP, hT⟩
    exact ⟨hP.finite_extremePoints.toFinset, by simpa using hT,
      by simpa using hP.convexHull_extremePoints⟩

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

/-- If a continuous linear functional is at most its value at a point `v` of a convex polytope
`P` on all vertices of `P`, then `v` is a maximizer of the functional on `P`. -/
theorem mem_toExposed_of_forall_extremePoints_le (hP : IsConvexPolytope P) {v : E}
    (hv : v ∈ P) {m : StrongDual ℝ E}
    (h : ∀ w ∈ P.extremePoints ℝ, m w ≤ m v) : v ∈ m.toExposed P := by
  refine ⟨hv, fun y hy => ?_⟩
  have hsub : P ⊆ {y | m y ≤ m v} := by
    rw [← hP.convexHull_extremePoints]
    exact convexHull_min h (convex_halfSpace_le m.toLinearMap.isLinear _)
  exact hsub hy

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

namespace IsConvexPolytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {P Q : Set E}

/-- The intersection of a convex polytope with a convex polyhedron is a convex polytope. -/
theorem inter_isConvexPolyhedron (hP : IsConvexPolytope P) (hQ : IsConvexPolyhedron Q) :
    IsConvexPolytope (P ∩ Q) := by
  classical
  obtain ⟨S, hS, rfl⟩ := isConvexPolytope_iff.mp hP
  let s := hS.toFinset
  let L : (s → ℝ) →L[ℝ] E :=
    (Fintype.linearCombination ℝ (fun i : s => (i : E))).toContinuousLinearMap
  let f : (s → ℝ) →ᴬ[ℝ] E := L.toContinuousAffineMap
  have hf_single (i : s) : f.toAffineMap (Pi.single i (1 : ℝ)) = (i : E) := by
    simp [f, L]
  let Δ : Set (s → ℝ) := convexHull ℝ (range fun i : s => Pi.single i (1 : ℝ))
  have hΔ : IsConvexPolytope Δ := (finite_range _).isConvexPolytope_convexHull
  have hfΔ : f '' Δ = convexHull ℝ S := by
    simp only [Δ]
    rw [← ContinuousAffineMap.coe_toAffineMap f, f.toAffineMap.image_convexHull, ← range_comp]
    have hcomp : (f.toAffineMap ∘ fun i : s => Pi.single i (1 : ℝ)) = ((↑) : s → E) :=
      funext hf_single
    rw [hcomp, Subtype.range_coe, hS.coe_toFinset]
  have hΔQ : IsConvexPolytope (Δ ∩ f ⁻¹' Q) :=
    isConvexPolytope_iff_isConvexPolyhedron_and_isBounded.mpr
      ⟨hΔ.isConvexPolyhedron.inter (hQ.preimage f),
        hΔ.isCompact.isBounded.subset inter_subset_left⟩
  have hsec : convexHull ℝ S ∩ Q = f.toAffineMap '' (Δ ∩ f ⁻¹' Q) := by
    rw [← hfΔ, ← ContinuousAffineMap.coe_toAffineMap f]
    exact (image_inter_preimage f.toAffineMap Δ Q).symm
  rw [hsec]
  exact hΔQ.image f.toAffineMap

/-- The section of a convex polytope by a hyperplane is a convex polytope. -/
theorem inter_hyperplane (hP : IsConvexPolytope P) (l : StrongDual ℝ E) (c : ℝ) :
    IsConvexPolytope (P ∩ {x | l x = c}) :=
  hP.inter_isConvexPolyhedron
    (isConvexPolyhedron_setOf_apply_eq l.toContinuousAffineMap c)

end IsConvexPolytope

end Set
