/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Geometric stars and radial coordinates

Open vertex stars cover the realization, and closed stars consist of points whose carriers
lie in the corresponding combinatorial closed star. Finite closed stars are compact. A closed
star is a neighbourhood of every point whose carrier contains its face, both in the realization
and relative to the polyhedron of any precomplex in it.

The closed star of a vertex is a cone on its link. Removing the apex gives a product of
that link with `[0, 1)`: the interval coordinate is the barycentric coordinate at the apex,
and the link coordinate is obtained by deleting that coordinate and normalizing the rest.
These coordinates are the radial part of the local models of triangulated manifolds.

The equivalence works for arbitrary vertex types. It is a homeomorphism whenever the weak
realization topology agrees with the coordinate topology, in particular for finite vertex types.
The geometric star and link are subsets of the original realization, so no extra vertices are
introduced into either local model.
An isolated vertex has empty link and empty punctured star, as the product formula requires.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2, “Pseudo-Radial Projection”, pp. 20–21 (the star is the cone on the link).
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The open star of a vertex consists of points with positive barycentric coordinate at
that vertex. Equivalently, their carriers contain the vertex. -/
def openStarRealization (v : ι) : Set (Realization K) := {x | 0 < x.val v}

/-- Membership in the open star is positivity of the corresponding coordinate. -/
@[simp]
theorem mem_openStarRealization {v : ι} {x : Realization K} :
    x ∈ K.openStarRealization v ↔ 0 < x.val v := Iff.rfl

/-- A point lies in the open star exactly when its carrier contains the vertex. -/
theorem mem_openStarRealization_iff_mem_support {v : ι} {x : Realization K} :
    x ∈ K.openStarRealization v ↔ v ∈ x.val.support := by
  rw [mem_openStarRealization, Finsupp.mem_support_iff]
  exact (lt_iff_le_and_ne).trans (by simp [Realization.nonneg K x v, ne_comm])

/-- Open stars are open for the weak topology, since coordinates are continuous. -/
theorem isOpen_openStarRealization (v : ι) : IsOpen (K.openStarRealization v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp (continuous_realization_coe K))

/-- A point lies in the open stars of all vertices of `σ` exactly when its carrier contains
`σ`. -/
theorem mem_biInter_openStarRealization_iff {σ : Finset ι} {x : Realization K} :
    x ∈ ⋂ v ∈ σ, K.openStarRealization v ↔ σ ⊆ x.val.support := by
  simp only [mem_iInter₂, mem_openStarRealization_iff_mem_support, Finset.subset_iff]

/-- The intersection of the open stars of the vertices of a finite set is open. -/
theorem isOpen_biInter_openStarRealization (σ : Finset ι) :
    IsOpen (⋂ v ∈ σ, K.openStarRealization v) :=
  isOpen_biInter_finset fun v _ => K.isOpen_openStarRealization v

/-- The points all of whose coordinates outside a finite set `s` are smaller than `ε` form an
open subset of the realization. -/
theorem isOpen_setOf_forall_notMem_lt (s : Finset ι) (ε : ℝ) :
    IsOpen {y : Realization K | ∀ v ∉ s, y.val v < ε} := by
  classical
  rcases le_or_gt ε 0 with hε | hε
  · -- Coordinates are nonnegative, so the condition does not depend on the point.
    convert isOpen_const (p := ∀ v, v ∈ s) using 1
    ext y
    refine ⟨fun h v ↦ by_contra fun hv ↦ ?_, fun h v hv ↦ absurd (h v) hv⟩
    linarith [h v hv, Realization.nonneg K y v]
  rw [← isClosed_compl_iff, isClosed_iff_faceInclusion]
  intro σ
  -- Over the closed simplex of `σ`, only the finitely many vertices of `σ` outside `s` matter.
  have heq : faceInclusion K σ ⁻¹' {y : Realization K | ∀ v ∉ s, y.val v < ε}ᶜ =
      ⋃ w ∈ σ.val \ s, {z | ε ≤ (faceInclusion K σ z).val w} := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt, mem_iUnion,
      exists_prop, Finset.mem_sdiff]
    constructor
    · rintro ⟨w, hw, hle⟩
      refine ⟨w, ⟨?_, hw⟩, hle⟩
      by_contra hwσ
      have hz : (faceInclusion K σ z).val w = 0 := by
        rw [faceInclusion_val]
        exact Finsupp.notMem_support_iff.mp fun h ↦ hwσ (StandardSimplex.support_subset z h)
      linarith
    · rintro ⟨w, ⟨-, hw⟩, hle⟩
      exact ⟨w, hw, hle⟩
  rw [heq]
  exact isClosed_biUnion_finset fun w _ ↦ isClosed_le continuous_const
    ((continuous_apply w).comp ((continuous_realization_coe K).comp (continuous_faceInclusion K σ)))

/-- The open simplex of a maximal face, the points whose carrier is that face, is open: by
maximality it is the intersection of the open stars of the vertices of the face. -/
theorem isOpen_setOf_support_eq_of_maximal {σ : Finset ι} (hσ : Maximal (· ∈ K) σ) :
    IsOpen {x : Realization K | x.val.support = σ} := by
  convert K.isOpen_biInter_openStarRealization σ using 1
  ext x
  rw [mem_biInter_openStarRealization_iff]
  exact ⟨fun h => h.ge, fun h => (hσ.2 (support_mem K x) h).antisymm h⟩

/-- Every realization point belongs to an open vertex star. -/
theorem exists_mem_openStarRealization (x : Realization K) :
    ∃ v, x ∈ K.openStarRealization v := by
  classical
  obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K x)
  exact ⟨v, (K.mem_openStarRealization_iff_mem_support).mpr hv⟩

/-- The open vertex stars cover the realization. -/
@[simp]
theorem iUnion_openStarRealization : ⋃ v, K.openStarRealization v = univ :=
  Set.eq_univ_of_forall fun x => mem_iUnion.mpr (K.exists_mem_openStarRealization x)

variable [DecidableEq ι]

/-- The realized closed star of a finite vertex set consists of points whose carriers lie
in its closed star. -/
def closedStarRealization (σ : Finset ι) : Set (Realization K) :=
  {x | x.val.support ∈ PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex σ}

/-- Membership in the realized closed star is closed-star membership of the carrier. -/
@[simp]
theorem mem_closedStarRealization {σ : Finset ι} {x : Realization K} :
    x ∈ K.closedStarRealization σ ↔
      x.val.support ∈ PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex σ :=
  Iff.rfl

/-- Each open star lies in its closed star. -/
theorem openStarRealization_subset_closedStarRealization (v : ι) :
    K.openStarRealization v ⊆ K.closedStarRealization {v} := by
  intro x hx
  apply PreAbstractSimplicialComplex.mem_closedStar.mpr
  refine ⟨support_mem K x, ?_⟩
  rw [Finset.union_singleton,
    Finset.insert_eq_of_mem ((K.mem_openStarRealization_iff_mem_support).mp hx)]
  exact support_mem K x

/-- The realization of a finite closed star is compact. -/
theorem isCompact_closedStarRealization {σ : Finset ι}
    (hfin :
      (PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex σ).faces.Finite) :
    IsCompact (K.closedStarRealization σ) :=
  K.isCompact_setOf_support_mem PreAbstractSimplicialComplex.closedStar_le hfin

/-- Closed-star membership is determined by adjoining the finite vertex set to the carrier. -/
theorem mem_closedStarRealization_iff {σ : Finset ι} {x : Realization K} :
    x ∈ K.closedStarRealization σ ↔ x.val.support ∪ σ ∈ K := by
  simp [mem_closedStarRealization, PreAbstractSimplicialComplex.mem_closedStar, support_mem]

/-- A point lies in the realized closed star of `σ` when its carrier and `σ` lie in one face. -/
theorem mem_closedStarRealization_of_support_subset {σ τ : Finset ι} {x : Realization K}
    (hτ : τ ∈ K) (hx : x.val.support ⊆ τ) (hσ : σ ⊆ τ) : x ∈ K.closedStarRealization σ := by
  obtain ⟨w, hw⟩ := support_nonempty K x
  exact K.mem_closedStarRealization_iff.mpr
    ((K.isRelLowerSet_faces hτ).2 (Finset.union_subset hx hσ) ⟨w, Finset.mem_union_left _ hw⟩)

/-- The vertex of every element of the carrier of a point of the realized closed star of `σ`
lies in that closed star. -/
theorem vertex_mem_closedStarRealization_of_mem_support {σ : Finset ι} {x : Realization K}
    (hx : x ∈ K.closedStarRealization σ) {w : ι} (hw : w ∈ x.val.support) :
    vertex K w ∈ K.closedStarRealization σ :=
  K.mem_closedStarRealization_of_support_subset (K.mem_closedStarRealization_iff.mp hx)
    (by rw [support_vertex]; exact Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hw))
    Finset.subset_union_right

/-- A realized closed star is a neighbourhood of every point whose carrier contains the
finite vertex set. In particular this applies to the face barycentre. -/
theorem closedStarRealization_mem_nhds {σ : Finset ι} {x : Realization K}
    (hx : σ ⊆ x.val.support) : K.closedStarRealization σ ∈ 𝓝 x := by
  refine Filter.mem_of_superset ((K.isOpen_biInter_openStarRealization σ).mem_nhds
    (K.mem_biInter_openStarRealization_iff.mpr hx)) fun y hy => ?_
  rw [mem_closedStarRealization_iff,
    Finset.union_eq_left.mpr (K.mem_biInter_openStarRealization_iff.mp hy)]
  exact support_mem K y

variable (v : ι)

/-- The polyhedron of the link of `v`, inside the realization of `K`. -/
def geometricLink : Set (Realization K) :=
  {x | x.val v = 0 ∧ x ∈ closedStarRealization K {v}}

/-- Geometric link membership is closed-star membership with zero apex coordinate. -/
@[simp]
theorem mem_geometricLink (x : Realization K) :
    x ∈ geometricLink K v ↔ x.val v = 0 ∧ x ∈ closedStarRealization K {v} := (Iff.rfl)

/-- The geometric link is compact whenever its closed star is compact. -/
theorem isCompact_geometricLink (hc : IsCompact (closedStarRealization K {v})) :
    IsCompact (geometricLink K v) := by
  have heq : geometricLink K v = {x : Realization K | x.val v = 0} ∩
      closedStarRealization K {v} := by
    ext x
    simp
  rw [heq]
  exact hc.inter_left
    (isClosed_eq ((continuous_apply v).comp (continuous_realization_coe K)) continuous_const)

/-- The coordinate vectors of the geometric link form a compact set whenever its closed star is
compact. -/
theorem isCompact_range_geometricLink (hc : IsCompact (closedStarRealization K {v})) :
    IsCompact (range fun y : geometricLink K v => (y.val.val : ι → ℝ)) := by
  have := isCompact_iff_compactSpace.mp (K.isCompact_geometricLink v hc)
  exact isCompact_range ((continuous_realization_coe K).comp continuous_subtypeVal)

/-- The apex coordinate of a geometric link point is zero. -/
@[simp]
theorem geometricLink_apex (x : geometricLink K v) : x.val.val v = 0 :=
  ((mem_geometricLink K v x.val).mp x.property).1

/-- A point lies in the geometric link exactly when its carrier is a link face. -/
theorem mem_geometricLink_iff (x : Realization K) :
    x ∈ geometricLink K v ↔
      x.val.support ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} := by
  simp [geometricLink, PreAbstractSimplicialComplex.mem_link,
    support_mem, Finset.disjoint_singleton_right]

/-- The geometric link is compact when its combinatorial link has finitely many faces,
even when the ambient vertex type is infinite. -/
theorem isCompact_geometricLink_of_finite
    (hfin : (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}).faces.Finite) :
    IsCompact (geometricLink K v) := by
  convert K.isCompact_setOf_support_mem PreAbstractSimplicialComplex.link_le hfin using 1
  exact Set.ext (mem_geometricLink_iff K v)

/-- The apex, regarded as a point of its geometric closed star. -/
def starApex : closedStarRealization K {v} :=
  ⟨vertex K v, by
    simp only [mem_closedStarRealization_iff, vertex_val,
      Finsupp.support_single v one_ne_zero, Finset.union_self]
    exact K.singleton_mem v⟩

/-- The underlying realization point of the closed-star apex is its vertex. -/
@[simp]
theorem starApex_val : (starApex K v).val = vertex K v := (rfl)

/-- A point of the closed star is the apex exactly when its apex coordinate is one. -/
theorem eq_starApex_iff (x : closedStarRealization K {v}) : x = starApex K v ↔ x.val.val v = 1 := by
  rw [← Subtype.coe_inj, starApex_val, Realization.eq_vertex_iff]

/-- A point of the closed star whose apex coordinate is not less than one is the apex. -/
theorem eq_starApex_of_not_lt {x : closedStarRealization K {v}} (hx : ¬x.val.val v < 1) :
    x = starApex K v :=
  (eq_starApex_iff K v x).mpr (le_antisymm (Realization.le_one K x.val v) (not_lt.mp hx))

/-- The punctured geometric closed star, expressed by the apex coordinate being less than one. -/
def puncturedClosedStar : Set (Realization K) :=
  {x | x ∈ closedStarRealization K {v} ∧ x.val v < 1}

/-- Membership in the punctured closed star. -/
@[simp]
theorem mem_puncturedClosedStar (x : Realization K) :
    x ∈ puncturedClosedStar K v ↔ x ∈ closedStarRealization K {v} ∧ x.val v < 1 := (Iff.rfl)

private def normalizedLinkSimplex (x : puncturedClosedStar K v) : Convexity.StdSimplex ℝ ι := by
  let w : Convexity.StdSimplex ℝ ι :=
    ⟨x.val.val, Realization.nonneg K x.val, Realization.sum_eq_one K x.val⟩
  apply w.restrict {v}ᶜ
  by_contra h
  have hx : x.val.val = Finsupp.single v (x.val.val v) := by
    apply Finsupp.eq_single_iff.mpr
    refine ⟨?_, rfl⟩
    intro u hu
    by_contra huv
    exact h ⟨u, by simpa using huv, Finsupp.mem_support_iff.mp hu⟩
  have hsum := Realization.sum_eq_one K x.val
  rw [hx, Finsupp.sum_single_index (by simp)] at hsum
  exact (ne_of_lt x.property.2) hsum

private theorem normalizedLinkCoordinates_apply (x : puncturedClosedStar K v) (u : ι) :
    (normalizedLinkSimplex K v x).weights u =
      if u = v then 0 else (1 - x.val.val v)⁻¹ * x.val.val u := by
  have hfilter : x.val.val.filter (· ∈ ({v}ᶜ : Set ι)) = x.val.val.erase v := by
    ext u
    simp [Finsupp.filter_apply, Finsupp.erase_apply]
  have hsum := Finsupp.add_sum_erase' x.val.val v (fun _ r => r) (fun _ => rfl)
  rw [Realization.sum_eq_one] at hsum
  have he : (x.val.val.erase v).sum (fun _ r => r) = 1 - x.val.val v := by linarith
  simp only [normalizedLinkSimplex, Convexity.StdSimplex.weights_restrict]
  rw [hfilter, he]
  simp [Finsupp.erase_apply]

private theorem normalizedLinkCoordinates_support (x : puncturedClosedStar K v) :
    (normalizedLinkSimplex K v x).weights.support = x.val.val.support.erase v := by
  simp only [normalizedLinkSimplex, Convexity.StdSimplex.support_weights_restrict]
  ext u
  simp [and_comm]

private theorem normalizedLinkCoordinates_mem (x : puncturedClosedStar K v) :
    (normalizedLinkSimplex K v x).weights ∈ (standardGeometricComplex K).space := by
  classical
  have hne : (x.val.val.support.erase v).Nonempty := by
    rw [← normalizedLinkCoordinates_support K v x, Finsupp.support_nonempty_iff]
    intro hzero
    have hsum := (normalizedLinkSimplex K v x).total
    simp [hzero] at hsum
  have hface : x.val.val.support.erase v ∈ K :=
    K.isRelLowerSet_faces.mem_of_le (support_mem K x.val) (Finset.erase_subset _ _) hne
  apply mem_realization_iff.mpr
  refine ⟨_, hface, ?_⟩
  simp only [Finset.coe_image]
  rw [mem_standardSimplex_iff]
  exact ⟨(normalizedLinkSimplex K v x).nonneg, (normalizedLinkSimplex K v x).total,
    (normalizedLinkCoordinates_support K v x).le⟩

/-- Radial projection from a punctured vertex star onto its geometric link. -/
def starLinkProjection (x : puncturedClosedStar K v) : geometricLink K v :=
  ⟨⟨(normalizedLinkSimplex K v x).weights, normalizedLinkCoordinates_mem K v x⟩, by
    refine ⟨?_, ?_⟩
    · simp [normalizedLinkCoordinates_apply]
    · have hsub : (x.val.val.support.erase v) ∪ {v} ⊆ x.val.val.support ∪ {v} :=
        Finset.union_subset_union (Finset.erase_subset _ _) Finset.Subset.rfl
      apply (K.mem_closedStarRealization_iff).mpr
      rw [normalizedLinkCoordinates_support]
      exact K.isRelLowerSet_faces.mem_of_le ((K.mem_closedStarRealization_iff).mp x.property.1) hsub
        ((Finset.singleton_nonempty v).mono Finset.subset_union_right)⟩

/-- Barycentric coordinates of radial projection onto the link. -/
@[simp]
theorem starLinkProjection_apply (x : puncturedClosedStar K v) (w : ι) :
    (starLinkProjection K v x).val.val w =
      if w = v then 0 else (1 - x.val.val v)⁻¹ * x.val.val w :=
  normalizedLinkCoordinates_apply K v x w

/-- The carrier of the radial projection is the carrier of the point with the apex removed. -/
@[simp]
theorem support_starLinkProjection (x : puncturedClosedStar K v) :
    (starLinkProjection K v x).val.val.support = x.val.val.support.erase v :=
  normalizedLinkCoordinates_support K v x

/-- Move from a link point towards the apex, with apex coordinate `t < 1`. -/
def starRay (y : geometricLink K v) (t : Ico (0 : ℝ) 1) : puncturedClosedStar K v := by
  classical
  let z : ι →₀ ℝ := (1 - t.val) • y.val.val + Finsupp.single v t.val
  have hzv : z v = t.val := by simp [z, y.property.1]
  have hsupport : z.support ⊆ y.val.val.support ∪ {v} := by
    apply Finsupp.support_add.trans
    exact Finset.union_subset_union Finsupp.support_smul (Finsupp.support_single_subset)
  have hzmem : z ∈ (standardGeometricComplex K).space := by
    apply mem_realization_iff.mpr
    refine ⟨y.val.val.support ∪ {v}, (K.mem_closedStarRealization_iff).mp y.property.2, ?_⟩
    simp only [Finset.coe_image]
    rw [mem_standardSimplex_iff]
    refine ⟨?_, ?_, hsupport⟩
    · intro w
      have hs : 0 ≤ (Finsupp.single v t.val) w := by
        by_cases h : v = w <;> simp [h, t.property.1]
      exact add_nonneg (mul_nonneg (sub_pos.mpr t.property.2).le (Realization.nonneg K y.val w)) hs
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (by simp)]
      rw [Finsupp.sum_smul_index' (by simp)]
      simp only [smul_eq_mul]
      rw [← Finsupp.mul_sum, Realization.sum_eq_one]
      ring
  refine ⟨⟨z, hzmem⟩, ?_, by simpa [hzv] using t.property.2⟩
  apply (K.mem_closedStarRealization_iff).mpr
  exact K.isRelLowerSet_faces.mem_of_le ((K.mem_closedStarRealization_iff).mp y.property.2)
    (Finset.union_subset_union hsupport Finset.Subset.rfl |>.trans (by simp))
    ((Finset.singleton_nonempty v).mono Finset.subset_union_right)

/-- Coordinates of a ray from the link to its star apex. -/
@[simp]
theorem starRay_apply (y : geometricLink K v) (t : Ico (0 : ℝ) 1) (w : ι) :
    (starRay K v y t).val.val w = (1 - t.val) * y.val.val w + if v = w then t.val else 0 := by
  simp [starRay, Finsupp.single_apply, eq_comm]

/-- Radial projection recovers the link point of a ray. -/
@[simp]
theorem starLinkProjection_starRay (y : geometricLink K v) (t : Ico (0 : ℝ) 1) :
    starLinkProjection K v (starRay K v y t) = y := by
  apply Subtype.ext
  apply Subtype.ext
  ext w
  by_cases h : w = v
  · simp [h]
  · simp [starLinkProjection_apply, starRay_apply, h, Ne.symm h,
      ← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr t.property.2).ne']

/-- The ray determined by a point's radial projection and apex coordinate recovers that point. -/
@[simp]
theorem starRay_starLinkProjection (x : puncturedClosedStar K v) :
    starRay K v (starLinkProjection K v x)
      ⟨x.val.val v, Realization.nonneg K x.val v,
        ((mem_puncturedClosedStar K v x.val).mp x.property).2⟩ = x := by
  apply Subtype.ext
  apply Subtype.ext
  ext w
  by_cases h : w = v
  · simp [h]
  · simp [starRay_apply, starLinkProjection_apply, h, Ne.symm h,
      ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr x.property.2).ne']

/-- The punctured closed star is the product of its geometric link and `[0, 1)`.
The interval coordinate is the coordinate at the apex. -/
def puncturedClosedStarEquiv :
    puncturedClosedStar K v ≃ geometricLink K v × Ico (0 : ℝ) 1 where
  toFun x := ⟨starLinkProjection K v x,
    ⟨x.val.val v, Realization.nonneg K x.val v, x.property.2⟩⟩
  invFun p := starRay K v p.1 p.2
  left_inv := starRay_starLinkProjection K v
  right_inv p := by
    apply Prod.ext
    · exact starLinkProjection_starRay K v p.1 p.2
    · exact Subtype.ext (by simp)

/-- The general radial equivalence records projection and the apex coordinate. -/
@[simp]
theorem puncturedClosedStarEquiv_apply (x : puncturedClosedStar K v) :
    puncturedClosedStarEquiv K v x =
      (starLinkProjection K v x, ⟨x.val.val v, Realization.nonneg K x.val v,
        ((mem_puncturedClosedStar K v x.val).mp x.property).2⟩) := (rfl)

/-- The inverse radial equivalence is the ray from the link to the apex. -/
@[simp]
theorem puncturedClosedStarEquiv_symm_apply (p : geometricLink K v × Ico (0 : ℝ) 1) :
    (puncturedClosedStarEquiv K v).symm p = starRay K v p.1 p.2 := (rfl)

/-- The coordinate description of the punctured star removes exactly the apex. -/
theorem puncturedClosedStar_eq_sdiff_vertex :
    puncturedClosedStar K v = closedStarRealization K {v} \ {vertex K v} := by
  ext x
  simp only [mem_puncturedClosedStar, mem_sdiff, mem_singleton_iff,
    Realization.eq_vertex_iff]
  exact and_congr_right fun _ => lt_iff_le_and_ne.trans
    (by simp [Realization.le_one K x v])

/-- The whole closed star consists of the apex and the rays from its link.
This includes the case of an isolated vertex, where the ray family is empty. -/
theorem closedStarRealization_singleton_eq_insert_range_starRay :
    closedStarRealization K {v} = insert (vertex K v)
      (range (fun p : geometricLink K v × Ico (0 : ℝ) 1 => (starRay K v p.1 p.2).val)) := by
  ext x
  constructor
  · intro hx
    by_cases h : x = vertex K v
    · exact mem_insert_iff.mpr (Or.inl h)
    · have hx' : x ∈ puncturedClosedStar K v := by
        rw [puncturedClosedStar_eq_sdiff_vertex]
        exact ⟨hx, h⟩
      let x' : puncturedClosedStar K v := ⟨x, hx'⟩
      refine mem_insert_iff.mpr (Or.inr ⟨puncturedClosedStarEquiv K v x', ?_⟩)
      exact congrArg Subtype.val ((puncturedClosedStarEquiv K v).symm_apply_apply x')
  · rintro (rfl | ⟨p, rfl⟩)
    · simp only [mem_closedStarRealization_iff, vertex_val,
        Finsupp.support_single v one_ne_zero, Finset.union_self]
      exact K.singleton_mem v
    · exact ((mem_puncturedClosedStar K v _).mp (starRay K v p.1 p.2).property).1

/-- The coordinate at a vertex is continuous on the punctured star. -/
private theorem continuous_puncturedStar_coordinate (w : ι) :
    Continuous (fun x : puncturedClosedStar K v => x.val.val w) :=
  (continuous_apply w).comp ((continuous_realization_coe K).comp continuous_subtypeVal)

/-- Radial projection is continuous when the realization has its coordinate topology. -/
theorem continuous_starLinkProjection
    (hK : Topology.IsInducing (fun x : Realization K => (x.val : ι → ℝ))) :
    Continuous (starLinkProjection K v) := by
  apply Continuous.subtype_mk
  apply hK.continuous_iff.mpr
  apply continuous_pi
  intro w
  simp only [Function.comp_apply, normalizedLinkCoordinates_apply]
  have hc := continuous_puncturedStar_coordinate K v
  have hinv := (continuous_const.sub (hc v)).inv₀
    (fun x => (sub_pos.mpr x.property.2).ne')
  by_cases h : w = v
  · simp only [h, ↓reduceIte]
    exact continuous_const
  · simp only [h, ↓reduceIte]
    exact hinv.mul (hc w)

/-- Radial projection onto the link is continuous when the chosen closed star is compact.
No hypothesis on the topology outside that star is needed. -/
theorem continuous_starLinkProjection_of_isCompact
    (hcompact : IsCompact (closedStarRealization K {v})) :
    Continuous (starLinkProjection K v) := by
  have hlink : Topology.IsEmbedding (fun x : geometricLink K v => (x.val.val : ι → ℝ)) :=
    (K.isClosedEmbedding_realization_coe_restrict hcompact).isEmbedding.comp
      (Topology.IsEmbedding.inclusion fun _ hx => ((mem_geometricLink K v _).mp hx).2)
  apply hlink.continuous_iff.mpr
  apply continuous_pi
  intro w
  simp only [Function.comp_apply, starLinkProjection_apply]
  have hc := continuous_puncturedStar_coordinate K v
  have hinv := (continuous_const.sub (hc v)).inv₀
    (fun x => (sub_pos.mpr x.property.2).ne')
  by_cases h : w = v
  · simp only [h, ↓reduceIte]
    exact continuous_const
  · simp only [h, ↓reduceIte]
    exact hinv.mul (hc w)

/-- The star rays vary continuously when the realization has its coordinate topology. -/
theorem continuous_starRay
    (hK : Topology.IsInducing (fun x : Realization K => (x.val : ι → ℝ))) :
    Continuous (fun p : geometricLink K v × Ico (0 : ℝ) 1 => starRay K v p.1 p.2) := by
  apply Continuous.subtype_mk
  apply hK.continuous_iff.mpr
  apply continuous_pi
  intro w
  have hc : Continuous (fun p : geometricLink K v × Ico (0 : ℝ) 1 => p.1.val.val w) :=
    (continuous_apply w).comp ((continuous_realization_coe K).comp
      (continuous_subtypeVal.comp continuous_fst))
  have ht : Continuous (fun p : geometricLink K v × Ico (0 : ℝ) 1 => (p.2 : ℝ)) :=
    continuous_subtypeVal.comp continuous_snd
  simp only [Function.comp_apply, add_apply, smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs
  · exact ((continuous_const.sub ht).mul hc).add ht
  · exact ((continuous_const.sub ht).mul hc).add continuous_const

/-- A vertex star with its apex removed is homeomorphic to its geometric link cross `[0, 1)`,
provided the realization has its coordinate topology. The homeomorphism uses radial barycentric
coordinates; `isClosedEmbedding_realization_coe` supplies the hypothesis for finite vertex types. -/
def puncturedClosedStarHomeomorph
    (hK : Topology.IsInducing (fun x : Realization K => (x.val : ι → ℝ))) :
    puncturedClosedStar K v ≃ₜ geometricLink K v × Ico (0 : ℝ) 1 where
  toEquiv := puncturedClosedStarEquiv K v
  continuous_toFun := (continuous_starLinkProjection K v hK).prodMk
    ((continuous_puncturedStar_coordinate K v v).subtype_mk _)
  continuous_invFun := continuous_starRay K v hK

/-- The forward homeomorphism records the radial projection and the apex coordinate. -/
@[simp]
theorem puncturedClosedStarHomeomorph_apply
    (hK : Topology.IsInducing (fun x : Realization K => (x.val : ι → ℝ)))
    (x : puncturedClosedStar K v) :
    puncturedClosedStarHomeomorph K v hK x =
      (starLinkProjection K v x, ⟨x.val.val v, Realization.nonneg K x.val v,
        ((mem_puncturedClosedStar K v x.val).mp x.property).2⟩) := (rfl)

/-- The inverse homeomorphism takes a link point along its ray towards the apex. -/
@[simp]
theorem puncturedClosedStarHomeomorph_symm_apply
    (hK : Topology.IsInducing (fun x : Realization K => (x.val : ι → ℝ)))
    (p : geometricLink K v × Ico (0 : ℝ) 1) :
    (puncturedClosedStarHomeomorph K v hK).symm p = starRay K v p.1 p.2 := (rfl)

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

open AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {A : AbstractSimplicialComplex ι} {σ : Finset ι}

/-- A closed face star is a neighbourhood of every point whose carrier contains that face,
relative to the original polyhedron in a containing weak realization. In particular this
applies to the face barycentre. -/
theorem setOf_support_mem_closedStar_mem_nhds (K : PreAbstractSimplicialComplex ι)
    {x : {x : Realization A // x.val.support ∈ K}} (hx : σ ⊆ x.val.val.support) :
    {y : {x : Realization A // x.val.support ∈ K} |
      y.val.val.support ∈ closedStar K σ} ∈ 𝓝 x := by
  have hopen := (A.isOpen_biInter_openStarRealization σ).preimage
    (continuous_subtypeVal (p := fun x : Realization A => x.val.support ∈ K))
  refine Filter.mem_of_superset
    (hopen.mem_nhds (A.mem_biInter_openStarRealization_iff.mpr hx)) fun y hy => ?_
  have hsub : σ ⊆ y.val.val.support := A.mem_biInter_openStarRealization_iff.mp hy
  exact mem_closedStar.mpr ⟨y.property,
      by simpa only [Finset.union_eq_left.mpr hsub] using y.property⟩

end PreAbstractSimplicialComplex
