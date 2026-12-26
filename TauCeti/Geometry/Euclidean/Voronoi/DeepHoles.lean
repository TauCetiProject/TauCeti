/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
public import TauCeti.Geometry.Euclidean.Voronoi.Cell

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Covering radius, deep holes, and Voronoi vertices

The *covering radius* (inhomogeneous minimum) of a set `A` in a pseudometric space is
`μ(A) = ⨆ x, Metric.infDist x A`, a *deep hole* attains `Metric.infDist x A = μ(A)`, and the
*packing radius* `ρ(A)` is half the infimum of distances between distinct points of `A`.

Building on `TauCeti.voronoiCellSet` from `TauCeti.Geometry.Euclidean.Voronoi.Cell`, we prove:

* `closedBall x (packingRadius A) ⊆ voronoiCellSet A x` for `x ∈ A`; for a nonempty closed `A`
  with bounded distance function in a proper space, `coveringRadius A` is the least radius whose
  closed balls about `A` cover the space. Covering radii are invariant under surjective isometries
  and scale linearly under nonzero dilations.
* For a full lattice `L` (`[DiscreteTopology L] [IsZLattice ℝ L]`) in a finite-dimensional real
  normed space, `voronoiCellSet (L : Set E) 0` is compact, `coveringRadius (L : Set E)` is its
  circumradius, deep holes exist (`TauCeti.exists_isDeepHole`), and `ρ(L) ≤ μ(L)`. In a strictly
  convex space, every deep hole translates to an extreme point of `voronoiCellSet (L : Set E) 0`
  (`TauCeti.IsDeepHole.exists_sub_mem_extremePoints`).
* In a finite-dimensional real inner product space, `voronoiCellSet (L : Set E) 0` is cut out by
  the finitely many bisectors of lattice vectors of norm at most `2 * coveringRadius (L : Set E)`,
  giving finitely many vertices (`TauCeti.finite_extremePoints_voronoiCellSet_zero`), strictness
  `ρ(L) < μ(L)` iff `2 ≤ finrank ℝ E` (`TauCeti.packingRadius_eq_coveringRadius_iff`), and covering
  density `Θ(L) = ω_n μ(L)^n / covolume(L) ≥ 1` (`TauCeti.one_le_coveringDensity`).

Concrete values for `ℤ^n ⊆ EuclideanSpace ℝ (Fin n)` and `a ℤ ⊆ ℝ`, plus sharpness examples for
`IsZLattice`, `StrictConvexSpace`, and the dimension hypotheses, conclude the file.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Chapter 2, Section 1.2, and Chapter 21.
* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, Section 1.1.
-/

public section

noncomputable section

open Metric Set Module MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace TauCeti

/-! ### Covering radius, deep holes, and packing radius in pseudometric spaces -/

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The **covering radius** (inhomogeneous minimum) of `A`: `⨆ x, Metric.infDist x A`. -/
def coveringRadius (A : Set X) : ℝ := ⨆ x : X, infDist x A
theorem coveringRadius_eq_sSup (A : Set X) :
    coveringRadius A = sSup (range fun x : X ↦ infDist x A) := by rw [coveringRadius, iSup]
/-- A **deep hole** of `A` is a point whose distance to `A` equals `coveringRadius A`. -/
def IsDeepHole (A : Set X) (x : X) : Prop := infDist x A = coveringRadius A
theorem isDeepHole_iff {A : Set X} {x : X} : IsDeepHole A x ↔ infDist x A = coveringRadius A :=
  Iff.rfl
/-- The **packing radius** of `A`: half the infimum of distances between distinct points of `A`. -/
def packingRadius (A : Set X) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r} / 2
theorem coveringRadius_nonneg (A : Set X) : 0 ≤ coveringRadius A :=
  Real.iSup_nonneg fun _ ↦ infDist_nonneg
theorem packingRadius_nonneg (A : Set X) : 0 ≤ packingRadius A :=
  div_nonneg (Real.sInf_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg) zero_le_two

/-- When `infDist · A` is bounded above, every point lies within `coveringRadius A` of `A`. -/
theorem infDist_le_coveringRadius {A : Set X}
    (hA : BddAbove (range fun x : X ↦ infDist x A)) (x : X) : infDist x A ≤ coveringRadius A :=
  le_ciSup hA x
/-- On a nonempty space with bounded `infDist · A`, `coveringRadius A ≤ r` iff every point lies
within `r` of `A`. -/
theorem coveringRadius_le_iff [Nonempty X] {A : Set X}
    (hA : BddAbove (range fun x : X ↦ infDist x A)) {r : ℝ} :
    coveringRadius A ≤ r ↔ ∀ x : X, infDist x A ≤ r :=
  ⟨fun h x ↦ (infDist_le_coveringRadius hA x).trans h, ciSup_le⟩
/-- Distinct points of `A` lie at distance at least `2 * packingRadius A`. -/
theorem two_mul_packingRadius_le_dist {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : 2 * packingRadius A ≤ dist x y := by
  rw [packingRadius, mul_div_cancel₀ _ two_ne_zero]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg⟩ ⟨x, hx, y, hy, hxy, rfl⟩
/-- For every `x ∈ A`, `closedBall x (packingRadius A) ⊆ voronoiCellSet A x`. -/
theorem closedBall_packingRadius_subset_voronoiCellSet {A : Set X} {x : X} (hx : x ∈ A) :
    closedBall x (packingRadius A) ⊆ voronoiCellSet A x := by
  intro y hy; rw [mem_voronoiCellSet]; intro z hz; rw [mem_closedBall] at hy
  rcases eq_or_ne x z with rfl | hxz
  · exact le_rfl
  · have htri := dist_triangle x y z; rw [dist_comm x y] at htri
    linarith [two_mul_packingRadius_le_dist hx hz hxz]

/-- In a proper space, closed balls of radius `r` about a nonempty closed `A` cover `univ` iff
every point has `infDist · A ≤ r`. -/
theorem biUnion_closedBall_eq_univ_iff [ProperSpace X] {A : Set X} (hAc : IsClosed A)
    (hne : A.Nonempty) {r : ℝ} : (⋃ x ∈ A, closedBall x r) = univ ↔ ∀ y : X, infDist y A ≤ r := by
  refine ⟨fun hcov y ↦ ?_, fun hle ↦ eq_univ_of_forall fun y ↦ ?_⟩
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ y)
    exact (infDist_le_dist_of_mem hx).trans (mem_closedBall.1 hyx)
  · obtain ⟨x, hx, hxy⟩ := hAc.exists_infDist_eq_dist hne y
    exact mem_iUnion₂.2 ⟨x, hx, mem_closedBall.2 (hxy ▸ hle y)⟩
/-- Closed balls of radius `coveringRadius A` centered at `A` cover the space. -/
theorem biUnion_closedBall_coveringRadius [ProperSpace X] {A : Set X} (hAc : IsClosed A)
    (hne : A.Nonempty) (hBdd : BddAbove (range fun x : X ↦ infDist x A)) :
    (⋃ x ∈ A, closedBall x (coveringRadius A)) = univ :=
  (biUnion_closedBall_eq_univ_iff hAc hne).2 (infDist_le_coveringRadius hBdd)
/-- The covering radius is the least `r ≥ 0` whose closed balls about `A` cover the space. -/
theorem isLeast_coveringRadius_biUnion_closedBall [ProperSpace X] [Nonempty X] {A : Set X}
    (hAc : IsClosed A) (hne : A.Nonempty) (hBdd : BddAbove (range fun x : X ↦ infDist x A)) :
    IsLeast {r : ℝ | 0 ≤ r ∧ (⋃ x ∈ A, closedBall x r) = univ} (coveringRadius A) :=
  ⟨⟨coveringRadius_nonneg A, biUnion_closedBall_coveringRadius hAc hne hBdd⟩, fun _ ⟨_, hcov⟩ ↦
    (coveringRadius_le_iff hBdd).2 ((biUnion_closedBall_eq_univ_iff hAc hne).1 hcov)⟩

private theorem infDist_image_isometryEquiv {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y)
    (A : Set X) (x : X) : infDist (e x) (e '' A) = infDist x A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  refine le_antisymm ((le_infDist hne).2 fun y hy ↦ ?_) ((le_infDist (hne.image e)).2 ?_)
  · rw [← e.dist_eq]; exact infDist_le_dist_of_mem (mem_image_of_mem e hy)
  · rintro _ ⟨y, hy, rfl⟩; rw [e.dist_eq]; exact infDist_le_dist_of_mem hy
/-- Surjective isometries preserve `coveringRadius`. -/
theorem coveringRadius_image_isometryEquiv {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y)
    (A : Set X) : coveringRadius (e '' A) = coveringRadius A := by
  rw [coveringRadius, coveringRadius, ← e.surjective.iSup_comp]
  exact iSup_congr fun x ↦ infDist_image_isometryEquiv e A x

end PseudoMetric

/-! ### Submodules, Voronoi cells, and scaling -/

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Distance to a `ℤ`-submodule is invariant under translation by elements of the submodule. -/
theorem infDist_add_mem_submodule (L : Submodule ℤ E) (x : E) {v : E} (hv : v ∈ L) :
    infDist (x + v) (L : Set E) = infDist x (L : Set E) := by
  have hL : (IsometryEquiv.addRight v) '' (L : Set E) = (L : Set E) := by
    ext y; exact ⟨fun ⟨_, hw, hwy⟩ ↦ hwy ▸ L.add_mem hw hv,
      fun hy ↦ ⟨y - v, L.sub_mem hy hv, sub_add_cancel y v⟩⟩
  have h := infDist_image_isometryEquiv (IsometryEquiv.addRight v) (L : Set E) x
  rwa [IsometryEquiv.addRight_apply, hL] at h
/-- Translating by a lattice vector preserves being a deep hole. -/
theorem isDeepHole_add_mem_submodule (L : Submodule ℤ E) (x : E) {v : E} (hv : v ∈ L) :
    IsDeepHole (L : Set E) (x + v) ↔ IsDeepHole (L : Set E) x := by
  rw [isDeepHole_iff, isDeepHole_iff, infDist_add_mem_submodule L x hv]
/-- The Voronoi cell of `v ∈ L` is the translate `v +ᵥ voronoiCellSet (L : Set E) 0`. -/
theorem voronoiCellSet_submodule_eq_vadd (L : Submodule ℤ E) {v : E} (hv : v ∈ L) :
    voronoiCellSet (L : Set E) v = v +ᵥ voronoiCellSet (L : Set E) 0 := by
  ext y; simp only [mem_voronoiCellSet, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe,
    dist_eq_norm, sub_zero]
  refine ⟨fun hy w hw ↦ ?_, fun hy w hw ↦ ?_⟩
  · simpa [show -v + y = y - v by abel, show y - v - w = y - (v + w) by abel] using
      hy (v + w) (L.add_mem hv hw)
  · have h := hy (w - v) (L.sub_mem hw hv)
    rwa [show -v + y = y - v by abel, show y - v - (w - v) = y - w by abel] at h
/-- On the origin Voronoi cell of a `ℤ`-submodule, distance to `L` equals the norm. -/
theorem infDist_eq_norm_of_mem_voronoiCellSet_zero (L : Submodule ℤ E) {x : E}
    (hx : x ∈ voronoiCellSet (L : Set E) 0) : infDist x (L : Set E) = ‖x‖ :=
  le_antisymm (by simpa using infDist_le_dist_of_mem (x := x) (s := (L : Set E)) L.zero_mem)
    (by simpa using (mem_voronoiCellSet_iff_le_infDist ⟨0, L.zero_mem⟩).1 hx)
/-- For a `ℤ`-submodule, the packing radius is half the infimum of norms of nonzero elements. -/
theorem packingRadius_submodule_eq (L : Submodule ℤ E) :
    packingRadius (L : Set E) = sInf ((norm : E → ℝ) '' ((L : Set E) \ {0})) / 2 := by
  unfold packingRadius; congr 2; ext r
  exact ⟨fun ⟨x, hx, y, hy, hxy, hr⟩ ↦
      ⟨x - y, ⟨L.sub_mem hx hy, sub_ne_zero.2 hxy⟩, hr ▸ (dist_eq_norm x y).symm⟩,
    fun ⟨v, ⟨hv, hv0⟩, hr⟩ ↦ ⟨v, hv, 0, L.zero_mem, hv0, hr ▸ dist_zero_right v⟩⟩

/-- For a closed `ℤ`-submodule of a proper space, `range (infDist · L)` equals the norms on
`voronoiCellSet (L : Set E) 0`. -/
theorem range_infDist_eq_image_norm_voronoiCellSet_zero [ProperSpace E] (L : Submodule ℤ E)
    (hLc : IsClosed (L : Set E)) :
    range (fun x : E ↦ infDist x (L : Set E)) = norm '' voronoiCellSet (L : Set E) 0 := by
  ext r; refine ⟨fun ⟨y, hy⟩ ↦ ?_,
    fun ⟨x, hx, hr⟩ ↦ ⟨x, hr ▸ infDist_eq_norm_of_mem_voronoiCellSet_zero L hx⟩⟩
  obtain ⟨v, hv, hyv⟩ := exists_mem_voronoiCellSet hLc ⟨0, L.zero_mem⟩ y
  rw [voronoiCellSet_submodule_eq_vadd L hv, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub] at hyv
  exact ⟨y - v, hyv, hy ▸ (infDist_eq_norm_of_mem_voronoiCellSet_zero L hyv).symm.trans
    (by rw [sub_eq_add_neg]; exact infDist_add_mem_submodule L y (L.neg_mem hv))⟩
/-- For a closed `ℤ`-submodule of a proper space, `coveringRadius` is the circumradius of
`voronoiCellSet (L : Set E) 0`. -/
theorem coveringRadius_eq_sSup_norm_voronoiCellSet_zero [ProperSpace E] (L : Submodule ℤ E)
    (hLc : IsClosed (L : Set E)) :
    coveringRadius (L : Set E) = sSup (norm '' voronoiCellSet (L : Set E) 0) := by
  rw [coveringRadius_eq_sSup, range_infDist_eq_image_norm_voronoiCellSet_zero L hLc]
/-- A point is a deep hole of a closed `ℤ`-submodule iff some translate lies in the origin Voronoi
cell at distance `coveringRadius (L : Set E)` from `0`. -/
theorem isDeepHole_iff_exists_sub_mem_voronoiCellSet_zero [ProperSpace E] (L : Submodule ℤ E)
    (hLc : IsClosed (L : Set E)) (x : E) :
    IsDeepHole (L : Set E) x ↔
      ∃ v ∈ L, x - v ∈ voronoiCellSet (L : Set E) 0 ∧ ‖x - v‖ = coveringRadius (L : Set E) := by
  refine ⟨fun hx ↦ ?_, fun ⟨v, hv, hxv, hnorm⟩ ↦ ?_⟩
  · obtain ⟨v, hv, hxv⟩ := exists_mem_voronoiCellSet hLc ⟨0, L.zero_mem⟩ x
    rw [voronoiCellSet_submodule_eq_vadd L hv, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub] at hxv
    exact ⟨v, hv, hxv, (infDist_eq_norm_of_mem_voronoiCellSet_zero L hxv).symm.trans
      (by rw [sub_eq_add_neg, infDist_add_mem_submodule L x (L.neg_mem hv)]; exact hx)⟩
  · rw [isDeepHole_iff, ← infDist_add_mem_submodule L x (L.neg_mem hv), ← sub_eq_add_neg,
      infDist_eq_norm_of_mem_voronoiCellSet_zero L hxv, hnorm]

end NormedAddCommGroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem infDist_smul_set {c : ℝ} (hc : c ≠ 0) (A : Set E) (x : E) :
    infDist (c • x) (c • A) = |c| * infDist x A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have hdist (y : E) : dist (c • x) (c • y) = |c| * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  refine le_antisymm ?_ ((le_infDist hne.smul_set).2 fun _ ⟨y, hy, h⟩ ↦
    h ▸ hdist y ▸ mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hy) (abs_nonneg c))
  rw [← div_le_iff₀' (abs_pos.2 hc), le_infDist hne]; intro y hy
  rw [div_le_iff₀' (abs_pos.2 hc), ← hdist y]; exact infDist_le_dist_of_mem (smul_mem_smul_set hy)

/-- Nonzero scalar dilation scales the covering radius by `|c|`. -/
theorem coveringRadius_smul {c : ℝ} (hc : c ≠ 0) (A : Set E) :
    coveringRadius (c • A) = |c| * coveringRadius A := by
  have hsurj : Function.Surjective (fun x : E ↦ c • x) := fun y ↦ ⟨c⁻¹ • y, smul_inv_smul₀ hc y⟩
  rw [coveringRadius, coveringRadius, ← hsurj.iSup_comp]
  simp_rw [infDist_smul_set hc A]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
/-- Positive scalar dilation multiplies the covering radius by `c`. -/
theorem coveringRadius_pos_smul {c : ℝ} (hc : 0 < c) (A : Set E) :
    coveringRadius (c • A) = c * coveringRadius A := by
  rw [coveringRadius_smul hc.ne', abs_of_pos hc]
/-- Positive scalar dilation preserves deep holes. -/
theorem isDeepHole_pos_smul {c : ℝ} (hc : 0 < c) (A : Set E) (x : E) :
    IsDeepHole (c • A) (c • x) ↔ IsDeepHole A x := by
  rw [isDeepHole_iff, isDeepHole_iff, infDist_smul_set hc.ne', coveringRadius_smul hc.ne',
    mul_right_inj' (abs_pos.2 hc.ne').ne']
/-- Linear isometry equivalences preserve the covering radius of a `ℤ`-submodule. -/
theorem coveringRadius_map_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E') (L : Submodule ℤ E) :
    coveringRadius ((L.map (e.toLinearMap.restrictScalars ℤ) : Submodule ℤ E') : Set E') =
      coveringRadius (L : Set E) := by
  simpa using coveringRadius_image_isometryEquiv e.toIsometryEquiv (L : Set E)

end NormedSpace

/-! ### Full discrete lattices in finite-dimensional normed spaces -/

section FullLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- In a nontrivial space, the packing radius of a full lattice is positive. -/
theorem packingRadius_pos_of_nontrivial [Nontrivial E] : 0 < packingRadius (L : Set E) := by
  have hne : ((L : Set E) \ {0}).Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    have htop : (⊤ : Submodule ℝ E) = ⊥ := IsZLattice.span_top (K := ℝ) (L := L) ▸
      eq_bot_iff.2 (Submodule.span_le.2 fun _ hx ↦ by simpa using sdiff_eq_empty.1 hempty hx)
    let ⟨x, hx⟩ := exists_ne (0 : E); exact hx ((Submodule.mem_bot ℝ).1 (htop ▸ Submodule.mem_top))
  obtain ⟨r, hrpos, hr⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set L)) ⟨0, L.zero_mem⟩ rfl
  rw [packingRadius_submodule_eq]
  refine div_pos (lt_of_lt_of_le hrpos (le_csInf (hne.image norm) fun _ ⟨v, ⟨hvL, hv0⟩, hv⟩ ↦
    hv ▸ le_of_not_gt fun hlt ↦ hv0 (congrArg Subtype.val (mem_singleton_iff.1 (hr (show
      (⟨v, hvL⟩ : L) ∈ ball (⟨0, L.zero_mem⟩ : L) r by simpa [Subtype.dist_eq] using hlt))))))
    zero_lt_two

variable [FiniteDimensional ℝ E]

/-- For a full lattice in a finite-dimensional real normed space, `infDist · L` is bounded above. -/
theorem bddAbove_range_infDist_lattice : BddAbove (range fun x : E ↦ infDist x (L : Set E)) := by
  have := ZLattice.module_free ℝ L; have := ZLattice.module_finite ℝ L
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hspan := Basis.ofZLatticeBasis_span ℝ L (Module.Free.chooseBasis ℤ L)
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded b).subset_closedBall 0
  refine ⟨R, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  obtain ⟨v, hv⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  have hvL : -(v : E) ∈ L := L.neg_mem ((SetLike.ext_iff.1 hspan (v : E)).1 v.property)
  have hmem : ‖(v : E) + x‖ ≤ R := by
    have h := mem_closedBall_zero_iff.1 (hR hv.left); rwa [Submodule.vadd_def, vadd_eq_add] at h
  exact (infDist_le_dist_of_mem hvL).trans
    (by simpa [dist_eq_norm, sub_neg_eq_add, add_comm] using hmem)

/-- The origin Voronoi cell of a full lattice lies in `closedBall 0 (coveringRadius L)`. -/
theorem voronoiCellSet_zero_subset_closedBall_coveringRadius :
    voronoiCellSet (L : Set E) 0 ⊆ closedBall 0 (coveringRadius (L : Set E)) := fun x hx ↦ by
  rw [mem_closedBall_zero_iff, ← infDist_eq_norm_of_mem_voronoiCellSet_zero L hx]
  exact infDist_le_coveringRadius (bddAbove_range_infDist_lattice L) x
/-- The origin Voronoi cell of a full lattice is compact. -/
theorem isCompact_voronoiCellSet_zero_lattice : IsCompact (voronoiCellSet (L : Set E) 0) :=
  (isCompact_closedBall 0 (coveringRadius (L : Set E))).of_isClosed_subset
    (isClosed_voronoiCellSet (L : Set E) 0)
    (voronoiCellSet_zero_subset_closedBall_coveringRadius L)
/-- The covering radius of a full lattice is the circumradius of its origin Voronoi cell. -/
theorem isLeast_coveringRadius_voronoiCellSet_zero :
    IsLeast {r : ℝ | 0 ≤ r ∧ voronoiCellSet (L : Set E) 0 ⊆ closedBall 0 r}
      (coveringRadius (L : Set E)) := by
  refine ⟨⟨coveringRadius_nonneg _, voronoiCellSet_zero_subset_closedBall_coveringRadius L⟩,
    fun r ⟨_, hr⟩ ↦ ?_⟩
  rw [coveringRadius_eq_sSup_norm_voronoiCellSet_zero L
    L.toAddSubgroup.isClosed_of_discreteTopology]
  exact csSup_le ⟨0, 0, mem_voronoiCellSet_self _ 0, norm_zero⟩
    fun _ ⟨_, hx, h⟩ ↦ h ▸ mem_closedBall_zero_iff.1 (hr hx)
/-- **Attainment in the Voronoi cell.** Every full lattice has a deep hole in
`voronoiCellSet (L : Set E) 0`. -/
theorem exists_mem_voronoiCellSet_zero_isDeepHole :
    ∃ x ∈ voronoiCellSet (L : Set E) 0, IsDeepHole (L : Set E) x := by
  obtain ⟨x, hxV, hxmax⟩ := (isCompact_voronoiCellSet_zero_lattice L).exists_isMaxOn
    ⟨0, mem_voronoiCellSet_self _ 0⟩ continuous_norm.continuousOn
  refine ⟨x, hxV, le_antisymm (infDist_le_coveringRadius (bddAbove_range_infDist_lattice L) x) ?_⟩
  rw [infDist_eq_norm_of_mem_voronoiCellSet_zero L hxV,
    coveringRadius_eq_sSup_norm_voronoiCellSet_zero L L.toAddSubgroup.isClosed_of_discreteTopology]
  exact csSup_le ⟨0, 0, mem_voronoiCellSet_self _ 0, norm_zero⟩
    fun _ ⟨y, hyV, h⟩ ↦ h ▸ isMaxOn_iff.1 hxmax y hyV
/-- **Existence of deep holes.** Every full lattice attains its covering radius. -/
theorem exists_isDeepHole : ∃ x : E, IsDeepHole (L : Set E) x :=
  let ⟨x, _, hx⟩ := exists_mem_voronoiCellSet_zero_isDeepHole L; ⟨x, hx⟩

/-- The packing radius of a full lattice never exceeds its covering radius. -/
theorem packingRadius_le_coveringRadius :
    packingRadius (L : Set E) ≤ coveringRadius (L : Set E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : ((L : Set E) \ {0}) = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hx.right (Subsingleton.elim x 0)
    rw [packingRadius_submodule_eq, h0, image_empty, Real.sInf_empty, zero_div]
    exact coveringRadius_nonneg _
  · obtain ⟨u, hu⟩ := exists_norm_eq (E := E) zero_le_one
    have hy : ‖packingRadius (L : Set E) • u‖ = packingRadius (L : Set E) := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (packingRadius_nonneg _)]
    have hyV := closedBall_packingRadius_subset_voronoiCellSet (A := (L : Set E)) L.zero_mem
      (mem_closedBall_zero_iff.2 hy.le)
    rw [← hy, ← infDist_eq_norm_of_mem_voronoiCellSet_zero L hyV]
    exact infDist_le_coveringRadius (bddAbove_range_infDist_lattice L) _

/-- In a nontrivial finite-dimensional space, the covering radius of a full lattice is positive. -/
theorem coveringRadius_pos_of_nontrivial [Nontrivial E] : 0 < coveringRadius (L : Set E) :=
  (packingRadius_pos_of_nontrivial L).trans_le (packingRadius_le_coveringRadius L)
/-- The covering radius of a full lattice vanishes iff the ambient space is zero-dimensional. -/
theorem coveringRadius_eq_zero_iff : coveringRadius (L : Set E) = 0 ↔ Subsingleton E := by
  refine ⟨fun h ↦ by_contra fun hnt ↦ ?_, fun _ ↦ ?_⟩
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hnt
    exact (coveringRadius_pos_of_nontrivial L).ne' h
  · have h0 : (fun x : E ↦ infDist x (L : Set E)) = fun _ ↦ 0 :=
      funext fun x ↦ Subsingleton.elim x 0 ▸ infDist_zero_of_mem L.zero_mem
    rw [coveringRadius, h0, ciSup_const]

/-- In a one-dimensional space, the packing and covering radii of a full lattice coincide. -/
theorem packingRadius_eq_coveringRadius_of_finrank_eq_one (h1 : finrank ℝ E = 1) :
    packingRadius (L : Set E) = coveringRadius (L : Set E) := by
  have := ZLattice.module_free ℝ L; have := ZLattice.module_finite ℝ L
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hspan := Basis.ofZLatticeBasis_span ℝ L (Module.Free.chooseBasis ℤ L)
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 (by rw [← Module.finrank_eq_card_basis b, h1])
  have hvL : b i₀ ∈ L := (SetLike.ext_iff.1 hspan (b i₀)).1 (Submodule.subset_span ⟨i₀, rfl⟩)
  have hrepr (x : E) : x = b.repr x i₀ • b i₀ := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fintype.sum_eq_single i₀ (fun j hj ↦ absurd (hi₀ j) hj)]
  have hρ : ‖b i₀‖ / 2 ≤ packingRadius (L : Set E) := by
    rw [packingRadius_submodule_eq]
    refine div_le_div_of_nonneg_right (le_csInf (Set.Nonempty.image norm ⟨b i₀, hvL, b.ne_zero i₀⟩)
      fun _ ⟨w, ⟨hwL, hw0⟩, h⟩ ↦ ?_) zero_le_two
    obtain ⟨k, hk⟩ := (b.mem_span_iff_repr_mem ℤ w).1 ((SetLike.ext_iff.1 hspan w).2 hwL) i₀
    have hw : w = (k : ℝ) • b i₀ := by rw [hrepr w, ← hk]; rfl
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs fun hk0 ↦ hw0 (by simp [hw, hk0])
    rw [← h, hw, norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg (b i₀)]
  refine le_antisymm (packingRadius_le_coveringRadius L)
    (((coveringRadius_le_iff (bddAbove_range_infDist_lattice L)).2 fun x ↦
      (infDist_le_dist_of_mem (L.smul_mem (round (b.repr x i₀)) hvL)).trans (by
        set t : ℝ := b.repr x i₀
        rw [dist_eq_norm, hrepr x, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul,
          Real.norm_eq_abs]
        nlinarith [abs_sub_round t, norm_nonneg (b i₀)])).trans hρ)

end FullLattice

/-! ### Extreme points of the Voronoi cell in strictly convex spaces -/

section StrictConvexLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

private theorem mem_extremePoints_closedBall_of_norm_eq {r : ℝ} {x : E} (hx : ‖x‖ = r) :
    x ∈ extremePoints ℝ (closedBall (0 : E) r) := by
  refine mem_extremePoints_iff_left.2 ⟨mem_closedBall_zero_iff.2 hx.le, fun y hy z hz hseg ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
  · have hr0 : r = 0 := hx.symm.trans hx0.symm
    subst hr0; rw [closedBall_zero, mem_singleton_iff] at hy
    exact hy.trans (norm_eq_zero.1 hx0.symm).symm
  · refine by_contra fun hyx ↦ ?_
    have hyz : y ≠ z := by rintro rfl; rw [openSegment_same] at hseg; exact hyx hseg.symm
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hlt := strictConvex_closedBall ℝ (0 : E) r hy hz hyz ha hb hab
    rw [interior_closedBall (0 : E) (hx ▸ hxpos).ne', mem_ball_zero_iff] at hlt; exact hlt.ne hx

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Every deep hole in `voronoiCellSet (L : Set E) 0` is an extreme point of that cell. -/
theorem mem_extremePoints_voronoiCellSet_zero_of_isDeepHole {x : E}
    (hxV : x ∈ voronoiCellSet (L : Set E) 0) (hx : IsDeepHole (L : Set E) x) :
    x ∈ extremePoints ℝ (voronoiCellSet (L : Set E) 0) :=
  ⟨hxV, fun _ hy _ hz hseg ↦ (mem_extremePoints_closedBall_of_norm_eq
    ((infDist_eq_norm_of_mem_voronoiCellSet_zero L hxV).symm.trans hx)).right
    (voronoiCellSet_zero_subset_closedBall_coveringRadius L hy)
    (voronoiCellSet_zero_subset_closedBall_coveringRadius L hz) hseg⟩
/-- **Deep holes are Voronoi vertices.** Every deep hole of a full lattice translates into an
extreme point of the origin Voronoi cell. -/
theorem IsDeepHole.exists_sub_mem_extremePoints {x : E} (hx : IsDeepHole (L : Set E) x) :
    ∃ v ∈ L, x - v ∈ extremePoints ℝ (voronoiCellSet (L : Set E) 0) := by
  have hLc : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
  obtain ⟨v, hv, hxvV, hnorm⟩ := (isDeepHole_iff_exists_sub_mem_voronoiCellSet_zero L hLc x).1 hx
  exact ⟨v, hv, mem_extremePoints_voronoiCellSet_zero_of_isDeepHole L hxvV
    (by rw [isDeepHole_iff, infDist_eq_norm_of_mem_voronoiCellSet_zero L hxvV, hnorm])⟩
/-- The covering radius equals the supremum of norms of the extreme points of the Voronoi cell. -/
theorem coveringRadius_eq_sSup_norm_extremePoints :
    coveringRadius (L : Set E) = sSup (norm '' extremePoints ℝ (voronoiCellSet (L : Set E) 0)) := by
  obtain ⟨x₀, hx₀V, hx₀⟩ := exists_mem_voronoiCellSet_zero_isDeepHole L
  have hx₀E := mem_extremePoints_voronoiCellSet_zero_of_isDeepHole L hx₀V hx₀
  have hle : ∀ r ∈ norm '' extremePoints ℝ (voronoiCellSet (L : Set E) 0),
      r ≤ coveringRadius (L : Set E) := fun _ ⟨_, hyE, h⟩ ↦
    h ▸ mem_closedBall_zero_iff.1 (voronoiCellSet_zero_subset_closedBall_coveringRadius L hyE.left)
  exact le_antisymm (((infDist_eq_norm_of_mem_voronoiCellSet_zero L hx₀V).symm.trans hx₀) ▸
      le_csSup ⟨_, hle⟩ ⟨x₀, hx₀E, rfl⟩) (csSup_le ⟨‖x₀‖, x₀, hx₀E, rfl⟩ hle)

end StrictConvexLattice

/-! ### Polyhedrality, strict packing-covering gap, and covering density in inner product spaces -/

section InnerProductLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

private theorem finite_lattice_inter_closedBall (R : ℝ) :
    ((L : Set E) ∩ closedBall 0 R).Finite := by
  have := ZLattice.module_free ℝ L; have := ZLattice.module_finite ℝ L
  have h := ZSpan.setFinite_inter ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)
    (isBounded_closedBall (x := (0 : E)) (r := R))
  rwa [Basis.ofZLatticeBasis_span, inter_comm] at h

private theorem exists_mem_closedBall_inner_gt {x : E} (hxV : x ∉ voronoiCellSet (L : Set E) 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v ∈ (L : Set E) ∩ closedBall 0 (2 * coveringRadius (L : Set E) + δ),
      ‖v‖ ^ 2 / 2 < ⟪x, v⟫ := by
  set R := coveringRadius (L : Set E)
  set S : Set ℝ := Icc 0 1 ∩ {t : ℝ | t • x ∈ voronoiCellSet (L : Set E) 0}
  have hScl : IsClosed S :=
    isClosed_Icc.inter ((isClosed_voronoiCellSet (L : Set E) 0).preimage (by fun_prop))
  have hSbdd : BddAbove S := ⟨1, fun _ ht ↦ ht.left.right⟩
  have ht₀ : sSup S ∈ S := hScl.csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hSbdd
  have ht₀_lt : sSup S < 1 :=
    lt_of_le_of_ne ht₀.left.right fun h1 ↦ hxV (by simpa [h1] using ht₀.right)
  set ε := δ / (2 * (‖x‖ + 1)); set t := min 1 (sSup S + ε)
  have ht_gt : sSup S < t := lt_min ht₀_lt (by linarith [show 0 < ε by positivity])
  have ht_pos : 0 < t := ht₀.left.left.trans_lt ht_gt
  have ht_not : t • x ∉ voronoiCellSet (L : Set E) 0 := fun hmem ↦
    ht_gt.not_ge (le_csSup hSbdd ⟨⟨ht_pos.le, min_le_left _ _⟩, hmem⟩)
  rw [mem_voronoiCellSet] at ht_not; push Not at ht_not; obtain ⟨v, hvL, hvlt⟩ := ht_not
  have htx_norm : ‖t • x‖ ≤ R + δ / 2 := by
    have hR := mem_closedBall_zero_iff.1
      (voronoiCellSet_zero_subset_closedBall_coveringRadius L ht₀.right)
    have hmul : ε * ‖x‖ ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [norm_nonneg x]
    have hstep : ‖(t - sSup S) • x‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht_gt.le)]
      exact (mul_le_mul_of_nonneg_right
        (by linarith [min_le_right 1 (sSup S + ε)]) (norm_nonneg x)).trans hmul
    have htri := norm_add_le (sSup S • x) ((t - sSup S) • x)
    rw [← add_smul, add_sub_cancel] at htri; linarith
  have hv_ball : v ∈ closedBall (0 : E) (2 * R + δ) := by
    rw [mem_closedBall_zero_iff]; rw [dist_zero_right] at hvlt
    have htri : ‖v‖ ≤ dist (t • x) v + ‖t • x‖ := by
      simpa [dist_eq_norm, add_comm] using norm_sub_le (t • x) (t • x - v)
    linarith
  have hinner_gt : ‖v‖ ^ 2 / 2 < t * ⟪x, v⟫ := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_lt_norm_sub_iff_inner_sub_lt (c := 0)] at hvlt
    simp only [sub_zero, norm_zero, zero_sub, real_inner_smul_left] at hvlt
    rw [inner_neg_right] at hvlt; linarith
  refine ⟨v, ⟨hvL, hv_ball⟩, by_contra fun hle ↦ ?_⟩
  push Not at hle; nlinarith [min_le_left 1 (sSup S + ε), sq_nonneg ‖v‖]

/-- **Finite half-space description of the Voronoi cell.** The origin Voronoi cell is cut out by
the finitely many bisectors of lattice vectors of norm at most `2 * coveringRadius (L : Set E)`. -/
theorem voronoiCellSet_zero_eq_biInter_closedBall_two_mul :
    voronoiCellSet (L : Set E) 0 =
      ⋂ v ∈ (L : Set E) ∩ closedBall 0 (2 * coveringRadius (L : Set E)),
        {x | ⟪x, v⟫ ≤ ‖v‖ ^ 2 / 2} := by
  set R := coveringRadius (L : Set E)
  set A := ((L : Set E) ∩ closedBall 0 (2 * R + 1)) \ closedBall 0 (2 * R)
  have hδ : ∃ δ > 0, (L : Set E) ∩ closedBall 0 (2 * R + δ) ⊆
      (L : Set E) ∩ closedBall 0 (2 * R) := by
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · exact ⟨1, zero_lt_one, fun v hv ↦ ⟨hv.left, by_contra fun hnot ↦ hAe.subset ⟨hv, hnot⟩⟩⟩
    · obtain ⟨v₀, hv₀A, hv₀min⟩ :=
        Set.exists_min_image A norm (finite_lattice_inter_closedBall L (2 * R + 1)).sdiff hAne
      have hgt : 2 * R < ‖v₀‖ := not_le.1 (mem_closedBall_zero_iff.not.1 hv₀A.right)
      refine ⟨min 1 ((‖v₀‖ - 2 * R) / 2), lt_min zero_lt_one (by linarith),
        fun v hv ↦ ⟨hv.left, by_contra fun hnot ↦ ?_⟩⟩
      have hvr := mem_closedBall_zero_iff.1 hv.right
      have hvA : v ∈ A := ⟨⟨hv.left, mem_closedBall_zero_iff.2
        (hvr.trans (by linarith [min_le_left 1 ((‖v₀‖ - 2 * R) / 2)]))⟩, hnot⟩
      linarith [hv₀min v hvA, min_le_right 1 ((‖v₀‖ - 2 * R) / 2)]
  obtain ⟨δ, hδpos, hsub⟩ := hδ
  exact Subset.antisymm (fun x hx ↦ mem_iInter₂.2 fun v hv ↦
      by simpa using inner_sub_le_of_mem_voronoiCellSet hx hv.left)
    (fun x hx ↦ by_contra fun hxV ↦ let ⟨v, hv, hgt⟩ := exists_mem_closedBall_inner_gt L hxV hδpos
      hgt.not_ge (mem_iInter₂.1 hx v (hsub hv)))

/-- **Finiteness of Voronoi vertices.** The origin Voronoi cell has finitely many extreme points. -/
theorem finite_extremePoints_voronoiCellSet_zero :
    (extremePoints ℝ (voronoiCellSet (L : Set E) 0)).Finite := by
  set F : Set E := (L : Set E) ∩ closedBall 0 (2 * coveringRadius (L : Set E))
  have : Finite F := (finite_lattice_inter_closedBall L _).to_subtype
  let f : F → Module.Dual ℝ E := fun v ↦ (innerSL ℝ (-(v : E))).toLinearMap
  let c : F → ℝ := fun v ↦ -(‖(v : E)‖ ^ 2 / 2)
  have hpoly : voronoiCellSet (L : Set E) 0 = polyhedron f c := by
    rw [voronoiCellSet_zero_eq_biInter_closedBall_two_mul L]; ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_polyhedron, Subtype.forall, F, f, c,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_neg_left, real_inner_comm,
      neg_le_neg_iff]
  rw [hpoly]; exact finite_extremePoints_polyhedron

private theorem infinite_sphere_of_two_le_finrank (h2 : 2 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    (sphere (0 : E) r).Infinite := by
  let b := stdOrthonormalBasis ℝ E
  let e₀ : E := b ⟨0, by omega⟩; let e₁ : E := b ⟨1, by omega⟩
  have he₀ : ‖e₀‖ = 1 := b.orthonormal.left ⟨0, by omega⟩
  have he₁ : ‖e₁‖ = 1 := b.orthonormal.left ⟨1, by omega⟩
  have horth : ⟪e₀, e₁⟫ = 0 := b.orthonormal.right (by simp)
  let φ : ℝ → E := fun t ↦ (r / √(1 + t ^ 2)) • (e₀ + t • e₁)
  refine infinite_of_injective_forall_mem (f := φ) (fun s t hst ↦ ?_) (fun t ↦ ?_)
  · have hdiv (u : ℝ) : ⟪φ u, e₁⟫ / ⟪φ u, e₀⟫ = u := by
      have h0 : ⟪φ u, e₀⟫ = r / √(1 + u ^ 2) := by
        simp [φ, inner_add_left, real_inner_smul_left, he₀, real_inner_comm e₀ e₁, horth]
      have h1 : ⟪φ u, e₁⟫ = u * (r / √(1 + u ^ 2)) := by
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          he₁, horth]; ring
      rw [h1, h0, mul_div_cancel_right₀ _ (div_pos hr (Real.sqrt_pos.2 (by positivity))).ne']
    rw [← hdiv s, ← hdiv t, hst]
  · have hsq : ‖e₀ + t • e₁‖ ^ 2 = 1 + t ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, horth, he₀, he₁]
      ring_nf; rw [sq_abs]
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_sq (norm_nonneg _), hsq, div_mul_cancel₀ _ (Real.sqrt_pos.2 (by positivity)).ne']

/-- **Strict packing-covering gap in dimension at least two.** -/
theorem packingRadius_lt_coveringRadius_of_two_le_finrank (h2 : 2 ≤ finrank ℝ E) :
    packingRadius (L : Set E) < coveringRadius (L : Set E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  refine lt_of_le_of_ne (packingRadius_le_coveringRadius L) fun heq ↦ ?_
  have hball : voronoiCellSet (L : Set E) 0 = closedBall 0 (coveringRadius (L : Set E)) :=
    Subset.antisymm (voronoiCellSet_zero_subset_closedBall_coveringRadius L)
      (heq ▸ closedBall_packingRadius_subset_voronoiCellSet L.zero_mem)
  have hsph : sphere (0 : E) (coveringRadius (L : Set E)) ⊆
      extremePoints ℝ (voronoiCellSet (L : Set E) 0) :=
    hball ▸ fun _ hx ↦ mem_extremePoints_closedBall_of_norm_eq (mem_sphere_zero_iff_norm.1 hx)
  exact infinite_sphere_of_two_le_finrank h2 (coveringRadius_pos_of_nontrivial L)
    ((finite_extremePoints_voronoiCellSet_zero L).subset hsph)

/-- In positive dimension, a full lattice has equal packing and covering radii iff `finrank = 1`. -/
theorem packingRadius_eq_coveringRadius_iff [Nontrivial E] :
    packingRadius (L : Set E) = coveringRadius (L : Set E) ↔ finrank ℝ E = 1 := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, packingRadius_eq_coveringRadius_of_finrank_eq_one L⟩
  have hpos : 0 < finrank ℝ E := Module.finrank_pos
  exact (packingRadius_lt_coveringRadius_of_two_le_finrank L (by omega)).ne heq

section CoveringDensity

variable [MeasurableSpace E] [BorelSpace E]

/-- The **covering density** `Θ(L) = ω_n μ(L)^n / covolume(L)` of a lattice `L`. -/
def coveringDensity (L : Submodule ℤ E) : ℝ :=
  (unitBallVolume (finrank ℝ E)).toReal * coveringRadius (L : Set E) ^ finrank ℝ E /
    ZLattice.covolume L volume

/-- **Covering density is at least one.** Closed balls of radius `coveringRadius (L : Set E)` about
`L` cover every fundamental domain of `L`, forcing `1 ≤ coveringDensity L`. -/
theorem one_le_coveringDensity : 1 ≤ coveringDensity L := by
  have := ZLattice.module_free ℝ L; have := ZLattice.module_finite ℝ L
  let b := Module.Free.chooseBasis ℤ L
  have hF : IsAddFundamentalDomain L (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) volume :=
    ZLattice.isAddFundamentalDomain b volume
  have : MeasurableVAdd L E := inferInstanceAs (MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E volume :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E volume)
  have hcov : ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) ⊆
      ⋃ v : L, closedBall (v : E) (coveringRadius (L : Set E)) ∩
        ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := fun y hyF ↦ by
    obtain ⟨v, hvL, hyv⟩ := mem_iUnion₂.1 (biUnion_closedBall_coveringRadius
      L.toAddSubgroup.isClosed_of_discreteTopology ⟨0, L.zero_mem⟩
      (bddAbove_range_infDist_lattice L) ▸ mem_univ y)
    exact mem_iUnion.2 ⟨⟨v, hvL⟩, hyv, hyF⟩
  have hvol : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) ≤
      volume (closedBall (0 : E) (coveringRadius (L : Set E))) :=
    ((measure_mono hcov).trans (measure_iUnion_le _)).trans_eq <|
      (tsum_congr fun v ↦ congrArg (fun s ↦ volume (s ∩ _))
        (Set.ext fun y ↦ by simp [Submodule.vadd_def, dist_eq_norm])).trans
      (hF.measure_eq_tsum (closedBall (0 : E) (coveringRadius (L : Set E)))).symm
  have hFpos : 0 < ZLattice.covolume L volume := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF, measureReal_def]
    exact ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero _)
      (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hball := volume_closedBall_eq_unitBallVolume_mul (0 : E) (coveringRadius_nonneg (L : Set E))
  rw [coveringDensity, one_le_div hFpos,
    ZLattice.covolume_eq_measure_fundamentalDomain L volume hF, measureReal_def]
  simpa [hball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (coveringRadius_nonneg _)] using
    ENNReal.toReal_mono (hball ▸ unitBallVolume_mul_ofReal_pow_ne_top _ _) hvol

end CoveringDensity

end InnerProductLattice

/-! ### Concrete calculations and sharpness checks -/

section Examples

private theorem abs_sub_round_le_abs_sub_int (x : ℝ) (k : ℤ) : |x - round x| ≤ |x - k| := by
  rcases eq_or_ne k (round x) with rfl | hne
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ) - k| := by
      rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne.symm)
    have htri := abs_sub_abs_le_abs_sub ((round x : ℝ) - k) ((round x : ℝ) - x)
    rw [show (round x : ℝ) - k - ((round x : ℝ) - x) = x - k by ring,
      abs_sub_comm (round x : ℝ) x] at htri
    linarith [abs_sub_round x]
private theorem abs_sub_round_eq_half_iff (x : ℝ) :
    |x - round x| = 1 / 2 ↔ ∃ k : ℤ, x = (k : ℝ) + 1 / 2 := by
  refine ⟨fun h ↦ (eq_or_eq_neg_of_abs_eq h).elim (fun _ ↦ ⟨round x, by linarith⟩)
    (fun _ ↦ ⟨round x - 1, by push_cast; linarith⟩),
    fun ⟨k, hk⟩ ↦ le_antisymm (abs_sub_round _) ?_⟩
  subst hk; set m : ℤ := k - round ((k : ℝ) + 1 / 2)
  rw [show |(k : ℝ) + 1 / 2 - round ((k : ℝ) + 1 / 2)| = |(m : ℝ) + 1 / 2| by
    simp only [m, Int.cast_sub]; ring_nf]
  rcases le_or_gt 0 m with hm | hm
  · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith)]; linarith
private theorem abs_le_abs_sub_int_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) (k : ℤ) :
    |x| ≤ |x - k| := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have htri := abs_sub_abs_le_abs_sub (k : ℝ) x; rw [abs_sub_comm] at htri; linarith
private theorem sqrt_natCast_div_four (n : ℕ) : √((n : ℝ) / 4) = √n / 2 := by
  rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- The standard integer lattice `ℤ^n` inside `EuclideanSpace ℝ (Fin n)`. -/
def stdIntLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
instance (n : ℕ) : DiscreteTopology (stdIntLattice n) :=
  inferInstanceAs
    (DiscreteTopology (Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)))
instance (n : ℕ) : IsZLattice ℝ (stdIntLattice n) :=
  inferInstanceAs
    (IsZLattice ℝ (Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)))

/-- A point lies in `stdIntLattice n` iff its coordinates are integers. -/
theorem mem_stdIntLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stdIntLattice n ↔ ∀ i, ∃ k : ℤ, x.ofLp i = k := by
  rw [stdIntLattice, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, mem_range,
    algebraMap_int_eq, eq_intCast]
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦ eq_comm

private theorem infDist_stdIntLattice {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    infDist x (stdIntLattice n : Set (EuclideanSpace ℝ (Fin n))) =
      √(∑ i : Fin n, (x.ofLp i - round (x.ofLp i)) ^ 2) := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (round (x.ofLp i) : ℝ)
  refine le_antisymm
    ((by simp [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs, v] :
      dist x v = √(∑ i : Fin n, (x.ofLp i - round (x.ofLp i)) ^ 2)) ▸
      infDist_le_dist_of_mem (mem_stdIntLattice_iff.2 fun i ↦ ⟨round (x.ofLp i), rfl⟩))
    ((le_infDist ⟨0, (stdIntLattice n).zero_mem⟩).2 fun w hw ↦ ?_)
  obtain ⟨k, hk⟩ := Classical.axiomOfChoice (mem_stdIntLattice_iff.1 hw)
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.dist_eq, hk i, ← sq_abs (x.ofLp i - round (x.ofLp i))]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round_le_abs_sub_int (x.ofLp i) (k i)) 2

/-- The origin Voronoi cell of `ℤ^n ⊆ ℝ^n` is the closed cube `[-1/2, 1/2]^n`. -/
theorem voronoiCellSet_stdIntLattice_zero (n : ℕ) :
    voronoiCellSet (stdIntLattice n : Set (EuclideanSpace ℝ (Fin n))) 0 =
      {x | ∀ i, |x.ofLp i| ≤ 1 / 2} := by
  ext x
  rw [mem_voronoiCellSet_iff_le_infDist ⟨0, (stdIntLattice n).zero_mem⟩, dist_zero_right,
    infDist_stdIntLattice, EuclideanSpace.norm_eq, mem_ofPred_eq,
    Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hle (i : Fin n) : (x.ofLp i - round (x.ofLp i)) ^ 2 ≤ ‖x.ofLp i‖ ^ 2 := by
    rw [Real.norm_eq_abs, ← sq_abs (x.ofLp i - round (x.ofLp i))]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa using abs_sub_round_le_abs_sub_int (x.ofLp i) 0) 2
  refine ⟨fun h i ↦ ?_, fun hx ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
  · have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).1
      (le_antisymm (Finset.sum_le_sum fun j _ ↦ hle j) h) i (Finset.mem_univ i)
    rw [Real.norm_eq_abs, sq_eq_sq_iff_abs_eq_abs, abs_abs] at heq
    exact heq ▸ abs_sub_round (x.ofLp i)
  · rw [Real.norm_eq_abs, ← sq_abs (x.ofLp i - round (x.ofLp i))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_sub_int_of_le_half (hx i) _) 2

/-- The covering radius of `ℤ^n` is `√n / 2`. -/
theorem coveringRadius_stdIntLattice (n : ℕ) :
    coveringRadius (stdIntLattice n : Set (EuclideanSpace ℝ (Fin n))) = √n / 2 := by
  refine le_antisymm
    ((coveringRadius_le_iff (bddAbove_range_infDist_lattice (stdIntLattice n))).2 fun x ↦ ?_) ?_
  · rw [infDist_stdIntLattice, ← sqrt_natCast_div_four]
    have hsum : ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 = (n : ℝ) / 4 := by simp; ring
    exact Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) 2).trans_eq hsum)
  · let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    have hp : infDist p (stdIntLattice n : Set (EuclideanSpace ℝ (Fin n))) = √n / 2 := by
      rw [infDist_stdIntLattice, ← sqrt_natCast_div_four]; congr 1
      have hhalf : (1 / 2 - (round (1 / 2 : ℝ) : ℝ)) ^ 2 = 1 / 4 := by
        rw [← sq_abs, (abs_sub_round_eq_half_iff (1 / 2)).2 ⟨0, by norm_num⟩]; norm_num
      simp only [p, hhalf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hp ▸ infDist_le_coveringRadius (bddAbove_range_infDist_lattice (stdIntLattice n)) p

/-- The deep holes of `ℤ^n` are precisely `(1/2, …, 1/2) + ℤ^n`. -/
theorem isDeepHole_stdIntLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    IsDeepHole (stdIntLattice n : Set (EuclideanSpace ℝ (Fin n))) x ↔
      ∀ i, ∃ k : ℤ, x.ofLp i = (k : ℝ) + 1 / 2 := by
  have hle (i : Fin n) : (x.ofLp i - round (x.ofLp i)) ^ 2 ≤ (1 / 4 : ℝ) := by
    rw [← sq_abs]; nlinarith [abs_sub_round (x.ofLp i), abs_nonneg (x.ofLp i - round (x.ofLp i))]
  rw [isDeepHole_iff, infDist_stdIntLattice, coveringRadius_stdIntLattice, ← sqrt_natCast_div_four,
    Real.sqrt_inj (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity),
    show (n : ℝ) / 4 = ∑ _i : Fin n, (1 / 4 : ℝ) by simp; ring,
    Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, true_imp_iff, ← abs_sub_round_eq_half_iff]
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_eq_sq_iff_abs_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- In dimension zero, `stdIntLattice 0` has covering radius `0` and unique deep hole `0`. -/
theorem coveringRadius_stdIntLattice_zero :
    coveringRadius (stdIntLattice 0 : Set (EuclideanSpace ℝ (Fin 0))) = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 0),
        IsDeepHole (stdIntLattice 0 : Set (EuclideanSpace ℝ (Fin 0))) x ↔ x = 0 :=
  ⟨by simp [coveringRadius_stdIntLattice],
    fun x ↦ by simp [isDeepHole_stdIntLattice_iff, Subsingleton.elim x 0]⟩
/-- In dimension two, the covering density of `ℤ²` is `π / 2`. -/
theorem coveringDensity_stdIntLattice_two : coveringDensity (stdIntLattice 2) = Real.pi / 2 := by
  rw [coveringDensity, finrank_euclideanSpace_fin, coveringRadius_stdIntLattice, unitBallVolume_two,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  have hcov : ZLattice.covolume (stdIntLattice 2) volume = 1 := by
    have hF := ZSpan.isAddFundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis volume
    rw [stdIntLattice, ZLattice.covolume_eq_measure_fundamentalDomain _ volume hF, measureReal_def,
      measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    simp [(EuclideanSpace.basisFun (Fin 2) ℝ).volume_parallelepiped]
  rw [hcov, div_one, div_pow]; norm_num [Real.sq_sqrt zero_le_two]; ring

private theorem span_singleton_real_eq_smul (a : ℝ) :
    (Submodule.span ℤ ({a} : Set ℝ) : Set ℝ) = a • range ((↑) : ℤ → ℝ) := by
  ext y; simp only [SetLike.mem_coe, Submodule.mem_span_singleton, zsmul_eq_mul, mem_smul_set,
    mem_range, smul_eq_mul]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, ⟨k, rfl⟩, by linarith⟩, fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, by linarith⟩⟩
private theorem infDist_and_coveringRadius_range_intCast (x : ℝ) :
    infDist x (range ((↑) : ℤ → ℝ)) = |x - round x| ∧
      coveringRadius (range ((↑) : ℤ → ℝ)) = 1 / 2 := by
  have hinf (y : ℝ) : infDist y (range ((↑) : ℤ → ℝ)) = |y - round y| := by
    refine le_antisymm ?_ ((le_infDist (Set.range_nonempty _)).2 fun _ ⟨k, hk⟩ ↦
      hk ▸ (Real.dist_eq y k).symm ▸ abs_sub_round_le_abs_sub_int y k)
    have h := infDist_le_dist_of_mem (x := y) (s := range ((↑) : ℤ → ℝ)) (mem_range_self (round y))
    rwa [Real.dist_eq] at h
  have hbdd : BddAbove (range fun y : ℝ ↦ infDist y (range ((↑) : ℤ → ℝ))) :=
    ⟨1 / 2, by rintro _ ⟨y, rfl⟩; dsimp only; rw [hinf y]; exact abs_sub_round y⟩
  refine ⟨hinf x,
    le_antisymm ((coveringRadius_le_iff hbdd).2 fun y ↦ (hinf y).le.trans (abs_sub_round y)) ?_⟩
  have h := infDist_le_coveringRadius hbdd (1 / 2 : ℝ)
  rwa [hinf, (abs_sub_round_eq_half_iff (1 / 2)).2 ⟨0, by norm_num⟩] at h

/-- The scaled lattice `a ℤ` (`a > 0`) in `ℝ` has covering radius `a / 2`. -/
theorem coveringRadius_span_singleton_real {a : ℝ} (ha : 0 < a) :
    coveringRadius (Submodule.span ℤ ({a} : Set ℝ) : Set ℝ) = a / 2 := by
  rw [span_singleton_real_eq_smul, coveringRadius_pos_smul ha,
    (infDist_and_coveringRadius_range_intCast 0).right]; ring
/-- The deep holes of `a ℤ` (`a > 0`) in `ℝ` are the points `(k + 1/2) a`. -/
theorem isDeepHole_span_singleton_real_iff {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IsDeepHole (Submodule.span ℤ ({a} : Set ℝ) : Set ℝ) x ↔ ∃ k : ℤ, x = (k : ℝ) * a + a / 2 := by
  have hx : x = a • (a⁻¹ * x) := by rw [smul_eq_mul, mul_inv_cancel_left₀ ha.ne']
  rw [span_singleton_real_eq_smul, hx, isDeepHole_pos_smul ha, isDeepHole_iff,
    (infDist_and_coveringRadius_range_intCast (a⁻¹ * x)).left,
    (infDist_and_coveringRadius_range_intCast 0).right, abs_sub_round_eq_half_iff]
  refine exists_congr fun k ↦ ?_
  constructor <;> intro h <;>
    simp only [smul_eq_mul] at h ⊢ <;> field_simp [ha.ne'] at h ⊢ <;> linarith

/-! ### Sharpness examples (necessity of hypotheses) -/

/-- **Sharpness of `IsZLattice`.** The rank-1 subgroup `ℤ × {0}` in `ℝ²` has unbounded
`infDist (0, t) L = |t|`, non-compact origin Voronoi cell, and `coveringRadius < infDist (0, 1)`. -/
example :
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ {!₂[(1 : ℝ), 0]}
    ¬ BddAbove (range fun x : EuclideanSpace ℝ (Fin 2) ↦
        infDist x (L : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ IsCompact (voronoiCellSet (L : Set (EuclideanSpace ℝ (Fin 2))) 0) ∧
      coveringRadius (L : Set (EuclideanSpace ℝ (Fin 2))) <
        infDist (!₂[(0 : ℝ), 1]) (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro L
  have hnorm (t : ℝ) : ‖(!₂[(0 : ℝ), t] : EuclideanSpace ℝ (Fin 2))‖ = |t| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hdist (t : ℝ) : infDist (!₂[(0 : ℝ), t]) (L : Set (EuclideanSpace ℝ (Fin 2))) = |t| := by
    refine le_antisymm (by
        have h0 := infDist_le_dist_of_mem (x := !₂[(0 : ℝ), t]) (s := (L : Set _)) L.zero_mem
        rwa [dist_zero_right, hnorm] at h0)
      ((le_infDist ⟨0, L.zero_mem⟩).2 fun v hv ↦ ?_)
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_zero, sub_zero, sq_abs]
    exact (Real.sqrt_sq_eq_abs t).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((k : ℝ) * 1)]))
  have hunbdd : ¬ BddAbove (range fun x : EuclideanSpace ℝ (Fin 2) ↦
      infDist x (L : Set (EuclideanSpace ℝ (Fin 2)))) := fun ⟨M, hM⟩ ↦ by
    have h := hM ⟨!₂[(0 : ℝ), |M| + 1], rfl⟩
    dsimp only at h; rw [hdist, abs_of_pos (by positivity)] at h; linarith [le_abs_self M]
  refine ⟨hunbdd, fun hcomp ↦ ?_, by
    rw [coveringRadius_eq_sSup, Real.sSup_of_not_bddAbove hunbdd, hdist]; norm_num⟩
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  have hle := mem_closedBall_zero_iff.1 (hR (show !₂[(0 : ℝ), |R| + 1] ∈
    voronoiCellSet (L : Set (EuclideanSpace ℝ (Fin 2))) 0 by
      rw [mem_voronoiCellSet_iff_le_infDist ⟨0, L.zero_mem⟩, dist_zero_right, hnorm, hdist]))
  rw [hnorm, abs_of_pos (by positivity)] at hle; linarith [le_abs_self R]

/-- **Sharpness of `StrictConvexSpace`.** In `(Fin 2 → ℝ)` with the sup norm, the full lattice `ℤ²`
has covering radius `1/2`, and `(1/2, 0)` is a deep hole in the origin Voronoi cell that is not an
extreme point of that cell. -/
example :
    let L : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (range (Pi.basisFun ℝ (Fin 2)))
    let p : Fin 2 → ℝ := ![1 / 2, 0]
    p ∈ voronoiCellSet (L : Set (Fin 2 → ℝ)) 0 ∧
      IsDeepHole (L : Set (Fin 2 → ℝ)) p ∧
      p ∉ extremePoints ℝ (voronoiCellSet (L : Set (Fin 2 → ℝ)) 0) := by
  intro L p
  have hV (x : Fin 2 → ℝ) (hx : ∀ i, |x i| ≤ 1 / 2) : x ∈ voronoiCellSet (L : Set _) 0 := by
    rw [mem_voronoiCellSet]; intro w hw
    obtain ⟨k, hk⟩ := Classical.axiomOfChoice (show ∀ i, ∃ k : ℤ, w i = k by
      simpa [eq_comm] using ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ w).1 hw)
    rw [dist_zero_right, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
    exact (abs_le_abs_sub_int_of_le_half (hx i) (k i)).trans
      (by simpa [Pi.sub_apply, hk i] using norm_le_pi_norm (x - w) i)
  have hpV : p ∈ voronoiCellSet (L : Set _) 0 := hV p fun i ↦ by fin_cases i <;> norm_num [p]
  have hpnorm : ‖p‖ = 1 / 2 := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by fin_cases i <;> norm_num [p])
    (by simpa [p] using norm_le_pi_norm p 0)
  have hcov : coveringRadius (L : Set (Fin 2 → ℝ)) = 1 / 2 :=
    le_antisymm ((coveringRadius_le_iff (bddAbove_range_infDist_lattice L)).2 fun x ↦
      (infDist_le_dist_of_mem (((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ
        (fun i ↦ (round (x i) : ℝ))).2 fun i ↦ ⟨round (x i), by simp⟩)).trans (by
          rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
          exact fun i ↦ by simpa using abs_sub_round (x i)))
      (by rw [← hpnorm, ← infDist_eq_norm_of_mem_voronoiCellSet_zero L hpV]
          exact infDist_le_coveringRadius (bddAbove_range_infDist_lattice L) p)
  refine ⟨hpV, by rw [isDeepHole_iff, infDist_eq_norm_of_mem_voronoiCellSet_zero L hpV,
      hpnorm, hcov], fun hE ↦ ?_⟩
  let y : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let z : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
  have h1 := congrFun (hE.right (hV y fun i ↦ by fin_cases i <;> norm_num [y])
    (hV z fun i ↦ by fin_cases i <;> norm_num [z])
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext i; fin_cases i <;> norm_num [p, y, z]⟩) 1
  norm_num [p, y] at h1

/-- **Sharpness of `Nontrivial E` and `2 ≤ finrank ℝ E`.** Both `stdIntLattice 0` and
`stdIntLattice 1` have equal packing and covering radii (`0` and `1/2`, respectively). -/
example :
    packingRadius (stdIntLattice 0 : Set (EuclideanSpace ℝ (Fin 0))) =
      coveringRadius (stdIntLattice 0 : Set (EuclideanSpace ℝ (Fin 0))) ∧
    packingRadius (stdIntLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) =
      coveringRadius (stdIntLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨?_, packingRadius_eq_coveringRadius_of_finrank_eq_one (stdIntLattice 1) (by simp)⟩
  rw [coveringRadius_stdIntLattice_zero.left]
  exact le_antisymm ((packingRadius_le_coveringRadius (stdIntLattice 0)).trans_eq
    coveringRadius_stdIntLattice_zero.left) (packingRadius_nonneg _)

end Examples

end TauCeti
