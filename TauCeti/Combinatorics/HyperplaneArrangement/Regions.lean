/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Combinatorics.HyperplaneArrangement.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Sign
import TauCeti.Analysis.Convex.Polyhedron.SignCell.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Regions of a real hyperplane arrangement

The regions of a hyperplane arrangement in `d → ℝ` are the connected components of its complement.
Two points of the complement lie in the same region exactly when they lie on the same side of every
hyperplane, so a region is determined by the signs of the linear forms `a i ⬝ᵥ x - c i` on it.
The regions are nonempty, convex and pairwise disjoint, and they cover the complement; they are open
when the arrangement is finite.

## Main definitions

* `TauCeti.Arrangement.regions`: the set of regions of a real arrangement.

## Main results

* `TauCeti.Arrangement.eq_connectedComponentIn_of_mem_regions`: a region is the component of each of
  its points.
* `TauCeti.Arrangement.sUnion_regions`, `TauCeti.Arrangement.pairwiseDisjoint_regions`: the regions
  partition the complement.
* `TauCeti.Arrangement.isOpen_of_mem_regions`, `TauCeti.Arrangement.convex_of_mem_regions`: the
  regions of a finite arrangement are open, and the regions of every arrangement are convex.
* `TauCeti.Arrangement.mem_connectedComponentIn_complement_iff`: the region of a point `x` of the
  complement consists of the points on the same side as `x` of every hyperplane.
* `TauCeti.Arrangement.regions_delete_of_hyperplane_eq`: deleting a repeated hyperplane keeps the
  regions.
* `TauCeti.Arrangement.inter_span_normal_nonempty_of_mem_regions`: every region meets the span of
  the normals.

## References

* R. P. Stanley, *An introduction to hyperplane arrangements*, in *Geometric combinatorics*,
  IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, §1.1.
-/

public section

namespace TauCeti.Arrangement

/-- The complement of a finite arrangement is open. -/
theorem isOpen_complement {K ι d : Type*} [Semiring K] [TopologicalSpace K]
    [IsTopologicalSemiring K] [T1Space K] [Finite ι] [Fintype d] (A : Arrangement K ι d) :
    IsOpen A.complement := by
  rw [complement_eq_compl_iUnion, isOpen_compl_iff]
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  have h : A.hyperplane i = {x | A.normal i ⬝ᵥ x = A.offset i} := Set.ext fun _ ↦ mem_hyperplane
  exact h ▸ isClosed_singleton.preimage (f := fun x ↦ A.normal i ⬝ᵥ x) (by fun_prop)

variable {ι d : Type*} [Fintype d] (A : Arrangement ℝ ι d)

/-- The regions of a real arrangement: the connected components of its complement. -/
noncomputable def regions : Set (Set (d → ℝ)) :=
  connectedComponentIn A.complement '' A.complement

variable {A}

@[simp]
theorem mem_regions_iff {R : Set (d → ℝ)} :
    R ∈ A.regions ↔ ∃ x ∈ A.complement, connectedComponentIn A.complement x = R :=
  Iff.rfl

/-- The component of a point of the complement is a region. -/
theorem connectedComponentIn_mem_regions {x : d → ℝ} (hx : x ∈ A.complement) :
    connectedComponentIn A.complement x ∈ A.regions :=
  Set.mem_image_of_mem _ hx

/-- A region is contained in the complement. -/
theorem subset_complement_of_mem_regions {R : Set (d → ℝ)} (hR : R ∈ A.regions) :
    R ⊆ A.complement := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_subset _ _

/-- A region is nonempty. -/
theorem nonempty_of_mem_regions {R : Set (d → ℝ)} (hR : R ∈ A.regions) : R.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact connectedComponentIn_nonempty_iff.2 hx

/-- A region is the component of each of its points. -/
theorem eq_connectedComponentIn_of_mem_regions {R : Set (d → ℝ)} {x : d → ℝ}
    (hR : R ∈ A.regions) (hx : x ∈ R) : R = connectedComponentIn A.complement x := by
  obtain ⟨y, -, rfl⟩ := hR
  exact connectedComponentIn_eq hx

/-- A region is connected. -/
theorem isConnected_of_mem_regions {R : Set (d → ℝ)} (hR : R ∈ A.regions) : IsConnected R := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact isConnected_connectedComponentIn_iff.2 hx

/-- The regions of a finite arrangement are open. -/
theorem isOpen_of_mem_regions [Finite ι] {R : Set (d → ℝ)} (hR : R ∈ A.regions) : IsOpen R := by
  obtain ⟨x, -, rfl⟩ := hR
  exact A.isOpen_complement.connectedComponentIn

variable (A) in
/-- The regions cover the complement. -/
@[simp]
theorem sUnion_regions : ⋃₀ A.regions = A.complement :=
  (Set.sUnion_subset fun _ ↦ subset_complement_of_mem_regions).antisymm fun _ hx ↦
    Set.mem_sUnion_of_mem (mem_connectedComponentIn hx) (connectedComponentIn_mem_regions hx)

variable (A) in
/-- Distinct regions are disjoint. -/
theorem pairwiseDisjoint_regions : A.regions.PairwiseDisjoint id := fun _ hR _ hS hne ↦
  Set.disjoint_left.2 fun _ hxR hxS ↦ hne <|
    (eq_connectedComponentIn_of_mem_regions hR hxR).trans
      (eq_connectedComponentIn_of_mem_regions hS hxS).symm

/-- A region of `A` is contained in a region of the deletion `A ∖ i₀`. -/
theorem exists_mem_regions_delete_subset (i₀ : ι) {R : Set (d → ℝ)} (hR : R ∈ A.regions) :
    ∃ S ∈ (A.delete i₀).regions, R ⊆ S := by
  obtain ⟨x, hx, rfl⟩ := hR
  have h : A.complement ⊆ (A.delete i₀).complement :=
    (A.complement_eq_complement_delete_inter i₀).trans_subset Set.inter_subset_left
  exact ⟨_, connectedComponentIn_mem_regions (h hx), connectedComponentIn_mono x h⟩

variable (A) in
/-- Deleting a hyperplane that another index repeats does not change the regions. -/
theorem regions_delete_of_hyperplane_eq {i₀ i : ι} (hi : i ≠ i₀)
    (h : A.hyperplane i = A.hyperplane i₀) : (A.delete i₀).regions = A.regions := by
  ext R
  simp only [mem_regions_iff, A.complement_delete_of_hyperplane_subset hi h.ge]

variable (A) in
/-- The affine form `x ↦ a i ⬝ᵥ x - c i` of the `i`-th hyperplane. -/
private noncomputable def affineForm (i : ι) : (d → ℝ) →ᴬ[ℝ] ℝ :=
  (dotProductCLM (A.normal i)).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (A.offset i)

private theorem affineForm_apply (i : ι) (x : d → ℝ) :
    A.affineForm i x = A.normal i ⬝ᵥ x - A.offset i := by
  simp [affineForm]

/-- **Regions by signs.** The region of a point `x` of the complement of a real arrangement consists
of the points on the same side as `x` of every hyperplane. -/
theorem mem_connectedComponentIn_complement_iff {x y : d → ℝ} (hx : x ∈ A.complement) :
    y ∈ connectedComponentIn A.complement x ↔
      ∀ i, SignType.sign (A.normal i ⬝ᵥ y - A.offset i) =
        SignType.sign (A.normal i ⬝ᵥ x - A.offset i) := by
  constructor
  · intro hy i
    exact isPreconnected_connectedComponentIn.sign_eq_of_continuousOn
      (f := fun z ↦ A.normal i ⬝ᵥ z - A.offset i) (by fun_prop)
      (fun z hz ↦ sub_ne_zero.2 (mem_complement.1 (connectedComponentIn_subset _ _ hz) i))
      hy (mem_connectedComponentIn hx)
  · -- The points on the same side as `x` of every hyperplane form a sign cell, which is convex.
    intro h
    refine (Convex.convex_signCell A.affineForm _).isPreconnected.subset_connectedComponentIn
      (Convex.mem_signCell_sign _ x) (fun z hz ↦ mem_complement.2 fun i ↦ ?_)
      (Convex.mem_signCell.2 fun i ↦ by simpa only [affineForm_apply] using h i)
    rw [← sub_ne_zero, ← affineForm_apply, ← sign_ne_zero, Convex.mem_signCell.1 hz i,
      sign_ne_zero, affineForm_apply]
    exact sub_ne_zero.2 (mem_complement.1 hx i)

/-- A region meets the span of the normals. -/
theorem inter_span_normal_nonempty_of_mem_regions {R : Set (d → ℝ)} (hR : R ∈ A.regions) :
    (R ∩ (Submodule.span ℝ (Set.range A.normal) : Set (d → ℝ))).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  obtain ⟨w, hw, hwx⟩ := TauCeti.exists_mem_span_range_forall_dotProduct_eq A.normal x
  exact ⟨w, (mem_connectedComponentIn_complement_iff hx).2 fun i ↦ by rw [hwx i], hw⟩

/-- A region is convex. -/
theorem convex_of_mem_regions {R : Set (d → ℝ)} (hR : R ∈ A.regions) : Convex ℝ R := by
  obtain ⟨x, hx, rfl⟩ := hR
  convert Convex.convex_signCell A.affineForm fun i ↦ SignType.sign (A.affineForm i x) using 1
  ext y
  simp only [mem_connectedComponentIn_complement_iff hx, Convex.mem_signCell, affineForm_apply]

end TauCeti.Arrangement
