/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.SignCell.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.Sign
import TauCeti.Topology.Algebra.Affine.Span
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Sign cells of infinite and of locally finite affine families

For any family `g` of continuous affine functions on a real topological vector space, the connected
component of a point `x` in the set where no `g i` vanishes is the sign cell of `x`, the set of
points at which every `g i` has the same sign as at `x`
(`TauCeti.Convex.connectedComponentIn_setOf_forall_ne_zero`).

If the zero sets of the `g i` form a locally finite family, and the space is locally connected, as
every real topological vector space is, then the sign cells form a locally finite family
(`TauCeti.Convex.locallyFinite_signCell`) and the sign cells with no zero sign are open
(`TauCeti.Convex.isOpen_signCell_of_locallyFinite`). If the zero sets are locally finite, then the
set where no `g i` vanishes is open (`TauCeti.Convex.isOpen_setOf_forall_ne_zero`); in a real
topological vector space it is also dense, provided that no `g i` vanishes identically
(`TauCeti.Convex.dense_setOf_forall_ne_zero`).
-/

public section

open Set Topology

namespace TauCeti.Convex

section Component

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V] {g : ι → V →ᴬ[ℝ] ℝ}

/-- The connected component of `x` in the set where no function of the affine family `g` vanishes
is the set of points at which every function of the family has the same sign as at `x`. -/
theorem connectedComponentIn_setOf_forall_ne_zero {x : V} (hx : ∀ i, g i x ≠ 0) :
    connectedComponentIn {y | ∀ i, g i y ≠ 0} x = signCell g fun i ↦ SignType.sign (g i x) := by
  refine Subset.antisymm (fun y hy ↦ mem_signCell.2 fun i ↦ ?_) ?_
  · exact isPreconnected_connectedComponentIn.sign_eq_of_continuousOn (g i).continuous.continuousOn
      (fun z hz ↦ mem_ofPred.1
        (connectedComponentIn_subset {y | ∀ i, g i y ≠ 0} x hz) i) hy (mem_connectedComponentIn hx)
  · refine (convex_signCell g _).isPreconnected.subset_connectedComponentIn
      (mem_signCell_sign g x) fun z hz i ↦ ?_
    rw [← sign_ne_zero, mem_signCell.1 hz i]
    exact sign_ne_zero.2 (hx i)

end Component

section LocallyFinite

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {g : ι → V →ᴬ[ℝ] ℝ}

/-- The sign cells of an affine family with locally finite zero sets form a locally finite
family. -/
theorem locallyFinite_signCell [LocallyConnectedSpace V]
    (hg : LocallyFinite fun i ↦ {x | g i x = 0}) : LocallyFinite (signCell g) := by
  intro x
  obtain ⟨U, hU, hUfin⟩ := hg x
  obtain ⟨W, hW, hWc, hWU⟩ := locallyConnectedSpace_iff_connected_subsets.1 inferInstance x U hU
  refine ⟨W, hW, ?_⟩
  -- On the connected set `W` the sign of `g i` is constant unless `g i` is one of the finitely many
  -- functions with a zero in `U`; the signs of these finitely many functions determine the cell.
  set I := {i | ({x | g i x = 0} ∩ U).Nonempty}
  have : Finite I := hUfin.to_subtype
  refine Finite.of_injOn (f := fun (σ : ι → SignType) (i : I) ↦ σ i) (mapsTo_univ _ _) ?_
    finite_univ
  rintro σ ⟨y, hy, hyW⟩ τ ⟨z, hz, hzW⟩ hστ
  funext i
  by_cases hi : i ∈ I
  · exact congrFun hστ ⟨i, hi⟩
  · rw [← mem_signCell.1 hy i, ← mem_signCell.1 hz i]
    exact hWc.sign_eq_of_continuousOn (g i).continuous.continuousOn
      (fun w hw h0 ↦ hi ⟨w, h0, hWU hw⟩) hyW hzW

/-- The set where no function of an affine family vanishes is the complement of the union of the
zero sets. -/
private theorem setOf_forall_ne_zero_eq_compl :
    {x | ∀ i, g i x ≠ 0} = (⋃ i, {x | g i x = 0})ᶜ := by
  ext x
  simp

/-- If the zero sets of an affine family are locally finite, then the set where no function of the
family vanishes is open. -/
theorem isOpen_setOf_forall_ne_zero (hg : LocallyFinite fun i ↦ {x | g i x = 0}) :
    IsOpen {x | ∀ i, g i x ≠ 0} := by
  rw [setOf_forall_ne_zero_eq_compl, isOpen_compl_iff]
  exact hg.isClosed_iUnion fun i ↦ isClosed_eq (g i).continuous continuous_const

/-- A sign cell with no zero sign of an affine family with locally finite zero sets is open. -/
theorem isOpen_signCell_of_locallyFinite [LocallyConnectedSpace V]
    (hg : LocallyFinite fun i ↦ {x | g i x = 0}) {σ : ι → SignType} (hσ : ∀ i, σ i ≠ 0) :
    IsOpen (signCell g σ) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have hx0 : ∀ i, g i x ≠ 0 := fun i ↦ sign_ne_zero.1 (mem_signCell.1 hx i ▸ hσ i)
  -- A connected neighbourhood of `x` on which no function vanishes lies in the cell.
  obtain ⟨W, hW, hWc, hWU⟩ := locallyConnectedSpace_iff_connected_subsets.1 inferInstance x _
    ((isOpen_setOf_forall_ne_zero hg).mem_nhds hx0)
  refine Filter.mem_of_superset hW fun y hy ↦ mem_signCell.2 fun i ↦ ?_
  rw [← mem_signCell.1 hx i]
  exact hWc.sign_eq_of_continuousOn (g i).continuous.continuousOn (fun z hz ↦ hWU hz i) hy
    (mem_of_mem_nhds hW)

/-- If the zero sets of an affine family are locally finite and no function of the family vanishes
identically, then the set where no function of the family vanishes is dense. -/
theorem dense_setOf_forall_ne_zero [ContinuousAdd V] [ContinuousSMul ℝ V]
    (hg : LocallyFinite fun i ↦ {x | g i x = 0}) (hne : ∀ i, ∃ x, g i x ≠ 0) :
    Dense {x | ∀ i, g i x ≠ 0} := by
  have : ContinuousNeg V := .of_continuousConstSMul ℝ V
  have : IsTopologicalAddGroup V := ⟨⟩
  have hcl (i : ι) : IsClosed {x | g i x = 0} := isClosed_eq (g i).continuous continuous_const
  rw [setOf_forall_ne_zero_eq_compl, ← interior_eq_empty_iff_dense_compl,
    ← (hg.isClosed_iUnion hcl).isNowhereDense_iff]
  refine hg.isNowhereDense_iUnion fun i ↦ (hcl i).isNowhereDense_iff.2 ?_
  obtain ⟨a, ha⟩ := hne i
  -- The zero set of `g i` is a proper affine subspace.
  have hS := ((AffineSubspace.mk' (0 : ℝ) ⊥).comap (g i).toAffineMap).interior_eq_empty_of_ne_top
    fun h ↦ ha (by simpa using h.ge (AffineSubspace.mem_top ℝ V a))
  simpa [Set.preimage] using hS

end LocallyFinite

end TauCeti.Convex
