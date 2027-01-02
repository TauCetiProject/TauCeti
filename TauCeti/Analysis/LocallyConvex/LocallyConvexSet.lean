/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Locally convex subsets

A subset `s` of a topological vector space is *locally convex* when every point of `s` has a convex
neighbourhood in `s` (`TauCeti.IsLocallyConvexSet`). Convex sets are locally convex, and so are
open sets when the ambient space is locally convex. Together with the condition
`s ⊆ closure (interior s)` of dense interior, this describes the domains on which
Glöckner and Neeb develop the calculus of Michal and Bastiani: they include the open sets and the
convex sets with nonempty interior, such as closed half-spaces, boxes and simplices.

The definition and its permanence properties are stated over any partially ordered semiring `𝕜`,
as Mathlib's `LocallyConvexSpace` is. For `𝕜 = ℝ` or `ℂ` use the order of
`open scoped ComplexOrder`, whose nonnegative elements are the nonnegative reals; then convexity
over `𝕜` is convexity over `ℝ` (`convex_RCLike_iff_convex_real`). Statements about open sets assume
`LocallyConvexSpace 𝕜 E`; a space with `PolynormableSpace 𝕜 E` has this property by
`PolynormableSpace.toLocallyConvexSpace`.

At a point `x` of a locally convex set with dense interior, the feasible directions, along which a
short segment from `x` stays in the set, span the space
(`TauCeti.IsLocallyConvexSet.span_feasible_eq_top`). A continuous linear map into a Hausdorff space
is therefore determined by its values on them, which makes derivatives within such a set unique.
Neither hypothesis can be dropped: in `ℝ²` the segment `[0, 1] × {0}` is convex, and its feasible
directions span only a line; the region `{(x, y) | 0 ≤ x, x² ≤ y ≤ 2 x²}` has dense interior, and
at the origin its only feasible direction is `0`.

## Main definitions

* `TauCeti.IsLocallyConvexSet 𝕜 s`: every point of `s` has a convex neighbourhood in `s`.

## Main results

* `Convex.isLocallyConvexSet`, `IsOpen.isLocallyConvexSet`: convex sets, and open sets of a locally
  convex space, are locally convex.
* `TauCeti.IsLocallyConvexSet.inter`, `TauCeti.IsLocallyConvexSet.inter_isOpen`,
  `Set.Finite.isLocallyConvexSet_biInter`, `TauCeti.isLocallyConvexSet_iInter_of_finite`:
  intersections.
* `TauCeti.IsLocallyConvexSet.preimage`: preimages under continuous linear maps.
* `TauCeti.IsLocallyConvexSet.prod`, `TauCeti.isLocallyConvexSet_set_pi`: products.
* `ContinuousLinearEquiv.isLocallyConvexSet_image_iff`,
  `ContinuousLinearEquiv.isLocallyConvexSet_preimage_iff`: invariance under continuous linear
  equivalences.
* `TauCeti.IsLocallyConvexSet.hasBasis_nhdsWithin`: in a locally convex space, every point of a
  locally convex set `s` has a basis of neighbourhoods in `s` that are convex and open in `s`.
* `Convex.subset_closure_interior`: a convex set with nonempty interior has dense interior.
* `TauCeti.IsLocallyConvexSet.span_feasible_eq_top`: the feasible directions at a point of a locally
  convex set with dense interior span the space.

That dense interior passes to products and to relatively open subsets is a statement about
topological spaces; see `TauCeti.prod_subset_closure_interior` and
`TauCeti.inter_subset_closure_interior`.

## References

* H. Glöckner and K.-H. Neeb, *Infinite-dimensional Lie groups*, book manuscript,
  [arXiv:2602.12362](https://arxiv.org/abs/2602.12362), 2026, Section 1.4.
-/

public section

open Filter Set Topology

namespace TauCeti

section Semiring

variable {𝕜 E F : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  {s t u : Set E} {x : E}

variable (𝕜) in
/-- A subset `s` of a topological vector space is *locally convex* if every point of `s` has a
convex neighbourhood in `s`. -/
def IsLocallyConvexSet (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ t ⊆ s, t ∈ 𝓝[s] x ∧ Convex 𝕜 t

/-- A set is locally convex if and only if each of its points has a convex neighbourhood in it. -/
theorem isLocallyConvexSet_iff :
    IsLocallyConvexSet 𝕜 s ↔ ∀ x ∈ s, ∃ t ⊆ s, t ∈ 𝓝[s] x ∧ Convex 𝕜 t :=
  Iff.rfl

/-- A convex set is locally convex. -/
theorem _root_.Convex.isLocallyConvexSet (hs : Convex 𝕜 s) : IsLocallyConvexSet 𝕜 s :=
  fun _ _ ↦ ⟨s, Subset.rfl, self_mem_nhdsWithin, hs⟩

/-- An open subset of a locally convex space is locally convex. -/
theorem _root_.IsOpen.isLocallyConvexSet [LocallyConvexSpace 𝕜 E] (hs : IsOpen s) :
    IsLocallyConvexSet 𝕜 s := fun x hx ↦ by
  obtain ⟨t, ⟨ht, htc⟩, hts⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := 𝕜) x).mem_iff.mp (hs.mem_nhds hx)
  exact ⟨t, hts, mem_nhdsWithin_of_mem_nhds ht, htc⟩

namespace IsLocallyConvexSet

/-- The intersection of two locally convex sets is locally convex. -/
theorem inter (hs : IsLocallyConvexSet 𝕜 s) (ht : IsLocallyConvexSet 𝕜 t) :
    IsLocallyConvexSet 𝕜 (s ∩ t) := fun x hx ↦ by
  obtain ⟨s', hs's, hs', hs'c⟩ := hs x hx.1
  obtain ⟨t', ht't, ht', ht'c⟩ := ht x hx.2
  exact ⟨s' ∩ t', inter_subset_inter hs's ht't,
    inter_mem (nhdsWithin_mono x inter_subset_left hs') (nhdsWithin_mono x inter_subset_right ht'),
    hs'c.inter ht'c⟩

/-- In a locally convex space, the intersection of a locally convex set with an open set is locally
convex. -/
theorem inter_isOpen [LocallyConvexSpace 𝕜 E] (hs : IsLocallyConvexSet 𝕜 s) (hu : IsOpen u) :
    IsLocallyConvexSet 𝕜 (s ∩ u) :=
  hs.inter hu.isLocallyConvexSet

/-- The preimage of a locally convex set under a continuous linear map is locally convex. -/
theorem preimage {s : Set F} (hs : IsLocallyConvexSet 𝕜 s) (f : E →L[𝕜] F) :
    IsLocallyConvexSet 𝕜 (f ⁻¹' s) := fun x hx ↦ by
  obtain ⟨t, hts, ht, htc⟩ := hs (f x) hx
  exact ⟨f ⁻¹' t, preimage_mono hts,
    f.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage f s) ht,
    htc.linear_preimage f.toLinearMap⟩

/-- The product of two locally convex sets is locally convex. -/
theorem prod {t : Set F} (hs : IsLocallyConvexSet 𝕜 s) (ht : IsLocallyConvexSet 𝕜 t) :
    IsLocallyConvexSet 𝕜 (s ×ˢ t) :=
  (hs.preimage (.fst 𝕜 E F)).inter (ht.preimage (.snd 𝕜 E F))

end IsLocallyConvexSet

/-- The intersection of a family of locally convex sets over a finite set of indices is locally
convex. -/
theorem _root_.Set.Finite.isLocallyConvexSet_biInter {ι : Type*} {I : Set ι} (hI : I.Finite)
    {s : ι → Set E} (hs : ∀ i ∈ I, IsLocallyConvexSet 𝕜 (s i)) :
    IsLocallyConvexSet 𝕜 (⋂ i ∈ I, s i) := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simpa only [biInter_empty] using convex_univ.isLocallyConvexSet
  | insert _ _ ih =>
    rw [biInter_insert]
    exact (hs _ (mem_insert _ _)).inter (ih fun i hi ↦ hs i (mem_insert_of_mem _ hi))

/-- The intersection of a finite family of locally convex sets is locally convex. -/
theorem isLocallyConvexSet_iInter_of_finite {ι : Sort*} [Finite ι] {s : ι → Set E}
    (hs : ∀ i, IsLocallyConvexSet 𝕜 (s i)) : IsLocallyConvexSet 𝕜 (⋂ i, s i) := by
  rw [← sInter_range, sInter_eq_biInter]
  exact (finite_range s).isLocallyConvexSet_biInter (forall_mem_range.mpr hs)

/-- The product of locally convex sets over a finite set of indices is locally convex. -/
theorem isLocallyConvexSet_set_pi {ι : Type*} {E : ι → Type*} [∀ i, AddCommMonoid (E i)]
    [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)] {I : Set ι} (hI : I.Finite)
    {s : ∀ i, Set (E i)} (hs : ∀ i ∈ I, IsLocallyConvexSet 𝕜 (s i)) :
    IsLocallyConvexSet 𝕜 (I.pi s) := by
  rw [pi_def]
  exact hI.isLocallyConvexSet_biInter fun i hi ↦ (hs i hi).preimage (.proj i)

/-- The preimage of a set under a continuous linear equivalence is locally convex if and only if
the set is. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.isLocallyConvexSet_preimage_iff (e : E ≃L[𝕜] F) {s : Set F} :
    IsLocallyConvexSet 𝕜 (e ⁻¹' s) ↔ IsLocallyConvexSet 𝕜 s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage (e : E →L[𝕜] F)⟩
  simpa only [ContinuousLinearEquiv.coe_coe, ← preimage_comp, e.self_comp_symm, preimage_id]
    using h.preimage (e.symm : F →L[𝕜] E)

/-- The image of a set under a continuous linear equivalence is locally convex if and only if the
set is. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.isLocallyConvexSet_image_iff (e : E ≃L[𝕜] F) :
    IsLocallyConvexSet 𝕜 (e '' s) ↔ IsLocallyConvexSet 𝕜 s := by
  rw [e.image_eq_preimage_symm, e.symm.isLocallyConvexSet_preimage_iff]

end Semiring

section Basis

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousAdd E] {s : Set E} {x : E}

/-- The interior of a convex set is convex, for scalars in any partially ordered semiring and
without continuity of scalar multiplication. Mathlib's `Convex.interior` assumes a field that acts
continuously. -/
private theorem convex_interior (hs : Convex 𝕜 s) : Convex 𝕜 (interior s) := by
  intro x hx y hy a b ha hb hab
  -- For small `v` both `x + v` and `y + v` lie in `s`, hence so does `a • x + b • y + v`.
  have hmem {z : E} (hz : z ∈ interior s) : ∀ᶠ v in 𝓝 (0 : E), z + v ∈ s :=
    (continuous_const_add z).tendsto' 0 z (add_zero z) (mem_interior_iff_mem_nhds.mp hz)
  have hcomb (v : E) : a • (x + v) + b • (y + v) = a • x + b • y + v := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have hlim : Tendsto (-(a • x + b • y) + ·) (𝓝 (a • x + b • y)) (𝓝 0) :=
    (continuous_const_add _).tendsto' _ _ (neg_add_cancel _)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hlim.eventually (hmem hx), hlim.eventually (hmem hy)] with z hxz hyz
  simpa only [hcomb, add_neg_cancel_left] using hs hxz hyz ha hb hab

/-- In a locally convex space, every point `x` of a locally convex set `s` has a basis of
neighbourhoods in `s` consisting of convex sets that are open in `s`. They can be taken to be the
traces `u ∩ s` of convex open neighbourhoods `u` of `x` in the space. -/
theorem IsLocallyConvexSet.hasBasis_nhdsWithin [LocallyConvexSpace 𝕜 E]
    (hs : IsLocallyConvexSet 𝕜 s) (hx : x ∈ s) :
    (𝓝[s] x).HasBasis (fun u ↦ x ∈ u ∧ IsOpen u ∧ Convex 𝕜 u ∧ Convex 𝕜 (u ∩ s)) (· ∩ s) := by
  refine ⟨fun v ↦ ⟨fun hv ↦ ?_, fun ⟨u, ⟨hxu, huo, _⟩, huv⟩ ↦
    mem_nhdsWithin.mpr ⟨u, huo, hxu, huv⟩⟩⟩
  obtain ⟨t, hts, ht, htc⟩ := hs x hx
  obtain ⟨w, hw, hwt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (inter_mem hv ht)
  obtain ⟨c, ⟨hc, hcc⟩, hcw⟩ := (LocallyConvexSpace.convex_basis (𝕜 := 𝕜) x).mem_iff.mp hw
  have hsub : interior c ∩ s ⊆ v ∩ t :=
    (inter_subset_inter_left s (interior_subset.trans hcw)).trans hwt
  have heq : interior c ∩ s = interior c ∩ t :=
    Subset.antisymm (subset_inter inter_subset_left (hsub.trans inter_subset_right))
      (inter_subset_inter_right _ hts)
  have hci := convex_interior hcc
  exact ⟨interior c, ⟨mem_interior_iff_mem_nhds.mpr hc, isOpen_interior, hci,
    heq ▸ hci.inter htc⟩, hsub.trans inter_subset_left⟩

end Basis

section RCLike

open scoped ComplexOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul 𝕜 E] {s : Set E} {x : E}

/-- A convex set with nonempty interior in a real or complex topological vector space has dense
interior. -/
theorem _root_.Convex.subset_closure_interior (hs : Convex 𝕜 s) (hne : (interior s).Nonempty) :
    s ⊆ closure (interior s) := by
  have : ContinuousNeg E := .of_continuousConstSMul 𝕜 E
  have : IsTopologicalAddGroup E := { }
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  rw [(convex_RCLike_iff_convex_real.mp hs).closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure

/-- **Feasible directions span.** Let `x` be a point of a locally convex set `s` with dense
interior. The directions `v` such that `x + t • v` lies in `s` for all sufficiently small
`t ≥ 0` span the whole space. -/
theorem IsLocallyConvexSet.span_feasible_eq_top (hs : IsLocallyConvexSet 𝕜 s)
    (hd : s ⊆ closure (interior s)) (hx : x ∈ s) :
    Submodule.span 𝕜 {v : E | ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε → x + (t : 𝕜) • v ∈ s} =
      ⊤ := by
  obtain ⟨c, hcs, hc, hcc⟩ := hs x hx
  obtain ⟨u, huo, hxu, huc⟩ := mem_nhdsWithin.mp hc
  -- The interior points of `s` in `u` form a nonempty open subset `w` of `c`.
  let w := u ∩ interior s
  have hwc : w ⊆ c := (inter_subset_inter_right u interior_subset).trans huc
  obtain ⟨y, hy⟩ : w.Nonempty := mem_closure_iff.mp (hd hx) u huo hxu
  -- The differences `z - x` with `z ∈ w` are feasible, and they form an open set.
  refine Submodule.eq_top_of_nonempty_interior' _ ⟨y - x, mem_interior.mpr
    ⟨(x + ·) ⁻¹' w, fun v hv ↦ Submodule.subset_span ⟨1, one_pos, fun t ht₀ ht₁ ↦ hcs ?_⟩,
      (huo.inter isOpen_interior).preimage (continuous_const_add x), ?_⟩⟩
  · exact hcc.add_smul_mem (mem_of_mem_nhdsWithin hx hc) (hwc hv)
      ⟨RCLike.ofReal_nonneg.mpr ht₀, by exact_mod_cast ht₁⟩
  · rwa [mem_preimage, add_sub_cancel]

end RCLike

end TauCeti
