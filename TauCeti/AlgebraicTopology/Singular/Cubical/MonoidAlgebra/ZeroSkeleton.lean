/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Support
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Cubical chains over the zero-skeleton

Let `C` be a CW complex in a space `X` and `f : Y → X` a continuous map. The chains of `Y`
supported over the zero-skeleton, in the preimage `TauCeti.preimageSkeleton C f 0`, split over the
zero-cells: a cube of `Y` over the zero-skeleton lies over a single zero-cell, since the cube is
connected and the zero-skeleton is discrete (`TauCeti.exists_forall_eq_zeroCellPoint`). So these
chains are the sums of the chains supported over the points of the zero-cells, and the sum is
direct, since the preimages of distinct points are disjoint.

When the chains over each zero-cell are the push-forwards of the chains of a space `Z q` embedded
in `Y` as the preimage of the point of `q`, such as a fibre of `f`, a chain over the zero-skeleton
is a finite sum of push-forwards of chains of the `Z q`, and these push-forwards are independent.
This is the first stage of the skeletal filtration of the chains of the total space of a map over a
CW complex, as for the based path space and the Moore-path replacement of a map.

For a CW complex relative to a base `D`, a cube over the zero-skeleton lies over `D` or over a
single zero-cell, so the chains over the zero-skeleton are the chains over `D` plus the sums of the
chains over the points of the zero-cells, and a sum of push-forwards over the zero-cells that is
supported over `D` vanishes term by term. This is the first stage of the relative skeletal
filtration, whose stage below it is the chains over `D`.

## Main results

* `TauCeti.cubicalChainModuleSupportedIn_preimageSkeleton_zero_eq_sup_iSup`: for a relative CW
  complex, the chains over the zero-skeleton are the chains over the base plus the sums of the
  chains over the points of the zero-cells.
* `TauCeti.cubicalChainModuleSupportedIn_preimageSkeleton_zero`: for an absolute CW complex, the
  chains over the zero-skeleton are the sums of the chains over the points of the zero-cells.
* `TauCeti.iSupIndep_cubicalChainModuleSupportedIn_preimage_zeroCellPoint`: chains over distinct
  zero-cells are independent.
* `TauCeti.exists_eq_sum_cubicalChainModuleLinearMap_of_mem_preimageSkeleton_zero`,
  `TauCeti.eq_zero_of_sum_cubicalChainModuleLinearMap_eq_zero_of_range_subset`: the same for the
  push-forwards of chains of spaces embedded as (for independence, mapped injectively into) the
  preimages of the points of the zero-cells.
* `TauCeti.exists_eq_add_sum_cubicalChainModuleLinearMap_of_mem_preimageSkeleton_zero`,
  `TauCeti.eq_zero_of_sum_cubicalChainModuleLinearMap_mem_preimage_base_of_range_subset`: the
  relative forms, with a chain over the base.
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex

namespace TauCeti

universe u

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {Y : Type u} [TopologicalSpace Y] {H : Type*} {R : Type*} [CommRing R]

omit [TopologicalSpace Y] in
/-- The preimage of the point of a zero-cell lies in the preimage of the zero-skeleton. -/
theorem preimage_zeroCellPoint_subset_preimageSkeleton_zero (f : Y → X) (q : cell C 0) :
    f ⁻¹' {(zeroCellPoint C q : X)} ⊆ preimageSkeleton C f 0 := fun y hy ↦ by
  rw [mem_preimage, mem_singleton_iff] at hy
  refine (mem_preimageSkeleton_iff _ _ _).2 ?_
  simpa [hy] using (zeroCellPoint C q).property

omit [TopologicalSpace Y] in
/-- The preimages of the points of distinct zero-cells are disjoint. -/
theorem pairwise_disjoint_preimage_zeroCellPoint (f : Y → X) :
    Pairwise (Function.onFun Disjoint fun q : cell C 0 ↦ f ⁻¹' {(zeroCellPoint C q : X)}) :=
  fun _ _ hqq' ↦ Disjoint.preimage _
    (disjoint_singleton.2 fun h ↦ hqq' (zeroCellPoint_injective C (Subtype.ext h)))

omit [TopologicalSpace Y] in
/-- The preimage of the base lies in the preimage of the zero-skeleton. -/
theorem preimage_base_subset_preimageSkeleton_zero (f : Y → X) :
    f ⁻¹' D ⊆ preimageSkeleton C f 0 := fun _ hy ↦
  (mem_preimageSkeleton_iff _ _ _).2 <| skeletonLT_monotone (C := C) zero_le_one
    (by rw [← SetLike.mem_coe, skeletonLT_zero_eq_base]; exact hy)

variable (C H R) in
/-- **The chains over the zero-skeleton of a relative CW complex split** into the chains over the
base and the chains supported over the points of the zero-cells. A cube over the zero-skeleton lies
over the base or over a single zero-cell, since the cube is connected and the base and the points
of the zero-cells are open and closed in the zero-skeleton. -/
theorem cubicalChainModuleSupportedIn_preimageSkeleton_zero_eq_sup_iSup (f : C(Y, X)) :
    cubicalChainModuleSupportedIn H R (preimageSkeleton C f 0) =
      cubicalChainModuleSupportedIn H R (f ⁻¹' D) ⊔
        ⨆ q : cell C 0, cubicalChainModuleSupportedIn H R (f ⁻¹' {(zeroCellPoint C q : X)}) := by
  refine le_antisymm ?_ (sup_le (cubicalChainModuleSupportedIn_mono
    (preimage_base_subset_preimageSkeleton_zero f)) (iSup_le fun q ↦
      cubicalChainModuleSupportedIn_mono (preimage_zeroCellPoint_subset_preimageSkeleton_zero f q)))
  rw [cubicalChainModuleSupportedIn_eq_span, Submodule.span_le]
  rintro _ ⟨n, σ, hσ, rfl⟩
  obtain hD | ⟨q, hq⟩ := forall_mem_base_or_exists_forall_eq_zeroCellPoint (C := C)
    (f.comp σ) fun t ↦ by simpa using (mem_preimageSkeleton_iff _ _ _).1 (hσ ⟨t, rfl⟩)
  · exact Submodule.mem_sup_left (cubicalChainModuleLof_ofCube_mem_cubicalChainModuleSupportedIn
      (by rintro _ ⟨t, rfl⟩; exact hD t))
  · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem q
      (cubicalChainModuleLof_ofCube_mem_cubicalChainModuleSupportedIn
        (by rintro _ ⟨t, rfl⟩; exact hq t)))

variable (H R) in
/-- **The chains over the zero-skeleton split over the zero-cells**: for an absolute CW complex,
they are the sums of the chains supported over the points of the zero-cells. -/
theorem cubicalChainModuleSupportedIn_preimageSkeleton_zero (C : Set X) [CWComplex C]
    (f : C(Y, X)) :
    cubicalChainModuleSupportedIn H R (preimageSkeleton C f 0) =
      ⨆ q : cell C 0, cubicalChainModuleSupportedIn H R (f ⁻¹' {(zeroCellPoint C q : X)}) := by
  rw [cubicalChainModuleSupportedIn_preimageSkeleton_zero_eq_sup_iSup, Set.preimage_empty,
    cubicalChainModuleSupportedIn_empty, bot_sup_eq]

variable (C H R) in
/-- **Chains over distinct zero-cells are independent.** -/
theorem iSupIndep_cubicalChainModuleSupportedIn_preimage_zeroCellPoint (f : Y → X) :
    iSupIndep fun q : cell C 0 ↦
      cubicalChainModuleSupportedIn H R (f ⁻¹' {(zeroCellPoint C q : X)}) :=
  iSupIndep_cubicalChainModuleSupportedIn (pairwise_disjoint_preimage_zeroCellPoint f)

/-- The chains of a space mapped into the preimage of the point of a zero-cell lie over the
zero-skeleton. -/
theorem cubicalChainModuleLinearMap_mem_preimageSkeleton_zero {f : C(Y, X)} {Z : Type u}
    [TopologicalSpace Z] {G : Type*} {g : C(Z, Y)} {q : cell C 0}
    (hgf : range g ⊆ f ⁻¹' {(zeroCellPoint C q : X)}) (x : cubicalChainModule Z G R) :
    cubicalChainModuleLinearMap (G' := H) R g x ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C f 0) := by
  rw [← g.comp_id, ← cubicalChainModuleLinearMap_linearMap (G' := H)]
  exact cubicalChainModuleSupportedIn_mono (preimage_zeroCellPoint_subset_preimageSkeleton_zero f q)
    (cubicalChainModuleLinearMap_mem_cubicalChainModuleSupportedIn (S := univ)
      (fun z _ ↦ hgf ⟨z, rfl⟩) (by simp))

section Embedding

/-! ### Spaces embedded over the points of the zero-cells -/

variable {f : C(Y, X)} {Z : cell C 0 → Type u} [∀ q, TopologicalSpace (Z q)] {G : cell C 0 → Type*}
  {g : ∀ q, C(Z q, Y)}

/-- **Push-forwards over distinct zero-cells are independent**: for spaces `Z q` mapped injectively
into the preimages of the points of the zero-cells, if a finite sum of push-forwards of chains of
the `Z q` over distinct zero-cells vanishes, every term vanishes. -/
theorem eq_zero_of_sum_cubicalChainModuleLinearMap_eq_zero_of_range_subset
    (hg : ∀ q, Function.Injective (g q))
    (hgf : ∀ q, range (g q) ⊆ f ⁻¹' {(zeroCellPoint C q : X)})
    {s : Finset (cell C 0)} {x : ∀ q, cubicalChainModule (Z q) (G q) R}
    (hx : ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R (g q) (x q) = 0)
    {q : cell C 0} (hq : q ∈ s) :
    x q = 0 :=
  cubicalChainModuleLinearMap_injective (H := H) (hg q) <| by
    rw [map_zero]
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      (iSupIndep_cubicalChainModuleSupportedIn_preimage_zeroCellPoint C H R f) s _
      (fun q _ ↦ ?_) hx q hq
    rw [← (g q).comp_id, ← cubicalChainModuleLinearMap_linearMap (G' := H)]
    exact cubicalChainModuleLinearMap_mem_cubicalChainModuleSupportedIn (S := univ)
      (fun z _ ↦ hgf q ⟨z, rfl⟩) (by simp)

/-- **Push-forwards over the zero-cells are independent of the base**: for spaces `Z q` mapped
injectively into the preimages of the points of the zero-cells, if a finite sum of push-forwards of
chains of the `Z q` over distinct zero-cells is supported over the base, every term vanishes. -/
theorem eq_zero_of_sum_cubicalChainModuleLinearMap_mem_preimage_base_of_range_subset
    (hg : ∀ q, Function.Injective (g q))
    (hgf : ∀ q, range (g q) ⊆ f ⁻¹' {(zeroCellPoint C q : X)})
    {s : Finset (cell C 0)} {x : ∀ q, cubicalChainModule (Z q) (G q) R}
    (hx : ∑ q ∈ s, cubicalChainModuleLinearMap (G' := H) R (g q) (x q) ∈
      cubicalChainModuleSupportedIn H R (f ⁻¹' D))
    {q : cell C 0} (hq : q ∈ s) :
    x q = 0 := by
  refine eq_zero_of_sum_cubicalChainModuleLinearMap_eq_zero_of_range_subset (H := H) hg hgf ?_ hq
  -- The sum is also supported over the points of the zero-cells, which miss the base.
  refine Submodule.disjoint_def.1 (disjoint_cubicalChainModuleSupportedIn (H := H) (R := R)
    (S := f ⁻¹' D) (S' := ⋃ q : cell C 0, f ⁻¹' {(zeroCellPoint C q : X)}) ?_) _ hx
    (Submodule.sum_mem _ fun q _ ↦ ?_)
  · refine Set.disjoint_iUnion_right.2 fun q ↦ Disjoint.preimage _ ?_
    exact Set.disjoint_singleton_right.2 (coe_zeroCellPoint_notMem_base C q)
  · rw [← (g q).comp_id, ← cubicalChainModuleLinearMap_linearMap (G' := H)]
    exact cubicalChainModuleLinearMap_mem_cubicalChainModuleSupportedIn (S := univ)
      (fun z _ ↦ Set.mem_iUnion_of_mem q (hgf q ⟨z, rfl⟩)) (by simp)

/-- **A chain over the zero-skeleton of a relative CW complex** is a chain over the base plus a
finite sum of push-forwards of chains of spaces `Z q` embedded as the preimages of the points of
the zero-cells, and the chains of the `Z q` vanish off the finite set. -/
theorem exists_eq_add_sum_cubicalChainModuleLinearMap_of_mem_preimageSkeleton_zero
    (hg : ∀ q, IsEmbedding (g q)) (hgf : ∀ q, range (g q) = f ⁻¹' {(zeroCellPoint C q : X)})
    {w : cubicalChainModule Y H R}
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C f 0)) :
    ∃ w₀ ∈ cubicalChainModuleSupportedIn H R (f ⁻¹' D),
      ∃ (W : ∀ q, cubicalChainModule (Z q) (G q) R) (t : Finset (cell C 0)),
        (∀ q ∉ t, W q = 0) ∧
          w = w₀ + ∑ q ∈ t, cubicalChainModuleLinearMap (G' := H) R (g q) (W q) := by
  rw [cubicalChainModuleSupportedIn_preimageSkeleton_zero_eq_sup_iSup] at hw
  obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hw₁
  choose W hW using fun q ↦ (show v q ∈ LinearMap.range
    (cubicalChainModuleLinearMap (G := G q) (G' := H) R (g q)) by
      rw [range_cubicalChainModuleLinearMap (hg q).isInducing, hgf]
      exact hv q)
  refine ⟨w₀, hw₀, W, v.support, fun q hq ↦
    cubicalChainModuleLinearMap_injective (H := H) (hg q).injective ?_, ?_⟩
  · rw [hW, map_zero, ← Finsupp.notMem_support_iff.1 hq]
  · simp only [Finsupp.sum, hW]

/-- **A chain over the zero-skeleton is a finite sum of push-forwards** of chains of spaces `Z q`
embedded as the preimages of the points of the zero-cells, for an absolute CW complex, and the
chains of the `Z q` vanish off the finite set. -/
theorem exists_eq_sum_cubicalChainModuleLinearMap_of_mem_preimageSkeleton_zero {C : Set X}
    [CWComplex C] {Z : cell C 0 → Type u} [∀ q, TopologicalSpace (Z q)] {G : cell C 0 → Type*}
    {g : ∀ q, C(Z q, Y)}
    (hg : ∀ q, IsEmbedding (g q)) (hgf : ∀ q, range (g q) = f ⁻¹' {(zeroCellPoint C q : X)})
    {w : cubicalChainModule Y H R}
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C f 0)) :
    ∃ (W : ∀ q, cubicalChainModule (Z q) (G q) R) (t : Finset (cell C 0)),
      (∀ q ∉ t, W q = 0) ∧ w = ∑ q ∈ t, cubicalChainModuleLinearMap (G' := H) R (g q) (W q) := by
  obtain ⟨w₀, hw₀, W, t, hWt, hw'⟩ :=
    exists_eq_add_sum_cubicalChainModuleLinearMap_of_mem_preimageSkeleton_zero hg hgf hw
  rw [Set.preimage_empty, cubicalChainModuleSupportedIn_empty, Submodule.mem_bot] at hw₀
  exact ⟨W, t, hWt, by rw [hw', hw₀, zero_add]⟩

end Embedding

end TauCeti
