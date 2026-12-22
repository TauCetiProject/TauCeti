/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Points at which a set is an embedded submanifold

Let `M` be a manifold modelled on `(E, H)` by `I : ModelWithCorners 𝕜 E H` and let `A ⊆ M` be any
set. `TauCeti.IsEmbeddedSubmanifoldAt I r k A x` says that `A` is, near the point `x`, a `C^r`
embedded `k`-dimensional submanifold of `M`: some chart of `M` at `x` with values in `E`, of class
`C^r` in both directions, carries `A` onto a `k`-dimensional subspace of `E`
(`TauCeti.IsSliceChart`). The condition is local, open in `x`, antitone in `r` (a `C^r'` submanifold
is a `C^r` submanifold for `r ≤ r'`), and invariant under `C^r` diffeomorphisms.

The points of `A` with this property form the **regular locus** `TauCeti.regularLocus I r k A`, the
others the **singular locus** `TauCeti.singularLocus I r k A`. The regular locus is open in `A`
and the singular locus is closed when `A` is. Both are compatible with restriction to open
submanifolds. No regularity of `A` is assumed: it can be a closed limit of submanifolds or the
support of a varifold. The dimension `k` is fixed, so a point near which `A` is a submanifold of
another dimension belongs to the singular locus.

The class `r` is part of every statement: a `C^1` curve in the plane that is not `C^2` has regular
points for `r = 1` that are singular for `r = 2`.

The image of a `C^r` embedding consists of regular points
(`TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Embedding`). Tangent spaces, affine subspaces and
graphs in normed spaces are in `TauCeti.Geometry.Manifold.EmbeddedSubmanifold.NormedSpace`, crossing
lines and half-lines in `TauCeti.Geometry.Manifold.EmbeddedSubmanifold.HalfLine`.

## Main definitions

* `TauCeti.IsEmbeddedSubmanifoldAt I r k A x`: `A` is a `C^r` embedded `k`-submanifold near `x`.
* `TauCeti.regularLocus I r k A`, `TauCeti.singularLocus I r k A`: the points of `A` where this
  holds, and those where it fails.

## Main results

* `TauCeti.isEmbeddedSubmanifoldAt_congr`: the predicate depends only on the germ of `A` at `x`.
* `TauCeti.isOpen_setOf_isEmbeddedSubmanifoldAt`: it holds on an open set of points.
* `TauCeti.isEmbeddedSubmanifoldAt_preimage_subtypeVal`: restriction to an open submanifold.
* `Diffeomorph.isEmbeddedSubmanifoldAt_image_iff`: invariance under `C^r` diffeomorphisms.
* `TauCeti.regularLocus_antitone`, `TauCeti.singularLocus_monotone`: dependence on `r`.
* `TauCeti.isOpen_preimage_subtypeVal_regularLocus`, `IsClosed.singularLocus`: the regular locus is
  open in `A`, and the singular locus of a closed set is closed.
-/

public section

open Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {r r' : ℕ∞ω} {k : ℕ} {A B : Set M} {x : M}

/-- `IsEmbeddedSubmanifoldAt I r k A x`: near `x`, the set `A ⊆ M` is a `C^r` embedded
`k`-dimensional submanifold. Some chart `φ` of `M` at `x`, valued in the model space `E` and `C^r`
in both directions, carries the part of `A` in its domain onto the part of a `k`-dimensional
subspace of `E` in its target.

The chart takes values in all of `E`, not in the range of `I`, so for a finite-dimensional real
manifold no point of the boundary of `M` satisfies the predicate. The point `x` is not required to
belong to `A`: if `M` is a boundaryless `C^r` manifold and `k < dim E`, the predicate also holds at
the points outside the closure of `A`. -/
def IsEmbeddedSubmanifoldAt (I : ModelWithCorners 𝕜 E H) (r : ℕ∞ω) (k : ℕ) (A : Set M) (x : M) :
    Prop :=
  ∃ (L : Submodule 𝕜 E) (φ : OpenPartialHomeomorph M E), Module.rank 𝕜 L = k ∧ x ∈ φ.source ∧
    IsSliceChart φ L A ∧ ContMDiffOn I 𝓘(𝕜, E) r φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, E) I r φ.symm φ.target

theorem isEmbeddedSubmanifoldAt_iff :
    IsEmbeddedSubmanifoldAt I r k A x ↔ ∃ (L : Submodule 𝕜 E) (φ : OpenPartialHomeomorph M E),
      Module.rank 𝕜 L = k ∧ x ∈ φ.source ∧ IsSliceChart φ L A ∧
        ContMDiffOn I 𝓘(𝕜, E) r φ φ.source ∧ ContMDiffOn 𝓘(𝕜, E) I r φ.symm φ.target :=
  Iff.rfl

namespace IsEmbeddedSubmanifoldAt

/-- A `C^r'` submanifold is a `C^r` submanifold for `r ≤ r'`. -/
theorem of_le (h : IsEmbeddedSubmanifoldAt I r' k A x) (hr : r ≤ r') :
    IsEmbeddedSubmanifoldAt I r k A x := by
  obtain ⟨L, φ, hL, hx, hA, hφ, hφ'⟩ := h
  exact ⟨L, φ, hL, hx, hA, hφ.of_le hr, hφ'.of_le hr⟩

/-- Being a submanifold near a point depends only on the germ of the set at the point. -/
theorem congr (h : IsEmbeddedSubmanifoldAt I r k A x) (hAB : A =ᶠ[𝓝 x] B) :
    IsEmbeddedSubmanifoldAt I r k B x := by
  obtain ⟨L, φ, hL, hx, hA, hφ, hφ'⟩ := h
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hAB
  refine ⟨L, φ.restrOpen U hUo, hL, ⟨hx, hxU⟩, isSliceChart_iff.2 fun y hy ↦ ?_,
    hφ.mono inter_subset_left, hφ'.mono fun y hy ↦ hy.1⟩
  rw [φ.coe_restrOpen]
  exact (hU y hy.2).symm.trans (hA.mem_iff hy.1)

end IsEmbeddedSubmanifoldAt

/-- Being a submanifold near a point depends only on the germ of the set at the point. -/
theorem isEmbeddedSubmanifoldAt_congr (hAB : A =ᶠ[𝓝 x] B) :
    IsEmbeddedSubmanifoldAt I r k A x ↔ IsEmbeddedSubmanifoldAt I r k B x :=
  ⟨fun h ↦ h.congr hAB, fun h ↦ h.congr hAB.symm⟩

variable (I r k A) in
/-- The points near which a set is a `C^r` embedded `k`-submanifold form an open set. -/
theorem isOpen_setOf_isEmbeddedSubmanifoldAt :
    IsOpen {x | IsEmbeddedSubmanifoldAt I r k A x} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨L, φ, hL, hx, h⟩ ↦
    mem_of_superset (φ.open_source.mem_nhds hx) fun _ hy ↦ ⟨L, φ, hL, hy, h⟩

/-- **Restriction to an open submanifold**: the trace of `A` on an open `U ⊆ M` is a submanifold of
`U` near a point of `U` exactly when `A` is a submanifold of `M` near this point. -/
@[simp]
theorem isEmbeddedSubmanifoldAt_preimage_subtypeVal {U : Opens M} {x : U} :
    IsEmbeddedSubmanifoldAt I r k (Subtype.val ⁻¹' A : Set U) x ↔
      IsEmbeddedSubmanifoldAt I r k A x := by
  let ι : OpenPartialHomeomorph U M := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  have hι : ContMDiffOn I I r ι.symm ι.target :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff U ι.symm ι.target).1 <|
      contMDiffOn_id.congr fun y hy ↦ ι.right_inv hy
  have hxι : x ∈ ι.source := by simp [ι]
  constructor
  · rintro ⟨L, φ, hL, hx, hA, hφ, hφ'⟩
    refine ⟨L, ι.symm.trans φ, hL, ?_, isSliceChart_iff.2 fun y hy ↦ ?_, ?_, ?_⟩
    · exact ⟨ι.map_source hxι, by rwa [← ι.left_inv hxι] at hx⟩
    · rw [OpenPartialHomeomorph.trans_source] at hy
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hA.mem_iff hy.2, mem_preimage]
      -- `ι` is the inclusion `U → M`, so `ι.symm y` is `y` read as a point of `U`.
      have hy' := ι.right_inv hy.1
      simp only [ι, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe] at hy' ⊢
      rw [hy']
    · exact hφ.comp (hι.mono inter_subset_left) fun y hy ↦ hy.2
    · exact contMDiff_subtypeVal.comp_contMDiffOn (hφ'.mono inter_subset_left)
  · rintro ⟨L, φ, hL, hx, hA, hφ, hφ'⟩
    refine ⟨L, ι.trans φ, hL, ⟨hxι, hx⟩, isSliceChart_iff.2 fun y hy ↦ ?_, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hy
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hA.mem_iff hy.2, mem_preimage]
      simp only [ι, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
    · exact hφ.comp contMDiff_subtypeVal.contMDiffOn fun y hy ↦ hy.2
    · exact hι.comp (hφ'.mono inter_subset_left) fun y hy ↦ hy.2

/-- **Invariance under diffeomorphisms**: a `C^r` diffeomorphism `f` carries the points near which
`A` is a `C^r` embedded `k`-submanifold to those near which `f '' A` is one. -/
theorem _root_.Diffeomorph.isEmbeddedSubmanifoldAt_image_iff (f : M ≃ₘ^r⟮I, J⟯ N) :
    IsEmbeddedSubmanifoldAt J r k (f '' A) (f x) ↔ IsEmbeddedSubmanifoldAt I r k A x := by
  have hf : Function.Injective f := f.injective
  constructor
  · rintro ⟨L, φ, hL, hx, hA, hφ, hφ'⟩
    refine ⟨L, f.toHomeomorph.transOpenPartialHomeomorph φ, hL, hx,
      isSliceChart_iff.2 fun y hy ↦ ?_, hφ.comp f.contMDiff.contMDiffOn fun y hy ↦ hy,
      f.symm.contMDiff.comp_contMDiffOn hφ'⟩
    rw [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage,
      Diffeomorph.coe_toHomeomorph] at hy
    rw [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply,
      Diffeomorph.coe_toHomeomorph, ← hA.mem_iff hy, hf.mem_set_image]
  · rintro ⟨L, φ, hL, hx, hA, hφ, hφ'⟩
    refine ⟨L, f.symm.toHomeomorph.transOpenPartialHomeomorph φ, hL, ?_,
      isSliceChart_iff.2 fun y hy ↦ ?_, hφ.comp f.symm.contMDiff.contMDiffOn fun y hy ↦ hy,
      f.contMDiff.comp_contMDiffOn hφ'⟩
    · rw [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage]
      exact (f.symm_apply_apply x).symm ▸ hx
    · rw [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage,
        Diffeomorph.coe_toHomeomorph] at hy
      rw [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply,
        Diffeomorph.coe_toHomeomorph, ← hA.mem_iff hy, ← hf.mem_set_image, f.apply_symm_apply]

/-! ### The regular and the singular locus -/

/-- The **regular locus** of a set `A ⊆ M`: the points `x ∈ A` near which `A` is a `C^r` embedded
`k`-dimensional submanifold. -/
def regularLocus (I : ModelWithCorners 𝕜 E H) (r : ℕ∞ω) (k : ℕ) (A : Set M) : Set M :=
  {x ∈ A | IsEmbeddedSubmanifoldAt I r k A x}

/-- The **singular locus** of a set `A ⊆ M`: the points `x ∈ A` near which `A` is not a `C^r`
embedded `k`-dimensional submanifold. -/
def singularLocus (I : ModelWithCorners 𝕜 E H) (r : ℕ∞ω) (k : ℕ) (A : Set M) : Set M :=
  A \ regularLocus I r k A

variable (I r k A) in
/-- The defining formula of `TauCeti.regularLocus`. -/
theorem regularLocus_def : regularLocus I r k A = {x ∈ A | IsEmbeddedSubmanifoldAt I r k A x} :=
  (rfl)

variable (I r k A) in
/-- The singular locus is the complement in `A` of the regular locus. -/
theorem singularLocus_def : singularLocus I r k A = A \ regularLocus I r k A :=
  (rfl)

@[simp]
theorem mem_regularLocus :
    x ∈ regularLocus I r k A ↔ x ∈ A ∧ IsEmbeddedSubmanifoldAt I r k A x :=
  Iff.rfl

@[simp]
theorem mem_singularLocus :
    x ∈ singularLocus I r k A ↔ x ∈ A ∧ ¬ IsEmbeddedSubmanifoldAt I r k A x := by
  rw [singularLocus_def, Set.mem_sdiff, mem_regularLocus]
  tauto

variable (I r k A) in
theorem regularLocus_subset : regularLocus I r k A ⊆ A :=
  sep_subset _ _

variable (I r k A) in
theorem singularLocus_subset : singularLocus I r k A ⊆ A :=
  sdiff_subset

variable (I r k A) in
/-- A set is the union of its regular and its singular locus. -/
@[simp]
theorem regularLocus_union_singularLocus : regularLocus I r k A ∪ singularLocus I r k A = A :=
  union_sdiff_cancel (regularLocus_subset I r k A)

variable (I r k A) in
/-- The regular and the singular locus are disjoint. -/
theorem disjoint_regularLocus_singularLocus :
    Disjoint (regularLocus I r k A) (singularLocus I r k A) :=
  disjoint_sdiff_right

@[simp]
theorem regularLocus_empty : regularLocus I r k (∅ : Set M) = ∅ :=
  subset_empty_iff.1 (regularLocus_subset I r k ∅)

@[simp]
theorem singularLocus_empty : singularLocus I r k (∅ : Set M) = ∅ :=
  subset_empty_iff.1 (singularLocus_subset I r k ∅)

variable (I k A) in
/-- The regular locus shrinks when the class of regularity grows. -/
theorem regularLocus_antitone : Antitone fun r ↦ regularLocus I r k A :=
  fun _ _ hr _ hx ↦ ⟨hx.1, hx.2.of_le hr⟩

variable (I k A) in
/-- The singular locus grows with the class of regularity. -/
theorem singularLocus_monotone : Monotone fun r ↦ singularLocus I r k A :=
  fun _ _ hr ↦ sdiff_subset_sdiff_right (regularLocus_antitone I k A hr)

variable (I r k A) in
/-- The regular locus of `A` is open in `A`. -/
theorem isOpen_preimage_subtypeVal_regularLocus :
    IsOpen (Subtype.val ⁻¹' regularLocus I r k A : Set A) := by
  convert (isOpen_setOf_isEmbeddedSubmanifoldAt I r k A).preimage continuous_subtypeVal using 1
  ext x
  simp

/-- The singular locus of a closed set is closed. -/
theorem _root_.IsClosed.singularLocus (hA : IsClosed A) : IsClosed (singularLocus I r k A) := by
  convert hA.inter (isOpen_setOf_isEmbeddedSubmanifoldAt I r k A).isClosed_compl using 1
  ext x
  simp

/-- The regular locus is local: sets that agree on an open `U` have the same regular points
in `U`. -/
theorem regularLocus_inter_congr {U : Set M} (hU : IsOpen U) (h : A ∩ U = B ∩ U) :
    regularLocus I r k A ∩ U = regularLocus I r k B ∩ U := by
  ext x
  refine and_congr_left fun hxU ↦ ?_
  have hAB (y : M) (hy : y ∈ U) : y ∈ A ↔ y ∈ B := by simpa [hy] using Set.ext_iff.1 h y
  exact and_congr (hAB x hxU) (isEmbeddedSubmanifoldAt_congr
    (mem_of_superset (hU.mem_nhds hxU) hAB))

/-- The singular locus is local: sets that agree on an open `U` have the same singular points
in `U`. -/
theorem singularLocus_inter_congr {U : Set M} (hU : IsOpen U) (h : A ∩ U = B ∩ U) :
    singularLocus I r k A ∩ U = singularLocus I r k B ∩ U := by
  ext x
  refine and_congr_left fun hxU ↦ ?_
  have hR := Set.ext_iff.1 (regularLocus_inter_congr (I := I) (r := r) (k := k) hU h) x
  have hAB := Set.ext_iff.1 h x
  simp only [mem_inter_iff, hxU, and_true] at hR hAB
  exact and_congr hAB (not_congr hR)

/-- The regular locus of the part of `A` in an open set `U` is the part of the regular locus of `A`
in `U`. -/
theorem regularLocus_inter_of_isOpen {U : Set M} (hU : IsOpen U) :
    regularLocus I r k (A ∩ U) = regularLocus I r k A ∩ U := by
  rw [← regularLocus_inter_congr hU (show A ∩ U ∩ U = A ∩ U by simp),
    inter_eq_left.2 ((regularLocus_subset _ _ _ _).trans inter_subset_right)]

/-- The singular locus of the part of `A` in an open set `U` is the part of the singular locus of
`A` in `U`. -/
theorem singularLocus_inter_of_isOpen {U : Set M} (hU : IsOpen U) :
    singularLocus I r k (A ∩ U) = singularLocus I r k A ∩ U := by
  rw [← singularLocus_inter_congr hU (show A ∩ U ∩ U = A ∩ U by simp),
    inter_eq_left.2 ((singularLocus_subset _ _ _ _).trans inter_subset_right)]

/-- The regular locus of the trace of `A` on an open submanifold `U` is the trace of the regular
locus of `A`. -/
@[simp]
theorem regularLocus_preimage_subtypeVal (U : Opens M) :
    regularLocus I r k (Subtype.val ⁻¹' A : Set U) = Subtype.val ⁻¹' regularLocus I r k A := by
  ext x
  simp

/-- The singular locus of the trace of `A` on an open submanifold `U` is the trace of the singular
locus of `A`. -/
@[simp]
theorem singularLocus_preimage_subtypeVal (U : Opens M) :
    singularLocus I r k (Subtype.val ⁻¹' A : Set U) = Subtype.val ⁻¹' singularLocus I r k A := by
  ext x
  simp

/-- A `C^r` diffeomorphism carries the regular locus of `A` onto that of the image of `A`. -/
theorem _root_.Diffeomorph.image_regularLocus (f : M ≃ₘ^r⟮I, J⟯ N) :
    f '' regularLocus I r k A = regularLocus J r k (f '' A) := by
  have hf : Function.Bijective f := f.bijective
  ext y
  obtain ⟨x, rfl⟩ := hf.surjective y
  rw [hf.injective.mem_set_image, mem_regularLocus, mem_regularLocus, hf.injective.mem_set_image,
    f.isEmbeddedSubmanifoldAt_image_iff]

/-- A `C^r` diffeomorphism carries the singular locus of `A` onto that of the image of `A`. -/
theorem _root_.Diffeomorph.image_singularLocus (f : M ≃ₘ^r⟮I, J⟯ N) :
    f '' singularLocus I r k A = singularLocus J r k (f '' A) := by
  have hf : Function.Injective f := f.injective
  rw [singularLocus_def, singularLocus_def, image_sdiff hf, f.image_regularLocus]

end TauCeti
