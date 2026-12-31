/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Topology.EuclideanNeighborhoodRetract
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Smooth retractive embeddings

Let `M` and `N` be `C^n` manifolds, possibly modelled on infinite-dimensional spaces. A *smooth
retractive embedding* of `M` into `N` is a `C^n` map `e : M → N` together with an open set `U ⊆ N`
containing the image of `e` and a `C^n` map `r : U → M` with `r (e x) = x` for every `x`. The pair
`(U, r)` is part of the data, recorded in `TauCeti.SmoothRetractiveEmbedding`, which adds smoothness
to `TauCeti.NeighborhoodRetraction`. The smoothness of `r` is on the open submanifold `U`. The
inclusion of a compact submanifold of a Euclidean space, of a complemented closed subspace of a
Banach space and of the unit sphere of a Hilbert space all carry such data.

Such a map `e` is a topological embedding. Between manifolds without boundary over `ℝ` or `ℂ`, with
`N` modelled on a Banach space and `1 ≤ n`, it is an immersion at every point in the sense of
`Manifold.IsImmersionAt`, since `dr` is a left inverse of `de`. Mathlib's
`Manifold.IsSmoothEmbedding` asks in addition for one normed space which is a complement of the
image of `de_x` for all `x` at once. This is automatic when the model of `N` is finite-dimensional,
but not for Banach manifolds with several components, so it is not part of the definition.

The composite `e ∘ r : U → N` is an idempotent map with image `e '' M`. It is used below in the form
of a map `N → N`, `TauCeti.SmoothRetractiveEmbedding.projection`, extended by the identity off `U`.
At a point `e x` its differential fixes every vector `de_x u`, and its range is the range of `de_x`.

## Main definitions

* `TauCeti.SmoothRetractiveEmbedding I J n M N`: a `C^n` map `M → N` with a `C^n` retraction of an
  open neighbourhood of its image.
* `TauCeti.SmoothRetractiveEmbedding.projection`: the map `e ∘ r`.
* `TauCeti.SmoothRetractiveEmbedding.retractExtend`: the retraction as a map on all of `N`, with
  a junk value off its domain.
* `TauCeti.SmoothRetractiveEmbedding.ofContMDiffOn`: retraction data from a map `N → M` which is
  `C^n` on an open set.
* `Submodule.smoothRetractiveEmbedding`: a complemented closed subspace, retracted by a bounded
  projection.

## Main results

* `TauCeti.SmoothRetractiveEmbedding.isEmbedding`, `isImmersionAt`, `isSmoothEmbedding`: a smooth
  retractive embedding is a topological embedding. Between manifolds without boundary, for `1 ≤ n`,
  it is an immersion at every point if the ambient model is complete, and an embedding in the sense
  of `Manifold.IsSmoothEmbedding` if the ambient model is finite-dimensional.
* `TauCeti.SmoothRetractiveEmbedding.mfderiv_projection_comp_mfderiv`: the identity
  `d(e ∘ r)_{e x} ∘ de_x = de_x`.
* `TauCeti.SmoothRetractiveEmbedding.range_mfderiv_projection`: the range of `d(e ∘ r)_{e x}` is
  the tangent space `de_x (T_x M)`.
* `TauCeti.SmoothRetractiveEmbedding.isIdempotentElem_fderiv_projection`: in a normed space, the
  derivative of `e ∘ r` at `e x` is idempotent.
-/

public section

noncomputable section

open Function Manifold Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

section Defs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

variable (I J n M N) in
/-- A **smooth retractive embedding** of `M` into `N`: a `C^n` map `e : M → N`, an open set
`nhd ⊆ N` containing its image, and a `C^n` map `retract : nhd → M` with `retract (e x) = x`. The
smoothness of `retract` is on the open submanifold `nhd`. -/
structure SmoothRetractiveEmbedding extends NeighborhoodRetraction M N where
  /-- The map `M → N` is `C^n`. -/
  contMDiff_coe_incl : ContMDiff I J n fun x ↦ (incl x : N)
  /-- The retraction is `C^n` on its open domain. -/
  contMDiff_retract : ContMDiff J I n retract

namespace SmoothRetractiveEmbedding

/-- The map `M → N` underlying a smooth retractive embedding. -/
@[coe]
def toFun (e : SmoothRetractiveEmbedding I J n M N) (x : M) : N :=
  e.incl x

instance instCoeFun : CoeFun (SmoothRetractiveEmbedding I J n M N) fun _ ↦ M → N :=
  ⟨toFun⟩

variable (e : SmoothRetractiveEmbedding I J n M N)

/-- The inclusion into the domain of the retraction is the embedding. -/
@[simp]
theorem coe_incl (x : M) : (e.incl x : N) = e x :=
  (rfl)

/-- A smooth retractive embedding is `C^n`. -/
theorem contMDiff : ContMDiff I J n e :=
  e.contMDiff_coe_incl

/-- A smooth retractive embedding is a topological embedding. -/
theorem isEmbedding : IsEmbedding e :=
  e.isEmbedding_incl

/-- The image of the embedding lies in the domain of the retraction. -/
@[simp]
theorem apply_mem_nhd (x : M) : e x ∈ e.nhd :=
  (e.incl x).property

/-- The image of the embedding lies in the domain of the retraction. -/
theorem range_subset_nhd : range e ⊆ e.nhd :=
  range_subset_iff.2 e.apply_mem_nhd

/-- The retraction is a left inverse of the embedding. -/
@[simp]
theorem retract_apply (x : M) (h : e x ∈ e.nhd) : e.retract ⟨e x, h⟩ = x :=
  e.retract_incl x

/-- Two smooth retractive embeddings are equal when the maps, the domains of the retractions and
the retractions agree. -/
@[ext]
theorem ext {e e' : SmoothRetractiveEmbedding I J n M N} (hnhd : e.nhd = e'.nhd)
    (hcoe : ∀ x, e x = e' x) (h : ∀ z hz hz', e.retract ⟨z, hz⟩ = e'.retract ⟨z, hz'⟩) :
    e = e' := by
  obtain ⟨⟨U, i, r, hri⟩, hi, hr⟩ := e
  obtain ⟨⟨V, j, s, hsj⟩, hj, hs⟩ := e'
  obtain rfl : U = V := hnhd
  obtain rfl : i = j := ContinuousMap.ext fun x ↦ Subtype.ext (hcoe x)
  obtain rfl : r = s := ContinuousMap.ext fun z ↦ h z z.property z.property
  rfl

/-- The inclusion into the open domain of the retraction is `C^n`. -/
theorem contMDiff_incl : ContMDiff I J n e.incl :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 e.contMDiff_coe_incl

/-! ### The composite of the retraction and the embedding -/

open Classical in
/-- The composite `e ∘ r` of the retraction `r` with the embedding `e`, extended by the
identity to a map `N → N`. -/
def projection (z : N) : N :=
  if h : z ∈ e.nhd then e (e.retract ⟨z, h⟩) else z

/-- On the domain of the retraction, `projection` is `e ∘ r`. -/
theorem projection_of_mem {z : N} (h : z ∈ e.nhd) : e.projection z = e (e.retract ⟨z, h⟩) :=
  dite_eq_left h

/-- On the domain of the retraction, `projection` is `e ∘ r`. -/
@[simp]
theorem projection_coe (z : e.nhd) : e.projection z = e (e.retract z) :=
  e.projection_of_mem z.property

/-- Off the domain of the retraction, `projection` is the identity. -/
theorem projection_of_notMem {z : N} (h : z ∉ e.nhd) : e.projection z = z :=
  dite_eq_right h

/-- The projection fixes the points of the image. -/
@[simp]
theorem projection_apply (x : M) : e.projection (e x) = e x := by
  rw [e.projection_of_mem (e.apply_mem_nhd x), e.retract_apply]

/-- The projection sends the domain of the retraction into the image of the embedding. -/
theorem projection_mem_range {z : N} (h : z ∈ e.nhd) : e.projection z ∈ range e :=
  e.projection_of_mem h ▸ mem_range_self _

/-- The projection is idempotent. -/
@[simp]
theorem projection_projection (z : N) : e.projection (e.projection z) = e.projection z := by
  by_cases h : z ∈ e.nhd
  · rw [e.projection_of_mem h, e.projection_apply]
  · rw [e.projection_of_notMem h, e.projection_of_notMem h]

/-- On the domain of the retraction, the image of the embedding is the fixed-point set of the
projection. -/
theorem projection_eq_self_iff {z : N} (h : z ∈ e.nhd) : e.projection z = z ↔ z ∈ range e := by
  refine ⟨fun hz ↦ hz ▸ e.projection_mem_range h, ?_⟩
  rintro ⟨x, rfl⟩
  exact e.projection_apply x

/-- The projection is `C^n` on the domain of the retraction. -/
theorem contMDiffOn_projection : ContMDiffOn J J n e.projection e.nhd := fun z hz ↦
  ((contMDiffAt_subtype_iff (x := ⟨z, hz⟩)).1 (((e.contMDiff.comp e.contMDiff_retract).congr
    e.projection_coe) ⟨z, hz⟩)).contMDiffWithinAt

/-! ### The retraction as a map on the ambient manifold -/

section Extend

variable [Nonempty M]

open Classical in
/-- The retraction, extended to a map on `N` by a constant junk value off its domain. -/
def retractExtend (z : N) : M :=
  if h : z ∈ e.nhd then e.retract ⟨z, h⟩ else Classical.arbitrary M

/-- On its domain, the extended retraction is the retraction. -/
theorem retractExtend_of_mem {z : N} (h : z ∈ e.nhd) : e.retractExtend z = e.retract ⟨z, h⟩ :=
  dite_eq_left h

/-- On its domain, the extended retraction is the retraction. -/
@[simp]
theorem retractExtend_coe (z : e.nhd) : e.retractExtend z = e.retract z :=
  e.retractExtend_of_mem z.property

/-- The extended retraction is a left inverse of the embedding. -/
@[simp]
theorem retractExtend_apply (x : M) : e.retractExtend (e x) = x := by
  rw [e.retractExtend_of_mem (e.apply_mem_nhd x), e.retract_apply]

/-- On the domain of the retraction, the projection is the extended retraction followed by the
embedding. -/
theorem apply_retractExtend {z : N} (h : z ∈ e.nhd) : e (e.retractExtend z) = e.projection z := by
  rw [e.retractExtend_of_mem h, e.projection_of_mem h]

/-- The extended retraction is `C^n` on the domain of the retraction. -/
theorem contMDiffOn_retractExtend : ContMDiffOn J I n e.retractExtend e.nhd := fun z hz ↦
  ((contMDiffAt_subtype_iff (x := ⟨z, hz⟩)).1
    (e.contMDiff_retract.congr e.retractExtend_coe ⟨z, hz⟩)).contMDiffWithinAt

end Extend

/-! ### The differential of the projection -/

/-- The projection is `C^n` at the points of the image. -/
theorem contMDiffAt_projection (x : M) : ContMDiffAt J J n e.projection (e x) :=
  e.contMDiffOn_projection.contMDiffAt (e.nhd.isOpen.mem_nhds (e.apply_mem_nhd x))

/-- **The differential of the projection fixes tangent vectors**:
`d(e ∘ r)_{e x} ∘ de_x = de_x`. -/
theorem mfderiv_projection_comp_mfderiv (hn : n ≠ 0) (x : M) :
    (mfderiv J J e.projection (e x)).comp (mfderiv I J e x) = mfderiv I J e x := by
  have hcomp : e.projection ∘ e = e := funext e.projection_apply
  exact (mfderiv_comp x ((e.contMDiffAt_projection x).mdifferentiableAt hn)
    (e.contMDiff.mdifferentiableAt hn)).symm.trans (by rw [hcomp])

/-- The range of the differential of the projection at a point of the image is the tangent space of
the embedded manifold: `d(e ∘ r)_{e x} (T_{e x} N) = de_x (T_x M)`. -/
theorem range_mfderiv_projection (hn : n ≠ 0) (x : M) :
    (mfderiv J J e.projection (e x)).range = (mfderiv I J e x).range := by
  have : Nonempty M := ⟨x⟩
  have hnhds : (e.nhd : Set N) ∈ 𝓝 (e x) := e.nhd.isOpen.mem_nhds (e.apply_mem_nhd x)
  have hr : MDifferentiableAt J I e.retractExtend (e x) :=
    (e.contMDiffOn_retractExtend.contMDiffAt hnhds).mdifferentiableAt hn
  have hcomp := mfderiv_comp (e x) (e.contMDiff.mdifferentiableAt hn) hr
  have heq : e ∘ e.retractExtend =ᶠ[𝓝 (e x)] e.projection :=
    Filter.eventuallyEq_of_mem hnhds fun _ ↦ e.apply_retractExtend
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨mfderiv J I e.retractExtend (e x) v, ?_⟩
    have hv := DFunLike.congr_fun (heq.mfderiv_eq.symm.trans hcomp) v
    rw [e.retractExtend_apply] at hv
    exact hv.symm
  · rintro _ ⟨u, rfl⟩
    exact ⟨mfderiv I J e x u, DFunLike.congr_fun (e.mfderiv_projection_comp_mfderiv hn x) u⟩

/-- The differential of the retraction is a left inverse of the differential of the embedding. -/
theorem mfderiv_retractExtend_comp_mfderiv [Nonempty M] (hn : n ≠ 0) (x : M) :
    (mfderiv J I e.retractExtend (e x)).comp (mfderiv I J e x) = .id 𝕜 (TangentSpace I x) := by
  have hr : MDifferentiableAt J I e.retractExtend (e x) := (e.contMDiffOn_retractExtend.contMDiffAt
    (e.nhd.isOpen.mem_nhds (e.apply_mem_nhd x))).mdifferentiableAt hn
  have hcomp : e.retractExtend ∘ e = id := funext e.retractExtend_apply
  exact (mfderiv_comp x hr (e.contMDiff.mdifferentiableAt hn)).symm.trans
    (by rw [hcomp, mfderiv_id])

include e in
/-- If the model of `N` is a Banach space, then so is the model of a nonempty manifold `M` with a
smooth retractive embedding into `N`. -/
theorem completeSpace [Nonempty M] [CompleteSpace E'] (hn : n ≠ 0) : CompleteSpace E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have : Nonempty M := ⟨x⟩
  exact ContinuousLinearMap.HasLeftInverse.completeSpace (E := E) (F := E')
    (L := mfderiv I J e x) ⟨mfderiv J I e.retractExtend (e x),
      DFunLike.congr_fun (e.mfderiv_retractExtend_comp_mfderiv hn x)⟩

/-! ### Constructions -/

/-- A smooth retractive embedding from a `C^n` map `f : M → N` and a map `r : N → M` which is `C^n`
on an open set `U` containing the image of `f` and satisfies `r (f x) = x`. -/
def ofContMDiffOn (f : M → N) (hf : ContMDiff I J n f) (U : Opens N) (hU : range f ⊆ U) (r : N → M)
    (hr : ContMDiffOn J I n r U) (hrf : LeftInverse r f) :
    SmoothRetractiveEmbedding I J n M N where
  nhd := U
  incl := ⟨fun x ↦ ⟨f x, hU (mem_range_self x)⟩, hf.continuous.subtype_mk _⟩
  retract := ⟨fun z ↦ r z, hr.continuousOn.comp_continuous continuous_subtypeVal Subtype.property⟩
  retract_incl := hrf
  contMDiff_coe_incl := hf
  contMDiff_retract z := contMDiffAt_subtype_iff.2 (hr.contMDiffAt (U.isOpen.mem_nhds z.property))

section OfContMDiffOn

variable {f : M → N} {hf : ContMDiff I J n f} {U : Opens N} {hU : range f ⊆ U} {r : N → M}
  {hr : ContMDiffOn J I n r U} {hrf : LeftInverse r f}

@[simp]
theorem coe_ofContMDiffOn : ⇑(ofContMDiffOn f hf U hU r hr hrf) = f :=
  (rfl)

@[simp]
theorem nhd_ofContMDiffOn : (ofContMDiffOn f hf U hU r hr hrf).nhd = U :=
  (rfl)

@[simp]
theorem retract_ofContMDiffOn (z : (ofContMDiffOn f hf U hU r hr hrf).nhd) :
    (ofContMDiffOn f hf U hU r hr hrf).retract z = r z :=
  (rfl)

theorem projection_ofContMDiffOn {z : N} (hz : z ∈ U) :
    (ofContMDiffOn f hf U hU r hr hrf).projection z = f (r z) :=
  (ofContMDiffOn f hf U hU r hr hrf).projection_of_mem hz

end OfContMDiffOn

end SmoothRetractiveEmbedding

end Defs

/-! ### Immersions from retractions -/

namespace SmoothRetractiveEmbedding

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'} [I.Boundaryless] [J.Boundaryless]
  {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J n N]
  (e : SmoothRetractiveEmbedding I J n M N)

/-- **Retractive embeddings are immersions.** Between manifolds without boundary, the model of the
ambient manifold being complete, a smooth retractive embedding of class `C^n`, `1 ≤ n`, is an
immersion at every point: the differential of the retraction is a left inverse of that of the
embedding. -/
theorem isImmersionAt [CompleteSpace E'] (hn : 1 ≤ n) (x : M) : IsImmersionAt I J n e x := by
  have : Nonempty M := ⟨x⟩
  exact e.contMDiff.contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id (g := e.retractExtend)
    isOpen_univ (mem_univ x) hn ((e.contMDiffOn_retractExtend.contMDiffAt
      (e.nhd.isOpen.mem_nhds (e.apply_mem_nhd x))).mdifferentiableAt (zero_lt_one.trans_le hn).ne')
    (.of_forall e.retractExtend_apply)

/-- Between manifolds without boundary, the model of the ambient manifold being
finite-dimensional, a smooth retractive embedding of class `C^n`, `1 ≤ n`, is a `C^n` embedding in
the sense of `Manifold.IsSmoothEmbedding`. -/
theorem isSmoothEmbedding [FiniteDimensional 𝕜 E'] (hn : 1 ≤ n) : IsSmoothEmbedding I J n e :=
  have : CompleteSpace E' := FiniteDimensional.completeSpace 𝕜 E'
  ⟨isImmersion_iff_forall_isImmersionAt.2 (e.isImmersionAt hn), e.isEmbedding⟩

end SmoothRetractiveEmbedding

/-! ### Embeddings into normed spaces -/

namespace SmoothRetractiveEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (e : SmoothRetractiveEmbedding I 𝓘(𝕜, F) n M F)

/-- For an embedding into a normed space, the derivative of the projection at `e x` fixes the
tangent vectors `de_x u`. -/
theorem fderiv_projection_mvfderiv (hn : n ≠ 0) (x : M) (u : TangentSpace I x) :
    fderiv 𝕜 e.projection (e x) (mvfderiv I e x u) = mvfderiv I e x u := by
  have h := mvfderiv_comp_apply x ((e.contMDiffAt_projection x).mdifferentiableAt hn)
    (e.contMDiff.mdifferentiableAt hn) u
  rw [show e.projection ∘ e = e from funext e.projection_apply, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply] at h
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply] at h ⊢
  exact h.symm

/-- For an embedding into a normed space, the range of the derivative of the projection at `e x` is
the tangent space of the embedded manifold. -/
theorem range_fderiv_projection (hn : n ≠ 0) (x : M) :
    (fderiv 𝕜 e.projection (e x)).range = (mvfderiv I e x).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    set w := (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (e x)).symm v with hw
    obtain ⟨u, hu⟩ : mfderiv 𝓘(𝕜, F) 𝓘(𝕜, F) e.projection (e x) w ∈
        (mfderiv I 𝓘(𝕜, F) e x).range :=
      e.range_mfderiv_projection hn x ▸ LinearMap.mem_range_self _ w
    refine ⟨u, ?_⟩
    calc mvfderiv I e x u
        = NormedSpace.fromTangentSpace (e x) (mfderiv I 𝓘(𝕜, F) e x u) :=
          mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _
      _ = NormedSpace.fromTangentSpace (e.projection (e x))
            (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, F) e.projection (e x) w) := by
          rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
          exact hu
      _ = mvfderiv 𝓘(𝕜, F) e.projection (e x) w :=
          (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).symm
      _ = fderiv 𝕜 e.projection (e x) v := by
          rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hw,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  · rintro _ ⟨u, rfl⟩
    exact ⟨mvfderiv I e x u, e.fderiv_projection_mvfderiv hn x u⟩

/-- For an embedding into a normed space, the derivative of the projection at a point of the image
is idempotent. -/
theorem isIdempotentElem_fderiv_projection (hn : n ≠ 0) (x : M) :
    IsIdempotentElem (fderiv 𝕜 e.projection (e x)) := by
  ext v
  obtain ⟨u, hu⟩ : fderiv 𝕜 e.projection (e x) v ∈ (mvfderiv I e x).range :=
    e.range_fderiv_projection hn x ▸ LinearMap.mem_range_self _ v
  rw [ContinuousLinearMap.coe_coe] at hu
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← hu,
    e.fderiv_projection_mvfderiv hn]

end SmoothRetractiveEmbedding

end TauCeti

/-! ### Complemented subspaces -/

namespace Submodule

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] (p : Submodule 𝕜 F)

/-- The inclusion of a subspace `p` which has a bounded projection `P`, with the retraction `P` of
the whole space onto `p`. -/
def smoothRetractiveEmbedding (n : ℕ∞ω) (P : F →L[𝕜] p) (hP : ∀ x : p, P x = x) :
    SmoothRetractiveEmbedding 𝓘(𝕜, p) 𝓘(𝕜, F) n p F :=
  .ofContMDiffOn (↑) p.subtypeL.contMDiff ⊤ (subset_univ _) P P.contMDiff.contMDiffOn hP

variable {n : ℕ∞ω} (P : F →L[𝕜] p) (hP : ∀ x : p, P x = x)

@[simp]
theorem coe_smoothRetractiveEmbedding : ⇑(p.smoothRetractiveEmbedding n P hP) = ((↑) : p → F) :=
  (rfl)

@[simp]
theorem nhd_smoothRetractiveEmbedding : (p.smoothRetractiveEmbedding n P hP).nhd = ⊤ :=
  (rfl)

@[simp]
theorem retract_smoothRetractiveEmbedding (z : (p.smoothRetractiveEmbedding n P hP).nhd) :
    (p.smoothRetractiveEmbedding n P hP).retract z = P z :=
  (rfl)

/-- The ambient projection of a complemented closed subspace is the given linear projection. -/
@[simp]
theorem projection_smoothRetractiveEmbedding (z : F) :
    (p.smoothRetractiveEmbedding n P hP).projection z = P z :=
  SmoothRetractiveEmbedding.projection_ofContMDiffOn (Opens.mem_top z)

end Submodule
