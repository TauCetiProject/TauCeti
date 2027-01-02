/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.TangentSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Glancing vectors at the boundary

The glancing set in the tangent bundle is the image of the tangent map of the boundary
inclusion. It includes the zero vectors over the boundary. Its intersection with the unit
sphere bundle gives the glancing directions of Paternain–Salo–Uhlmann, *Geometric Inverse
Problems, with Emphasis on Two Dimensions*, §3.1.

`TauCeti.isClosed_setOf_isGlancing` and `TauCeti.isGlancing_tangentMap_iff` show that this
set is closed and intrinsic already for a C¹ manifold. In particular the nonzero
non-glancing vectors, where one studies smoothness of the geodesic exit time, form an open set.
-/

public section

open Bundle Filter Set
open scoped Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {z : TangentBundle (𝓡∂ (n + 1)) M}

/-- A vector is glancing if it lies over the boundary and is tangent to the boundary there. -/
def _root_.TangentBundle.IsGlancing (z : TangentBundle (𝓡∂ (n + 1)) M) : Prop :=
  ∃ h : z.proj ∈ (𝓡∂ (n + 1)).boundary M, z.snd ∈ boundaryTangentSpace ⟨z.proj, h⟩

open TangentBundle (IsGlancing)

/-- The base point and velocity conditions for glancing. -/
theorem isGlancing_iff :
    IsGlancing z ↔ ∃ h : z.proj ∈ (𝓡∂ (n + 1)).boundary M,
      z.snd ∈ boundaryTangentSpace ⟨z.proj, h⟩ :=
  Iff.rfl

/-- The base point of a glancing vector lies on the boundary. -/
theorem _root_.TangentBundle.IsGlancing.mem_boundary (h : IsGlancing z) :
    z.proj ∈ (𝓡∂ (n + 1)).boundary M :=
  h.fst

/-- At a known boundary point only tangency needs to be tested. -/
theorem _root_.TangentBundle.isGlancing_iff_mem_boundaryTangentSpace
    (z : TangentBundle (𝓡∂ (n + 1)) M)
    (h : z.proj ∈ (𝓡∂ (n + 1)).boundary M) :
    IsGlancing z ↔ z.snd ∈ boundaryTangentSpace ⟨z.proj, h⟩ :=
  ⟨fun hz ↦ hz.snd, fun hv ↦ ⟨h, hv⟩⟩

/-- The zero vector is glancing exactly over the boundary. -/
@[simp]
theorem isGlancing_mk_zero_iff (x : M) :
    IsGlancing (TotalSpace.mk' _ x (0 : TangentSpace (𝓡∂ (n + 1)) x)) ↔
      x ∈ (𝓡∂ (n + 1)).boundary M :=
  ⟨IsGlancing.mem_boundary, fun hx ↦ ⟨hx, Submodule.zero_mem _⟩⟩

/-- Normalizing a nonzero velocity leaves the glancing test unchanged, as does any
rescaling by a nonzero factor. -/
@[simp]
theorem isGlancing_mk_smul_iff {x : M} {a : ℝ} (ha : a ≠ 0)
    (v : TangentSpace (𝓡∂ (n + 1)) x) :
    IsGlancing (TotalSpace.mk' _ x (a • v)) ↔ IsGlancing (TotalSpace.mk' _ x v) := by
  simp only [isGlancing_iff, TotalSpace.mk', Submodule.smul_mem_iff _ ha]

/-- Reversing a velocity preserves glancing. -/
@[simp]
theorem _root_.TangentSpace.isGlancing_mk_neg_iff {x : M} (v : TangentSpace (𝓡∂ (n + 1)) x) :
    IsGlancing (TotalSpace.mk' _ x (-v)) ↔ IsGlancing (TotalSpace.mk' _ x v) := by
  simp [isGlancing_iff]

/-- In dimension one the only glancing vectors are the zero vectors over boundary points. -/
theorem isGlancing_iff_of_dim_one {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace (0 + 1)) P] {w : TangentBundle (𝓡∂ (0 + 1)) P} :
    IsGlancing w ↔ w.proj ∈ (𝓡∂ (0 + 1)).boundary P ∧ w.snd = 0 := by
  constructor
  · rintro ⟨hb, hv⟩
    rw [Submodule.finrank_eq_zero.mp (finrank_boundaryTangentSpace _), Submodule.mem_bot] at hv
    exact ⟨hb, hv⟩
  · rintro ⟨hb, hv⟩
    exact ⟨hb, hv.symm ▸ Submodule.zero_mem _⟩

/-- Glancing vectors are exactly the image of the tangent bundle of the boundary. -/
theorem range_tangentMap_subtypeVal_boundary :
    range (tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) = {z | IsGlancing z} := by
  ext w
  constructor
  · rintro ⟨⟨q, u⟩, rfl⟩
    simp only [mem_ofPred_eq, isGlancing_iff, tangentMap_proj, tangentMap_snd]
    exact ⟨q.property, mfderiv_subtypeVal_mem_boundaryTangentSpace q u⟩
  · obtain ⟨x, v⟩ := w
    rintro ⟨hx, hv⟩
    rw [boundaryTangentSpace_def, LinearMap.mem_range] at hv
    obtain ⟨u, hu⟩ := hv
    rw [ContinuousLinearMap.coe_coe] at hu
    refine ⟨⟨⟨x, hx⟩, u⟩, TotalSpace.ext tangentMap_proj (heq_of_eq ?_)⟩
    rw [tangentMap_snd]
    exact hu

variable [IsManifold (𝓡∂ (n + 1)) 1 M]

/-- The glancing set is closed in the ambient tangent bundle, even without a metric. -/
theorem isClosed_setOf_isGlancing :
    IsClosed {z : TangentBundle (𝓡∂ (n + 1)) M | IsGlancing z} := by
  refine isClosed_iff_frequently.mpr fun z hz ↦ ?_
  have hp : Continuous (fun w : TangentBundle (𝓡∂ (n + 1)) M ↦ w.proj) :=
    FiberBundle.continuous_proj _ _
  have hb := ((𝓡∂ (n + 1)).isClosed_boundary (M := M) one_ne_zero).mem_of_frequently_of_tendsto
    (hz.mono fun _ hw ↦ IsGlancing.mem_boundary hw) (hp.tendsto z)
  -- Read all nearby velocities in the same chart, centred at the limiting base point.
  let e := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) z.proj
  let f := fun w : TangentBundle (𝓡∂ (n + 1)) M ↦ (e w).2 0
  have hf : ContinuousAt f z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.continuousAt.comp
      (e.continuousAt FiberBundle.mem_trivializationAt_proj_source).snd
  have key (w : TangentBundle (𝓡∂ (n + 1)) M)
      (hw : w.proj ∈ (𝓡∂ (n + 1)).boundary M)
      (hs : w.proj ∈ (extChartAt (𝓡∂ (n + 1)) z.proj).source) :
      IsGlancing w ↔ f w = 0 := by
    rw [w.isGlancing_iff_mem_boundaryTangentSpace hw,
      mem_boundaryTangentSpace_iff_tangentCoordChange hs]
    cases w
    simp only [f, e, TangentBundle.trivializationAt_snd_eq_tangentCoordChange]
  refine (key z hb (mem_extChartAt_source _)).mpr ?_
  have hs := (hp.tendsto z).eventually (extChartAt_source_mem_nhds (I := 𝓡∂ (n + 1)) z.proj)
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    ((hz.and_eventually hs).mono fun w hw ↦ (key w (IsGlancing.mem_boundary hw.1) hw.2).mp hw.1)
    hf.tendsto

/-- The nonzero non-glancing vectors form an open set in the tangent bundle. -/
theorem isOpen_setOf_ne_zero_and_not_isGlancing :
    IsOpen {z : TangentBundle (𝓡∂ (n + 1)) M | z.snd ≠ 0 ∧ ¬ IsGlancing z} := by
  have heq : {z : TangentBundle (𝓡∂ (n + 1)) M | z.snd ≠ 0 ∧ ¬ IsGlancing z} =
      zeroSectionCompl _ (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) ∩ {z | IsGlancing z}ᶜ := by
    ext
    simp
  rw [heq]
  exact (isOpen_zeroSectionCompl ℝ _ _).inter isClosed_setOf_isGlancing.isOpen_compl

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- A diffeomorphism preserves and reflects glancing, in particular a Riemannian isometry. -/
theorem isGlancing_tangentMap_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
    {k : WithTop ℕ∞} (hk : k ≠ 0) (Φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ N)
    (z : TangentBundle (𝓡∂ (n + 1)) M) :
    IsGlancing (tangentMap (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ z) ↔ IsGlancing z := by
  obtain ⟨x, v⟩ := z
  simp only [isGlancing_iff, tangentMap_proj, tangentMap_snd]
  have hb : Φ x ∈ (𝓡∂ (n + 1)).boundary N ↔ x ∈ (𝓡∂ (n + 1)).boundary M := by
    rw [← mem_preimage, Φ.preimage_boundary hk]
  constructor
  · rintro ⟨hy, hv⟩
    have hz := hb.mp hy
    exact ⟨hz, (mfderiv_mem_boundaryTangentSpace_iff hk Φ ⟨x, hz⟩).mp hv⟩
  · rintro ⟨hz, hv⟩
    exact ⟨hb.mpr hz, (mfderiv_mem_boundaryTangentSpace_iff hk Φ ⟨x, hz⟩).mpr hv⟩

end TauCeti
