/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Topology.EMetricSpace.Component
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Escape
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

/-!
# Normal domains in open Riemannian submanifolds

Let `W` be an open subset of a Riemannian manifold `M`, with the restricted metric, and let `U` be
a normal domain of `M` at a point `p ∈ W`. If `exp_p` maps `U` into `W`, then the radial geodesics
of `U` stay in `W`, so `U`, read in the tangent space of `W` at `p`, is a normal domain of `W`.

This lets results on normal balls that are proved for metric spaces be applied in an extended metric
space, on the finite-distance component of the centre.

## Main results

* `TauCeti.Manifold.IsNormalDomain.preimage_mfderiv_subtype_val`: a normal domain of `M` whose
  exponential image lies in an open set `W` is a normal domain of `W`.
* `TauCeti.Manifold.IsNormalDomain.eballTopOpens_ball`: a normal ball at a point of an extended
  metric space is a normal ball of the finite-distance component of that point.
-/

public section

open Bundle Function Set TopologicalSpace
open scoped ContDiff Manifold TauCeti

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {W : Opens M} {p : W} {U : Set (TangentSpace I (p : M))}

/-- If the exponential image of a normal domain `U` lies in the open set `W`, then the tangent
vectors of `W` that belong to `U` lie in the domain of the exponential map of `W`. -/
private theorem mem_expDomain_of_mfderiv_subtype_val_mem (h : IsNormalDomain I M (p : M) U)
    (hW : riemannianExp I M (p : M) '' U ⊆ W) {v : TangentSpace I p}
    (hv : mfderiv I I (Subtype.val : W → M) p v ∈ U) : v ∈ expDomain I W p := by
  set w := mfderiv I I (Subtype.val : W → M) p v
  have hU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • w ∈ U := h.smul_mem hv ht.1 ht.2
  -- The radial geodesic of `M` over `[0, 1]` has compact image, which lies in `W`. The geodesic of
  -- `W` stays in this image, so it is defined at time `1`.
  let S : Set M := (fun t : ℝ ↦ riemannianExp I M (p : M) (t • w)) '' Icc 0 1
  have hS : IsCompact S :=
    isCompact_Icc.image_of_continuousOn <| (continuousOn_riemannianExp (p : M)).comp
      (continuous_id.smul continuous_const).continuousOn fun t ht ↦ h.subset_expDomain (hU t ht)
  have hSW : S ⊆ range (Subtype.val : W → M) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨_, hW (mem_image_of_mem _ (hU t ht))⟩, rfl⟩
  have hSc : IsCompact ((Subtype.val : W → M) ⁻¹' S) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hSW).2 hS
  refine mem_expDomain_iff.2
    (mem_geodesicInterval_of_isCompact_of_mapsTo_Ico hSc zero_le_one fun t ht ↦ ?_)
  exact ⟨t, Ico_subset_Icc_self ht.1, (riemannianExp_smul _ _ _).trans
    ((IsLocalRiemannianIsometry.subtype_val W).maximalGeodesic_mfderiv_of_mem ht.2)⟩

/-- **Normal domains of open submanifolds.** Let `U` be a normal domain of `M` at a point `p` of
the open set `W`, with `exp_p(U) ⊆ W`. Then `U`, read in the tangent space of `W` at `p`, is a
normal domain for the restricted metric of `W`. -/
theorem IsNormalDomain.preimage_mfderiv_subtype_val (h : IsNormalDomain I M (p : M) U)
    (hW : riemannianExp I M (p : M) '' U ⊆ W) :
    IsNormalDomain I W p (mfderiv I I (Subtype.val : W → M) p ⁻¹' U) :=
  (IsLocalRiemannianIsometry.subtype_val (I := I) W).isNormalDomain_preimage_mfderiv h
    fun _ hv ↦ mem_expDomain_of_mfderiv_subtype_val_mem h hW hv

/-- **Normal balls of the finite-distance component.** If `0 < R` and the tangent ball of radius `R`
lies in a normal domain at a point `p` of an extended metric space, then the tangent ball of radius
`R` of the finite-distance component of `p` is a normal domain of that component at `p`. -/
theorem IsNormalDomain.eballTopOpens_ball {M : Type*} [EMetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {p : M} {U : Set (TangentSpace I p)} {R : ℝ} (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 R ⊆ U) (hR : 0 < R) :
    IsNormalDomain I (eballTopOpens p) (eballTopOpens.self p) (Metric.ball 0 R) := by
  have hp := IsNormalDomain.preimage_mfderiv_subtype_val (p := eballTopOpens.self p)
    (h.ball hU hR) (by
      rw [h.image_riemannianExp_ball hU]
      exact Metric.eball_subset_eball le_top)
  convert hp using 1
  ext v
  simp only [mem_preimage, mem_ball_zero_iff,
    (IsLocalRiemannianIsometry.subtype_val (I := I) (eballTopOpens p)).norm_mfderiv]

end TauCeti.Manifold
