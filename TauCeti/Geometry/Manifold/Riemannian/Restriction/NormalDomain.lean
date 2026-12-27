/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Topology.EMetricSpace.Component
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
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
  -- The times at which the ray through `w` lies in `U` contain an open interval around `[0, 1]`.
  have hopen : IsOpen {t : ℝ | t • w ∈ U} :=
    h.isOpen.preimage (continuous_id.smul continuous_const)
  obtain ⟨a, ha, haU⟩ := exists_Ioc_subset_of_mem_nhds
    (hopen.mem_nhds (show (0 : ℝ) • w ∈ U by rw [zero_smul]; exact h.zero_mem)) ⟨-1, by simp⟩
  obtain ⟨b, hb, hbU⟩ := exists_Ico_subset_of_mem_nhds
    (hopen.mem_nhds (show (1 : ℝ) • w ∈ U by rwa [one_smul])) ⟨2, by simp⟩
  have hray (t : ℝ) (ht : t ∈ Ioo a b) : t • w ∈ U := by
    rcases le_total t 0 with h0 | h0
    · exact haU ⟨ht.1, h0⟩
    · rcases le_total t 1 with h1 | h1
      · exact h.smul_mem hv h0 h1
      · exact hbU ⟨h1, ht.2⟩
  let γ := maximalGeodesic I M (p : M) w
  have hγW (t : ℝ) (ht : t ∈ Ioo a b) : γ t ∈ W := by
    rw [show γ t = riemannianExp I M (p : M) (t • w) from (riemannianExp_smul _ _ _).symm]
    exact hW (mem_image_of_mem _ (hray t ht))
  have hsub : Ioo a b ⊆ geodesicInterval I M (p : M) w := fun t ht ↦
    mem_geodesicInterval_iff_smul_mem_expDomain.2 (h.subset_expDomain (hray t ht))
  -- Read the radial geodesic as a curve in `W`.
  classical
  let η : ℝ → W := fun t ↦ if ht : t ∈ Ioo a b then ⟨γ t, hγW t ht⟩ else p
  have heq : EqOn ((Subtype.val : W → M) ∘ η) γ (Ioo a b) := fun t ht ↦ by
    simp only [comp_apply, η, ht, ↓reduceDIte]
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, zero_lt_one.trans hb⟩
  have hf := IsLocalRiemannianIsometry.subtype_val (I := I) W
  have hγ : IsGeodesicCurveOnFrom I ((Subtype.val : W → M) ∘ η) (Ioo a b) (p : M) w :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (p : M) w).mono (uniqueDiffOn_Ioo a b) hsub h0).congr
      heq
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) I 2 η (Ioo a b) :=
    (ContMDiffOn.subtypeVal_comp_iff W η _).1 hγ.isGeodesicCurveOn.contMDiffOn
  have hηp : η 0 = p := Subtype.ext ((heq h0).trans (maximalGeodesic_zero _ _))
  exact mem_expDomain_iff.2 (mem_geodesicInterval_iff.2
    ⟨η, a, b, (hf.isGeodesicCurveOnFrom_comp_iff hη hηp).1 hγ, ⟨ha.trans zero_lt_one, hb⟩⟩)

/-- **Normal domains of open submanifolds.** Let `U` be a normal domain of `M` at a point `p` of
the open set `W`, with `exp_p(U) ⊆ W`. Then `U`, read in the tangent space of `W` at `p`, is a
normal domain for the restricted metric of `W`. -/
theorem IsNormalDomain.preimage_mfderiv_subtype_val (h : IsNormalDomain I M (p : M) U)
    (hW : riemannianExp I M (p : M) '' U ⊆ W) :
    IsNormalDomain I W p (mfderiv I I (Subtype.val : W → M) p ⁻¹' U) := by
  have hf := IsLocalRiemannianIsometry.subtype_val (I := I) W
  have hdom : mfderiv I I (Subtype.val : W → M) p ⁻¹' U ⊆ expDomain I W p :=
    fun v hv ↦ mem_expDomain_of_mfderiv_subtype_val_mem h hW hv
  have hcomm (v : TangentSpace I p) (hv : v ∈ mfderiv I I (Subtype.val : W → M) p ⁻¹' U) :
      riemannianExp I M (p : M) (mfderiv I I (Subtype.val : W → M) p v) =
        (riemannianExp I W p v : M) := hf.riemannianExp_mfderiv_of_mem (hdom hv)
  have hopen : IsOpen (mfderiv I I (Subtype.val : W → M) p ⁻¹' U) :=
    h.isOpen.preimage (mfderiv I I (Subtype.val : W → M) p).continuous
  refine ⟨hopen, by rw [mem_preimage, map_zero]; exact h.zero_mem, ?_, hdom,
    fun u hu v hv huv ↦ ?_, ?_⟩
  · have := h.starConvex
    rw [← map_zero (mfderiv I I (Subtype.val : W → M) p)] at this
    exact this.linear_preimage (mfderiv I I (Subtype.val : W → M) p).toLinearMap
  · refine hf.mfderiv_injective p (h.injOn hu hv ?_)
    rw [hcomm u hu, hcomm v hv, huv]
  · rintro ⟨v, hv⟩
    obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv p
    have he' : ⇑e = mfderiv I I (Subtype.val : W → M) p := funext he
    have hed : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I (p : M)) ∞
        (mfderiv I I (Subtype.val : W → M) p) v := by
      simpa only [ContinuousLinearEquiv.coe_toDiffeomorph,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, he'] using
        e.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v
    have hcomp := IsLocalDiffeomorphAt.comp (hf := hed) (hg := h.isLocalDiffeomorphOn ⟨_, hv⟩)
    refine (hcomp.congr_of_eventuallyEq ?_).of_comp_left
      (hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl (riemannianExp I W p v))
      (continuousAt_riemannianExp (hdom hv))
    filter_upwards [hopen.mem_nhds hv] with u hu
    exact (hcomm u hu).symm

/-- **Normal balls of the finite-distance component.** If the tangent ball of radius `R` lies in a
normal domain at a point `p` of an extended metric space, then the tangent ball of radius `R` of the
finite-distance component of `p` is a normal domain of that component at `p`. -/
theorem IsNormalDomain.eballTopOpens_ball {M : Type*} [EMetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {p : M} {U : Set (TangentSpace I p)} {R : ℝ} (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 R ⊆ U) (hR : 0 < R) :
    IsNormalDomain I (eballTopOpens p) ⟨p, Metric.mem_eball_self ENNReal.zero_lt_top⟩
      (Metric.ball 0 R) := by
  let c : eballTopOpens p := ⟨p, Metric.mem_eball_self ENNReal.zero_lt_top⟩
  have hp := IsNormalDomain.preimage_mfderiv_subtype_val (W := eballTopOpens p) (p := c)
    (h.ball hU hR) (by
      rw [h.image_riemannianExp_ball hU]
      exact Metric.eball_subset_eball le_top)
  convert hp using 1
  obtain ⟨e, he⟩ := (IsLocalRiemannianIsometry.subtype_val (I := I)
    (eballTopOpens p)).exists_linearIsometryEquiv_eq_mfderiv c
  ext v
  refine mem_ball_zero_iff.trans (Iff.trans ?_ mem_ball_zero_iff.symm)
  rw [← he v, e.norm_map]

end TauCeti.Manifold
