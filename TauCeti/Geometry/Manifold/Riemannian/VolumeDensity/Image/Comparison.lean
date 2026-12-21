/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Restriction
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Riemannian volume distortion under a local immersion

On an open domain, the target volume of an injective image in equal dimensions
is the volume for the pullback metric. Comparing its density with the original
density bounds the volume loss and gain on measurable subsets.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

/-- Two-sided bounds for the differential give volume comparison on every measurable subset
of the open comparison region where the map is injective. Source and target must have the
same dimension, and the bound on the inverse tangent norm is expressed on source vectors. -/
theorem riemannianVolume_image_bounds_of_norm_mfderiv {f : M → N} (U : Opens M)
    (hf : ContMDiffOn I J 1 f U)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {s : Set M} (hs : MeasurableSet s) (hsU : s ⊆ U) (hinj : InjOn f s)
    {c : ℝ} (hc : 0 ≤ c)
    (hup : ∀ x ∈ s, ∀ v : TangentSpace I x, ‖mfderiv I J f x v‖ ≤ c * ‖v‖)
    (hlo : ∀ x ∈ s, ∀ v : TangentSpace I x, ‖v‖ ≤ c * ‖mfderiv I J f x v‖) :
    riemannianVolume J N (f '' s) ≤ ENNReal.ofReal c ^ Module.finrank ℝ E *
      riemannianVolume I M s ∧
    riemannianVolume I M s ≤ ENNReal.ofReal c ^ Module.finrank ℝ E *
      riemannianVolume J N (f '' s) := by
  let : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let : IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  -- The lower norm bound places the measured set inside the open injective-differential locus.
  let V : Opens M := ⟨_, hf.isOpen_injective_mfderiv U.isOpen le_rfl⟩
  have hsV : s ⊆ V := fun x hx ↦
    ⟨hsU hx, (ContinuousLinearMap.antilipschitz_of_bound _ (K := ⟨c, hc⟩) (hlo x hx)).injective⟩
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := 0) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let gV := g.restrictOpenTangentSpace V
  let h := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := J) (n := 0) (F := F) (V := fun y : N ↦ TangentSpace J y)
  let fV : V → N := f ∘ Subtype.val
  have hfV : ContMDiff I J 1 fV := hf.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property.1
  have hiV (x : V) : Function.Injective (mfderiv I J fV x) :=
    Manifold.injective_mfderiv_comp_subtype_val_iff.2 x.property.2
  let gp := h.pullback fV (by simpa using hfV) hiV
  let sV : Set V := Subtype.val ⁻¹' s
  have hsV' : MeasurableSet sV := hs.preimage measurable_subtypeVal
  -- Identify the target image volume and the source volume on their metric copies.
  have hval : Subtype.val '' sV = s :=
    (Subtype.image_preimage_coe (V : Set M) s).trans (inter_eq_right.2 hsV)
  have himage : fV '' sV = f '' s :=
    (image_image f Subtype.val sV).symm.trans (congrArg (f '' ·) hval)
  have hsource := (TauCeti.riemannianVolume_preimage_restrictOpenTangentSpace V hsV').trans
    (congrArg (riemannianVolume I M) hval)
  have htarget := TauCeti.riemannianVolume_image_eq_pullback hfV hiV hsV'
    (fun x hx y hy hxy ↦ Subtype.ext (hinj hx hy hxy)) hdim
  rw [himage] at htarget
  rw [htarget, ← hsource]
  -- The two norms are the square roots of the restricted and pullback quadratic forms.
  have hmetric (x : V) (v : TangentSpace I x) :
      gV.inner x v v = ‖Manifold.tangentSpaceOpenEquiv (I := I) x v‖ ^ 2 ∧
      gp.inner x v v = ‖mfderiv I J f x.val (Manifold.tangentSpaceOpenEquiv (I := I) x v)‖ ^ 2 := by
    constructor
    · rw [← real_inner_self_eq_norm_sq, RiemannianMetric.inner_riemannianBundle]
      simpa only [g, gV, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] using
        g.restrictOpenTangentSpace_inner V x v v
    · simp only [gp, h, fV, ContMDiffRiemannianMetric.pullback_ofIsContMDiffRiemannianBundle_inner,
        Manifold.mfderiv_comp_subtype_val_apply, real_inner_self_eq_norm_sq,
        Manifold.tangentSpaceOpenEquiv_apply]
  constructor
  · refine gV.riemannianVolume_preimage_ofWithMetric_le_pow_mul_of_inner_le gp hsV' hc
      fun x hx v ↦ ?_
    rw [(hmetric x v).1, (hmetric x v).2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hup x hx _) _
  · refine gp.riemannianVolume_preimage_ofWithMetric_le_pow_mul_of_inner_le gV hsV' hc
      fun x hx v ↦ ?_
    rw [(hmetric x v).1, (hmetric x v).2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hlo x hx _) _

end TauCeti
