/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.AreaFormula
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Coarea
public import TauCeti.Analysis.InnerProductSpace.Coarea
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.Coarea.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# The coarea formula on countably rectifiable sets

Let `E` be a countably `k`-rectifiable subset of a Euclidean space `V` whose `k`-dimensional
Hausdorff measure is locally finite, and let `g : V → W` be locally Lipschitz on `E`, with values in
a Euclidean space of dimension `r`. This file proves the weighted coarea formula

`∫_E w J dμHE[k] = ∫_W (∫_(E ∩ g ⁻¹' {y}) w dμHE[k - r]) dy`,

where `J` is the coarea Jacobian `J(D†)` of the approximate tangential derivative `D` of `g` along
`E`. For `E = V` this is the coarea formula of `TauCeti.MeasureTheory.Function.Coarea.Lipschitz`. If
`k < r`, then `J` is zero, and almost every fibre is null in dimension `0`, that is, empty.

## The argument

Up to a null set, `E` is a disjoint union of bi-Lipschitz images `f(B)` of Borel sets of `ℝᵏ`, and
`g ∘ f` extends to a Lipschitz map `G` on `ℝᵏ`. The Euclidean area formula for `f`, the Euclidean
coarea formula for `G`, and the area formula for `f` along the rectifiable fibres `B ∩ G⁻¹(y)`
reduce the theorem to the identity `J(D†) J(Df) = J(DG†) J(Df|_{ker DG})` of
`LinearMap.normDet_adjoint_mul_normDet`. The part of `E` outside the patches is null, so it is null
in almost every fibre.

## Main declarations

* `TauCeti.tangentialCoareaJacobian`: the tangential coarea Jacobian.
* `TauCeti.approximateTangentPlane_eq_ker_of_eqOn_const`: the approximate tangent plane of a level
  set is the kernel of the derivative.
* `LipschitzWith.ae_lintegral_image_inter_preimage`: the area formula along almost every fibre of a
  Lipschitz map.
* `LocallyLipschitzOn.ae_countablyRectifiable_inter_preimage_of_countablyRectifiable`: almost every
  fibre is countably `(k - r)`-rectifiable.
* `LocallyLipschitzOn.lintegral_tangentialCoareaJacobian_mul_eq_lintegral_setLIntegral_fiber`: the
  weighted coarea formula.
* `LocallyLipschitzOn.ae_ae_surjective_tangentialFDeriv_fiber`: the critical set is null in almost
  every fibre.
* `LocallyLipschitzOn.integral_tangentialCoareaJacobian_eq_integral_measureReal_fiber`:
  the real-valued coarea formula.
-/

public section

open Filter Function Metric MeasureTheory Measure Module Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section Jacobian

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {k : ℕ} {E E₁ E₂ : Set V} {g g₁ g₂ : V → W} {x : V}

/-- The **tangential coarea Jacobian** `J(D†)` of `g : V → W` along `E` at `x`, where
`D = tangentialFDeriv k E g x` is the approximate tangential derivative, extended by zero to the
orthogonal complement of the approximate tangent plane. It is `0` if `g` is not tangentially
differentiable at `x`, unless `W` is trivial. -/
noncomputable def tangentialCoareaJacobian (k : ℕ) (E : Set V) (g : V → W) (x : V) : ℝ :=
  (tangentialFDeriv k E g x).adjoint.normDet

theorem tangentialCoareaJacobian_def (k : ℕ) (E : Set V) (g : V → W) (x : V) :
    tangentialCoareaJacobian k E g x = (tangentialFDeriv k E g x).adjoint.normDet := (rfl)

/-- The tangential coarea Jacobian is nonnegative. -/
theorem tangentialCoareaJacobian_nonneg (k : ℕ) (E : Set V) (g : V → W) (x : V) :
    0 ≤ tangentialCoareaJacobian k E g x :=
  LinearMap.normDet_nonneg _

/-- The tangential coarea Jacobian is positive exactly where the tangential derivative is onto. -/
theorem tangentialCoareaJacobian_pos_iff :
    0 < tangentialCoareaJacobian k E g x ↔ Surjective (tangentialFDeriv k E g x) :=
  ContinuousLinearMap.normDet_adjoint_pos_iff

omit [FiniteDimensional ℝ W] in
/-- On a set where `G` is constant, the approximate tangent plane at a point where `G` has a
surjective derivative, and where the plane has the complementary dimension, is the kernel of the
derivative. -/
theorem approximateTangentPlane_eq_ker_of_eqOn_const {G : V → W} {S : Set V} {B : V →L[ℝ] W}
    (hx : x ∈ S) (hS : ∀ z ∈ S, G z = G x) (hG : HasFDerivWithinAt G B S x) (hB : Surjective B)
    (hu : ∃! P : Submodule ℝ V,
      IsApproximateTangentPlane (finrank ℝ V - finrank ℝ W) S x P) :
    approximateTangentPlane (finrank ℝ V - finrank ℝ W) S x = LinearMap.ker B.toLinearMap := by
  set m := finrank ℝ V - finrank ℝ W
  have h1 := HasTangentialFDerivAt.of_hasFDerivWithinAt hu hG
  have h2 := (HasTangentialFDerivAt.congr_of_eqOn (g₂ := fun _ ↦ G x) hS hx).2
    (HasTangentialFDerivAt.of_hasFDerivWithinAt hu (hasFDerivWithinAt_const (G x) x S))
  have h0 := h1.unique h2
  refine Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) ?_
  · have h := congrArg (fun L : V →L[ℝ] W ↦ L v) h0
    simpa [approximateTangentProjection_eq, Submodule.starProjection_eq_self_iff.2 hv] using h
  · rw [(isApproximateTangentPlane_approximateTangentPlane hu.exists).finrank_eq]
    have h := B.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hB, finrank_top] at h
    omega

end Jacobian

section FibreArea

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- Almost every fibre of a Lipschitz map between Euclidean spaces has locally finite Hausdorff
measure of the complementary dimension. -/
theorem _root_.LipschitzWith.ae_isLocallyFiniteMeasure_restrict_preimage {G : U → W} {K : ℝ≥0}
    (hG : LipschitzWith K G) :
    ∀ᵐ y : W, IsLocallyFiniteMeasure
      ((μHE[finrank ℝ U - finrank ℝ W] : Measure U).restrict (G ⁻¹' {y})) := by
  have h (n : ℕ) : ∀ᵐ y : W, μHE[finrank ℝ U - finrank ℝ W] (ball (0 : U) n ∩ G ⁻¹' {y}) < ∞ :=
    hG.ae_euclideanHausdorffMeasure_inter_preimage_lt_top_of_integrableOn
      measurableSet_ball.nullMeasurableSet
      (hG.integrableOn_normDet_adjoint_fderiv measure_ball_lt_top.ne)
  filter_upwards [ae_all_iff.2 h] with y hy
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact ⟨ball 0 n, isOpen_ball.mem_nhds (by simpa using hn), by
    rw [Measure.restrict_apply measurableSet_ball]; exact hy n⟩

/-- **The area formula along the fibres of a Lipschitz map.** Let `f` and `G` be Lipschitz on a
Euclidean space `U`, with `f` injective on the Borel set `B`. For almost every `y`, integrals over
the image under `f` of the fibre `B ∩ G ⁻¹' {y}` are integrals over that fibre, weighted by the
Jacobian of `Df` restricted to the kernel of `DG`. -/
theorem _root_.LipschitzWith.ae_lintegral_image_inter_preimage {f : U → V} {G : U → W}
    {K L : ℝ≥0} {B : Set U} (hf : LipschitzWith K f) (hG : LipschitzWith L G)
    (hB : MeasurableSet B) (hinj : InjOn f B) :
    ∀ᵐ y : W, ∀ h : V → ℝ≥0∞,
      ∫⁻ x in f '' (B ∩ G ⁻¹' {y}), h x ∂μHE[finrank ℝ U - finrank ℝ W] =
        ∫⁻ u in B ∩ G ⁻¹' {y}, ENNReal.ofReal ((fderiv ℝ f u).toLinearMap ∘ₗ
          (LinearMap.ker (fderiv ℝ G u).toLinearMap).subtype).normDet * h (f u)
          ∂μHE[finrank ℝ U - finrank ℝ W] := by
  filter_upwards [hG.ae_countablyRectifiable_inter_preimage volume B,
    hG.ae_isLocallyFiniteMeasure_restrict_preimage,
    hG.ae_euclideanHausdorffMeasure_compl_setOf_regular_inter_preimage_eq_zero,
    hG.ae_ae_restrict_preimage_of_ae volume hf.ae_differentiableAt le_add_tsub]
    with y hrect hfin hreg hfd h
  set m := finrank ℝ U - finrank ℝ W
  have hym : MeasurableSet (G ⁻¹' {y}) := hG.continuous.measurable (measurableSet_singleton y)
  have hSm : MeasurableSet (B ∩ G ⁻¹' {y}) := hB.inter hym
  have : IsLocallyFiniteMeasure ((μHE[m] : Measure U).restrict (B ∩ G ⁻¹' {y})) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.restrict_mono inter_subset_right le_rfl)
  rw [hf.locallyLipschitz.locallyLipschitzOn.lintegral_image_eq_lintegral_tangentialJacobian_mul
    hrect hSm.nullMeasurableSet (hinj.mono inter_subset_left)]
  refine lintegral_congr_ae ((ae_restrict_iff' hSm).2 ?_)
  filter_upwards [hrect.ae_existsUnique_isApproximateTangentPlane hSm.nullMeasurableSet,
    (ae_restrict_iff' hym).1 hfd, measure_eq_zero_iff_ae_notMem.1 hreg] with u hu hfu hGu huS
  have hGu' : DifferentiableAt ℝ G u ∧ Surjective (fderiv ℝ G u) := by
    by_contra hcon
    exact hGu ⟨hcon, huS.2⟩
  have hplane := approximateTangentPlane_eq_ker_of_eqOn_const huS
    (fun z hz ↦ (hz.2 : G z = y).trans (huS.2 : G u = y).symm)
    hGu'.1.hasFDerivAt.hasFDerivWithinAt hGu'.2 (hu huS)
  rw [(hfu huS.2).hasFDerivAt.hasFDerivWithinAt.tangentialJacobian_eq (hu huS), hplane]
  rfl

end FibreArea

section Patch

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {k : ℕ} {E : Set V} {g gExt : V → W}
  {KExt K_f L_f : ℝ≥0} {B : Set (EuclideanSpace ℝ (Fin k))} {f : EuclideanSpace ℝ (Fin k) → V}

omit [MeasurableSpace W] [BorelSpace W] in
/-- On a bi-Lipschitz patch, the tangential coarea Jacobian of `g` times the area Jacobian of the
patch is the coarea Jacobian of `g ∘ f` times the area Jacobian of the patch along the kernel of
the derivative of `g ∘ f`. -/
private lemma ae_tangentialCoareaJacobian_mul_normDet (hEm : NullMeasurableSet E μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict E)] (hgExt_lip : LipschitzWith KExt gExt)
    (hgExt_eq : EqOn g gExt (f '' B)) (hBm : MeasurableSet B) (hf_lip : LipschitzWith K_f f)
    (hf_anti : AntilipschitzWith L_f (B.domRestrict f)) (hsub : f '' B ⊆ E) :
    ∀ᵐ u ∂volume.restrict B, DifferentiableAt ℝ f u ∧
      tangentialCoareaJacobian k E g (f u) * (fderiv ℝ f u).normDet =
        (fderiv ℝ (gExt ∘ f) u).adjoint.normDet *
          ((fderiv ℝ f u).toLinearMap ∘ₗ
            (LinearMap.ker (fderiv ℝ (gExt ∘ f) u).toLinearMap).subtype).normDet := by
  refine (ae_restrict_iff' hBm).2 ?_
  filter_upwards [ae_regular_and_density_on_patch hEm hBm hf_lip hf_anti, (hgExt_lip.comp
    hf_lip).ae_differentiableAt] with u hreg hgf_diff huB
  obtain ⟨hf_diff, hinj, hdens, hdiff⟩ := hreg huB
  refine ⟨hf_diff, ?_⟩
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hfA := hf_diff.hasFDerivAt.hasFDerivWithinAt (s := B)
  have hdiff' : Tendsto (fun r ↦ μHE[finrank ℝ (EuclideanSpace ℝ (Fin k))]
      ((E \ f '' B) ∩ closedBall (f u) r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin k))))) r))
      (𝓝[>] 0) (𝓝 0) := by rwa [hk]
  have hgf := hgf_diff.hasFDerivAt.hasFDerivWithinAt.congr (s := B)
    (fun _ hv ↦ hgExt_eq (mem_image_of_mem f hv)) (hgExt_eq (mem_image_of_mem f huB))
  have hcomp := hfA.tangentialFDeriv_comp_eq hinj hf_anti huB hsub hdens hdiff' hgf
  have hplane := hfA.approximateTangentPlane_eq_range hinj hf_anti huB hsub hdens hdiff'
  rw [hk] at hcomp hplane
  set L := tangentialFDeriv k E g (f u)
  have hker : (LinearMap.range (fderiv ℝ f u).toLinearMap)ᗮ ≤ LinearMap.ker L.toLinearMap := by
    intro v hv
    have h := congrArg (fun M : V →L[ℝ] W ↦ M v)
      (tangentialFDeriv_comp_approximateTangentProjection k E g (f u))
    rw [← hplane] at hv
    simpa [approximateTangentProjection_eq,
      (Submodule.starProjection_apply_eq_zero_iff _).2 hv, eq_comm] using h
  have h := LinearMap.normDet_adjoint_mul_normDet (fderiv ℝ f u).toLinearMap L.toLinearMap hker
  rw [← hcomp]
  exact h

/-- The weight that turns the coarea formula for `gExt ∘ f` on the parameter space into the coarea
formula for `g` on a patch. Where `gExt ∘ f` has a surjective derivative it is almost everywhere
the area Jacobian of `f` along the fibre of `gExt ∘ f`. -/
private noncomputable def patchWeight (k : ℕ) (E : Set V) (g gExt : V → W)
    (f : EuclideanSpace ℝ (Fin k) → V) (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  tangentialCoareaJacobian k E g (f u) * (fderiv ℝ f u).normDet /
    (fderiv ℝ (gExt ∘ f) u).adjoint.normDet

omit [MeasurableSpace W] [BorelSpace W] in
private lemma aemeasurable_patchWeight (hEm : NullMeasurableSet E μHE[k])
    (hBm : MeasurableSet B) (hf_lip : LipschitzWith K_f f)
    (hf_anti : AntilipschitzWith L_f (B.domRestrict f)) (hsub : f '' B ⊆ E)
    (hJ : AEMeasurable (tangentialCoareaJacobian k E g) (μHE[k].restrict E)) :
    AEMeasurable (patchWeight k E g gExt f) (volume.restrict B) := by
  have hJB : AEMeasurable (fun u ↦ tangentialCoareaJacobian k E g (f u)) (volume.restrict B) := by
    refine ⟨hJ.mk _ ∘ f, hJ.measurable_mk.comp hf_lip.continuous.measurable,
      (ae_restrict_iff' hBm).2 ?_⟩
    refine hf_anti.ae_addHaar_of_euclideanHausdorffMeasure_image volume
      (p := fun x ↦ tangentialCoareaJacobian k E g x = hJ.mk _ x) ?_
    rw [finrank_euclideanSpace_fin]
    exact ((ae_restrict_iff'₀ hEm).1 hJ.ae_eq_mk).mono fun x hx hxB ↦ hx (hsub hxB)
  exact (hJB.mul (ContinuousLinearMap.continuous_normDet.measurable.comp
    (measurable_fderiv ℝ f)).aemeasurable).div
      (ContinuousLinearMap.continuous_normDet_adjoint.measurable.comp
        (measurable_fderiv ℝ (gExt ∘ f))).aemeasurable

/-- On a patch, almost every fibre integral of `g` is a weighted fibre integral of `gExt ∘ f`. -/
private lemma ae_setLIntegral_patch_fiber_eq (hEm : NullMeasurableSet E μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict E)] (hgExt_lip : LipschitzWith KExt gExt)
    (hgExt_eq : EqOn g gExt (f '' B)) (hBm : MeasurableSet B) (hf_lip : LipschitzWith K_f f)
    (hf_anti : AntilipschitzWith L_f (B.domRestrict f)) (hsub : f '' B ⊆ E) (w : V → ℝ≥0∞) :
    (fun y ↦ ∫⁻ x in f '' B ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W]) =ᵐ[volume]
      fun y ↦ ∫⁻ u in B ∩ (gExt ∘ f) ⁻¹' {y},
        ENNReal.ofReal (patchWeight k E g gExt f u) * w (f u) ∂μHE[k - finrank ℝ W] := by
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hG : LipschitzWith (KExt * K_f) (gExt ∘ f) := hgExt_lip.comp hf_lip
  have h1 := hf_lip.ae_lintegral_image_inter_preimage hG hBm
    (injOn_iff_injective.mpr hf_anti.injective)
  have h2 := hG.ae_euclideanHausdorffMeasure_compl_setOf_regular_inter_preimage_eq_zero
  have h3 := (hG.locallyLipschitz.locallyLipschitzOn
    (s := B)).ae_ae_restrict_preimage_of_ae_restrict volume
    (ae_tangentialCoareaJacobian_mul_normDet hEm hgExt_lip hgExt_eq hBm hf_lip hf_anti hsub)
    (k := k - finrank ℝ W) (by rw [hk]; exact le_add_tsub)
  rw [hk] at h1 h2
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  have hset : f '' B ∩ g ⁻¹' {y} = f '' (B ∩ (gExt ∘ f) ⁻¹' {y}) := by
    rw [← image_inter_preimage]
    refine congrArg (f '' ·) (Set.ext fun u ↦ and_congr_right fun hu ↦ ?_)
    simp only [mem_preimage, mem_singleton_iff, comp_apply, hgExt_eq (mem_image_of_mem f hu)]
  have hSm : MeasurableSet (B ∩ (gExt ∘ f) ⁻¹' {y}) :=
    hBm.inter (hG.continuous.measurable (measurableSet_singleton y))
  rw [hset, hy1 w]
  refine lintegral_congr_ae ((ae_restrict_iff' hSm).2 ?_)
  filter_upwards [(ae_restrict_iff' hSm).1 hy3, measure_eq_zero_iff_ae_notMem.1 hy2]
    with u hu hreg huS
  have hs : Surjective (fderiv ℝ (gExt ∘ f) u) := by
    by_contra hcon
    exact hreg ⟨fun h ↦ hcon h.2, huS.2⟩
  have hne := ContinuousLinearMap.normDet_adjoint_ne_zero_iff.2 hs
  rw [patchWeight, (div_eq_iff hne).2 ((hu huS).2.trans (mul_comm _ _))]

/-- The coarea formula on one bi-Lipschitz patch. -/
private lemma patch_coarea_formula (hEm : NullMeasurableSet E μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict E)] (hgExt_lip : LipschitzWith KExt gExt)
    (hgExt_eq : EqOn g gExt (f '' B)) (hBm : MeasurableSet B) (hf_lip : LipschitzWith K_f f)
    (hf_anti : AntilipschitzWith L_f (B.domRestrict f)) (hsub : f '' B ⊆ E)
    (hJ : AEMeasurable (tangentialCoareaJacobian k E g) (μHE[k].restrict E))
    {w : V → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun y ↦ ∫⁻ x in f '' B ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W]) ∧
      ∫⁻ x in f '' B, ENNReal.ofReal (tangentialCoareaJacobian k E g x) * w x ∂μHE[k] =
        ∫⁻ y, ∫⁻ x in f '' B ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W] := by
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hG : LipschitzWith (KExt * K_f) (gExt ∘ f) := hgExt_lip.comp hf_lip
  have hfib := ae_setLIntegral_patch_fiber_eq hEm hgExt_lip hgExt_eq hBm hf_lip hf_anti hsub w
  have hρ := (aemeasurable_patchWeight (gExt := gExt) hEm hBm hf_lip hf_anti hsub
    hJ).ennreal_ofReal.mul (hw.comp hf_lip.continuous.measurable).aemeasurable
  refine ⟨(hG.aemeasurable_setLIntegral_euclideanHausdorffMeasure_inter_preimage volume
    hBm.nullMeasurableSet hρ (by rw [hk]; exact le_add_tsub)).congr hfib.symm, ?_⟩
  have hco := hG.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hBm.nullMeasurableSet hρ
  have harea := hf_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul hBm
    (injOn_iff_injective.mpr hf_anti.injective)
    (fun x ↦ ENNReal.ofReal (tangentialCoareaJacobian k E g x) * w x)
  rw [hk] at hco harea
  refine harea.trans (Eq.trans (lintegral_congr_ae ?_) (hco.trans (lintegral_congr_ae hfib.symm)))
  filter_upwards [ae_tangentialCoareaJacobian_mul_normDet hEm hgExt_lip hgExt_eq hBm hf_lip hf_anti
    hsub] with u hu
  simp only [Pi.mul_apply, comp_apply]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (LinearMap.normDet_nonneg _),
    ← ENNReal.ofReal_mul (LinearMap.normDet_nonneg _), mul_comm (fderiv ℝ f u).normDet,
    patchWeight]
  congr 2
  rcases eq_or_ne (fderiv ℝ (gExt ∘ f) u).adjoint.normDet 0 with h0 | h0
  · rw [hu.2, h0, zero_mul, zero_mul]
  · exact (mul_div_cancel₀ _ h0).symm

end Patch

end TauCeti

section RectifiableCoarea

open TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {k : ℕ} {E N : Set V} {g : V → W}

namespace LocallyLipschitzOn

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- If `g` is locally Lipschitz on a `k`-dimensional null set `N`, then almost every fibre of `g`
in `N` is null in dimension `k - dim W`. No relation between `k` and `dim W` is assumed. -/
theorem ae_euclideanHausdorffMeasure_sub_finrank_inter_preimage_eq_zero [MeasurableSpace W]
    [BorelSpace W] (hg : LocallyLipschitzOn N g) (hN : μHE[k] N = 0) :
    ∀ᵐ y : W, μHE[k - finrank ℝ W] (N ∩ g ⁻¹' {y}) = 0 := by
  refine hg.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero volume ?_
  rw [euclideanHausdorffMeasure_eq_zero_iff] at hN ⊢
  exact nonpos_iff_eq_zero.1 (hN ▸ hausdorffMeasure_mono (by exact_mod_cast le_add_tsub) N)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **Almost every fibre of a locally Lipschitz map on a countably `k`-rectifiable set is countably
`(k - dim W)`-rectifiable.** No measurability or finiteness of the set is assumed. -/
theorem ae_countablyRectifiable_inter_preimage_of_countablyRectifiable
    [MeasurableSpace W] [BorelSpace W] (hg : LocallyLipschitzOn E g)
    (hE : CountablyRectifiable k E) :
    ∀ᵐ y : W, CountablyRectifiable (k - finrank ℝ W) (E ∩ g ⁻¹' {y}) := by
  classical
  obtain ⟨A, f, hf, hcover⟩ := countablyRectifiable_iff.1 hE
  choose K hK using hf
  let F (i : ℕ) (u : EuclideanSpace ℝ (Fin k)) : V := if h : u ∈ A i then f i ⟨u, h⟩ else 0
  have hF (i : ℕ) : LipschitzOnWith (K i) (F i) (A i) := fun u hu v hv ↦ by
    simpa only [F, dite_eq_left hu, dite_eq_left hv, Subtype.edist_eq] using hK i ⟨u, hu⟩ ⟨v, hv⟩
  have hgF (i : ℕ) : LocallyLipschitzOn (A i ∩ F i ⁻¹' E) (g ∘ F i) :=
    hg.comp (LipschitzOnWith.locallyLipschitzOn ((hF i).mono inter_subset_left)) fun _ hu ↦ hu.2
  have hpatch (i : ℕ) := (hgF i).ae_countablyRectifiable_inter_preimage volume
  rw [finrank_euclideanSpace_fin] at hpatch
  filter_upwards [(hg.mono
    sdiff_subset).ae_euclideanHausdorffMeasure_sub_finrank_inter_preimage_eq_zero hcover,
    ae_all_iff.2 hpatch] with y hy hyn
  refine ((CountablyRectifiable.of_null hy).union (.iUnion fun i ↦ (hyn i).image
    ((hF i).mono fun _ hu ↦ hu.1.1))).mono ?_
  rintro x ⟨hxE, hxy⟩
  by_cases hx : x ∈ ⋃ i, range (f i)
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx
    have hu : F i u = f i u := dite_eq_left u.property
    exact Or.inr (mem_iUnion.2 ⟨i, u, ⟨⟨u.property, by rwa [mem_preimage, hu]⟩, by
      simpa only [mem_preimage, comp_apply, hu] using hxy⟩, hu⟩)
  · exact Or.inl ⟨⟨hxE, hx⟩, hxy⟩

variable (hg : LocallyLipschitzOn E g) (hE : CountablyRectifiable k E)
  (hEm : NullMeasurableSet E μHE[k]) [IsLocallyFiniteMeasure (μHE[k].restrict E)]
include hg hE hEm

/-- The tangential coarea Jacobian of a locally Lipschitz map on a rectifiable set is almost
everywhere measurable. -/
theorem aemeasurable_tangentialCoareaJacobian :
    AEMeasurable (tangentialCoareaJacobian k E g) (μHE[k].restrict E) :=
  ContinuousLinearMap.continuous_normDet_adjoint.measurable.comp_aemeasurable
    (hg.aemeasurable_tangentialFDeriv hE hEm)

variable [MeasurableSpace W] [BorelSpace W]

private lemma aemeasurable_and_lintegral_setLIntegral_fiber {w : V → ℝ≥0∞}
    (hw : AEMeasurable w (μHE[k].restrict E)) :
    AEMeasurable (fun y ↦ ∫⁻ x in E ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W]) ∧
      ∫⁻ x in E, ENNReal.ofReal (tangentialCoareaJacobian k E g x) * w x ∂μHE[k] =
        ∫⁻ y, ∫⁻ x in E ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W] := by
  obtain ⟨B, f, gExt, K_f, L_f, K_g, hBm, hTm, hbi, hgExt, hdisj, hsubE, hcover_ae⟩ :=
    hg.exists_disjoint_measurable_bilipschitz_extension_cover hE hEm
  have hp (n : ℕ) := patch_coarea_formula hEm (hgExt n).1 (hgExt n).2 (hBm n) (hbi n).1 (hbi n).2
    (hsubE n) (hg.aemeasurable_tangentialCoareaJacobian hE hEm) hw.measurable_mk
  -- the part of `E` outside the patches or where `w` differs from its representative is null
  set N := {x ∈ E | x ∉ ⋃ n, f n '' B n ∨ w x ≠ hw.mk w x}
  have hN : μHE[k] N = 0 := by
    refine measure_mono_null (t := (E \ ⋃ n, f n '' B n) ∪ {x | ¬(x ∈ E → w x = hw.mk w x)})
      (fun x hx ↦ hx.2.imp (fun h ↦ ⟨hx.1, h⟩) fun h hcon ↦ h (hcon hx.1))
      (measure_union_null (ae_subset.1 hcover_ae.symm.subset) ?_)
    exact ae_iff.1 ((ae_restrict_iff'₀ hEm).1 hw.ae_eq_mk)
  have hTg (n : ℕ) (y : W) : MeasurableSet (f n '' B n ∩ g ⁻¹' {y}) := by
    have : f n '' B n ∩ g ⁻¹' {y} = f n '' B n ∩ gExt n ⁻¹' {y} := Set.ext fun x ↦
      and_congr_right fun hx ↦ by simp only [mem_preimage, (hgExt n).2 hx]
    rw [this]
    exact (hTm n).inter ((hgExt n).1.continuous.measurable (measurableSet_singleton y))
  have hfib : (fun y ↦ ∫⁻ x in E ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W]) =ᵐ[volume]
      fun y ↦ ∑' n, ∫⁻ x in f n '' B n ∩ g ⁻¹' {y}, hw.mk w x ∂μHE[k - finrank ℝ W] := by
    filter_upwards [(hg.mono (sep_subset E
      _)).ae_euclideanHausdorffMeasure_sub_finrank_inter_preimage_eq_zero hN] with y hy
    have hy' := measure_eq_zero_iff_ae_notMem.1 hy
    rw [← lintegral_iUnion (fun n ↦ hTg n y) fun i j hij ↦
      (hdisj hij).mono inter_subset_left inter_subset_left, ← iUnion_inter]
    have hset : (E ∩ g ⁻¹' {y} : Set V) =ᵐ[μHE[k - finrank ℝ W]]
        ((⋃ n, f n '' B n) ∩ g ⁻¹' {y} : Set V) := by
      filter_upwards [hy'] with x hx
      refine ⟨fun h ↦ ⟨?_, h.2⟩, fun h ↦ ⟨iUnion_subset hsubE h.1, h.2⟩⟩
      by_contra hcon
      exact hx ⟨⟨h.1, Or.inl hcon⟩, h.2⟩
    rw [setLIntegral_congr hset]
    have hm : MeasurableSet ((⋃ n, f n '' B n) ∩ g ⁻¹' {y}) := by
      rw [iUnion_inter]
      exact .iUnion fun n ↦ hTg n y
    refine lintegral_congr_ae ((ae_restrict_iff' hm).2 (hy'.mono fun x hx hxy ↦ ?_))
    by_contra hcon
    exact hx ⟨⟨iUnion_subset hsubE hxy.1, Or.inr hcon⟩, hxy.2⟩
  refine ⟨(AEMeasurable.tsum fun n ↦ (hp n).1).congr hfib.symm, ?_⟩
  rw [lintegral_congr_ae hfib, lintegral_tsum fun n ↦ (hp n).1,
    lintegral_congr_ae (hw.ae_eq_mk.mono fun x hx ↦
      congrArg (ENNReal.ofReal (tangentialCoareaJacobian k E g x) * ·) hx),
    setLIntegral_congr hcover_ae.symm, lintegral_iUnion hTm hdisj]
  exact tsum_congr fun n ↦ (hp n).2

/-- Weighted fibre integrals of a locally Lipschitz map on a rectifiable set are almost everywhere
measurable. -/
theorem aemeasurable_setLIntegral_fiber_of_countablyRectifiable {w : V → ℝ≥0∞}
    (hw : AEMeasurable w (μHE[k].restrict E)) :
    AEMeasurable fun y : W ↦ ∫⁻ x in E ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W] :=
  (hg.aemeasurable_and_lintegral_setLIntegral_fiber hE hEm hw).1

/-- **The weighted coarea formula on a countably rectifiable set.** Let `g : V → W` be locally
Lipschitz on a countably `k`-rectifiable set `E` of locally finite `k`-dimensional measure. The
integral over `E` of a weight times the tangential coarea Jacobian of `g` is the integral over `W`
of the `(k - dim W)`-dimensional integrals of the weight over the fibres of `g` in `E`. -/
theorem lintegral_tangentialCoareaJacobian_mul_eq_lintegral_setLIntegral_fiber {w : V → ℝ≥0∞}
    (hw : AEMeasurable w (μHE[k].restrict E)) :
    ∫⁻ x in E, ENNReal.ofReal (tangentialCoareaJacobian k E g x) * w x ∂μHE[k] =
      ∫⁻ y, ∫⁻ x in E ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W] :=
  (hg.aemeasurable_and_lintegral_setLIntegral_fiber hE hEm hw).2

/-- The measures of the fibres of a locally Lipschitz map on a rectifiable set are almost everywhere
measurable. -/
theorem aemeasurable_euclideanHausdorffMeasure_fiber_of_countablyRectifiable :
    AEMeasurable fun y : W ↦ μHE[k - finrank ℝ W] (E ∩ g ⁻¹' {y}) := by
  simpa using hg.aemeasurable_setLIntegral_fiber_of_countablyRectifiable hE hEm
    (w := fun _ ↦ 1) aemeasurable_const

/-- **The coarea formula on a countably rectifiable set.** -/
theorem lintegral_tangentialCoareaJacobian_eq_lintegral_euclideanHausdorffMeasure_fiber :
    ∫⁻ x in E, ENNReal.ofReal (tangentialCoareaJacobian k E g x) ∂μHE[k] =
      ∫⁻ y : W, μHE[k - finrank ℝ W] (E ∩ g ⁻¹' {y}) := by
  simpa using hg.lintegral_tangentialCoareaJacobian_mul_eq_lintegral_setLIntegral_fiber hE hEm
    (w := fun _ ↦ 1) aemeasurable_const

/-- **Sard's lemma on a countably rectifiable set.** For almost every `y`, the tangential
derivative of `g` is onto at almost every point of the fibre of `g` over `y` in `E`. -/
theorem ae_ae_surjective_tangentialFDeriv_fiber :
    ∀ᵐ y : W, ∀ᵐ x ∂μHE[k - finrank ℝ W], x ∈ E ∩ g ⁻¹' {y} →
      Surjective (tangentialFDeriv k E g x) := by
  have hJ := hg.aemeasurable_tangentialCoareaJacobian hE hEm
  set Z := {x | hJ.mk _ x = 0}
  have hZ : MeasurableSet Z := hJ.measurable_mk (measurableSet_singleton 0)
  have h0 := hg.lintegral_tangentialCoareaJacobian_mul_eq_lintegral_setLIntegral_fiber hE hEm
    (w := Z.indicator 1) (measurable_one.indicator hZ).aemeasurable
  rw [lintegral_congr_ae (g := 0) (hJ.ae_eq_mk.mono fun x hx ↦ ?_)] at h0
  · have hN : μHE[k] {x ∈ E | tangentialCoareaJacobian k E g x ≠ hJ.mk _ x} = 0 :=
      by simpa only [Classical.not_imp] using ae_iff.1 ((ae_restrict_iff'₀ hEm).1 hJ.ae_eq_mk)
    have hae := (lintegral_eq_zero_iff'
      (hg.aemeasurable_setLIntegral_fiber_of_countablyRectifiable hE hEm
        (measurable_one.indicator hZ).aemeasurable)).1 (h0.symm.trans (by simp))
    filter_upwards [hae, (hg.mono (sep_subset E
      _)).ae_euclideanHausdorffMeasure_sub_finrank_inter_preimage_eq_zero hN] with y hy1 hy2
    simp only [lintegral_indicator_one hZ, Pi.zero_apply, Measure.restrict_apply hZ] at hy1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hy1, measure_eq_zero_iff_ae_notMem.1 hy2]
      with x hx1 hx2 hxE
    refine ContinuousLinearMap.normDet_adjoint_ne_zero_iff.1 fun hzero ↦ ?_
    have heq : tangentialCoareaJacobian k E g x = hJ.mk _ x := by
      by_contra hcon
      exact hx2 ⟨⟨hxE.1, hcon⟩, hxE.2⟩
    exact hx1 ⟨heq.symm.trans hzero, hxE⟩
  · by_cases hxZ : x ∈ Z
    · simp [hx, show hJ.mk _ x = 0 from hxZ]
    · simp [hxZ]

/-- Almost every fibre has finite measure if the tangential coarea Jacobian is integrable. -/
theorem ae_euclideanHausdorffMeasure_fiber_lt_top_of_integrableOn
    (hint : IntegrableOn (tangentialCoareaJacobian k E g) E μHE[k]) :
    ∀ᵐ y : W, μHE[k - finrank ℝ W] (E ∩ g ⁻¹' {y}) < ∞ := by
  refine ae_lt_top' (hg.aemeasurable_euclideanHausdorffMeasure_fiber_of_countablyRectifiable
    hE hEm) ?_
  rw [← hg.lintegral_tangentialCoareaJacobian_eq_lintegral_euclideanHausdorffMeasure_fiber hE hEm]
  exact hint.lintegral_lt_top.ne

/-- **The real-valued coarea formula on a countably rectifiable set.** -/
theorem integral_tangentialCoareaJacobian_eq_integral_measureReal_fiber
    (hint : IntegrableOn (tangentialCoareaJacobian k E g) E μHE[k]) :
    ∫ x in E, tangentialCoareaJacobian k E g x ∂μHE[k] =
      ∫ y : W, μHE[k - finrank ℝ W].real (E ∩ g ⁻¹' {y}) := by
  simp only [measureReal_def]
  rw [integral_toReal
      (hg.aemeasurable_euclideanHausdorffMeasure_fiber_of_countablyRectifiable hE hEm)
      (hg.ae_euclideanHausdorffMeasure_fiber_lt_top_of_integrableOn hE hEm hint),
    ← hg.lintegral_tangentialCoareaJacobian_eq_lintegral_euclideanHausdorffMeasure_fiber hE hEm]
  exact integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x ↦ tangentialCoareaJacobian_nonneg k E g x) hint.aestronglyMeasurable

end LocallyLipschitzOn

namespace LipschitzOnWith

variable {K : ℝ≥0}

/-- The tangential coarea Jacobian of a `K`-Lipschitz map is at most `K ^ dim W`. -/
theorem ae_tangentialCoareaJacobian_le (hg : LipschitzOnWith K g E)
    (hE : CountablyRectifiable k E) (hEm : NullMeasurableSet E μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict E)] :
    ∀ᵐ x ∂μHE[k], x ∈ E → tangentialCoareaJacobian k E g x ≤ (K : ℝ) ^ finrank ℝ W :=
  (hg.ae_hasTangentialFDerivAt_and_norm_le hE hEm).mono fun x hx hxE ↦
    (tangentialCoareaJacobian_def k E g x).trans_le
      ((ContinuousLinearMap.normDet_adjoint_le_norm_pow _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hx hxE).2 _))

end LipschitzOnWith

end RectifiableCoarea
