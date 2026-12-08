/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.DC
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Smoothing
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Convergence
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Pow
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Mixed wedge integrals under a complex Hessian perturbation

Adding the complex Hessian of a potential to a closed real two-form preserves its mixed wedge
integrals with a closed reference form. In particular, this gives the mass identity used to
normalize the complex Monge–Ampère equation.

The exactness argument uses the identity `i∂∂̄u = (1/2) d dᶜu` and the de Rham pairing.
See Dinew and Kołodziej, *A priori estimates for complex Hessian equations*, Anal. PDE 7 (2014),
§2.
-/

public section

noncomputable section

open Filter Set ContinuousAlternatingMap
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The complex Hessian of a smooth real potential is the exterior derivative of a smooth
real one-form. -/
theorem exists_smoothForm_mextDeriv_eq_ddbarForm {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    ∃ η : SmoothForm 𝓘(ℝ, E) M ℝ 1, (mextDerivₗ 𝓘(ℝ, E) 1 η).val = ddbarForm E u := by
  let f := SmoothForm.ofFunction ⟨fun x ↦ (u x : ℂ),
    Complex.ofRealCLM.contDiff.comp_contMDiff hu⟩
  refine ⟨(2 : ℝ)⁻¹ • SmoothForm.mapCoeff Complex.reCLM
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).dC f), ?_⟩
  have hf (x : M) : f.val x 0 = u x := congrFun (SmoothForm.ofFunction_apply_zero _) x
  funext x
  ext v
  have hv : ![v 0, v 1] = v := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h := congrArg Complex.re
    (ddbarForm_apply_eq_inv_two_smul_mextDerivₗ_dC_apply f hf x (v 0) (v 1))
  rw [hv, Complex.ofReal_re] at h
  rw [map_smul, SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.smul_toRoughForm,
    Pi.smul_apply, _root_.smul_apply, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, Complex.reCLM_apply]
  rw [h]
  simp [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq]

/-- The mixed integral of the wedge powers of two closed forms is invariant under adding the
complex Hessian of a smooth real potential to the first form. The orientation is arbitrary. -/
private theorem integralTopForm_wedgePow_ddbarForm_eq_of_smooth [FiniteDimensional ℝ E]
    [T2Space M] [CompactSpace M] {k l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * k + 2 * l)))
    (χ κ : SmoothForm 𝓘(ℝ, E) M ℝ 2) (hχ : χ.IsClosed) (hκ : κ.IsClosed)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    integralTopForm o (RoughForm.wedge (fun x ↦ (χ.val x + ddbarForm E u x).wedgePow k)
      (κ.wedgePow l).val) =
      integralTopForm o (RoughForm.wedge (χ.wedgePow k).val (κ.wedgePow l).val) := by
  obtain ⟨η, hη⟩ := exists_smoothForm_mextDeriv_eq_ddbarForm hu
  have hex : mextDerivₗ 𝓘(ℝ, E) 1 η ∈ exactForms 𝓘(ℝ, E) M 2 := by
    rw [exactForms_succ]
    exact LinearMap.mem_range_self _ η
  have hsub : χ - (χ + mextDerivₗ 𝓘(ℝ, E) 1 η) ∈ exactForms 𝓘(ℝ, E) M 2 := by
    simpa only [sub_add_cancel_left] using neg_mem hex
  have hpow := SmoothForm.wedgePow_sub_wedgePow_mem_exactForms
    ((mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 hχ)) hsub k
  have href : κ.wedgePow l ∈ compactlySupportedClosedForms 𝓘(ℝ, E) M (2 * l) :=
    (mem_compactlySupportedClosedForms _).2
      ⟨(mem_compactlySupportedForms _).2 (HasCompactSupport.of_compactSpace _),
        SmoothForm.wedgePow_mem_closedForms
          ((mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 hκ)) l⟩
  have h := integralTopForm_wedge_eq_of_sub_mem_exactForms o hpow href
  have hleft : (SmoothForm.wedgePow (χ + mextDerivₗ 𝓘(ℝ, E) 1 η) k).val =
      (fun x ↦ (χ.val x + ddbarForm E u x).wedgePow k) := by
    funext x
    rw [SmoothForm.wedgePow_apply, SmoothForm.add_toRoughForm, Pi.add_apply, hη]
  exact hleft ▸ h.symm

/-- The coordinate complex Hessian depends continuously on the second derivative of a real
potential. -/
private theorem continuous_comp_chartIteratedFDeriv_ddbar (x : M) :
    Continuous (fun u : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ ↦
      (⟨fun z : (extChartAt 𝓘(ℝ, E) x).target ↦ (ddbarForm E u).inChartAt x z,
        ((isSmoothForm_ddbarForm u.contMDiff).continuousOn_inChartAt x).domRestrict⟩ :
        C((extChartAt 𝓘(ℝ, E) x).target, E [⋀^Fin 2]→L[ℝ] ℝ))) := by
  let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let B (D : E [×2]→L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      D.curryLeft
  have hB : Continuous B := continuous_const.clm_comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ).continuous
  -- Cache the inner operator-space instances before constructing maps on bilinear forms.
  let : SeminormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : SeminormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  let precomp := (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) J) ∘L
    ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)
  let flip := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let imagPart := (4 : ℝ)⁻¹ • (precomp - flip ∘L precomp ∘L flip)
  let A (D : E [×2]→L[ℝ] ℝ) :=
    TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ (imagPart (B D))
  have hA : Continuous A :=
    (TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ).continuous.comp
      (imagPart.continuous.comp hB)
  refine ((ContinuousMap.continuous_postcomp (⟨A, hA⟩ :
    C(E [×2]→L[ℝ] ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))).comp
      (ContMDiffMap.continuous_chartIteratedFDeriv x 2 le_rfl)).congr fun u ↦ ?_
  ext z : 1
  have hz : (z : E) ∈ (chartAt E x).target := by simpa using z.prop
  have hC : ContDiffAt ℝ 2 (u ∘ (chartAt E x).symm) (z : E) :=
    ((contMDiffOn_iff_contDiffOn.1
      (u.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))))).contDiffAt
      ((chartAt E x).open_target.mem_nhds hz))
  have hD : B (ContMDiffMap.chartIteratedFDeriv u x 2 le_rfl z) =
      fderiv ℝ (fderiv ℝ (u ∘ (chartAt E x).symm)) z := by
    ext v w
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin1_apply,
      ContinuousMultilinearMap.curryLeft_apply, ContMDiffMap.chartIteratedFDeriv_self_target_apply]
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_extChartAt_target x)
      (by simpa using hC) z.prop, iteratedFDeriv_two_apply]
    rfl
  simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  refine Eq.trans ?_ (inChartAt_ddbarForm x hz (u.contMDiff _)).symm
  apply congrArg (TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ)
  -- Expose the composition of linear maps to rewrite its input before evaluating it.
  change imagPart (B (ContMDiffMap.chartIteratedFDeriv u x 2 le_rfl z)) = _
  rw [hD]
  ext a b
  rw [imLeviFormCLM_apply, im_leviForm_apply]
  simp [imagPart, precomp, flip, J, div_eq_mul_inv, mul_comm]

/-- The mixed wedge form whose integral is evaluated along the smooth approximation. -/
private def ddbarMixedWedgePow (χ κ : SmoothForm 𝓘(ℝ, E) M ℝ 2) (k l : ℕ)
    (u : M → ℝ) : RoughForm 𝓘(ℝ, E) M ℝ (2 * k + 2 * l) :=
  RoughForm.wedge (fun x ↦ (χ.val x + ddbarForm E u x).wedgePow k) (κ.wedgePow l).val

/-- The mixed wedge form of a `C²` potential is continuous. -/
private theorem isSmoothForm_ddbarMixedWedgePow
    (χ κ : SmoothForm 𝓘(ℝ, E) M ℝ 2) (k l : ℕ) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) : IsSmoothForm 𝓘(ℝ, E) 0
      (ddbarMixedWedgePow χ κ k l u) := by
  have hα := (χ.isSmoothForm.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).add
    (isSmoothForm_ddbarForm hu)
  have hp (j : ℕ) : IsSmoothForm 𝓘(ℝ, E) 0
      (fun x ↦ (χ.val x + ddbarForm E u x).wedgePow j) := by
    induction j with
    | zero =>
      have he : (fun x ↦ (χ.val x + ddbarForm E u x).wedgePow 0) = (χ.wedgePow 0).val := by
        funext x
        rw [SmoothForm.wedgePow_apply]
        exact _root_.ContinuousAlternatingMap.ext fun w ↦
          (wedgePow_zero_apply _ w).trans (wedgePow_zero_apply _ w).symm
      rw [he]
      exact (χ.wedgePow 0).isSmoothForm.of_le (by simp)
    | succ j ih =>
      have he : (fun x ↦ (χ.val x + ddbarForm E u x).wedgePow (j + 1)) =
          RoughForm.wedge (fun x ↦ (χ.val x + ddbarForm E u x).wedgePow j)
            (χ.val + ddbarForm E u) := by
        funext x
        rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', wedgePow_succ, Pi.add_apply]
      rw [he]
      exact ih.wedge hα
  exact (hp k).wedge ((κ.wedgePow l).isSmoothForm.of_le (by simp))

/-- Mixed wedge coefficients depend continuously on the potential in the weak Whitney topology. -/
private theorem continuous_ddbarMixedWedgePow_inChartAt
    (χ κ : SmoothForm 𝓘(ℝ, E) M ℝ 2) (k l : ℕ) (x : M) :
    Continuous (fun f : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ ↦
      (⟨_, ((isSmoothForm_ddbarMixedWedgePow χ κ k l f.contMDiff).continuousOn_inChartAt
        x).domRestrict⟩ :
        C((extChartAt 𝓘(ℝ, E) x).target, E [⋀^Fin (2 * k + 2 * l)]→L[ℝ] ℝ))) := by
  let T := (extChartAt 𝓘(ℝ, E) x).target
  let P := E [⋀^Fin 2]→L[ℝ] ℝ
  let left : C(T, P) := ⟨T.domRestrict (RoughForm.inChartAt χ.val x),
    (χ.isSmoothForm.continuousOn_inChartAt x).domRestrict⟩
  let right : C(T, P) := ⟨T.domRestrict (RoughForm.inChartAt κ.val x),
    (κ.isSmoothForm.continuousOn_inChartAt x).domRestrict⟩
  let wedgeMap : C(P × P, E [⋀^Fin (2 * k + 2 * l)]→L[ℝ] ℝ) :=
    ⟨_, by
      simpa only [Function.comp_apply, pairedWedgeCLM_apply] using
        (((pairedWedgeCLM (k := 2 * k) (l := 2 * l) (ContinuousLinearMap.mul ℝ ℝ)).continuous.comp
          ((continuous_wedgePow k).comp continuous_fst)).clm_apply
          ((continuous_wedgePow l).comp continuous_snd))⟩
  let mapPair : C(T, P × P) → C(T, E [⋀^Fin (2 * k + 2 * l)]→L[ℝ] ℝ) :=
    ContinuousMap.comp wedgeMap
  have hmap (f : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) :
      mapPair (ContinuousMap.prodMk (left + ⟨_,
        ((isSmoothForm_ddbarForm f.contMDiff).continuousOn_inChartAt x).domRestrict⟩) right) =
        ⟨_, ((isSmoothForm_ddbarMixedWedgePow χ κ k l f.contMDiff).continuousOn_inChartAt
        x).domRestrict⟩ := by
    ext z : 1
    simp only [mapPair, wedgeMap, ContinuousMap.comp_apply, ContinuousMap.prodMk,
      ContinuousMap.add_apply, ContinuousMap.coe_mk, left, right, ddbarMixedWedgePow,
      Set.domRestrict_apply, RoughForm.wedge_def, RoughForm.inChartAt_wedgeWith]
    have hadd := congrFun (RoughForm.inChartAt_add χ.val (ddbarForm E f) x) (z : E)
    simp only [Pi.add_apply] at hadd
    rw [← hadd]
    let D := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm
      (range 𝓘(ℝ, E)) z
    let y := (extChartAt 𝓘(ℝ, E) x).symm z
    have hcoord {j : ℕ} (α : RoughForm 𝓘(ℝ, E) M ℝ j) :
        α.inChartAt x z = (α y).compContinuousLinearMap D :=
      _root_.ContinuousAlternatingMap.ext fun w ↦ RoughForm.inChartAt_apply α x z w
    simp only [hcoord, wedgePow_compContinuousLinearMap, SmoothForm.wedgePow_apply, Pi.add_apply]
    rfl
  exact ((ContinuousMap.continuous_postcomp _).comp (ContinuousMap.continuous_prodMk.comp
    ((continuous_const.add (continuous_comp_chartIteratedFDeriv_ddbar x)).prodMk
      continuous_const))).congr hmap

/-- The mixed integral of the wedge powers of two closed real two-forms is invariant under
adding the complex Hessian of a `C²` real potential to the first form. -/
theorem integralTopForm_wedgePow_ddbarForm_eq [FiniteDimensional ℝ E]
    [T2Space M] [CompactSpace M] {k l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * k + 2 * l)))
    (χ κ : SmoothForm 𝓘(ℝ, E) M ℝ 2) (hχ : χ.IsClosed) (hκ : κ.IsClosed)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    integralTopForm o (RoughForm.wedge (fun x ↦ (χ.val x + ddbarForm E u x).wedgePow k)
      (κ.wedgePow l).val) =
      integralTopForm o (RoughForm.wedge (χ.wedgePow k).val (κ.wedgePow l).val) := by
  let v : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ := ⟨u, hu⟩
  let S : Set C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ := {f | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}
  have hd : Dense S := ContMDiffMap.dense_setOf_contMDiff
  have hne : (𝓝[S] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd v)
  let top (f : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) := ddbarMixedWedgePow χ κ k l f
  have htop (f : C^2⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) : IntegrableTopForm (top f) := by
    let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
    exact (isSmoothForm_ddbarMixedWedgePow χ κ k l f.contMDiff).integrableTopForm
      (HasCompactSupport.of_compactSpace _) b
  have hconst : Tendsto (fun f ↦ integralTopForm o (top f)) (𝓝[S] v)
      (𝓝 (integralTopForm o (RoughForm.wedge (χ.wedgePow k).val (κ.wedgePow l).val))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := S) (a := v)] with f hf
    exact integralTopForm_wedgePow_ddbarForm_eq_of_smooth o χ κ hχ hκ hf |>.symm
  refine tendsto_nhds_unique' hne (tendsto_integralTopForm_of_tendstoUniformlyOn o htop
    (htop v) ?_) hconst
  · intro x K hK hK'
    let T := (extChartAt 𝓘(ℝ, E) x).target
    have hcont := continuous_ddbarMixedWedgePow_inChartAt χ κ k l x
    have hpre : IsCompact (Subtype.val ⁻¹' K : Set T) :=
      Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (by
        rw [Subtype.image_preimage_val, inter_eq_right.mpr hK']
        exact hK)
    have ht := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      ((hcont.tendsto v).mono_left (nhdsWithin_le_nhds (s := S))) _ hpre
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    intro ε hε
    filter_upwards [ht ε hε] with f hf z hz
    exact hf ⟨z, hK' hz⟩ hz

/-- A `C²` complex Hessian perturbation of a closed real two-form preserves the integral of its
top power. This is the mass identity for the complex Monge–Ampère equation. -/
theorem integralTopForm_ddbarForm_wedgePow_eq [FiniteDimensional ℝ E] [T2Space M]
    [CompactSpace M] {k : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * k)))
    (χ : SmoothForm 𝓘(ℝ, E) M ℝ 2) (hχ : χ.IsClosed)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    integralTopForm o (fun x ↦ (χ.val x + ddbarForm E u x).wedgePow k) =
      integralTopForm o (χ.wedgePow k).val := by
  have h₀ (φ : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) :
      φ.wedge (χ.wedgePow 0).val = φ := by
    funext x
    exact _root_.ContinuousAlternatingMap.ext fun w ↦ by
      rw [RoughForm.wedge_apply_zero_right, SmoothForm.wedgePow_apply,
        wedgePow_zero_apply, mul_one]
  simpa only [h₀] using integralTopForm_wedgePow_ddbarForm_eq (l := 0) o χ χ hχ hχ hu

end TauCeti
