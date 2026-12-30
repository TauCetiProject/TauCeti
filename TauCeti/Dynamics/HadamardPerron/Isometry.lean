/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Basic
public import TauCeti.Dynamics.HadamardPerron.Stable
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.InnerProductSpace.Projection.Isometry

/-!
# Transport of Hadamard–Perron objects along linear isometries

Splitting-preserving linear isometric equivalences between real inner product spaces preserve
Hadamard–Perron boxes, graphs, `C¹` perturbed split maps, and stable graph families with the
same constants.

## Main results

* `LinearIsometryEquiv.symm_mem_hadamardPerronBox_iff`: membership in `hadamardPerronBox` is
  preserved by splitting-preserving linear isometric equivalences.
* `LinearIsometryEquiv.symm_mem_hadamardPerronGraph_iff`: membership in `hadamardPerronGraph` is
  preserved by splitting-preserving linear isometric equivalences.
* `TauCeti.HadamardPerron.IsC1PerturbedSplit.conj_linearIsometryEquiv`: transporting a `C¹`
  perturbed split map along splitting-preserving input and output isometries preserves
  `IsC1PerturbedSplit` with the same constants.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.conj_linearIsometryEquiv`: conjugating a
  sequence of bijections by splitting-preserving linear isometries transports
  `IsHadamardPerronStableFamily`.
-/

public section

open Function Metric Set
open scoped NNReal

namespace LinearIsometryEquiv

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  {E₁ F₁ : Submodule ℝ V₁} {E₂ F₂ : Submodule ℝ V₂}

/-- A splitting-preserving linear isometric equivalence preserves membership in
`TauCeti.HadamardPerron.hadamardPerronBox`. -/
theorem symm_mem_hadamardPerronBox_iff
    [E₁.HasOrthogonalProjection] [F₁.HasOrthogonalProjection]
    [E₂.HasOrthogonalProjection] [F₂.HasOrthogonalProjection]
    (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (hE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hF : ∀ w : F₁, U (w : V₁) ∈ F₂)
    (hE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (hF' : ∀ w : F₂, U.symm (w : V₂) ∈ F₁)
    {r : ℝ} (z : V₂) :
    z ∈ TauCeti.HadamardPerron.hadamardPerronBox E₂ F₂ r ↔
      U.symm z ∈ TauCeti.HadamardPerron.hadamardPerronBox E₁ F₁ r := by
  have hpe : E₂.orthogonalProjectionOnto z =
      U.restrictSubmoduleIsometry hE hE' (E₁.orthogonalProjectionOnto (U.symm z)) := by
    simpa only [apply_symm_apply] using U.orthogonalProjectionOnto_apply hE hE' (U.symm z)
  have hpf : F₂.orthogonalProjectionOnto z =
      U.restrictSubmoduleIsometry hF hF' (F₁.orthogonalProjectionOnto (U.symm z)) := by
    simpa only [apply_symm_apply] using U.orthogonalProjectionOnto_apply hF hF' (U.symm z)
  simp only [TauCeti.HadamardPerron.mem_hadamardPerronBox, hpe, hpf, norm_map]

/-- A splitting-preserving linear isometric equivalence preserves membership in
`TauCeti.HadamardPerron.hadamardPerronGraph`. -/
theorem symm_mem_hadamardPerronGraph_iff
    {r : ℝ} {ψ : F₁ → E₁} (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (hE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hF : ∀ w : F₁, U (w : V₁) ∈ F₂)
    (hE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (hF' : ∀ w : F₂, U.symm (w : V₂) ∈ F₁) (z : V₂) :
    z ∈ TauCeti.HadamardPerron.hadamardPerronGraph r
      (U.restrictSubmoduleIsometry hE hE' ∘ ψ ∘ (U.restrictSubmoduleIsometry hF hF').symm) ↔
      U.symm z ∈ TauCeti.HadamardPerron.hadamardPerronGraph r ψ := by
  let uF := U.restrictSubmoduleIsometry hF hF'
  simp only [TauCeti.HadamardPerron.mem_hadamardPerronGraph, comp_apply]
  constructor
  · rintro ⟨w, hw, hzw⟩
    refine ⟨uF.symm w, by simpa only [uF.symm.norm_map] using hw, ?_⟩
    have h1 := congrArg U.symm hzw
    rw [map_add, U.coe_restrictSubmoduleIsometry_apply hE hE', U.symm_apply_apply,
      ← U.coe_restrictSubmoduleIsometry_symm_apply hF hF'] at h1
    exact h1
  · rintro ⟨w, hw, hzw⟩
    refine ⟨uF w, by simpa only [uF.norm_map] using hw, ?_⟩
    have h1 := congrArg U hzw
    rw [U.apply_symm_apply, map_add, ← U.coe_restrictSubmoduleIsometry_apply hF hF',
      ← U.coe_restrictSubmoduleIsometry_apply hE hE'] at h1
    simpa only [uF, LinearIsometryEquiv.symm_apply_apply] using h1

end LinearIsometryEquiv

namespace TauCeti.HadamardPerron

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  {E₁ F₁ : Submodule ℝ V₁} [E₁.HasOrthogonalProjection] [F₁.HasOrthogonalProjection]
  {E₂ F₂ : Submodule ℝ V₂} [E₂.HasOrthogonalProjection] [F₂.HasOrthogonalProjection]

private theorem norm_proj_fderiv_conj_le
    (U W : V₁ ≃ₗᵢ[ℝ] V₂)
    (hUE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hUF : ∀ w : F₁, U (w : V₁) ∈ F₂)
    (hUE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (hUF' : ∀ w : F₂, U.symm (w : V₂) ∈ F₁)
    (hWE : ∀ v : E₁, W (v : V₁) ∈ E₂) (hWE' : ∀ v : E₂, W.symm (v : V₂) ∈ E₁)
    {A : E₁ →L[ℝ] E₁} {δ : ℝ≥0} {r : ℝ} {f : V₁ → V₁}
    (hA : ∀ w ∈ hadamardPerronBox E₁ F₁ r,
      ‖E₁.orthogonalProjectionOnto ∘L fderiv ℝ f w - A ∘L E₁.orthogonalProjectionOnto‖ ≤ δ)
    {z : V₂} (hz : z ∈ hadamardPerronBox E₂ F₂ r) :
    let uE := U.restrictSubmoduleIsometry hUE hUE'
    let wE := W.restrictSubmoduleIsometry hWE hWE'
    ‖E₂.orthogonalProjectionOnto ∘L fderiv ℝ (W ∘ f ∘ U.symm) z -
      ((wE : E₁ →L[ℝ] E₂) ∘L A ∘L (uE.symm : E₂ →L[ℝ] E₁)) ∘L
        E₂.orthogonalProjectionOnto‖ ≤ δ := by
  intro uE wE
  have hzw : U.symm z ∈ hadamardPerronBox E₁ F₁ r :=
    (U.symm_mem_hadamardPerronBox_iff hUE hUF hUE' hUF' z).1 hz
  have hfd : fderiv ℝ (W ∘ f ∘ U.symm) z =
      (W : V₁ →L[ℝ] V₂) ∘L fderiv ℝ f (U.symm z) ∘L (U.symm : V₂ →L[ℝ] V₁) := by
    rw [W.comp_fderiv]
    exact congrArg ((W : V₁ →L[ℝ] V₂).comp ·)
      (U.symm.toContinuousLinearEquiv.comp_right_fderiv (f := f) (x := z))
  have hproj (v : V₂) : E₂.orthogonalProjectionOnto v =
      uE (E₁.orthogonalProjectionOnto (U.symm v)) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      U.orthogonalProjectionOnto_apply hUE hUE' (U.symm v)
  have hfac : E₂.orthogonalProjectionOnto ∘L fderiv ℝ (W ∘ f ∘ U.symm) z -
      ((wE : E₁ →L[ℝ] E₂) ∘L A ∘L (uE.symm : E₂ →L[ℝ] E₁)) ∘L
        E₂.orthogonalProjectionOnto =
      (wE : E₁ →L[ℝ] E₂) ∘L
        (E₁.orthogonalProjectionOnto ∘L fderiv ℝ f (U.symm z) -
          A ∘L E₁.orthogonalProjectionOnto) ∘L
        (U.symm : V₂ →L[ℝ] V₁) :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [hfd]
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        W.orthogonalProjectionOnto_apply hWE hWE',
        hproj v, uE.symm_apply_apply, map_sub, wE]
  rw [hfac, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  exact hA _ hzw

/-- Transporting a `C¹` perturbed split map by splitting-preserving input and output linear
isometries `U` and `W` preserves `IsC1PerturbedSplit` with the same constants. -/
theorem IsC1PerturbedSplit.conj_linearIsometryEquiv
    {A : E₁ →L[ℝ] E₁} {B : F₁ →L[ℝ] F₁} {μ lam : ℝ} {δ : ℝ≥0} {r : ℝ} {f : V₁ → V₁}
    (hf : IsC1PerturbedSplit E₁ F₁ A B μ lam δ r f)
    (U W : V₁ ≃ₗᵢ[ℝ] V₂)
    (hUE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hUF : ∀ w : F₁, U (w : V₁) ∈ F₂)
    (hUE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (hUF' : ∀ w : F₂, U.symm (w : V₂) ∈ F₁)
    (hWE : ∀ v : E₁, W (v : V₁) ∈ E₂) (hWF : ∀ w : F₁, W (w : V₁) ∈ F₂)
    (hWE' : ∀ v : E₂, W.symm (v : V₂) ∈ E₁) (hWF' : ∀ w : F₂, W.symm (w : V₂) ∈ F₁) :
    let uE := U.restrictSubmoduleIsometry hUE hUE'
    let uF := U.restrictSubmoduleIsometry hUF hUF'
    let wE := W.restrictSubmoduleIsometry hWE hWE'
    let wF := W.restrictSubmoduleIsometry hWF hWF'
    IsC1PerturbedSplit E₂ F₂
      ((wE : E₁ →L[ℝ] E₂) ∘L A ∘L (uE.symm : E₂ →L[ℝ] E₁))
      ((wF : F₁ →L[ℝ] F₂) ∘L B ∘L (uF.symm : F₂ →L[ℝ] F₁))
      μ lam δ r (W ∘ f ∘ U.symm) := by
  intro uE uF wE wF
  have hmaps : MapsTo U.symm (hadamardPerronBox E₂ F₂ r) (hadamardPerronBox E₁ F₁ r) :=
    fun z hz ↦ (U.symm_mem_hadamardPerronBox_iff hUE hUF hUE' hUF' z).1 hz
  refine ⟨by simp [hf.map_zero], fun x ↦ ?_, by
    rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    exact hf.opNorm_le,
    (W.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := 1)).comp_contDiffOn
      (hf.contDiffOn.comp
        (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := 1)).contDiffOn
        hmaps),
    fun z hz ↦ norm_proj_fderiv_conj_le U W hUE hUF hUE' hUF' hWE hWE'
      hf.norm_fst_fderiv_sub_le hz,
    fun z hz ↦ norm_proj_fderiv_conj_le U W hUF hUE hUF' hUE' hWF hWF'
      (fun w hw ↦ hf.norm_snd_fderiv_sub_le w (by simpa only [hadamardPerronBox_comm] using hw))
      (by simpa only [hadamardPerronBox_comm] using hz)⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, wE.norm_map]
  simpa only [uE.symm.norm_map] using hf.le_norm_apply (uE.symm x)

/-- Conjugating a sequence of bijections by linear isometries preserving the orthogonal splitting
transports `IsHadamardPerronStableFamily`. -/
theorem IsHadamardPerronStableFamily.conj_linearIsometryEquiv
    {r γ lam' μ' : ℝ} {Φ : ℤ → V₁ ≃ V₁} {ψ : ℤ → F₁ → E₁}
    (U : ℤ → V₁ ≃ₗᵢ[ℝ] V₂)
    (hE : ∀ n (v : E₁), U n (v : V₁) ∈ E₂) (hF : ∀ n (w : F₁), U n (w : V₁) ∈ F₂)
    (hE' : ∀ n (v : E₂), (U n).symm (v : V₂) ∈ E₁)
    (hF' : ∀ n (w : F₂), (U n).symm (w : V₂) ∈ F₁)
    (h : IsHadamardPerronStableFamily E₁ F₁ r γ lam' μ' Φ ψ) :
    let uE (n : ℤ) := (U n).restrictSubmoduleIsometry (hE n) (hE' n)
    let uF (n : ℤ) := (U n).restrictSubmoduleIsometry (hF n) (hF' n)
    IsHadamardPerronStableFamily E₂ F₂ r γ lam' μ'
      (fun n ↦ (U n).symm.toEquiv.trans ((Φ n).trans (U (n + 1)).toEquiv))
      (fun n ↦ uE n ∘ ψ n ∘ (uF n).symm) := by
  intro uE uF
  have hbox (n : ℤ) (z : V₂) :=
    (U n).symm_mem_hadamardPerronBox_iff (hE n) (hF n) (hE' n) (hF' n) (r := r) z
  have hgr (n : ℤ) (z : V₂) :=
    (U n).symm_mem_hadamardPerronGraph_iff (r := r) (ψ := ψ n) (hE n) (hF n) (hE' n) (hF' n) z
  have hgr_img (n : ℤ) : hadamardPerronGraph r (uE n ∘ ψ n ∘ (uF n).symm) =
      U n '' hadamardPerronGraph r (ψ n) := by
    rw [(U n).image_eq_preimage_symm]
    exact ext fun z ↦ hgr n z
  refine ⟨fun n ↦ by simp [h.map_zero n],
    fun n ↦ ((uE n).toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := 1)).comp_contDiffOn
      ((h.contDiffOn n).comp
        ((uF n).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := 1)).contDiffOn
        fun w hw ↦ by simpa only [mem_ball_zero_iff, (uF n).symm.norm_map] using hw),
    fun n w hw ↦ mem_ball_zero_iff.2 <| by
      rw [comp_apply, comp_apply, (uE n).norm_map]
      exact mem_ball_zero_iff.1
        (h.mapsTo n (by simpa only [mem_ball_zero_iff, (uF n).symm.norm_map] using hw)),
    fun n w hw ↦ by
      have hwn : (uF n).symm w ∈ ball (0 : F₁) r := by
        simpa only [mem_ball_zero_iff, (uF n).symm.norm_map] using hw
      rw [← norm_iteratedFDeriv_one, (uE n).norm_iteratedFDeriv_comp_left,
        (uF n).symm.norm_iteratedFDeriv_comp_right, norm_iteratedFDeriv_one]
      exact h.norm_fderiv_lt n _ hwn,
    fun n ↦ by
      ext z
      have himg : ((U n).symm.toEquiv.trans ((Φ n).trans (U (n + 1)).toEquiv)).symm ''
          hadamardPerronGraph r (uE (n + 1) ∘ ψ (n + 1) ∘ (uF (n + 1)).symm) =
          U n '' ((Φ n).symm '' hadamardPerronGraph r (ψ (n + 1))) := by
        rw [hgr_img (n + 1), image_image, image_image]
        exact image_congr fun v _ ↦ by simp
      rw [himg, (U n).image_eq_preimage_symm, mem_inter_iff, mem_preimage, hbox n z, hgr n z]
      exact Set.ext_iff.1 (h.symm_image_inter n) ((U n).symm z),
    fun n y hy z hz hyz ↦ by
      have hsub (w : V₂) : ((U n).symm.toEquiv.trans ((Φ n).trans (U (n + 1)).toEquiv)).symm w =
          U n ((Φ n).symm ((U (n + 1)).symm w)) := by simp
      rw [hsub y, hsub z, ← map_sub, (U n).norm_map, ← (U (n + 1)).symm.norm_map (y - z), map_sub]
      exact h.mul_norm_sub_lt n _ ((hgr (n + 1) y).1 hy) _ ((hgr (n + 1) z).1 hz)
        ((U (n + 1)).symm.injective.ne hyz),
    fun n z zs C ν hν hν' h0 hbox' horb hdecay ↦
      (hgr n z).2 <| h.mem_graph_of_forward n ((U n).symm z) (fun L ↦ (U (n + L)).symm (zs L))
        C ν hν hν' (by simpa only [Nat.cast_zero, add_zero] using congrArg (U n).symm h0)
        (fun L ↦ (hbox (n + L) (zs L)).1 (hbox' L))
        (fun L ↦ by
          have hstep := congrArg (U (n + L + 1)).symm (horb L)
          have hcast : n + ((L + 1 : ℕ) : ℤ) = n + L + 1 := by push_cast; ring
          have hLHS : (U (n + L + 1)).symm (U (n + L + 1) ((Φ (n + L)) ((U (n + L)).symm (zs L)))) =
              Φ (n + L) ((U (n + L)).symm (zs L)) := (U (n + L + 1)).symm_apply_apply _
          rw [hcast, ← hstep]; exact hLHS.symm)
        (fun L ↦ by simpa only [LinearIsometryEquiv.norm_map] using hdecay L)⟩

end TauCeti.HadamardPerron
