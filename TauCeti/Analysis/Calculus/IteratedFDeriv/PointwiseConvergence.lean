/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Pointwise convergence of iterated derivatives

Convergence of zero-order derivatives gives convergence of values. Evaluating an
iterated derivative of bilinear coefficients at fixed vectors preserves convergence.
-/

public noncomputable section

open Filter Set
open scoped ContDiff Topology

variable {𝕜 E X Y F ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {l : Filter ι}

/-- Convergence of zero-order derivatives at a point implies convergence of values. -/
theorem Filter.Tendsto.of_iteratedFDeriv_zero {f : ι → E → F} {f₀ : E → F} {x : E}
    (h : Tendsto (fun i ↦ iteratedFDeriv 𝕜 0 (f i) x) l (𝓝 (iteratedFDeriv 𝕜 0 f₀ x))) :
    Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)) := by
  let e := continuousMultilinearCurryFin0 𝕜 E F
  simpa only [e, Function.comp_def, continuousMultilinearCurryFin0_apply,
    iteratedFDeriv_zero_apply] using (e.continuous.tendsto _).comp h

variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

-- Keep the two levels of operator norms explicit when elaborating higher derivatives.
private local instance : SeminormedAddCommGroup (Y →L[𝕜] F) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
private local instance : NormedAddCommGroup (Y →L[𝕜] F) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace 𝕜 (Y →L[𝕜] F) := ContinuousLinearMap.toNormedSpace
private local instance : SeminormedAddCommGroup (X →L[𝕜] Y →L[𝕜] F) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
private local instance : NormedAddCommGroup (X →L[𝕜] Y →L[𝕜] F) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace 𝕜 (X →L[𝕜] Y →L[𝕜] F) :=
  ContinuousLinearMap.toNormedSpace

/-- Convergence of derivatives of bilinear coefficients at possibly varying points
implies convergence after evaluating the coefficients at two fixed vectors. -/
theorem Filter.Tendsto.iteratedFDeriv_bilinear_apply
    {x : E} {x' : ι → E} {m : ℕ}
    {f : ι → E → X →L[𝕜] Y →L[𝕜] F} {f₀ : E → X →L[𝕜] Y →L[𝕜] F}
    (h : Tendsto (fun i ↦ iteratedFDeriv 𝕜 m (f i) (x' i)) l (𝓝 (iteratedFDeriv 𝕜 m f₀ x)))
    (hf : ∀ i, ContDiffAt 𝕜 m (f i) (x' i)) (hf₀ : ContDiffAt 𝕜 m f₀ x)
    (u : X) (v : Y) (w : Fin m → E) :
    Tendsto (fun i ↦ iteratedFDeriv 𝕜 m (fun y ↦ f i y u v) (x' i) w) l
      (𝓝 (iteratedFDeriv 𝕜 m (fun y ↦ f₀ y u v) x w)) := by
  have heval (B : E → X →L[𝕜] Y →L[𝕜] F) (x : E) (hB : ContDiffAt 𝕜 m B x) :
      iteratedFDeriv 𝕜 m (fun y ↦ B y u v) x w = iteratedFDeriv 𝕜 m B x w u v := by
    obtain ⟨U, hU, hBU⟩ := hB.contDiffOn le_rfl (by simp)
    obtain ⟨s, hsU, hs, hx⟩ := mem_nhds_iff.mp hU
    have hBs := hBU.mono hsU
    have hnu := hs.mem_nhds hx
    have hu : ContDiffOn 𝕜 m (fun y ↦ B y u) s := hBs.clm_apply contDiffOn_const
    have huv : ContDiffOn 𝕜 m (fun y ↦ B y u v) s := hu.clm_apply contDiffOn_const
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (huv.contDiffAt hnu) hx,
      ← iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hB hx,
      iteratedFDerivWithin_clm_apply_const_apply hs.uniqueDiffOn hu le_rfl hx,
      iteratedFDerivWithin_clm_apply_const_apply hs.uniqueDiffOn hBs le_rfl hx]
  have hc : Continuous
      (fun B : (E [×m]→L[𝕜] X →L[𝕜] Y →L[𝕜] F) ↦ B w u v) := by fun_prop
  simpa only [heval, hf, hf₀, Function.comp_def] using (hc.tendsto _).comp h
