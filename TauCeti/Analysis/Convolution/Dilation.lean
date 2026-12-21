/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Dilation equivariance of convolution

For an additive Haar measure `μ` on a finite-dimensional real normed space `E` of dimension
`n = Module.finrank ℝ E`, the `L¹`-normalized dilation `φ_t(y) = (t ^ n)⁻¹ • φ (t⁻¹ • y)`
satisfies the convolution scaling identity
`(φ_t ⋆ f_s) x = (s ^ n)⁻¹ • (φ_{t / s} ⋆ f) (s⁻¹ • x)` for every `s > 0` and `t : ℝ`.

## Main declarations

* `MeasureTheory.convolution_inv_pow_finrank_smul_comp_inv_smul`: fixed-scale `L¹`-dilation
  identity for convolution against `ContinuousLinearMap.lsmul 𝕜 𝕜`.
-/

public section

namespace MeasureTheory

open Module ContinuousLinearMap
open scoped Convolution

variable {E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- Fixed-scale `L¹`-dilation identity for convolution: for `s > 0` and any `t : ℝ`,
`(φ_t ⋆ f_s) x = (s ^ n)⁻¹ • (φ_{t / s} ⋆ f) (s⁻¹ • x)`, where
`g_r(y) = (r ^ finrank ℝ E)⁻¹ • g (r⁻¹ • y)`. -/
theorem convolution_inv_pow_finrank_smul_comp_inv_smul (φ : E → 𝕜) (f : E → F) {s : ℝ}
    (hs : 0 < s) (t : ℝ) (x : E) :
    ((fun y => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ]
      (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y))) x =
    (s ^ finrank ℝ E)⁻¹ •
      ((fun y => ((t / s) ^ finrank ℝ E)⁻¹ • φ ((t / s)⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) (s⁻¹ • x) := by
  have : SMulCommClass ℝ 𝕜 F := (ContinuousConstSMul.smulCommClass_real 𝕜 F).symm
  have : IsScalarTower ℝ 𝕜 F :=
    ⟨fun r a v => by simpa only [lsmulReal_apply] using (lsmulReal 𝕜 F).map_smul₂ r a v⟩
  have hsn : 0 < s ^ finrank ℝ E := pow_pos hs _
  simp only [convolution_def, lsmul_apply]
  have hsub := Measure.integral_comp_smul_of_nonneg μ (fun y =>
    ((t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) • ((s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • (x - y))))
    s (hR := hs.le)
  rw [← smul_inv_smul₀ hsn.ne' (∫ y, _ ∂μ), ← hsub, ← integral_smul, ← integral_smul]
  congr 1 with u
  have harg : t⁻¹ • (s • u) = (t / s)⁻¹ • u := by
    rw [smul_smul, inv_div, div_eq_mul_inv, mul_comm s]
  have hcoeff : s ^ finrank ℝ E * ((t ^ finrank ℝ E)⁻¹ * (s ^ finrank ℝ E)⁻¹) =
      (s ^ finrank ℝ E)⁻¹ * ((t / s) ^ finrank ℝ E)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv, inv_mul_cancel_left₀ hsn.ne']
    rw [mul_comm (t ^ finrank ℝ E)⁻¹, mul_inv_cancel_left₀ hsn.ne']
  rw [smul_sub, inv_smul_smul₀ hs.ne', harg, smul_assoc, smul_assoc,
    ← smul_comm (s ^ finrank ℝ E)⁻¹]
  simp only [smul_smul, hcoeff]

end MeasureTheory
