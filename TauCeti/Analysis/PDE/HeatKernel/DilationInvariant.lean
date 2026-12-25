/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# The heat flow of a datum invariant under dilations

Let `g` be a function on a finite-dimensional real inner product space `E` with `g (c • y) = g y`
for all `c > 0`, for example the indicator of a cone, and let `u(t, x) = (K_t ⋆ g)(x)` be its heat
flow, with `K_t` the heat kernel. Then `u` is invariant under parabolic scaling,
`u(c² t, c x) = u(t, x)` (`TauCeti.heatKernel_convolution_sq_mul_smul`). For essentially bounded
`g`, differentiating this at `c = 1` and using the heat equation `∂ₜu = Δu` gives the elliptic
equation

`D u(t, ·)(x) x + 2t Δ u(t, ·)(x) = 0`

(`TauCeti.fderiv_add_laplacian_heatKernel_convolution_eq_zero`).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace Laplacian MeasureTheory Module
open scoped Convolution

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : E → F} {t : ℝ}

/-- **Parabolic scaling of the heat flow.** If `g (c • y) = g y` for every `y`, where `c > 0`, then
`(K_{c² t} ⋆ g)(c x) = (K_t ⋆ g)(x)`. -/
theorem heatKernel_convolution_sq_mul_smul {c : ℝ} (hc : 0 < c) (hg : ∀ y, g (c • y) = g y)
    (t : ℝ) (x : E) : (heatKernel (c ^ 2 * t) ⋆ g) (c • x) = (heatKernel t ⋆ g) x := by
  have hK (z : E) : heatKernel (c ^ 2 * t) z = c⁻¹ ^ finrank ℝ E * heatKernel t (c⁻¹ • z) := by
    rw [heatKernel_mul_eq_mul_heatKernel_smul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hz (z : E) : heatKernel (c ^ 2 * t) z • g (c • x - z) =
      c⁻¹ ^ finrank ℝ E • (fun w => heatKernel t w • g (x - w)) (c⁻¹ • z) := by
    beta_reduce
    rw [hK, mul_smul, ← hg (x - c⁻¹ • z), smul_sub, smul_inv_smul₀ hc.ne']
  simp only [convolution_def, lsmul_apply, hz]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun w => heatKernel t w • g (x - w)) hc.le, smul_smul, inv_pow,
    inv_mul_cancel₀ (pow_pos hc _).ne', one_smul]

/-- **The heat flow of a dilation-invariant datum solves `D u(x) x + 2t Δu(x) = 0`.** Let `g` be
essentially bounded with `g (c • y) = g y` for all `c > 0`, and let `u = K_t ⋆ g` with `t > 0`. -/
theorem fderiv_add_laplacian_heatKernel_convolution_eq_zero (ht : 0 < t) {M : ℝ}
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) (hg : ∀ c : ℝ, 0 < c → ∀ y, g (c • y) = g y) (x : E) :
    fderiv ℝ (heatKernel t ⋆ g) x x + (2 * t) • Δ (heatKernel t ⋆ g) x = 0 := by
  -- The curve `c ↦ (c² t, c x)`, along which the heat flow is constant for `c > 0`.
  have hcurve : HasDerivAt (fun c : ℝ => (c ^ 2 * t, c • x)) (2 * t, x) 1 := by
    have h1 : HasDerivAt (fun c : ℝ => c ^ 2 * t) (2 * t) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const t
    have h2 : HasDerivAt (fun c : ℝ => c • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    exact h1.prodMk h2
  have hflow := hasFDerivAt_heatKernel_convolution_uncurry ht hM x
  rw [show (t, x) = (fun c : ℝ => (c ^ 2 * t, c • x)) 1 by simp] at hflow
  have hcomp := hflow.comp_hasDerivAt (1 : ℝ) hcurve
  have hconst : (fun p : ℝ × E => (heatKernel p.1 ⋆ g) p.2) ∘ (fun c : ℝ => (c ^ 2 * t, c • x))
      =ᶠ[nhds 1] fun _ => (heatKernel t ⋆ g) x := by
    filter_upwards [lt_mem_nhds one_pos] with c hc
    exact heatKernel_convolution_sq_mul_smul hc (hg c hc) t x
  have h0 := hcomp.unique ((hasDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq hconst)
  simpa [add_comm] using h0

end TauCeti
