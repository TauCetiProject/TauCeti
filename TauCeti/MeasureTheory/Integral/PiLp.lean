/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.FDeriv.Pi.LpProj
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Constructions.PiLp

/-!
# Derivative energy on finite `L^p` products

Two facts about the derivative energy `∫ ‖Df‖²` of functions on a finite product.

A function `f` on a factor `E i`, lifted to `PiLp p E` through the coordinate projection, has a
derivative of the same norm (`PiLp.norm_fderiv_comp_proj`). Under the product of probability
measures transported to `PiLp p E`, the projection pushes the product law to the factor law, so
the lift keeps the integrability and the energy of the derivative of `f`.

On the Hilbert product `PiLp 2 E`, the squared norm of the gradient of a scalar function is the
sum of the squared norms of its coordinates. Integrating, the derivative energy of `f` under any
measure is the sum over the coordinates of the energies of the coordinates of its gradient, and
each coordinate inherits the integrability of the derivative norm.

## Main results

* `PiLp.memLp_norm_fderiv_comp_proj` and `PiLp.integral_norm_fderiv_comp_proj_sq`: lifting a
  function on a factor through the coordinate projection preserves the `Lᵠ` integrability and the
  energy of its derivative.
* `PiLp.memLp_norm_gradient_apply`: each coordinate of the gradient inherits the `Lᵠ`
  integrability of the derivative norm.
* `PiLp.sum_lintegral_eNorm_gradient_apply_sq`: the derivative energy is the sum of the energies
  of the coordinates of the gradient.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PiLp

section Proj

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, MeasurableSpace (E i)]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {f : E i → F}

/-- If the derivative norm of a function `f` on a factor `E i` is in `Lᵠ (μ i)`, then so is the
derivative norm of its lift `f ∘ PiLp.proj p E i` under the product law transported to
`PiLp p E`. -/
theorem memLp_norm_fderiv_comp_proj {q : ℝ≥0∞} (hf : MemLp (fun y ↦ ‖fderiv 𝕜 f y‖) q (μ i)) :
    MemLp (fun x : PiLp p E ↦
      ‖fderiv 𝕜 (fun y ↦ f ((PiLp.proj p E i : PiLp p E →L[𝕜] E i) y)) x‖) q
      ((Measure.pi μ).map (WithLp.toLp p)) := by
  simp only [norm_fderiv_comp_proj]
  exact hf.comp_measurePreserving (measurePreserving_apply_map_toLp_pi μ i)

/-- The derivative energy of the lift `f ∘ PiLp.proj p E i` of a function `f` on a factor `E i`,
under the product law transported to `PiLp p E`, is the derivative energy of `f` under `μ i`. -/
theorem integral_norm_fderiv_comp_proj_sq
    (hf : AEStronglyMeasurable (fun y ↦ ‖fderiv 𝕜 f y‖) (μ i)) :
    ∫ x : PiLp p E, ‖fderiv 𝕜 (fun y ↦ f ((PiLp.proj p E i : PiLp p E →L[𝕜] E i) y)) x‖ ^ 2
      ∂(Measure.pi μ).map (WithLp.toLp p) = ∫ y, ‖fderiv 𝕜 f y‖ ^ 2 ∂μ i := by
  have hm := measurePreserving_apply_map_toLp_pi (p := p) μ i
  have hint : AEStronglyMeasurable (fun y ↦ ‖fderiv 𝕜 f y‖ ^ 2)
      (((Measure.pi μ).map (WithLp.toLp p)).map fun x : PiLp p E ↦ x i) :=
    hm.map_eq.symm ▸ hf.pow 2
  simp only [norm_fderiv_comp_proj]
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hint]

end Proj

section Gradient

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

/-- Each coordinate of the gradient of a scalar function on `PiLp 2 E` inherits the `Lᵠ`
integrability of the norm of its derivative. -/
theorem memLp_norm_gradient_apply {ν : Measure (PiLp 2 E)} {f : PiLp 2 E → 𝕜} {q : ℝ≥0∞}
    (hf : MemLp (fun z ↦ ‖fderiv 𝕜 f z‖) q ν) (i : ι) :
    MemLp (fun z ↦ ‖gradient f z i‖) q ν :=
  hf.mono' (by fun_prop) (ae_of_all _ fun z ↦ by
    simpa only [Real.norm_of_nonneg (norm_nonneg _), TauCeti.norm_gradient_eq_norm_fderiv] using
      norm_apply_le (gradient f z) i)

/-- The derivative energy of a scalar function on `PiLp 2 E` under any measure is the sum over
the coordinates of the energies of the coordinates of its gradient. -/
theorem sum_lintegral_eNorm_gradient_apply_sq (ν : Measure (PiLp 2 E)) (f : PiLp 2 E → 𝕜) :
    ∑ i, ∫⁻ z, ‖gradient f z i‖ₑ ^ 2 ∂ν = ∫⁻ z, ‖fderiv 𝕜 f z‖ₑ ^ 2 ∂ν := by
  rw [← lintegral_finsetSum' _ fun i _ ↦ by fun_prop]
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ← TauCeti.norm_gradient_eq_norm_fderiv, ← ENNReal.ofReal_pow (norm_nonneg _),
    norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Gradient

end PiLp
