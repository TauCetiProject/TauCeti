/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
public import TauCeti.MeasureTheory.Constructions.PiLp
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.MeasureTheory.Function.Lp.Pi

/-!
# Derivative energy on `L^p` products

Identities for the derivative energy `∫ ‖Df‖²` of maps into or on the `L^p` products
`WithLp p (F × E)` and `PiLp p E = WithLp p (∀ i, E i)`.

For maps `f` and `g`, the derivative of `w ↦ (f w, g w)` into the Euclidean product
`WithLp 2 (F × E)` in a direction `v` has squared length `‖df v‖² + ‖dg v‖²`
(`TauCeti.norm_fderiv_toLp_prodMk_apply_sq`). Integrating over a set, the energy of the pair in
the direction `v` is the sum of the energies of `f` and `g`
(`TauCeti.setIntegral_norm_fderiv_toLp_prodMk_apply_sq`). For the graph `w ↦ (w, u w)` of a map
`u` and a unit vector `v`, this says that the energy of the graph is the measure of the set plus
the energy of `u`, the energy identity of Gromov's graph construction.

A function `f` on a factor `E i`, lifted to `PiLp p E` through the coordinate projection, has a
derivative of the same norm (`PiLp.norm_fderiv_comp_proj`). Under the product measure
transported to `PiLp p E`, the lift therefore keeps the integrability of the derivative of `f`
when the other factors are finite, and keeps its energy when all factors are probability
measures, since the projection then pushes the product law to the factor law.

On the Hilbert product `PiLp 2 E`, the squared norm of the gradient of a scalar function is the
sum of the squared norms of its coordinates. Integrating, the derivative energy of `f` under any
measure is the sum over the coordinates of the energies of the coordinates of its gradient, and
each coordinate inherits the integrability of the derivative norm.

## Main results

* `TauCeti.setIntegral_norm_fderiv_toLp_prodMk_apply_sq`: the energy of a pair into
  `WithLp 2 (F × E)` is the sum of the energies of its components.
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

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [MeasurableSpace G] {μ : Measure G}

/-- On a measurable set where `f` and `g` are differentiable, the energy in the direction `v` of
the map `w ↦ (f w, g w)` into the Euclidean product is the sum of the energies of `f` and `g`. -/
theorem setIntegral_norm_fderiv_toLp_prodMk_apply_sq {f : G → F} {g : G → E} {S : Set G}
    (hS : MeasurableSet S) (hf : ∀ y ∈ S, DifferentiableAt 𝕜 f y)
    (hg : ∀ y ∈ S, DifferentiableAt 𝕜 g y) (v : G)
    (hfi : IntegrableOn (fun y ↦ ‖fderiv 𝕜 f y v‖ ^ 2) S μ)
    (hgi : IntegrableOn (fun y ↦ ‖fderiv 𝕜 g y v‖ ^ 2) S μ) :
    ∫ y in S, ‖fderiv 𝕜 (fun w ↦ WithLp.toLp 2 (f w, g w)) y v‖ ^ 2 ∂μ =
      ∫ y in S, ‖fderiv 𝕜 f y v‖ ^ 2 ∂μ + ∫ y in S, ‖fderiv 𝕜 g y v‖ ^ 2 ∂μ := by
  rw [setIntegral_congr_fun hS fun y hy ↦ norm_fderiv_toLp_prodMk_apply_sq (hf y hy) (hg y hy) v,
    integral_add hfi hgi]

end TauCeti

namespace PiLp

section Proj

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, MeasurableSpace (E i)]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (μ : ∀ i, Measure (E i)) (i : ι) {f : E i → F}

/-- If the derivative norm of a function `f` on a factor `E i` is in `Lᵠ (μ i)` and the other
factors are finite, then the derivative norm of its lift `f ∘ PiLp.proj p E i` is in `Lᵠ` of the
product measure transported to `PiLp p E`. -/
theorem memLp_norm_fderiv_comp_proj [∀ j, SigmaFinite (μ j)]
    (hfin : ∀ j, j ≠ i → IsFiniteMeasure (μ j)) {q : ℝ≥0∞}
    (hf : MemLp (fun y ↦ ‖fderiv 𝕜 f y‖) q (μ i)) :
    MemLp (fun x : PiLp p E ↦
      ‖fderiv 𝕜 (fun y ↦ f ((PiLp.proj p E i : PiLp p E →L[𝕜] E i) y)) x‖) q
      ((Measure.pi μ).map (WithLp.toLp p)) := by
  classical
  simp only [norm_fderiv_comp_proj]
  rw [← MeasurableEquiv.coe_toLp,
    (MeasurableEquiv.toLp p (∀ i, E i)).measurableEmbedding.memLp_map_measure_iff]
  exact TauCeti.memLp_comp_eval μ hfin hf

/-- The derivative energy of the lift `f ∘ PiLp.proj p E i` of a function `f` on a factor `E i`,
under the product law transported to `PiLp p E`, is the derivative energy of `f` under `μ i`. -/
theorem integral_norm_fderiv_comp_proj_sq [∀ i, IsProbabilityMeasure (μ i)]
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
