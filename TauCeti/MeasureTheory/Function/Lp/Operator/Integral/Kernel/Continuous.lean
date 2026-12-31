/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Integral operators with a continuous kernel on a compact space

Let `X` be a compact space with a measure `μ` and let `k` be a continuous scalar kernel. The
integral operator of `k` sends every `μ`-integrable function `f` to the continuous function
`y ↦ ∫ k y x • f x dμ(x)`. Consequently an integrable `f` that satisfies the eigenvalue equation
`∫ k y x • f x dμ(x) = c • f y` for almost every `y`, with `c ≠ 0`, agrees almost everywhere with a
continuous function that satisfies the equation at every point. For `c = 0` this fails: every
integrable function is an eigenfunction of the zero kernel.

## Main results

* `TauCeti.continuous_integral_kernel_smul`: the integral operator of a continuous kernel has
  continuous values.
* `TauCeti.exists_continuousMap_ae_eq_of_ae_integral_kernel_smul_eq`: eigenfunctions of nonzero
  eigenvalue have continuous representatives.
-/

public section

open MeasureTheory

namespace TauCeti

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] {f : X → E}

/-- On a compact space `X`, integrating a jointly continuous scalar kernel `k y x` against an
integrable function `f` gives a continuous function `y ↦ ∫ k y x • f x dμ(x)`. The measure need not
be finite. -/
theorem continuous_integral_kernel_smul {Y : Type*} [TopologicalSpace Y] {k : Y → X → 𝕜}
    (hk : Continuous (Function.uncurry k)) (hf : Integrable f μ) :
    Continuous fun y ↦ ∫ x, k y x • f x ∂μ := by
  have : SMulCommClass ℝ 𝕜 E := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  refine (((ContinuousLinearMap.lsmul 𝕜 𝕜).continuousMapIntegralCLM hf).continuous.comp
    (ContinuousMap.curry ⟨_, hk⟩).continuous).congr fun y ↦ ?_
  simp

/-- **Eigenfunctions of a continuous kernel are continuous.** On a compact space `X`, let `f` be
integrable with `∫ k y x • f x dμ(x) = c • f y` for almost every `y`, where the kernel `k` is
continuous and `c ≠ 0`. Then `f` is almost everywhere equal to a continuous function `g` with
`∫ k y x • g x dμ(x) = c • g y` for every `y`. -/
theorem exists_continuousMap_ae_eq_of_ae_integral_kernel_smul_eq {k : X → X → 𝕜}
    (hk : Continuous (Function.uncurry k)) (hf : Integrable f μ) {c : 𝕜} (hc : c ≠ 0)
    (h : ∀ᵐ y ∂μ, ∫ x, k y x • f x ∂μ = c • f y) :
    ∃ g : C(X, E), f =ᵐ[μ] g ∧ ∀ y, ∫ x, k y x • g x ∂μ = c • g y := by
  let g : C(X, E) := ⟨fun y ↦ c⁻¹ • ∫ x, k y x • f x ∂μ,
    (continuous_integral_kernel_smul hk hf).const_smul _⟩
  have hfg : f =ᵐ[μ] g := h.mono fun y hy ↦ by simp [g, hy, hc]
  refine ⟨g, hfg, fun y ↦ ?_⟩
  rw [← integral_congr_ae (hfg.mono fun x hx ↦ congrArg (k y x • ·) hx)]
  simp [g, hc]

end TauCeti
