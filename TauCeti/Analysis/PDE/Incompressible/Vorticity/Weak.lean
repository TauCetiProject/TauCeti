/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Vorticity.Pairing
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding

/-!
# The weak vorticity equation in the plane

Let `E` be an oriented Euclidean plane with quarter turn `J`. The weak scalar vorticity of a
velocity field `u` with weak derivative `∇u` is `ω = -trace (J ∇u)`
(`Orientation.weakScalarVorticity`), which is `∂₁u₂ - ∂₂u₁` in every positively oriented
orthonormal frame (`Orientation.weakScalarVorticity_eq_inner_sub_inner`). This file shows that the
vorticity of a weak solution of the Navier–Stokes equations with force `f` satisfies the vorticity
equation

`∂ₜω + u · ∇ω = νΔω + curl f`

weakly
(`TauCeti.IsNavierStokesWeakSolution.hasWeakLineDerivOn_integral_weakScalarVorticity_mul`): for
every scalar test function `χ`, the function `t ↦ ∫ ω(t) χ` has weak derivative
`∫ ⟪f(t), -J ∇χ⟫ + ν ∫ ω(t) Δχ + ∫ ω(t) ⟪u(t), ∇χ⟫` on the interval of existence, where
`∫ ⟪f(t), -J ∇χ⟫` is the weak form of `∫ curl f(t) χ`. No regularity beyond the energy
class is needed: `ω(t)` lies in `L²` at almost every time.

## The argument

The curl `-J ∇χ` of a test function is a solenoidal test field (`Orientation.curlCLM`), and testing
the weak formulation of the velocity equation against it gives the vorticity equation. The three
terms are the pairings `Orientation.integral_inner_curlCLM`,
`Orientation.integral_hilbertSchmidtInner_fderiv_curlCLM` and
`Orientation.integral_inner_fderiv_curlCLM_apply`; the last one needs `u ∈ L⁴`, which
Ladyzhenskaya's inequality provides in the plane.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 2 (the vorticity-stream formulation in two dimensions).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, American Mathematical Society, 2022, Theorem 4.5
  (the two-dimensional theory on `ℝ²`).
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace Module Set SolenoidalW1p
open scoped ENNReal InnerProductSpace Gradient Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2)) {μ : Measure E}
  [μ.IsAddHaarMeasure]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- **The weak vorticity equation in the plane.** Let `E` be an oriented plane with quarter turn
`J` and an additive Haar measure `μ`, let `ν ∈ ℝ`, and let `u` be a weak solution of the
Navier–Stokes equations on `(a, b)` with force `f`. Its weak scalar vorticity
`ω(t) = -trace (J ∇u(t))`, which is `∂₁u₂ - ∂₂u₁` in a positively oriented orthonormal frame, solves
the vorticity equation `∂ₜω + u · ∇ω = νΔω + curl f` weakly: for every test function `χ`, the
function `t ↦ ∫ ω(t) χ` has the weak derivative
`∫ ⟪f(t), -J ∇χ⟫ + ν ∫ ω(t) Δχ + ∫ ω(t) ⟪u(t), ∇χ⟫` on `(a, b)`. -/
theorem IsNavierStokesWeakSolution.hasWeakLineDerivOn_integral_weakScalarVorticity_mul
    {ν a b : ℝ} {f : ℝ → Lp E 2 μ} {u₀ : (solenoidalLp E 2 μ).toSubmodule}
    {u : ℝ → SolenoidalW1p E 2 μ} (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (χ : 𝓓((⊤ : Opens E), ℝ)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, o.weakScalarVorticity (weakFDerivL E 2 μ (u t)) x * χ x ∂μ)
      (fun t ↦ ∫ x, ⟪f t x, o.curlCLM χ x⟫_ℝ ∂μ +
        ν * (∫ x, o.weakScalarVorticity (weakFDerivL E 2 μ (u t)) x *
          (LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), ℝ) χ) x ∂μ) +
        ∫ x, o.weakScalarVorticity (weakFDerivL E 2 μ (u t)) x *
          ⟪(toLpL E 2 μ (u t) : Lp E 2 μ) x, ∇ (χ : E → ℝ) x⟫_ℝ ∂μ) 1 := by
  refine ((h.hasWeakLineDerivOn _ (o.curlCLM_mem_solenoidalSubmodule χ)).congr_ae
    (.of_forall fun t ↦ o.integral_inner_curlCLM (hasWeakFDerivOn (u t)) χ)).congr_ae_deriv
    (.of_forall fun t ↦ ?_)
  have hw := hasWeakFDerivOn (u t)
  -- In the plane `u(t) ∈ L⁴`, by Ladyzhenskaya's inequality.
  have hw4 : MemLp (toLpL E 2 μ (u t) : Lp E 2 μ) 4 μ :=
    hw.memLp_four (by simp [(Fact.out : finrank ℝ E = 2)]) (Lp.memLp _) (Lp.memLp _)
  have hsol : IsSolenoidalOn μ ⊤ ⇑(toLpL E 2 μ (u t) : Lp E 2 μ) :=
    coeFn_prev_subtypeₗᵢ (u t) ▸ (u t).isSolenoidalOn
  dsimp only
  rw [o.integral_hilbertSchmidtInner_fderiv_curlCLM hw χ,
    o.integral_inner_fderiv_curlCLM_apply hsol hw (Lp.memLp _) hw4 (Lp.memLp _) χ]
  ring

end TauCeti
