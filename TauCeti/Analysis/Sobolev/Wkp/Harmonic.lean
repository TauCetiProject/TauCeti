/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.Sobolev.Wkp.PreciseRepresentative
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Strong solutions of Laplace's equation

Let `E` be a finite-dimensional real inner product space of dimension `n` with an additive Haar
measure, `Ω ⊆ E` open, `1 ≤ p ≤ ∞`, and let `u ∈ W^{2,p}(Ω)` be a strong solution of Laplace's
equation on an open set `U ⊆ Ω`: the trace of its weak Hessian vanishes almost everywhere on `U`.
This file shows that `u` is a classical harmonic function there, and that it obeys the interior
Lipschitz estimate of harmonic functions.

* `u` is weakly harmonic on `U`
  (`TauCeti.Wkp.weaklyHarmonicOn_value_of_trace_iteratedGradient_eq_zero`), so by Weyl's lemma its
  precise representative `ū` is harmonic on `U`
  (`TauCeti.Wkp.harmonicOnNhd_preciseRepresentative_of_trace_iteratedGradient_eq_zero`).
* If `B(x₀, 2 r) ⊆ Ω`, `Δu = 0` and `|u| ≤ M` almost everywhere on `B(x₀, 2 r)`, then `ū` is
  Lipschitz on `B(x₀, r)` with constant `2ⁿ n M / r`
  (`TauCeti.Wkp.lipschitzOnWith_preciseRepresentative_of_trace_iteratedGradient_eq_zero`).

The second statement is the interior Hölder estimate of Krylov and Safonov for strong solutions
of `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu = f`
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_sum_mul_iteratedGradient_eq`) in the
case `a = I`, `f = 0`, where its bound `C r^(-α) (M + r ‖f‖_{Lⁿ} / λ)` holds with the exponent
`α = 1` and `C = 2ⁿ n`: for the Laplacian the estimate is the interior derivative bound
`|∇u| ≤ 2ⁿ n M / r` of harmonic functions
(`InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_norm_le`). The general theorem only provides
some exponent `α ≤ 1` depending on the dimension and the ellipticity ratio. Unlike that theorem,
no integrability exponent `p ≥ n` is needed here.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.3, Theorem 7 (estimates on
  derivatives of harmonic functions).
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Corollary 9.24 (the interior Hölder estimate of Krylov and Safonov).
-/

public section

open InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
  TauCeti.MeasureTheory
open scoped Distributions

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- **Strong solutions of Laplace's equation are weakly harmonic.** If the trace of the weak
Hessian of `u ∈ W^{2,p}(Ω)` vanishes almost everywhere on an open set `U ⊆ Ω`, then `u` is weakly
harmonic on `U`. -/
theorem weaklyHarmonicOn_value_of_trace_iteratedGradient_eq_zero (u : Wkp mu Omega p 2)
    {U : Opens E} (hU : U ≤ Omega)
    (hu : ∀ᵐ x ∂mu.restrict U, LinearMap.trace ℝ E (iteratedGradient 1 u x) = 0) :
    WeaklyHarmonicOn mu U (value 2 u) := by
  refine weaklyHarmonicOn_iff.2 ⟨(locallyIntegrableOn_value 2 u).mono_set hU, fun φ ↦ ?_⟩
  -- The test function `φ` on `U` is also a test function on `Ω`.
  have hφ : ((TestFunction.monoCLM ℝ φ : 𝓓(Omega, ℝ)) : E → ℝ) = φ := by
    simp [hU]
  rw [← hφ, integral_laplacian_smul_value_eq, hφ]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hu] with x hx
  by_cases hxU : x ∈ U
  · simp [hx hxU]
  · simp [φ.zero_on_compl hxU]

/-- **Strong solutions of Laplace's equation are harmonic.** If the trace of the weak Hessian of
`u ∈ W^{2,p}(Ω)` vanishes almost everywhere on an open set `U ⊆ Ω`, then the precise
representative of `u` is harmonic on `U`. -/
theorem harmonicOnNhd_preciseRepresentative_of_trace_iteratedGradient_eq_zero
    (u : Wkp mu Omega p 2) {U : Opens E} (hU : U ≤ Omega)
    (hu : ∀ᵐ x ∂mu.restrict U, LinearMap.trace ℝ E (iteratedGradient 1 u x) = 0) :
    HarmonicOnNhd (preciseRepresentative mu (value 2 u)) U := by
  obtain ⟨v, hv, huv⟩ :=
    (weaklyHarmonicOn_value_of_trace_iteratedGradient_eq_zero u hU hu).exists_harmonicOnNhd_ae_eq
  have heq : EqOn (preciseRepresentative mu (value 2 u)) v U :=
    eqOn_preciseRepresentative_of_continuousOn U.isOpen
      ((locallyIntegrableOn_value 2 u).mono_set hU) huv hv.continuousOn
  exact fun x hx ↦ (harmonicAt_congr_nhds
    (Filter.eventually_of_mem (U.isOpen.mem_nhds hx) heq)).2 (hv x hx)

/-- **The interior Lipschitz estimate for strong solutions of Laplace's equation.** Let
`B(x₀, 2 r) ⊆ Ω` and let `u ∈ W^{2,p}(Ω)` satisfy `Δu = tr D²u = 0` and `|u| ≤ M` almost
everywhere on `B(x₀, 2 r)`. Then the precise representative of `u` is Lipschitz on `B(x₀, r)` with
constant `2ⁿ n M / r`, where `n` is the dimension of `E`.

This is the Krylov–Safonov Hölder estimate for `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu = f` with `a = I` and `f = 0`, with
the exponent `α = 1`. -/
theorem lipschitzOnWith_preciseRepresentative_of_trace_iteratedGradient_eq_zero
    (u : Wkp mu Omega p 2) {x₀ : E} {r M : ℝ} (hΩ : ball x₀ (2 * r) ⊆ Omega)
    (hM : ∀ᵐ x ∂mu.restrict (ball x₀ (2 * r)), |value 2 u x| ≤ M)
    (hu : ∀ᵐ x ∂mu.restrict (ball x₀ (2 * r)),
      LinearMap.trace ℝ E (iteratedGradient 1 u x) = 0) :
    LipschitzOnWith (2 ^ finrank ℝ E * finrank ℝ E * M / r).toNNReal
      (preciseRepresentative mu (value 2 u)) (ball x₀ r) := by
  let B : Opens E := ⟨ball x₀ (2 * r), isOpen_ball⟩
  have hh : HarmonicOnNhd (preciseRepresentative mu (value 2 u)) (ball x₀ (2 * r)) :=
    harmonicOnNhd_preciseRepresentative_of_trace_iteratedGradient_eq_zero u (U := B) hΩ hu
  -- The almost everywhere bound holds at every point for the continuous representative.
  have hle := hh.continuousOn.norm.le_of_ae_le (μ := mu) isOpen_ball continuousOn_const <| by
    filter_upwards [hM, ae_restrict_of_ae_restrict_of_subset hΩ (ae_eq_preciseRepresentative 2 u)]
      with x hx hxū
    rwa [← hxū, Real.norm_eq_abs]
  exact hh.lipschitzOnWith_ball_of_norm_le hle

end TauCeti.Wkp
