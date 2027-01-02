/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Probability.Moments.LaplaceDeterminacy.InnerProduct

/-!
# Uniqueness of the Laplace transform of vector-valued functions

Let `μ` be a measure on a second-countable real inner product space `E`, and let `f` and `g` be
functions on `E` with values in a real Banach space. If the integrals of `exp ⟪u, x⟫ • f x` and
`exp ⟪u, x⟫ • g x` converge absolutely and agree for all `u` in a neighbourhood of one point `u₀`,
then `f = g` almost everywhere. The real case with `u₀ = 0` and `g = 0` is
`MeasureTheory.ae_eq_zero_of_integral_exp_inner_mul_eq_zero`; the general case follows by testing
against continuous linear functionals and by a translation in `u`.

## Main results

* `MeasureTheory.ae_eq_zero_of_integral_exp_inner_smul_eq_zero`: the case `u₀ = 0` and `g = 0`.
* `MeasureTheory.ae_eq_of_integral_exp_inner_smul_eq`: uniqueness near any point `u₀`.
-/

public section

open Filter Real
open scoped RealInnerProductSpace Topology

namespace MeasureTheory

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure E}

/-- A Banach-space-valued function `h` such that `exp ⟪u, ·⟫ • h` is integrable with integral `0`
for all `u` near zero vanishes almost everywhere. The measure need not be finite. -/
theorem ae_eq_zero_of_integral_exp_inner_smul_eq_zero {h : E → F}
    (hint : ∀ᶠ u in 𝓝 (0 : E), Integrable (fun x ↦ exp ⟪u, x⟫ • h x) μ)
    (hzero : ∀ᶠ u in 𝓝 (0 : E), ∫ x, exp ⟪u, x⟫ • h x ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  have hh : AEStronglyMeasurable h μ := by simpa using hint.self_of_nhds.aestronglyMeasurable
  obtain ⟨t, ht, hmem⟩ := hh.isSeparable_ae_range
  refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ ht (fun c ↦ ?_) hmem
  refine ae_eq_zero_of_integral_exp_inner_mul_eq_zero ?_ ?_
  · filter_upwards [hint] with u hu
    simpa only [map_smul, smul_eq_mul] using c.integrable_comp hu
  · filter_upwards [hint, hzero] with u hu hu0
    simpa only [map_smul, smul_eq_mul, hu0, map_zero] using c.integral_comp_comm hu

/-- **Uniqueness of the Laplace transform**: if `exp ⟪u, ·⟫ • f` and `exp ⟪u, ·⟫ • g` are
integrable with equal integrals for all `u` near one point `u₀`, then `f = g` almost everywhere. -/
theorem ae_eq_of_integral_exp_inner_smul_eq {f g : E → F} {u₀ : E}
    (hf : ∀ᶠ u in 𝓝 u₀, Integrable (fun x ↦ exp ⟪u, x⟫ • f x) μ)
    (hg : ∀ᶠ u in 𝓝 u₀, Integrable (fun x ↦ exp ⟪u, x⟫ • g x) μ)
    (h : ∀ᶠ u in 𝓝 u₀, ∫ x, exp ⟪u, x⟫ • f x ∂μ = ∫ x, exp ⟪u, x⟫ • g x ∂μ) :
    f =ᵐ[μ] g := by
  have hshift : Tendsto (fun u : E ↦ u₀ + u) (𝓝 0) (𝓝 u₀) := by
    simpa using (continuous_const_add u₀).tendsto 0
  have hexp (u x : E) : exp ⟪u, x⟫ • exp ⟪u₀, x⟫ • (f x - g x) =
      exp ⟪u₀ + u, x⟫ • f x - exp ⟪u₀ + u, x⟫ • g x := by
    rw [smul_smul, ← exp_add, ← inner_add_left, add_comm u, smul_sub]
  have h0 : (fun x ↦ exp ⟪u₀, x⟫ • (f x - g x)) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_integral_exp_inner_smul_eq_zero ?_ ?_
    · filter_upwards [hshift.eventually hf, hshift.eventually hg] with u hfu hgu
      simpa only [hexp, Pi.sub_def] using hfu.sub hgu
    · filter_upwards [hshift.eventually hf, hshift.eventually hg, hshift.eventually h]
        with u hfu hgu hu
      simp only [hexp]
      rw [integral_sub hfu hgu, hu, sub_self]
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 ((smul_eq_zero.1 hx).resolve_left (exp_pos _).ne')

end MeasureTheory
