/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Densities with vanishing Fourier integrals

Let `F` be a measure on a complete second-countable real inner product space `E`
and `g` an `F`-integrable complex function. If `∫ g(ω) exp(i⟪ω, t⟫) dF(ω) = 0` for every `t`,
then `g = 0`
`F`-almost everywhere
(`MeasureTheory.Integrable.ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I`). For a real
function `g` this is the uniqueness of characteristic functions applied to the finite measures
with densities `g⁺` and `g⁻` against `F`; the complex case reduces to its real and imaginary
parts. It is the Fourier uniqueness behind the density of plane waves in `L²(F)`.

Adapted from `ae_eq_zero_of_integral_mul_exp_inner_mul_I` and its real version in B. Braams,
`lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>), file `MSSS/RandomFields/Spectral.lean`.

## Main results

* `MeasureTheory.Integrable.mul_exp_inner_mul_I`: multiplying by a plane wave preserves
  integrability.
* `MeasureTheory.Integrable.ae_eq_zero_of_forall_integral_ofReal_mul_exp_inner_mul_I`: the real
  case.
* `MeasureTheory.Integrable.ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I`: the complex case.
-/

public section

open MeasureTheory Complex
open scoped ComplexConjugate RealInnerProductSpace

namespace MeasureTheory.Integrable

section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- Multiplying an integrable function by the plane wave `ω ↦ exp(i⟪ω, t⟫)` preserves
integrability. -/
theorem mul_exp_inner_mul_I {F : Measure E} {g : E → ℂ} (hg : Integrable g F)
    (t : E) : Integrable (fun ω ↦ g ω * exp ((⟪ω, t⟫ : ℂ) * I)) F :=
  hg.mul_bdd (by fun_prop : Continuous fun ω : E ↦ exp ((⟪ω, t⟫ : ℂ) * I)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ (norm_exp_ofReal_mul_I _).le)

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]

/-- A real integrable function whose Fourier integrals against a measure `F` all vanish is zero
`F`-almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_ofReal_mul_exp_inner_mul_I {F : Measure E}
    {g : E → ℝ} (hg : Integrable g F)
    (h : ∀ t : E, ∫ ω, (g ω : ℂ) * exp ((⟪ω, t⟫ : ℂ) * I) ∂F = 0) :
    g =ᵐ[F] 0 := by
  set p : E → ℝ := fun ω ↦ max (g ω) 0
  set n : E → ℝ := fun ω ↦ max (-g ω) 0
  have hp : Integrable p F := hg.sup (integrable_zero E ℝ F)
  have hn : Integrable n F := hg.neg.sup (integrable_zero E ℝ F)
  have hpn (ω : E) : p ω - n ω = g ω := max_zero_sub_max_neg_zero_eq_self (g ω)
  have := isFiniteMeasure_withDensity_ofReal (μ := F) hp.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal (μ := F) hn.hasFiniteIntegral
  -- Uniqueness of characteristic functions identifies the measures with densities `p` and `n`.
  have heq : F.withDensity (fun ω ↦ ENNReal.ofReal (p ω)) =
      F.withDensity fun ω ↦ ENNReal.ofReal (n ω) := by
    refine Measure.ext_of_charFun (funext fun t ↦ sub_eq_zero.mp ?_)
    rw [hp.aemeasurable.charFun_withDensity_ofReal (ae_of_all _ fun _ ↦ le_max_right _ _),
      hn.aemeasurable.charFun_withDensity_ofReal (ae_of_all _ fun _ ↦ le_max_right _ _), ← h t]
    have hpc : Integrable (fun ω ↦ (p ω : ℂ)) F := hp.ofReal
    have hnc : Integrable (fun ω ↦ (n ω : ℂ)) F := hn.ofReal
    refine (integral_sub (mul_exp_inner_mul_I hpc t) (mul_exp_inner_mul_I hnc t)).symm.trans ?_
    -- `beta_reduce` exposes the integrands applied to `ω`.
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      beta_reduce
      rw [← hpn ω, Complex.ofReal_sub, sub_mul])
  -- Equal measures with densities have almost everywhere equal densities.
  have hrn : (fun ω ↦ ENNReal.ofReal (p ω)) =ᵐ[F] fun ω ↦ ENNReal.ofReal (n ω) :=
    (withDensity_eq_iff hp.aemeasurable.ennreal_ofReal hn.aemeasurable.ennreal_ofReal
      hp.lintegral_lt_top.ne).mp heq
  filter_upwards [hrn] with ω hω
  rw [← hpn, Pi.zero_apply, sub_eq_zero]
  exact (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hω

/-- A complex integrable function whose Fourier integrals against a measure `F` all vanish is
zero `F`-almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I {F : Measure E}
    {g : E → ℂ} (hg : Integrable g F)
    (h : ∀ t : E, ∫ ω, g ω * exp ((⟪ω, t⟫ : ℂ) * I) ∂F = 0) :
    g =ᵐ[F] 0 := by
  have hconj (t : E) : ∫ ω, conj (g ω) * exp ((⟪ω, t⟫ : ℂ) * I) ∂F = 0 := by
    calc _ = conj (∫ ω, g ω * exp ((⟪ω, -t⟫ : ℂ) * I) ∂F) := by
          rw [← integral_conj]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          -- `beta_reduce` exposes the integrands applied to `ω`.
          beta_reduce
          rw [map_mul, ← exp_conj, map_mul, conj_ofReal, conj_I, inner_neg_right, ofReal_neg,
            neg_mul_neg]
      _ = 0 := by rw [h (-t), map_zero]
  have hgc : Integrable (fun ω ↦ conj (g ω)) F :=
    hg.mono (continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ (norm_conj (g ω)).le)
  -- `2 re g = g + conj g` and `2 i im g = g - conj g` have vanishing Fourier integrals.
  have hre (t : E) : ∫ ω, ((g ω).re : ℂ) * exp ((⟪ω, t⟫ : ℂ) * I) ∂F = 0 := by
    have h2 : ∫ ω, (2 : ℂ) * (((g ω).re : ℂ) * exp ((⟪ω, t⟫ : ℂ) * I)) ∂F = 0 := by
      have heq (ω : E) : (2 : ℂ) * (((g ω).re : ℂ) * exp ((⟪ω, t⟫ : ℂ) * I)) =
          g ω * exp ((⟪ω, t⟫ : ℂ) * I) + conj (g ω) * exp ((⟪ω, t⟫ : ℂ) * I) := by
        rw [← add_mul, Complex.add_conj, ← mul_assoc, ofReal_mul, ofReal_ofNat]
      rw [integral_congr_ae (ae_of_all _ heq), integral_add (mul_exp_inner_mul_I hg t)
        (mul_exp_inner_mul_I hgc t), h t, hconj t, add_zero]
    rwa [integral_const_mul, mul_eq_zero, or_iff_right two_ne_zero] at h2
  have him (t : E) : ∫ ω, ((g ω).im : ℂ) * exp ((⟪ω, t⟫ : ℂ) * I) ∂F = 0 := by
    have h2 : ∫ ω, (2 * I : ℂ) * (((g ω).im : ℂ) * exp ((⟪ω, t⟫ : ℂ) * I)) ∂F = 0 := by
      have heq (ω : E) : (2 * I : ℂ) * (((g ω).im : ℂ) * exp ((⟪ω, t⟫ : ℂ) * I)) =
          g ω * exp ((⟪ω, t⟫ : ℂ) * I) - conj (g ω) * exp ((⟪ω, t⟫ : ℂ) * I) := by
        rw [← sub_mul, Complex.sub_conj, ← mul_assoc, ofReal_mul, ofReal_ofNat]
        ring
      rw [integral_congr_ae (ae_of_all _ heq), integral_sub (mul_exp_inner_mul_I hg t)
        (mul_exp_inner_mul_I hgc t), h t, hconj t, sub_zero]
    rwa [integral_const_mul, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero I_ne_zero)]
      at h2
  filter_upwards [ae_eq_zero_of_forall_integral_ofReal_mul_exp_inner_mul_I hg.re hre,
    ae_eq_zero_of_forall_integral_ofReal_mul_exp_inner_mul_I hg.im him] with ω h₁ h₂
  exact Complex.ext h₁ h₂

end MeasureTheory.Integrable
