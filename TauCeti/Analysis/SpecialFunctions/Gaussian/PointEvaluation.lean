/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.SpecialFunctions.Gaussian.EntireDensity
import TauCeti.Analysis.SpecialFunctions.Gaussian.HolomorphicReproducing
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Point evaluations in the Gaussian `L²` space of entire functions

Write `N = Fintype.card ι`, `|w|² = ∑ i, ‖w i‖²` and `⟨w, z⟩ = ∑ i, conj (w i) * z i` on
`ι → ℂ`, and let `μ = π^(-N) dw`. Let `ℬ` be the space of entire functions `F` on `ι → ℂ` with
`‖F‖²_ℬ = ∫ |F(w)|² exp (-|w|²) dμ < ∞`. This file proves the pointwise bound

  `|F(z)|² exp (-|z|²) ≤ ‖F‖²_ℬ`

for every `F ∈ ℬ` and every `z`, so that point evaluations are continuous on `ℬ`.

The Bargmann kernel `w ↦ exp ⟨w, z⟩` has `∫ |exp ⟨w, z⟩|² exp (-|w|²) dμ(w) = exp |z|²`
(`TauCeti.integral_cexp_reproducing` with `b = conj z`). For an entire `F` with
`∫ |F(w)| exp (-|w|²/2) dμ < ∞`, the reproducing formula `TauCeti.integral_mul_cexp_reproducing`
and the Cauchy–Schwarz inequality `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq` give
`|F(z)|² ≤ ‖F‖²_ℬ exp |z|²`. A general `F ∈ ℬ` is the limit of its dilations `F (r • ·)`, `r < 1`,
which have this integrability (`TauCeti.integrable_norm_comp_smul_mul_exp_neg_sum_norm_sq_div_two`)
and whose norms converge to `‖F‖_ℬ` (`TauCeti.tendsto_integral_norm_comp_smul_sq_mul_exp`).

The bound for the weighted `L¹` norm, `|F(z)| exp (-|z|²/2) ≤ ‖F‖₁`, is
`TauCeti.norm_mul_exp_neg_sum_norm_sq_le_integral`.

## Main results

* `TauCeti.integral_norm_cexp_sq_mul_exp_neg_sum_norm_sq`: the Gaussian `L²` norm of the Bargmann
  kernel, `∫ |exp ⟨w, z⟩|² exp (-|w|²) dμ(w) = exp |z|²`.
* `TauCeti.norm_sq_mul_exp_neg_sum_norm_sq_le_integral`: the pointwise bound
  `|F(z)|² exp (-|z|²) ≤ ‖F‖²_ℬ` for an entire `F` with `|F|² exp (-|w|²)` integrable.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), the origin of these results. It is cited
  second-hand and was not consulted directly.
-/

public section

open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **The Gaussian `L²` norm of the Bargmann kernel**:
`∫ |exp ⟨w, z⟩|² exp (-|w|²) dμ(w) = exp |z|²` for the measure `μ = π^(-N) dw`, where
`N = Fintype.card ι`, `⟨w, z⟩ = ∑ i, conj (w i) * z i` and `|w|² = ∑ i, ‖w i‖²`. -/
theorem integral_norm_cexp_sq_mul_exp_neg_sum_norm_sq (z : ι → ℂ) :
    ∫ w : ι → ℂ, ‖cexp (∑ i, conj (w i) * z i)‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)
      ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) = Real.exp (∑ i, ‖z i‖ ^ 2) := by
  have h := integral_cexp_reproducing (ι := ι) one_pos (fun _ ↦ false) (fun i ↦ conj (z i)) z
  simp only [Bool.false_eq_true, ite_false, ofReal_one, one_mul, neg_mul] at h
  -- The integrand is `conj (exp ⟨w, z⟩) exp ⟨w, z⟩ exp (-|w|²)`, a real function.
  have hpt (w : ι → ℂ) : cexp (∑ i, conj (z i) * w i) * cexp (∑ i, conj (w i) * z i) *
      cexp (-∑ i, (‖w i‖ : ℂ) ^ 2) =
      ((‖cexp (∑ i, conj (w i) * z i)‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2) : ℝ) : ℂ) := by
    have hc : cexp (∑ i, conj (z i) * w i) = conj (cexp (∑ i, conj (w i) * z i)) := by
      simp [← exp_conj, map_sum, mul_comm]
    rw [hc, conj_mul', ← ofReal_pow, ofReal_mul, ofReal_exp]
    push_cast
    ring
  have hz : ∑ i, conj (z i) * z i = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ conj_mul' (z i)
  simp only [hpt, integral_complex_ofReal, hz, ← ofReal_exp] at h
  exact_mod_cast h

/-- The pointwise bound `|F(z)|² exp (-|z|²) ≤ ‖F‖²_ℬ` for an entire `F` with
`∫ |F(w)| exp (-|w|²/2) dw < ∞`, by the reproducing formula and Cauchy–Schwarz. -/
private theorem norm_sq_mul_exp_le_integral_of_integrable {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (h1 : Integrable fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2))
    (z : ι → ℂ) :
    ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ≤ ∫ w, ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)
      ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) := by
  have hK := integral_norm_cexp_sq_mul_exp_neg_sum_norm_sq z
  set μ : Measure (ι → ℂ) := ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume
  have hc := hF.continuous
  set f : (ι → ℂ) → ℝ := fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
  set g : (ι → ℂ) → ℝ := fun w ↦
    ‖cexp (∑ i, conj (w i) * z i)‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)
  have hsq (a : ℝ) (w : ι → ℂ) : (a * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2)) ^ 2 =
      a ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2) := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    ring_nf
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
    simpa only [f, hsq] using
      (integrable_norm_sq_mul_exp_neg_sum_norm_sq hF h1).smul_measure ENNReal.ofReal_ne_top
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
    simp only [g, hsq]
    exact Integrable.of_integral_ne_zero (hK ▸ (Real.exp_pos _).ne')
  -- `|F(z)| ≤ ∫ f g dμ` by the reproducing formula.
  have hle : ‖F z‖ ≤ ∫ w, f w * g w ∂μ := by
    nth_rewrite 1 [← integral_mul_cexp_reproducing hF h1 z]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun w ↦ ?_))
    simp only [f, g, norm_mul, ← ofReal_pow, ← ofReal_sum, ← ofReal_neg, norm_exp_ofReal]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    ring_nf
  have hCS := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
    (sq_integral_mul_le_integral_sq_mul_integral_sq hf hg)
  simp only [f, g, hsq, hK] at hCS
  calc ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)
      ≤ (∫ w, ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2) ∂μ) * Real.exp (∑ i, ‖z i‖ ^ 2) *
          Real.exp (-∑ i, ‖z i‖ ^ 2) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Point evaluations are bounded on the Gaussian `L²` space of entire functions.** Let `F` be
an entire function on `ι → ℂ` with `|F(w)|² exp (-|w|²)` integrable, where
`|w|² = ∑ i, ‖w i‖²`. Then for every `z`, `|F(z)|² exp (-|z|²) ≤ ∫ |F(w)|² exp (-|w|²) dμ(w)` for
the measure `μ = π^(-N) dw`, `N = Fintype.card ι`. -/
theorem norm_sq_mul_exp_neg_sum_norm_sq_le_integral {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (h2 : Integrable fun w ↦ ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2))
    (z : ι → ℂ) :
    ‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ≤ ∫ w, ‖F w‖ ^ 2 * Real.exp (-∑ i, ‖w i‖ ^ 2)
      ∂(ENNReal.ofReal ((1 / π) ^ Fintype.card ι) • volume) := by
  -- The bound holds for the dilations `F (r • ·)` with `0 < r < 1`; let `r → 1`.
  have hlim : Tendsto (fun r : ℝ ↦ ‖F (r • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (𝓝[<] 1)
      (𝓝 (‖F z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2))) := by
    have h : ContinuousAt (fun r : ℝ ↦ ‖F (r • z)‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) 1 := by
      have := hF.continuous
      fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_smul_measure]
  refine le_of_tendsto_of_tendsto hlim
    ((tendsto_integral_norm_comp_smul_sq_mul_exp h2).const_smul _)
    (eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun r hr ↦ ?_)
  have hr1 : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
  simpa only [integral_smul_measure] using norm_sq_mul_exp_le_integral_of_integrable
    (F := fun w ↦ F (r • w)) (hF.comp (differentiable_id.const_smul r))
    (integrable_norm_comp_smul_mul_exp_neg_sum_norm_sq_div_two h2 hr1) z

end TauCeti
