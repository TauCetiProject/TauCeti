/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.IntegralConvolution
import TauCeti.InformationTheory.DifferentialEntropy.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Group.Convolution.Integrable

/-!
# Differential entropy of a convolution

Adding an independent summand does not decrease the differential entropy: for probability
measures `μ` and `ν` on `EuclideanSpace ℝ ι` with finite second moments,
`max (h(μ), h(ν)) ≤ h(μ ∗ ν)` in `EReal` (`TauCeti.max_differentialEntropy_le_conv`). In terms of
independent random vectors `X ∼ μ` and `Y ∼ ν`, `h(X + Y) ≥ h(X)` and `h(X + Y) ≥ h(Y)`. When
`h(μ) = ⊥`, for instance when `μ` has no density, the bound by `h(μ)` is empty; the bound by
`h(ν)` still says that `h(μ ∗ ν) ≥ h(ν)`.

The convolution `μ ∗ ν` is the mixture of the translates `ν.map (x + ·)` over `x ∼ μ`. Against
the standard Gaussian law `γ = N(0, 1)`, each translate has divergence
`klDiv (ν.map (x + ·)) γ = (d log (2π) + ∫ ‖x + y‖² dν(y)) / 2 - h(ν)`, since translation does not
change the differential entropy (`TauCeti.differentialEntropy_map_of_measurePreserving`) and by
the formula for the divergence from a Gaussian law
(`TauCeti.klDiv_multivariateGaussian_eq_sub_differentialEntropy`), with `d` the dimension. The
divergence of a mixture is at most the average divergence of its components
(`TauCeti.klDiv_conv_le_lintegral`), and the quadratic terms average to `∫ ‖z‖² d(μ ∗ ν)(z)`,
which is the quadratic term in the same formula for `μ ∗ ν`. Comparing the two formulas gives
`h(ν) ≤ h(μ ∗ ν)`, and `μ ∗ ν = ν ∗ μ` gives `h(μ) ≤ h(μ ∗ ν)`.

## Main statements

* `TauCeti.differentialEntropy_le_conv_right`: `h(ν) ≤ h(μ ∗ ν)`.
* `TauCeti.differentialEntropy_le_conv_left`: `h(μ) ≤ h(μ ∗ ν)`.
* `TauCeti.max_differentialEntropy_le_conv`: `max (h(μ), h(ν)) ≤ h(μ ∗ ν)`.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2024, Theorem 2.7 (b) and (c).
* M. Madiman, J. Melbourne and P. Xu, *Forward and reverse entropy power inequalities in convex
  geometry*, in *Convexity and Concentration*, IMA Vol. Math. Appl. 161, Springer, 2017,
  Theorem 2.1.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real

namespace TauCeti

variable {ι : Type*} [Fintype ι] {μ ν : Measure (EuclideanSpace ℝ ι)}

/-- The divergence of a probability measure `ρ` with finite second moment from the standard
Gaussian law `N(0, 1)`. -/
private theorem klDiv_multivariateGaussian_zero_one [DecidableEq ι]
    {ρ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ) :
    (klDiv ρ (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) : EReal) =
      (((Fintype.card ι * Real.log (2 * π) + ∫ z, ‖z‖ ^ 2 ∂ρ) / 2 : ℝ) : EReal) -
        differentialEntropy ρ := by
  rw [klDiv_multivariateGaussian_eq_sub_differentialEntropy hρ Matrix.PosDef.one 0]
  simp [Real.log_pow, add_div]

/-- The divergence of a translate `ν.map (x + ·)` from the standard Gaussian law `N(0, 1)`. -/
private theorem klDiv_map_add_multivariateGaussian_zero_one [DecidableEq ι]
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (x : EuclideanSpace ℝ ι) :
    (klDiv (ν.map (x + ·)) (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) : EReal) =
      (((Fintype.card ι * Real.log (2 * π) + ∫ y, ‖x + y‖ ^ 2 ∂ν) / 2 : ℝ) : EReal) -
        differentialEntropy ν := by
  have hm : MemLp id 2 (ν.map (x + ·)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact (memLp_const x).add hν
  have he : differentialEntropy (ν.map (x + ·)) = differentialEntropy ν :=
    differentialEntropy_map_of_measurePreserving (MeasurableEquiv.addLeft x)
      (measurePreserving_add_left volume x) ν
  rw [klDiv_multivariateGaussian_zero_one hm, he, integral_map (by fun_prop) (by fun_prop)]

/-- An extended nonnegative real whose image in `EReal` is a real number `t` is
`ENNReal.ofReal t`, and `t` is nonnegative. -/
private theorem nonneg_and_eq_ofReal_of_coe_eq {x : ENNReal} {t : ℝ} (h : (x : EReal) = t) :
    0 ≤ t ∧ x = ENNReal.ofReal t := by
  have ht : 0 ≤ t := by exact_mod_cast h ▸ EReal.coe_ennreal_nonneg x
  refine ⟨ht, ?_⟩
  rw [← EReal.coe_ennreal_eq_coe_ennreal_iff, h, EReal.coe_ennreal_ofReal, max_eq_left ht]

/-- **Adding an independent summand does not decrease the differential entropy.** For
probability measures `μ` and `ν` with finite second moments, `h(ν) ≤ h(μ ∗ ν)` in `EReal`
(Polyanskiy–Wu, Theorem 2.7 (b) and (c); Madiman–Melbourne–Xu, Theorem 2.1). -/
theorem differentialEntropy_le_conv_right [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    differentialEntropy ν ≤ differentialEntropy (μ ∗ ν : Measure (EuclideanSpace ℝ ι)) := by
  classical
  -- `h(ν)` is not `⊤`, so it is either `⊥`, where there is nothing to prove, or a real `a`.
  have hne : differentialEntropy ν ≠ ⊤ := fun h ↦ by
    have := differentialEntropy_le_log_det_add_integral_inner hν Matrix.PosDef.one 0
    simp [h] at this
  induction hdν : differentialEntropy ν using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hdν hne
  | coe a =>
  set c : ℝ := Fintype.card ι * Real.log (2 * π)
  -- The divergence of each translate of `ν` from `N(0, 1)`.
  have hk (x : EuclideanSpace ℝ ι) := nonneg_and_eq_ofReal_of_coe_eq
    (t := (c + ∫ y, ‖x + y‖ ^ 2 ∂ν) / 2 - a)
    (by rw [klDiv_map_add_multivariateGaussian_zero_one hν x, hdν, EReal.coe_sub])
  -- The quadratic terms of the translates average to that of `μ ∗ ν`.
  have hconv := Measure.memLp_id_conv hμ hν
  have hint : Integrable (fun z ↦ ‖z‖ ^ 2) (μ ∗ ν) := by
    simpa using hconv.integrable_norm_pow' (p := 2)
  have hMi : Integrable (fun x ↦ ∫ y, ‖x + y‖ ^ 2 ∂ν) μ := by
    simpa using ((integrable_conv_iff hint.1).1 hint).2
  have hfi₀ : Integrable (fun x ↦ (c + ∫ y, ‖x + y‖ ^ 2 ∂ν) / 2) μ :=
    ((integrable_const c).add hMi).div_const 2
  have hI : ∫ x, ((c + ∫ y, ‖x + y‖ ^ 2 ∂ν) / 2 - a) ∂μ =
      (c + ∫ z, ‖z‖ ^ 2 ∂(μ ∗ ν)) / 2 - a := by
    rw [integral_sub hfi₀ (integrable_const a), integral_div,
      integral_add (integrable_const c) hMi, integral_conv hint]
    simp
  -- Convexity of the divergence along the mixture, compared with the formula for `μ ∗ ν`.
  have hdp := klDiv_conv_le_lintegral μ ν (multivariateGaussian 0 (1 : Matrix ι ι ℝ))
  simp_rw [fun x ↦ (hk x).2] at hdp
  have hfi : Integrable (fun x ↦ (c + ∫ y, ‖x + y‖ ^ 2 ∂ν) / 2 - a) μ :=
    hfi₀.sub (integrable_const a)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (.of_forall fun x ↦ (hk x).1), hI] at hdp
  have h := klDiv_multivariateGaussian_zero_one hconv
  generalize differentialEntropy (μ ∗ ν : Measure (EuclideanSpace ℝ ι)) = e at h ⊢
  induction e using EReal.rec with
  | bot =>
    rw [EReal.coe_sub_bot, EReal.coe_ennreal_eq_top_iff] at h
    exact absurd (top_le_iff.1 (h ▸ hdp)) ENNReal.ofReal_ne_top
  | top => exact le_top
  | coe e =>
    rw [← EReal.coe_sub] at h
    rw [(nonneg_and_eq_ofReal_of_coe_eq h).2,
      ENNReal.ofReal_le_ofReal_iff (hI ▸ integral_nonneg fun x ↦ (hk x).1)] at hdp
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **Adding an independent summand does not decrease the differential entropy.** For
probability measures `μ` and `ν` with finite second moments, `h(μ) ≤ h(μ ∗ ν)` in `EReal`. -/
theorem differentialEntropy_le_conv_left [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    differentialEntropy μ ≤ differentialEntropy (μ ∗ ν : Measure (EuclideanSpace ℝ ι)) := by
  rw [Measure.conv_comm]
  exact differentialEntropy_le_conv_right hν hμ

/-- **Adding an independent summand does not decrease the differential entropy.** For
probability measures `μ` and `ν` with finite second moments,
`max (h(μ), h(ν)) ≤ h(μ ∗ ν)` in `EReal` (Madiman–Melbourne–Xu, Theorem 2.1). -/
theorem max_differentialEntropy_le_conv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    max (differentialEntropy μ) (differentialEntropy ν) ≤
      differentialEntropy (μ ∗ ν : Measure (EuclideanSpace ℝ ι)) :=
  max_le (differentialEntropy_le_conv_left hμ hν) (differentialEntropy_le_conv_right hμ hν)

end TauCeti
