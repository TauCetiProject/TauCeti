/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.StochasticApproximation.AsymptoticLinearity
import TauCeti.Probability.CentralLimitTheorem.LinearImage
import TauCeti.Probability.Martingale.Difference.Independent

/-!
# The Polyak–Ruppert central limit theorem

Stochastic approximation looks for a zero `x⋆` of a vector field `R` on `EuclideanSpace ℝ n`,
observed with additive noise, through the recursion `x (t + 1) = x t - γ t • (R (x t) + ξ t)`.
Polyak and Juditsky, and independently Ruppert, showed that the average of the iterates is
asymptotically normal at rate `√t`. Let `A` be positively stable (the Jacobian of `R` at `x⋆`),
`γ` an admissible step schedule, and let the noise `ξ 0, ξ 1, …` be independent, identically
distributed, centred and square-integrable with covariance matrix `S`. If the nonlinearity of `R`
is small along the iterates in the averaged sense
`t^(-1/2) ∑_{i < t} ‖R (x i) - A (x i - x⋆)‖ → 0` in probability, then the averaged iterate
`xbar t = t⁻¹ • ∑_{i < t} x (i + 1)` satisfies `√t (xbar t - x⋆) → N(0, A⁻¹ S A⁻ᵀ)` in law
(`TauCeti.tendstoInDistribution_sqrt_smul_averagedIterate_sub`). For linear
`R θ = A (θ - x⋆)` the hypothesis on `R` holds identically, so the theorem applies with no
condition on the iterates.

Independent centred noise is a martingale difference sequence for the filtration of its strict
past, so the asymptotic linearity of the averaged iterate
(`TauCeti.tendstoInMeasure_sqrt_smul_averagedIterate_sub_add`) shows that `√t (xbar t - x⋆)`
differs from `-A⁻¹ t^(-1/2) ∑_{i < t} ξ i` by a term tending to `0` in probability. By the
multivariate central limit theorem, the latter converges in law to `N(0, A⁻¹ S A⁻ᵀ)`, and
Slutsky's lemma transfers the limit.

## Main results

* `TauCeti.tendstoInDistribution_sqrt_smul_averagedIterate_sub`: the Polyak–Ruppert central limit
  theorem for independent identically distributed noise.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855, Theorem 2.
* D. Ruppert, *Efficient estimations from a slowly convergent Robbins–Monro process*, technical
  report, Cornell University, 1988.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, Theorem B.1,
  second display, and its proof.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {γ : ℕ → ℝ}
  {R : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {xstar : EuclideanSpace ℝ n}
  {Ω Ω' : Type*} {m₀ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {x ξ : ℕ → Ω → EuclideanSpace ℝ n} {Z : Ω' → EuclideanSpace ℝ n}

/-- **The Polyak–Ruppert central limit theorem.** Let `A` be positively stable and `γ` admissible
for `A`, and let `x t` follow the stochastic approximation recursion
`x (t + 1) = x t - γ t • (R (x t) + ξ t)` for a measurable vector field `R`, from an almost
everywhere measurable start. Let the noise `ξ 0, ξ 1, …` be independent, identically distributed,
centred and square-integrable, with covariance matrix `S`. If
`t^(-1/2) ∑_{i < t} ‖R (x i) - A (x i - x⋆)‖ → 0` in probability, then `√t (xbar t - x⋆)`
converges in law to any random vector `Z` with law `N(0, A⁻¹ S A⁻ᵀ)`. -/
theorem tendstoInDistribution_sqrt_smul_averagedIterate_sub (hA : A.IsPositivelyStable)
    (hγ : A.IsAdmissibleStepSize γ) (hR : Measurable R) (hx₀ : AEMeasurable (x 0) P)
    (hrec : ∀ t ω, x (t + 1) ω = x t ω - γ t • (R (x t ω) + ξ t ω))
    (hindep : iIndepFun ξ P)
    (hident : ∀ t, IdentDistrib (ξ t) (ξ 0) P P) (hL2 : MemLp (ξ 0) 2 P) (hmean : P[ξ 0] = 0)
    (hlin : TendstoInMeasure P (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ *
      ∑ i ∈ range t, ‖R (x i ω) - Matrix.toEuclideanLin A (x i ω - xstar)‖) atTop 0)
    (hZ : HasLaw Z (multivariateGaussian 0 (A⁻¹ * covMatrix (P.map (ξ 0)) * A⁻¹ᵀ)) P') :
    TendstoInDistribution (fun (t : ℕ) ω ↦ √(t : ℝ) • (averagedIterate x t ω - xstar))
      atTop Z (fun _ ↦ P) P' := by
  -- Replace the noise by a measurable version `ξ'`, and the iterates by those `x'` it drives.
  set ξ' : ℕ → Ω → EuclideanSpace ℝ n := fun t ↦ (hident t).aemeasurable_fst.mk (ξ t)
  have hξξ' (t : ℕ) : ξ t =ᵐ[P] ξ' t := (hident t).aemeasurable_fst.ae_eq_mk
  let x' : ℕ → Ω → EuclideanSpace ℝ n := fun t ↦
    Nat.rec (x 0) (fun t y ω ↦ y ω - γ t • (R (y ω) + ξ' t ω)) t
  have hxx' : ∀ᵐ ω ∂P, ∀ t, x' t ω = x t ω := ae_all_iff.2 fun t ↦ by
    induction t with
    | zero => exact .of_forall fun _ ↦ rfl
    | succ t ih =>
      filter_upwards [ih, hξξ' t] with ω h₁ h₂
      simp only [x', hrec, ← h₁, h₂]
  -- The noise is a martingale difference sequence for the filtration of its strict past.
  have hmean' (t : ℕ) : P[ξ' t] = 0 :=
    (integral_congr_ae (hξξ' t)).symm.trans (((hident t).integral_eq).trans hmean)
  obtain ⟨ℱ, hℱ, hc⟩ := (hindep.congr hξξ').exists_filtration_condExp_eq_zero
    (fun t ↦ (hident t).aemeasurable_fst.measurable_mk.stronglyMeasurable) hmean'
  have hξ₂ (t : ℕ) : MemLp (ξ' t) 2 P := ((hident t).memLp_iff.mpr hL2).ae_eq (hξξ' t)
  have hbdd : ∃ C, ∀ t, ∫ ω, ‖ξ' t ω‖ ^ 2 ∂P ≤ C :=
    ⟨∫ ω, ‖ξ 0 ω‖ ^ 2 ∂P, fun t ↦ by
      have h : (fun ω ↦ ‖ξ t ω‖ ^ 2) =ᵐ[P] fun ω ↦ ‖ξ' t ω‖ ^ 2 :=
        (hξξ' t).mono fun ω h ↦ by simp only [h]
      rw [← integral_congr_ae h]
      simpa only [Function.comp_def] using
        ((hident t).comp (u := fun v : EuclideanSpace ℝ n ↦ ‖v‖ ^ 2) (by fun_prop)).integral_eq.le⟩
  have hlinear : TendstoInMeasure P (fun (t : ℕ) ω ↦ √(t : ℝ) • (averagedIterate x t ω - xstar) +
      (√(t : ℝ))⁻¹ • Matrix.toEuclideanLin A⁻¹ (∑ i ∈ range t, ξ i ω)) atTop 0 :=
    (tendstoInMeasure_sqrt_smul_averagedIterate_sub_add (x := x') (xstar := xstar) hA hγ
      hx₀.aestronglyMeasurable (fun _ _ ↦ rfl) hℱ hξ₂ hc hbdd
      (hlin.congr_left fun t ↦ hxx'.mono fun ω h ↦ by simp only [h])).congr_left fun t ↦ by
        filter_upwards [hxx', ae_all_iff.2 hξξ'] with ω h₁ h₂
        simp only [averagedIterate_def, h₁, h₂]
  -- The central limit theorem for the images of the noise under `-A⁻¹`.
  have hclt := (-A⁻¹).tendstoInDistribution_inv_sqrt_smul_toEuclideanLin_sum hindep hident hL2
    (by rw [hmean, map_zero])
    (by simpa only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg] using hZ)
  have hx (t : ℕ) : AEMeasurable (x t) P := by
    induction t with
    | zero => exact hx₀
    | succ t ih =>
      exact (ih.sub (((hR.comp_aemeasurable ih).add (hident t).aemeasurable_fst).const_smul
        (γ t))).congr (.of_forall fun ω ↦ (hrec t ω).symm)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hclt ?_ fun t ↦
    (((aestronglyMeasurable_averagedIterate (fun i ↦ (hx (i + 1)).aestronglyMeasurable) t).sub
      aestronglyMeasurable_const).const_smul (√(t : ℝ))).aemeasurable
  convert hlinear using 3 with t ω
  simp only [Pi.sub_apply, map_neg, LinearMap.neg_apply, smul_neg, sub_neg_eq_add]

end TauCeti
