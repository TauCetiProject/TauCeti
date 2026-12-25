/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.HamiltonianMonteCarlo
public import TauCeti.Probability.Kernel.Metropolis.Hastings.Density
public import TauCeti.Probability.Kernel.UnadjustedLangevin.Basic
import Mathlib.Tactic.Module
import TauCeti.Probability.Kernel.Invariance

/-!
# The Metropolis-adjusted Langevin kernel

The unadjusted Langevin algorithm proposes `y = x - h • g x + √(2 h) • ξ` from `x`, with `ξ` a
standard Gaussian vector. The *Metropolis-adjusted Langevin algorithm* accepts this proposal with
the Metropolis–Hastings probability

`min 1 (exp (-U y) * q y x / (exp (-U x) * q x y))`, `q x y = exp (-‖y - x + h • g x‖² / (4 h))`,

and stays at `x` otherwise. Its kernel `TauCeti.malaKernel U g h` is reversible with respect to the
measure with density `exp (-U)`, for `0 ≤ h`, every potential `U` and every drift `g`; the drift
need not be the gradient of `U`, and the target need not be finite. If `U` or `g` is not measurable,
the definition gives the identity kernel, which is reversible for every measure.

It is also Hamiltonian Monte Carlo with a single leapfrog step: if `(q', p')` is the result of one
leapfrog step of size `ε` from `(q, p)`, then `q' - q + (ε² / 2) • g q = ε • p` and
`q - q' + (ε² / 2) • g q' = -ε • p'`, so `q'` is the Langevin proposal with step size `ε² / 2` and
the two acceptance probabilities agree.

## Main definitions

* `TauCeti.malaKernel U g h`: the kernel of one step of the Metropolis-adjusted Langevin algorithm.

## Main results

* `TauCeti.metropolisHastingsAcceptance_ulaDensity`: the acceptance probability as the minimum of
  `1` and an exponential.
* `TauCeti.malaKernel_apply`: the law of one step.
* `TauCeti.isReversible_malaKernel`, `TauCeti.invariant_malaKernel`: reversibility with respect to
  the measure with density `exp (-U)`, and its invariance.
* `TauCeti.hmcKernel_numSteps_one_eq_malaKernel`: Hamiltonian Monte Carlo with one leapfrog step of
  size `ε` is the Metropolis-adjusted Langevin algorithm with step size `ε² / 2`.

## References

* R. M. Neal, *MCMC using Hamiltonian dynamics*, in: Handbook of Markov Chain Monte Carlo,
  CRC Press, 2011; the numbering is that of arXiv:1206.1901v1, Section 5.2, equations
  (5.12)–(5.17).
* G. O. Roberts and R. L. Tweedie, *Exponential convergence of Langevin distributions and their
  discrete approximations*, Bernoulli 2 (1996), 341–363, for the algorithm.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The acceptance probability of a Langevin proposal.** For the target density `exp (-U)`, a move
from `x` to `y` proposed by the unadjusted Langevin algorithm is accepted with probability
`min 1 (exp (U x - U y + (‖y - x + h • g x‖² - ‖x - y + h • g y‖²) / (4 h)))`. -/
theorem metropolisHastingsAcceptance_ulaDensity (U : E → ℝ) (g : E → E) (h : ℝ) (x y : E) :
    metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x))) (ulaDensity g h) x y =
      ENNReal.ofReal (min 1 (exp (U x - U y +
        (‖y - x + h • g x‖ ^ 2 - ‖x - y + h • g y‖ ^ 2) / (4 * h)))) := by
  rw [metropolisHastingsAcceptance_def, ulaDensity_def, ulaDensity_def,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add,
    ← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub, ENNReal.ofReal_min, ENNReal.ofReal_one]
  congr 3
  ring

/-- **The Langevin and the Hamiltonian acceptance probabilities agree.** For the position reached
from `(q, p)` by one leapfrog step of size `h`, the Metropolis–Hastings acceptance probability of
the Langevin proposal with step size `h² / 2` is that of Hamiltonian Monte Carlo. -/
theorem metropolisHastingsAcceptance_ulaDensity_leapfrogStep (U : E → ℝ) (g : E → E) (h : ℝ)
    (q p : E) :
    metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x))) (ulaDensity g (h ^ 2 / 2))
        q (leapfrogStep g h (q, p)).1 =
      ENNReal.ofReal
        (min 1 (exp (hamiltonian U (q, p) - hamiltonian U (leapfrogStep g h (q, p))))) := by
  have h₁ : (leapfrogStep g h (q, p)).1 - q + (h ^ 2 / 2) • g q = h • p := by
    rw [leapfrogStep_apply]
    module
  have h₂ : q - (leapfrogStep g h (q, p)).1 + (h ^ 2 / 2) • g (leapfrogStep g h (q, p)).1 =
      (-h) • (leapfrogStep g h (q, p)).2 := by
    simp only [leapfrogStep_apply]
    module
  rw [metropolisHastingsAcceptance_ulaDensity, h₁, h₂, hamiltonian_apply, hamiltonian_apply,
    norm_smul, norm_smul, mul_pow, mul_pow, norm_neg, norm_eq_abs, sq_abs]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  congr 3
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The kernel of one step of the **Metropolis-adjusted Langevin algorithm** for the potential `U`,
the drift `g` and the step size `h`: the Metropolis–Hastings kernel whose proposal is one step of
the unadjusted Langevin algorithm, with the acceptance probability for the target density
`exp (-U)`. -/
def malaKernel (U : E → ℝ) (g : E → E) (h : ℝ) : Kernel E E :=
  (ulaKernel g h).metropolisHastings
    (metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x))) (ulaDensity g h))

theorem malaKernel_def (U : E → ℝ) (g : E → E) (h : ℝ) :
    malaKernel U g h = (ulaKernel g h).metropolisHastings
      (metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x))) (ulaDensity g h)) := (rfl)

/-- The Metropolis-adjusted Langevin kernel is a Markov kernel, for every potential, every drift and
every step size. -/
instance isMarkovKernel_malaKernel (U : E → ℝ) (g : E → E) (h : ℝ) :
    IsMarkovKernel (malaKernel U g h) :=
  Kernel.isMarkovKernel_metropolisHastings _ (metropolisHastingsAcceptance_le_one _ _)

/-- With step size `0` the Metropolis-adjusted Langevin kernel is the identity kernel. -/
@[simp]
theorem malaKernel_stepSize_zero (U : E → ℝ) (g : E → E) :
    malaKernel U g 0 = Kernel.id := by
  rw [malaKernel_def]
  simp only [ulaKernel_zero_right]
  exact Kernel.metropolisHastings_id fun _ ↦ metropolisHastingsAcceptance_le_one _ _ _ _

variable [BorelSpace E] {U : E → ℝ} {g : E → E} {h : ℝ}

/-- If the drift is not measurable, nothing is proposed and the kernel is the identity kernel. -/
theorem malaKernel_of_not_measurable_drift (U : E → ℝ) (hg : ¬ Measurable g) (h : ℝ) :
    malaKernel U g h = Kernel.id := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  rw [malaKernel_def]
  simp only [ulaKernel_of_not_measurable hg hh, Kernel.zero_metropolisHastings]

/-- If the acceptance probability is jointly measurable, so is the potential: the acceptance
probabilities of a move and of its reverse determine the potential difference. -/
private theorem measurable_of_measurable_acceptance (hg : Measurable g)
    (ha : Measurable (Function.uncurry (metropolisHastingsAcceptance
      (fun x ↦ ENNReal.ofReal (exp (-U x))) (ulaDensity g h)))) : Measurable U := by
  have hlog (t : ℝ) : log (min 1 (exp t) / min 1 (exp (-t))) = t := by
    rcases le_total t 0 with ht | ht
    · rw [min_eq_right (exp_le_one_iff.2 ht), min_eq_left (one_le_exp (neg_nonneg.2 ht)), div_one,
        log_exp]
    · rw [min_eq_left (one_le_exp ht), min_eq_right (exp_le_one_iff.2 (neg_nonpos.2 ht)), one_div,
        ← exp_neg, neg_neg, log_exp]
  set a := metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x))) (ulaDensity g h)
  set s : E → ℝ := fun y ↦ (‖y - 0 + h • g 0‖ ^ 2 - ‖0 - y + h • g y‖ ^ 2) / (4 * h) with hs
  have hU : U = fun y ↦ U 0 + s y - log ((a 0 y).toReal / (a y 0).toReal) := by
    ext y
    have hval (x y : E) : (a x y).toReal = min 1 (exp (U x - U y +
        (‖y - x + h • g x‖ ^ 2 - ‖x - y + h • g y‖ ^ 2) / (4 * h))) :=
      (congrArg ENNReal.toReal (metropolisHastingsAcceptance_ulaDensity U g h x y)).trans
        (ENNReal.toReal_ofReal (by positivity))
    have h₁ : (a 0 y).toReal = min 1 (exp (U 0 - U y + s y)) := hval 0 y
    have h₂ : (a y 0).toReal = min 1 (exp (-(U 0 - U y + s y))) := by
      rw [hval, hs]
      congr 2
      ring
    rw [h₁, h₂, hlog]
    ring
  have h₁ : Measurable (a 0) := ha.of_uncurry_left
  have h₂ : Measurable fun y ↦ a y 0 := ha.of_uncurry_right
  have h₃ : Measurable s := by
    rw [hs]
    fun_prop
  rw [hU]
  fun_prop

/-- If the potential is not measurable, the kernel is the identity kernel. -/
theorem malaKernel_of_not_measurable_potential (hU : ¬ Measurable U) (g : E → E) (h : ℝ) :
    malaKernel U g h = Kernel.id := by
  by_cases hg : Measurable g
  · rw [malaKernel_def]
    exact Kernel.metropolisHastings_of_not_measurable _ fun ha ↦
      hU (measurable_of_measurable_acceptance hg ha)
  · exact malaKernel_of_not_measurable_drift U hg h

/-- **The law of one step of the Metropolis-adjusted Langevin algorithm.** For a measurable
potential and every drift, the step from `x` gives a set `B` the integral of the acceptance
probability over `B` against the law of the Langevin proposal, plus the rejection probability if
`x` lies in `B`. -/
theorem malaKernel_apply (hU : Measurable U) (g : E → E) (h : ℝ) (x : E) (B : Set E) :
    malaKernel U g h x B =
      (∫⁻ y in B, metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x)))
        (ulaDensity g h) x y ∂ulaKernel g h x) +
      (1 - ∫⁻ y, metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x)))
        (ulaDensity g h) x y ∂ulaKernel g h x) * B.indicator 1 x := by
  by_cases hgh : Measurable g ∨ h = 0
  · have hq : Measurable (Function.uncurry (ulaDensity g h)) := by
      rcases hgh with hg | rfl
      · exact measurable_ulaDensity hg h
      · simp [Function.uncurry_def, ulaDensity_def]
    have ha := measurable_metropolisHastingsAcceptance
      (p := fun x ↦ ENNReal.ofReal (exp (-U x))) hU.neg.exp.ennreal_ofReal hq
    simp [malaKernel_def, Kernel.metropolisHastings_apply, Kernel.withDensity_apply' _ ha]
  · obtain ⟨hg, hh⟩ := not_or.1 hgh
    simp [malaKernel_of_not_measurable_drift U hg, ulaKernel_of_not_measurable hg hh,
      Kernel.id_apply]

/-- **Reversibility of the Metropolis-adjusted Langevin algorithm.** For a step size `0 ≤ h` the
kernel satisfies detailed balance with respect to the measure with density `exp (-U)`, for every
potential `U` and every drift `g`. The drift need not be the gradient of `U`, and the target need
not be finite. -/
theorem isReversible_malaKernel (U : E → ℝ) (g : E → E) (hh : 0 ≤ h) :
    (malaKernel U g h).IsReversible (targetMeasure U) := by
  by_cases hU : Measurable U
  swap
  · rw [malaKernel_of_not_measurable_potential hU]
    exact Kernel.isReversible_id _
  by_cases hg : Measurable g
  swap
  · rw [malaKernel_of_not_measurable_drift U hg]
    exact Kernel.isReversible_id _
  rcases hh.eq_or_lt with rfl | hh
  · rw [malaKernel_stepSize_zero]
    exact Kernel.isReversible_id _
  set c := ENNReal.ofReal ((4 * π * h) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have := (Kernel.isReversible_metropolisHastings_metropolisHastingsAcceptance
    (p := fun x ↦ ENNReal.ofReal (exp (-U x))) (ulaKernel_apply_eq_withDensity hg hh)
    hU.neg.exp.ennreal_ofReal (measurable_ulaDensity hg h) fun _ _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [ulaDensity_def])).smul c⁻¹
  rw [withDensity_smul_measure, smul_smul, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top,
    one_smul, ← targetMeasure_def] at this
  exact this

/-- **Invariance of the target under the Metropolis-adjusted Langevin algorithm.** For a step size
`0 ≤ h`, every potential `U` and every drift, the kernel leaves the measure with density `exp (-U)`
invariant. -/
theorem invariant_malaKernel (U : E → ℝ) (g : E → E) (hh : 0 ≤ h) :
    (malaKernel U g h).Invariant (targetMeasure U) :=
  (isReversible_malaKernel U g hh).invariant

/-! ### Hamiltonian Monte Carlo with one leapfrog step -/

/-- **One leapfrog step is a Langevin proposal.** The position after one leapfrog step of size `h`
from `q`, with a standard Gaussian momentum, has the law of one step of the unadjusted Langevin
algorithm with step size `h² / 2`. -/
theorem map_fst_leapfrogStep_stdGaussian (hg : Measurable g) (h : ℝ) (q : E) :
    (stdGaussian E).map (fun p ↦ (leapfrogStep g h (q, p)).1) = ulaKernel g (h ^ 2 / 2) q := by
  have hneg : (stdGaussian E).map (fun p ↦ -p) = stdGaussian E := by
    simpa using stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))
  have hsq : √(2 * (h ^ 2 / 2)) = |h| := by rw [mul_div_cancel₀ _ two_ne_zero, sqrt_sq_eq_abs]
  rw [ulaKernel_apply hg, hsq]
  rcases abs_choice h with habs | habs <;> rw [habs]
  · congr 1
    ext p
    rw [leapfrogStep_apply]
    module
  · conv_rhs => rw [← hneg, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext p
    simp only [leapfrogStep_apply, Function.comp_apply]
    module

/-- With one leapfrog step of nonzero size and a potential or a drift that is not measurable, the
Hamiltonian Monte Carlo kernel is the identity kernel, as the Langevin kernel is. -/
private theorem hmcKernel_numSteps_one_of_not_measurable (hh : h ≠ 0)
    (hUg : ¬ (Measurable U ∧ Measurable g)) : hmcKernel U g h 1 = Kernel.id := by
  rw [hmcKernel_def, Function.iterate_one]
  by_cases hg : Measurable g
  · rw [Kernel.deterministicMetropolisHastings_of_not_measurable_weight,
      Kernel.auxiliaryVariable_id]
    intro ha
    -- The momentum that leads from `x` to `y` is a measurable function of `(x, y)`.
    refine hUg ⟨measurable_of_measurable_acceptance (h := h ^ 2 / 2) hg ?_, hg⟩
    have hp : Measurable fun z : E × E ↦ (z.1, h⁻¹ • (z.2 - z.1 + (h ^ 2 / 2) • g z.1)) := by
      fun_prop
    convert ha.comp hp using 1
    ext ⟨x, y⟩
    have hy : (leapfrogStep g h (x, h⁻¹ • (y - x + (h ^ 2 / 2) • g x))).1 = y := by
      rw [leapfrogStep_apply]
      simp only [smul_sub, smul_inv_smul₀ hh]
      module
    exact (congrArg (metropolisHastingsAcceptance _ _ x) hy.symm).trans
      (metropolisHastingsAcceptance_ulaDensity_leapfrogStep U g h x _)
  · rw [Kernel.deterministicMetropolisHastings_of_not_measurable, Kernel.auxiliaryVariable_id]
    intro hf
    have h₁ : Measurable fun q ↦ q - (h ^ 2 / 2) • g q := by
      convert (measurable_fst.comp hf).comp (measurable_id.prodMk (measurable_const (a := 0)))
        using 1
      ext q
      simp only [Function.comp_apply, momentumFlip_apply, leapfrogStep_apply, id_eq]
      module
    have h₂ : g = fun q ↦ (h ^ 2 / 2)⁻¹ • (q - (q - (h ^ 2 / 2) • g q)) := by
      ext q
      rw [sub_sub_cancel, inv_smul_smul₀ (by positivity)]
    exact hg (h₂ ▸ (measurable_id.sub h₁).const_smul _)

/-- **Hamiltonian Monte Carlo with one leapfrog step is the Metropolis-adjusted Langevin
algorithm.** For every potential and every drift, one leapfrog step of size `h`, of either sign,
gives the Langevin step size `h² / 2`. -/
theorem hmcKernel_numSteps_one_eq_malaKernel (U : E → ℝ) (g : E → E) (h : ℝ) :
    hmcKernel U g h 1 = malaKernel U g (h ^ 2 / 2) := by
  by_cases hUg : Measurable U ∧ Measurable g
  swap
  · rcases eq_or_ne h 0 with rfl | hh
    · simp
    rw [hmcKernel_numSteps_one_of_not_measurable hh hUg]
    rcases not_and_or.1 hUg with hU | hg
    · rw [malaKernel_of_not_measurable_potential hU]
    · rw [malaKernel_of_not_measurable_drift U hg]
  obtain ⟨hU, hg⟩ := hUg
  ext q B hB
  have ha := measurable_metropolisHastingsAcceptance
    (p := fun x ↦ ENNReal.ofReal (exp (-U x))) hU.neg.exp.ennreal_ofReal
    (measurable_ulaDensity hg (h ^ 2 / 2))
  have hq : Measurable fun p ↦ (leapfrogStep g h (q, p)).1 := by
    simp only [leapfrogStep_apply]
    fun_prop
  rw [hmcKernel_apply hU hg h 1 q hB, malaKernel_apply hU, ← map_fst_leapfrogStep_stdGaussian hg,
    setLIntegral_map hB ha.of_uncurry_left hq, lintegral_map ha.of_uncurry_left hq]
  simp only [Function.iterate_one, ← metropolisHastingsAcceptance_ulaDensity_leapfrogStep U g h]
  set a := metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x)))
    (ulaDensity g (h ^ 2 / 2))
  have haq : Measurable fun p ↦ a q (leapfrogStep g h (q, p)).1 := ha.of_uncurry_left.comp hq
  have hle : ∫⁻ p, a q (leapfrogStep g h (q, p)).1 ∂stdGaussian E ≤ 1 :=
    (lintegral_mono fun _ ↦ metropolisHastingsAcceptance_le_one _ _ _ _).trans (by simp)
  have hind : Measurable fun p ↦ B.indicator (1 : E → ℝ≥0∞) (leapfrogStep g h (q, p)).1 :=
    (measurable_one.indicator hB).comp hq
  rw [lintegral_add_left (f := fun p ↦ a q (leapfrogStep g h (q, p)).1 *
      B.indicator 1 (leapfrogStep g h (q, p)).1) (haq.mul hind),
    lintegral_mul_const (f := fun p ↦ 1 - a q (leapfrogStep g h (q, p)).1) _
      (measurable_const.sub haq), lintegral_sub haq (hle.trans_lt ENNReal.one_lt_top).ne
      (.of_forall fun _ ↦ metropolisHastingsAcceptance_le_one _ _ _ _), lintegral_one, measure_univ,
    ← lintegral_indicator (hq hB)]
  congr 2
  ext p
  by_cases hp : (leapfrogStep g h (q, p)).1 ∈ B <;> simp [hp]

end TauCeti
