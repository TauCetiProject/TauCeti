/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.HamiltonianMonteCarlo
public import TauCeti.Probability.Kernel.Metropolis.Hastings.Density
public import TauCeti.Probability.Kernel.UnadjustedLangevin
import Mathlib.Tactic.Module
import TauCeti.Probability.Kernel.Invariance

/-!
# The Metropolis-adjusted Langevin kernel

The unadjusted Langevin algorithm proposes `y = x - h • g x + √(2 h) • ξ` from `x`, with `ξ` a
standard Gaussian vector. The *Metropolis-adjusted Langevin algorithm* accepts this proposal with
the Metropolis–Hastings probability

`min 1 (exp (-U y) * q y x / (exp (-U x) * q x y))`, `q x y = exp (-‖y - x + h • g x‖² / (4 h))`,

and stays at `x` otherwise. Its kernel `TauCeti.malaKernel U g h` is reversible with respect to the
measure with density `exp (-U)`, for `0 ≤ h` and any measurable drift `g`; the drift need not be the
gradient of `U`, and the target need not be finite.

It is also Hamiltonian Monte Carlo with a single leapfrog step: if `(q', p')` is the result of one
leapfrog step of size `ε` from `(q, p)`, then `q' - q + (ε² / 2) • g q = ε • p` and
`q - q' + (ε² / 2) • g q' = -ε • p'`, so `q'` is the Langevin proposal with step size `ε² / 2` and
the two acceptance probabilities agree.

## Main definitions

* `TauCeti.malaKernel U g h`: the kernel of one step of the Metropolis-adjusted Langevin algorithm.

## Main results

* `TauCeti.isReversible_malaKernel`, `TauCeti.invariant_malaKernel`: reversibility with respect to
  the measure with density `exp (-U)`, and its invariance.
* `TauCeti.hmcKernel_one_eq_malaKernel`: Hamiltonian Monte Carlo with one leapfrog step of size `ε`
  is the Metropolis-adjusted Langevin algorithm with step size `ε² / 2`.

## References

* R. M. Neal, *MCMC using Hamiltonian dynamics*, in: Handbook of Markov Chain Monte Carlo,
  CRC Press, 2011, Section 5.2, equations (5.12)–(5.17).
* G. O. Roberts and R. L. Tweedie, *Exponential convergence of Langevin distributions and their
  discrete approximations*, Bernoulli 2 (1996), 341–363, for the algorithm.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The Langevin and the Hamiltonian acceptance probabilities agree.** For the position reached
from `(q, p)` by one leapfrog step of size `h ≠ 0`, the Metropolis–Hastings acceptance probability
of the Langevin proposal with step size `h² / 2` is that of Hamiltonian Monte Carlo. -/
theorem metropolisHastingsAcceptance_ulaDensity_leapfrogStep (U : E → ℝ) (g : E → E) {h : ℝ}
    (hh : h ≠ 0) (q p : E) :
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
  rw [metropolisHastingsAcceptance_def, ulaDensity_def, ulaDensity_def, h₁, h₂,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add,
    ← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub, ENNReal.ofReal_min, ENNReal.ofReal_one,
    hamiltonian_apply, hamiltonian_apply, norm_smul, norm_smul, mul_pow, mul_pow, norm_neg,
    norm_eq_abs, sq_abs]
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
  set a := metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x))) (ulaDensity g 0)
  classical
  by_cases ha : Measurable (Function.uncurry a)
  · ext x B hB
    have hle : a x x ≤ 1 := metropolisHastingsAcceptance_le_one _ _ x x
    rw [Kernel.metropolisHastings_apply_of_measurable _ ha x hB, Kernel.id_apply,
      setLIntegral_dirac' ha.of_uncurry_left hB, lintegral_dirac' _ ha.of_uncurry_left,
      Measure.dirac_apply' _ hB]
    by_cases hx : x ∈ B <;> simp [hx, add_tsub_cancel_of_le hle]
  · exact Kernel.metropolisHastings_of_not_measurable _ ha

variable [BorelSpace E] {U : E → ℝ} {g : E → E} {h : ℝ}

/-- **Reversibility of the Metropolis-adjusted Langevin algorithm.** For a measurable potential `U`,
a measurable drift `g` and a step size `0 ≤ h`, the kernel satisfies detailed balance with respect
to the measure with density `exp (-U)`. The drift need not be the gradient of `U`, and the target
need not be finite. -/
theorem isReversible_malaKernel (hU : Measurable U) (hg : Measurable g) (hh : 0 ≤ h) :
    (malaKernel U g h).IsReversible (targetMeasure U) := by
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

/-- **Invariance of the target under the Metropolis-adjusted Langevin algorithm.** For a measurable
potential, a measurable drift and a step size `0 ≤ h`, the kernel leaves the measure with density
`exp (-U)` invariant. -/
theorem invariant_malaKernel (hU : Measurable U) (hg : Measurable g) (hh : 0 ≤ h) :
    (malaKernel U g h).Invariant (targetMeasure U) :=
  (isReversible_malaKernel hU hg hh).invariant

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

/-- **Hamiltonian Monte Carlo with one leapfrog step is the Metropolis-adjusted Langevin
algorithm.** For a measurable potential and a measurable drift, one leapfrog step of size `h`, of
either sign, gives the Langevin step size `h² / 2`. -/
theorem hmcKernel_one_eq_malaKernel (hU : Measurable U) (hg : Measurable g) (h : ℝ) :
    hmcKernel U g h 1 = malaKernel U g (h ^ 2 / 2) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  ext q B hB
  set a := metropolisHastingsAcceptance (fun x ↦ ENNReal.ofReal (exp (-U x)))
    (ulaDensity g (h ^ 2 / 2)) with ha_def
  have ha : Measurable (Function.uncurry a) := measurable_metropolisHastingsAcceptance
    hU.neg.exp.ennreal_ofReal (measurable_ulaDensity hg _)
  have hq : Measurable fun p ↦ (leapfrogStep g h (q, p)).1 := by
    simp only [leapfrogStep_apply]
    fun_prop
  have haq : Measurable fun p ↦ a q (leapfrogStep g h (q, p)).1 := ha.of_uncurry_left.comp hq
  have hle : ∫⁻ p, a q (leapfrogStep g h (q, p)).1 ∂stdGaussian E ≤ 1 :=
    (lintegral_mono fun _ ↦ metropolisHastingsAcceptance_le_one _ _ _ _).trans (by simp)
  rw [hmcKernel_apply hU hg h 1 q hB, malaKernel_def,
    Kernel.metropolisHastings_apply_of_measurable _ ha q hB, ← map_fst_leapfrogStep_stdGaussian hg,
    setLIntegral_map hB ha.of_uncurry_left hq, lintegral_map ha.of_uncurry_left hq]
  simp only [Function.iterate_one, ← metropolisHastingsAcceptance_ulaDensity_leapfrogStep U g hh,
    ← ha_def]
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
