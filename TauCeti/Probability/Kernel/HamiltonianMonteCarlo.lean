/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Kernel.AuxiliaryVariable
public import TauCeti.Probability.Kernel.MetropolisHastings
public import TauCeti.Statistics.Bayes.Leapfrog
import TauCeti.Probability.Kernel.Invariance

/-!
# The Hamiltonian Monte Carlo kernel

Let `E` be a finite-dimensional real inner product space, `U : E → ℝ` a potential and
`g : E → E` a drift field standing for the gradient of `U`. The target is the measure
`targetMeasure U` with density `exp (-U)` against Lebesgue measure; it is not assumed to be
finite. On phase space `E × E` the Hamiltonian is `hamiltonian U (q, p) = U q + ‖p‖² / 2`.

For a measurable potential and a measurable drift, one step of **Hamiltonian Monte Carlo** with step
size `h` and `n` leapfrog steps, `hmcKernel U g h n`, starts at a position `q`, draws a momentum `p`
from the standard Gaussian law, runs `n` leapfrog steps from `(q, p)` to `(q', p')`, and moves to
`q'` with probability `min 1 (exp (H (q, p) - H (q', p')))`, staying at `q` otherwise
(`TauCeti.hmcKernel_apply`). It is assembled from two general
constructions: the Metropolis–Hastings kernel on phase space with the deterministic proposal
`momentumFlip ∘ (leapfrogStep g h)^[n]`, and the auxiliary-variable kernel that draws the momentum
and forgets it afterwards.

The main result is that this kernel satisfies detailed balance with respect to the target, for
every measurable potential and every measurable drift, every step size and every number of steps.
The drift need not be the gradient of `U`; it affects the acceptance rate, not reversibility.
The proof combines three facts. The product of the target with the standard Gaussian law is a
constant multiple of the measure with density `exp (-H)` on phase space. The proposal is a
measurable involution preserving Lebesgue measure. For such a proposal, the acceptance probability
`min 1 (p (f z) / p z)` gives detailed balance for the density `p`, and detailed balance passes from
phase space to positions by forgetting the momentum.

## Main definitions

* `TauCeti.hamiltonian U`: the separable Hamiltonian `U q + ‖p‖² / 2`.
* `TauCeti.targetMeasure U`: Lebesgue measure with density `exp (-U)`.
* `TauCeti.hmcKernel U g h n`: the Hamiltonian Monte Carlo kernel.

## Main results

* `TauCeti.targetMeasure_prod_stdGaussian`: the joint law of position and momentum has density
  `(2π)^(-d/2) exp (-H)` against Lebesgue measure on phase space.
* `TauCeti.hmcKernel_apply`: the law of one step from `q`.
* `TauCeti.isReversible_hmcKernel`: the kernel is reversible with respect to the target.
* `TauCeti.invariant_hmcKernel`: the kernel leaves the target invariant.
* `TauCeti.hmcKernel_numSteps_zero`, `TauCeti.hmcKernel_stepSize_zero`: with no leapfrog step,
  or with step size `0`, the kernel is the identity.

## References

* R. M. Neal, *MCMC using Hamiltonian dynamics*, in *Handbook of Markov Chain Monte Carlo*,
  Chapman & Hall/CRC (2011), §3.2.
* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018), Algorithm 5.3 and Theorem 5.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*}

section Hamiltonian

variable [SeminormedAddCommGroup E]

/-- The separable **Hamiltonian** `H (q, p) = U q + ‖p‖² / 2` on phase space, the potential
energy of the position plus the kinetic energy of the momentum. -/
def hamiltonian (U : E → ℝ) (z : E × E) : ℝ := U z.1 + ‖z.2‖ ^ 2 / 2

theorem hamiltonian_apply (U : E → ℝ) (z : E × E) :
    hamiltonian U z = U z.1 + ‖z.2‖ ^ 2 / 2 := (rfl)

/-- Negating the momentum does not change the Hamiltonian. -/
@[simp]
theorem hamiltonian_neg_snd (U : E → ℝ) (q p : E) :
    hamiltonian U (q, -p) = hamiltonian U (q, p) := by
  simp [hamiltonian_apply]

/-- Flipping the momentum does not change the Hamiltonian. -/
theorem hamiltonian_momentumFlip (U : E → ℝ) (z : E × E) :
    hamiltonian U (momentumFlip z) = hamiltonian U z := by
  simp [hamiltonian_apply]

/-- The Hamiltonian of a measurable potential is measurable. -/
theorem measurable_hamiltonian [MeasurableSpace E] [OpensMeasurableSpace E] {U : E → ℝ}
    (hU : Measurable U) : Measurable (hamiltonian U) := by
  rw [funext (hamiltonian_apply U)]
  fun_prop

end Hamiltonian

/-- The **target measure** of a potential `U`: Lebesgue measure with density `exp (-U)`. It need
not be finite, and it is not normalized. -/
def targetMeasure [MeasureSpace E] (U : E → ℝ) : Measure E :=
  volume.withDensity fun x ↦ ENNReal.ofReal (exp (-U x))

theorem targetMeasure_def [MeasureSpace E] (U : E → ℝ) :
    targetMeasure U = volume.withDensity fun x ↦ ENNReal.ofReal (exp (-U x)) := (rfl)

/-- The target measure is σ-finite whenever Lebesgue measure is, for every potential. -/
instance sigmaFinite_targetMeasure [MeasureSpace E] [SigmaFinite (volume : Measure E)]
    (U : E → ℝ) : SigmaFinite (targetMeasure U) := by
  rw [targetMeasure_def]
  infer_instance

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The **Hamiltonian Monte Carlo kernel** for the potential `U`, the drift `g`, the step size `h`
and `n` leapfrog steps. For a measurable potential and a measurable drift, from `q` it draws a
momentum `p` from the standard Gaussian law, runs `n` leapfrog steps from `(q, p)` to `(q', p')`,
and moves to `q'` with probability `min 1 (exp (H (q, p) - H (q', p')))`, staying at `q` otherwise
(`TauCeti.hmcKernel_apply`). -/
def hmcKernel (U : E → ℝ) (g : E → E) (h : ℝ) (n : ℕ) : Kernel E E :=
  (Kernel.deterministicMetropolisHastings (momentumFlip ∘ (leapfrogStep g h)^[n]) fun z ↦
    ENNReal.ofReal (min 1 (exp (hamiltonian U z - hamiltonian U ((leapfrogStep g h)^[n] z))))
    ).auxiliaryVariable (stdGaussian E)

/-- The Hamiltonian Monte Carlo kernel draws the momentum as an auxiliary variable and applies
the Metropolis–Hastings kernel on phase space with the deterministic proposal
`momentumFlip ∘ (leapfrogStep g h)^[n]`. -/
theorem hmcKernel_def (U : E → ℝ) (g : E → E) (h : ℝ) (n : ℕ) :
    hmcKernel U g h n =
      (Kernel.deterministicMetropolisHastings (momentumFlip ∘ (leapfrogStep g h)^[n]) fun z ↦
        ENNReal.ofReal (min 1 (exp (hamiltonian U z - hamiltonian U ((leapfrogStep g h)^[n] z))))
        ).auxiliaryVariable (stdGaussian E) := (rfl)

variable [BorelSpace E]

/-- The joint law of a position drawn from the target and an independent standard Gaussian
momentum is `(2π)^(-d/2)` times the measure with density `exp (-H)` against Lebesgue measure on
phase space, where `d` is the dimension of `E`. -/
theorem targetMeasure_prod_stdGaussian {U : E → ℝ} (hU : Measurable U) :
    (targetMeasure U).prod (stdGaussian E) =
      ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
        ((volume : Measure E).prod volume).withDensity
          fun z ↦ ENNReal.ofReal (exp (-hamiltonian U z)) := by
  rw [targetMeasure_def, Probability.stdGaussian_eq_withDensity_norm,
    prod_withDensity (by fun_prop) (by fun_prop),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), hamiltonian_apply, neg_add, exp_add]
  ring_nf

/-- The Hamiltonian Monte Carlo kernel is a Markov kernel, for every potential and every drift. -/
instance isMarkovKernel_hmcKernel (U : E → ℝ) (g : E → E) (h : ℝ) (n : ℕ) :
    IsMarkovKernel (hmcKernel U g h n) := by
  have := Kernel.isMarkovKernel_deterministicMetropolisHastings
    (f := momentumFlip ∘ (leapfrogStep g h)^[n]) fun z ↦
      ENNReal.ofReal_le_one.2 (min_le_left 1
        (exp (hamiltonian U z - hamiltonian U ((leapfrogStep g h)^[n] z))))
  rw [hmcKernel_def]
  infer_instance

/-- **The law of one Hamiltonian Monte Carlo step.** For a measurable potential and a measurable
drift, the step from `q` gives a measurable set `B` the Gaussian average over the momentum `p` of
the acceptance probability times the indicator that the proposed position lies in `B`, plus the
rejection probability times the indicator that `q` lies in `B`. -/
theorem hmcKernel_apply {U : E → ℝ} (hU : Measurable U) {g : E → E} (hg : Measurable g) (h : ℝ)
    (n : ℕ) (q : E) {B : Set E} (hB : MeasurableSet B) :
    hmcKernel U g h n q B = ∫⁻ p, (ENNReal.ofReal (min 1 (exp (hamiltonian U (q, p) -
        hamiltonian U ((leapfrogStep g h)^[n] (q, p))))) *
          B.indicator 1 ((leapfrogStep g h)^[n] (q, p)).1 +
      (1 - ENNReal.ofReal (min 1 (exp (hamiltonian U (q, p) -
        hamiltonian U ((leapfrogStep g h)^[n] (q, p)))))) * B.indicator 1 q) ∂stdGaussian E := by
  have hΨ : Measurable (leapfrogStep g h)^[n] :=
    ((measurePreserving_leapfrogStep (μ := volume) hg h).iterate n).measurable
  have hf : Measurable (momentumFlip ∘ (leapfrogStep g h)^[n]) :=
    (measurePreserving_momentumFlip_comp_iterate_leapfrogStep (μ := volume) hg h n).measurable
  have ha : Measurable fun z ↦ ENNReal.ofReal (min 1 (exp (hamiltonian U z -
      hamiltonian U ((leapfrogStep g h)^[n] z)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_exp.comp
      ((measurable_hamiltonian hU).sub ((measurable_hamiltonian hU).comp hΨ))))
  rw [hmcKernel_def, Kernel.auxiliaryVariable_apply' _ _ _ hB]
  refine lintegral_congr fun p ↦ ?_
  simp only [Kernel.deterministicMetropolisHastings_apply hf ha, add_apply,
    smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hB.prod .univ), Function.comp_apply,
    momentumFlip_apply, Set.indicator_prod_one, Set.indicator_univ, Pi.one_apply, mul_one]

/-- **Reversibility of Hamiltonian Monte Carlo.** For a measurable potential `U` and a measurable
drift `g`, every step size and every number of leapfrog steps, the Hamiltonian Monte Carlo kernel
satisfies detailed balance with respect to the measure with density `exp (-U)`. The drift need not
be the gradient of `U`, and the target need not be finite. -/
theorem isReversible_hmcKernel {U : E → ℝ} (hU : Measurable U) {g : E → E} (hg : Measurable g)
    (h : ℝ) (n : ℕ) : (hmcKernel U g h n).IsReversible (targetMeasure U) := by
  have hK := Kernel.isReversible_deterministicMetropolisHastings_of_measurePreserving
    (p := fun z ↦ ENNReal.ofReal (exp (-hamiltonian U z)))
    (measurePreserving_momentumFlip_comp_iterate_leapfrogStep (μ := volume) hg h n)
    (involutive_momentumFlip_comp_iterate_leapfrogStep g h n)
    (measurable_hamiltonian hU).neg.exp.ennreal_ofReal fun _ ↦ ENNReal.ofReal_ne_top
  -- The acceptance probability `min 1 (p (f z) / p z)` of the density `p = exp (-H)` is the
  -- one of the kernel, since the momentum flip does not change `H`.
  have hacc : (fun z ↦ min 1
      (ENNReal.ofReal (exp (-hamiltonian U ((momentumFlip ∘ (leapfrogStep g h)^[n]) z))) /
        ENNReal.ofReal (exp (-hamiltonian U z)))) =
      fun z ↦ ENNReal.ofReal (min 1 (exp (hamiltonian U z -
        hamiltonian U ((leapfrogStep g h)^[n] z)))) := by
    funext z
    rw [Function.comp_apply, hamiltonian_momentumFlip, ← ENNReal.ofReal_div_of_pos (exp_pos _),
      ← exp_sub, neg_sub_neg, ENNReal.ofReal_min, ENNReal.ofReal_one]
  rw [hacc] at hK
  rw [hmcKernel_def]
  refine Kernel.IsReversible.auxiliaryVariable ?_
  rw [targetMeasure_prod_stdGaussian hU]
  exact hK.smul _

/-- **Invariance of the target under Hamiltonian Monte Carlo.** For a measurable potential and a
measurable drift, the Hamiltonian Monte Carlo kernel leaves the measure with density `exp (-U)`
invariant. -/
theorem invariant_hmcKernel {U : E → ℝ} (hU : Measurable U) {g : E → E} (hg : Measurable g)
    (h : ℝ) (n : ℕ) : (hmcKernel U g h n).Invariant (targetMeasure U) :=
  (isReversible_hmcKernel hU hg h n).invariant

/-- If `n` leapfrog steps are the identity, every proposal is the current position with the
momentum flipped and is accepted, so the Hamiltonian Monte Carlo kernel stays put. -/
private theorem hmcKernel_of_iterate_eq_id {U : E → ℝ} {g : E → E} {h : ℝ} {n : ℕ}
    (hid : (leapfrogStep g h)^[n] = id) : hmcKernel U g h n = Kernel.id := by
  have hflip : Measurable (momentumFlip (E := E)) :=
    (measurePreserving_momentumFlip (μ := volume)).measurable
  have hone : (fun z : E × E ↦ ENNReal.ofReal (min 1 (exp (hamiltonian U z -
      hamiltonian U ((leapfrogStep g h)^[n] z))))) = 1 := by
    funext z
    simp [hid]
  ext q B hB
  rw [hmcKernel_def, hone, hid, Function.comp_id,
    Kernel.deterministicMetropolisHastings_one hflip, Kernel.auxiliaryVariable_apply' _ _ _ hB,
    Kernel.id_apply, Measure.dirac_apply' _ hB]
  simp [Kernel.deterministic_apply, Measure.dirac_apply' _ (hB.prod .univ),
    Set.indicator_prod_one]

/-- With no leapfrog step the Hamiltonian Monte Carlo kernel is the identity. -/
@[simp]
theorem hmcKernel_numSteps_zero (U : E → ℝ) (g : E → E) (h : ℝ) :
    hmcKernel U g h 0 = Kernel.id :=
  hmcKernel_of_iterate_eq_id (Function.iterate_zero _)

/-- With step size `0` the Hamiltonian Monte Carlo kernel is the identity. -/
@[simp]
theorem hmcKernel_stepSize_zero (U : E → ℝ) (g : E → E) (n : ℕ) :
    hmcKernel U g 0 n = Kernel.id :=
  hmcKernel_of_iterate_eq_id (by rw [leapfrogStep_zero, Function.iterate_id])

end TauCeti
