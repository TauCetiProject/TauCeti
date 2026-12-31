/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Probability.Kernel.Disintegration.WithDensity

/-!
# Posterior kernels at atoms, from densities, and under invariance

Bayes' formula determines the posterior at every observation of positive marginal mass: the
posterior mass of a measurable set `s` of parameters at an atom `x` of the observations is
`∫⁻ ω in s, κ ω {x} ∂μ / (κ ∘ₘ μ) {x}`, and in particular that of each parameter atom is the joint
mass divided by the marginal mass. Neither the parameter space nor the observation space needs to
be countable. In particular, the formula evaluates reverse transition probabilities of a
Markov chain at atoms of its marginal law. At an observation atom of positive marginal mass,
the whole posterior law is the prior weighted by the likelihood of that observation and
normalized by its marginal mass (`posterior_apply_of_ne_zero`). On a discrete observation space,
a posterior is therefore identified at every observation of positive probability, rather than
only almost everywhere, once the prior weighted by the likelihood is recognized as a multiple of
a probability measure (`ProbabilityTheory.posterior_apply_eq_of_withDensity_eq_smul`); this is
how conjugate updates for discrete data are computed.

When the likelihood has a density `ℓ` with respect to a reference measure on the observations,
`ProbabilityTheory.posterior_ae_eq_smul_withDensity` identifies the posterior at almost every
observation `x` with the joint measure `μ.withDensity (ℓ · x)` normalized by its total mass, the
evidence of `x`, and shows that this evidence is positive and finite for almost every `x`. This is
the form in which variational inference uses the posterior: for a fixed observation, a finite
measure on the parameters whose normalization is the posterior and whose mass is the evidence.
The reversed joint law of observation and parameter has density `ℓ` with respect to
`ν.prod μ`, so the posterior, its disintegration, normalizes the sections `ℓ · x` by the
evidence (`Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`); the marginal law
`κ ∘ₘ μ` has the evidence as density with respect to `ν`
(`Measure.bind_eq_withDensity_of_ae_eq`). When the prior has a
density too, `ProbabilityTheory.ae_eq_posterior_of_mul_eq_mul` identifies the posterior with a
Markov kernel whose density is proportional to prior times likelihood. Conjugate updates are
instances of this.

The marginal law `κ ∘ₘ μ` itself serves as a reference measure at parameter atoms: for a fixed
parameter `ω`, `ProbabilityTheory.Kernel.posterior_apply_singleton_ae_eq_mul_rnDeriv` gives the
posterior mass of `ω`, at almost every observation, as `μ {ω}` times the Radon–Nikodym derivative
`(κ ω).rnDeriv (κ ∘ₘ μ)`. This derivative is a density of the whole law `κ ω` if `μ {ω}` is
positive. If `μ {ω} = 0`, the law `κ ω` may have a part singular to `κ ∘ₘ μ`, but then both sides
vanish. On a countable parameter space, the formula holds at almost every observation for all
parameters simultaneously
(`ProbabilityTheory.Kernel.ae_forall_posterior_apply_singleton_eq_mul_rnDeriv`).

Bayes' formula at parameter atoms (`posterior_apply_singleton_eq_div`) uses Mathlib's joint-law
identity `compProd_posterior_eq_map_swap`, while `posterior_apply_of_ne_zero` is read off from
Mathlib's `Measure.condKernel_apply_of_ne_zero`.
For a finite kernel preserving a finite measure, `Kernel.Invariant.compProd_posterior_eq_map_swap`
specializes the joint-law identity to the invariant measure. For a Markov kernel,
`Kernel.Invariant.posterior` shows that the posterior preserves the same measure, using
Mathlib's `posterior_comp_self`.

On a nonempty standard Borel space, let `π` be a finite invariant measure for a finite
kernel `κ`. At each state `x` of positive mass, `Kernel.Invariant.posterior_apply_singleton`
gives the reverse transition mass from `x` to `y` as `π {y} * κ y {x} / π {x}`. If `κ` is
Markov, `Kernel.Invariant.posterior_posterior` shows that reversing twice with the same
prior recovers `κ` almost everywhere for `π`. For the uniform law on a finite state space,
`Kernel.Invariant.posterior_uniformOn_apply_singleton` says that reversal transposes the
transition matrix.

## Provenance

`ProbabilityTheory.Kernel.ae_forall_posterior_apply_singleton_eq_mul_rnDeriv` is adapted from
Statlib (https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/ForMathlib/Probability/Kernel/Posterior.lean` by Rémy Degenne, declaration
`posterior_singleton_ae_eq`. The version for a fixed parameter of an arbitrary standard Borel space
is not in that file.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [StandardBorelSpace Ω] [Nonempty Ω]
  {κ : Kernel Ω X} [IsFiniteKernel κ] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Bayes' formula at an atom of the observation space.** At an observation `x` with nonzero
marginal mass, the posterior mass of a measurable set `s` of parameters is the joint mass of
`s × {x}`, `∫⁻ ω in s, κ ω {x} ∂μ`, divided by the marginal mass of `x`. At a zero-mass
observation the joint-law identity does not determine the posterior, so that case is excluded. -/
theorem posterior_apply_eq_setLIntegral_div [MeasurableSingletonClass X] {x : X}
    (hx : (κ ∘ₘ μ) {x} ≠ 0) {s : Set Ω} (hs : MeasurableSet s) :
    (κ†μ) x s = (∫⁻ ω in s, κ ω {x} ∂μ) / (κ ∘ₘ μ) {x} := by
  apply (ENNReal.eq_div_iff hx (measure_ne_top _ _)).2
  have h := congrArg (fun ν : Measure (X × Ω) ↦ ν ({x} ×ˢ s))
    (compProd_posterior_eq_map_swap (κ := κ) (μ := μ))
  simpa only [Measure.map_apply measurable_swap ((measurableSet_singleton x).prod hs),
    Set.preimage_swap_prod, Measure.compProd_apply_prod (measurableSet_singleton x) hs,
    Measure.compProd_apply_prod hs (measurableSet_singleton x), lintegral_singleton,
    mul_comm] using h

/-- **Bayes' formula at atoms.** At an observation with nonzero marginal mass, the posterior
mass of a parameter atom is its joint mass with the observation divided by the marginal mass.
At a zero-mass observation the joint-law identity does not determine the posterior, so that
case is excluded. -/
theorem posterior_apply_singleton_eq_div [MeasurableSingletonClass X] {x : X}
    (hx : (κ ∘ₘ μ) {x} ≠ 0) (ω : Ω) :
    (κ†μ) x {ω} = μ {ω} * κ ω {x} / (κ ∘ₘ μ) {x} := by
  rw [posterior_apply_eq_setLIntegral_div hx (measurableSet_singleton ω), lintegral_singleton,
    mul_comm]

/-- **Bayes' formula from densities, at a parameter atom.** For a fixed parameter `ω`, at almost every
observation, the posterior mass of `ω` is its prior mass times the Radon–Nikodym derivative of its
sampling law `κ ω` with respect to the marginal law `κ ∘ₘ μ` of the observations. If `ω` has positive
prior mass, this derivative is a density of `κ ω`; if it has zero prior mass, `κ ω` need not be
absolutely continuous with respect to `κ ∘ₘ μ`, and both sides vanish. Neither space needs to be
countable, and no atom of the observation space is needed. -/
theorem Kernel.posterior_apply_singleton_ae_eq_mul_rnDeriv (κ : Kernel Ω X) [IsFiniteKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ω : Ω) :
    ∀ᵐ x ∂(κ ∘ₘ μ), (κ†μ) x {ω} = μ {ω} * (κ ω).rnDeriv (κ ∘ₘ μ) x := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    ((κ†μ).measurable_coe (measurableSet_singleton ω))
    ((Measure.measurable_rnDeriv _ _).const_mul _) fun s hs _ ↦ ?_
  -- By the joint-law identity, both sides integrate over `s` to the joint mass of `{ω} × s`.
  have h := congrArg (fun ν : Measure (X × Ω) ↦ ν (s ×ˢ {ω}))
    (compProd_posterior_eq_map_swap (κ := κ) (μ := μ))
  simp only [Measure.map_apply measurable_swap (hs.prod (measurableSet_singleton ω)),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hs (measurableSet_singleton ω),
    Measure.compProd_apply_prod (measurableSet_singleton ω) hs, lintegral_singleton] at h
  rw [h, lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), mul_comm]
  rcases eq_or_ne (μ {ω}) 0 with hω | hω
  · simp [hω]
  · have h_ac : κ ω ≪ κ ∘ₘ μ := Measure.AbsolutelyContinuous.mk fun t ht h0 ↦ by
      rw [Measure.bind_apply ht κ.aemeasurable, lintegral_eq_zero_iff (κ.measurable_coe ht)] at h0
      exact Filter.Eventually.self_of_ae_of_measure_singleton_ne_zero h0 hω
    rw [Measure.setLIntegral_rnDeriv h_ac]

/-- **Bayes' formula from densities, on a countable parameter space.** At almost every observation,
the formula of `Kernel.posterior_apply_singleton_ae_eq_mul_rnDeriv` holds for all parameters `ω`
simultaneously: the posterior mass of `ω` is its prior mass times the Radon–Nikodym derivative of
its sampling law `κ ω` with respect to the marginal law `κ ∘ₘ μ`. -/
theorem Kernel.ae_forall_posterior_apply_singleton_eq_mul_rnDeriv [Countable Ω] (κ : Kernel Ω X)
    [IsFiniteKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂(κ ∘ₘ μ), ∀ ω, (κ†μ) x {ω} = μ {ω} * (κ ω).rnDeriv (κ ∘ₘ μ) x :=
  ae_all_iff.2 (κ.posterior_apply_singleton_ae_eq_mul_rnDeriv μ)

/-- **Bayes' formula at an observation atom.** At an observation with nonzero marginal mass, the
posterior is the prior weighted by the likelihood of that observation and normalized by its
marginal mass. -/
theorem posterior_apply_of_ne_zero [MeasurableSingletonClass X] {x : X}
    (hx : (κ ∘ₘ μ) {x} ≠ 0) :
    (κ†μ) x = ((κ ∘ₘ μ) {x})⁻¹ • μ.withDensity (fun ω ↦ κ ω {x}) := by
  have hfst : ((μ ⊗ₘ κ).map Prod.swap).fst = κ ∘ₘ μ := by
    rw [Measure.fst_map_swap, Measure.snd_compProd]
  ext s hs
  rw [posterior, Measure.condKernel_apply_of_ne_zero (hfst ▸ hx), hfst, smul_apply,
    smul_eq_mul, withDensity_apply _ hs,
    Measure.map_apply measurable_swap ((measurableSet_singleton x).prod hs),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hs (measurableSet_singleton x)]

/-- **Conjugate updates at an atom.** If the prior weighted by the likelihood of the observation
`x` is a nonzero multiple of a probability measure `ν`, then the posterior at `x` is `ν`. The
multiple is then the marginal mass of `{x}`. -/
theorem posterior_apply_eq_of_withDensity_eq_smul [MeasurableSingletonClass X] {x : X}
    {ν : Measure Ω} [IsProbabilityMeasure ν] {c : ℝ≥0∞} (hc : c ≠ 0)
    (h : (μ.withDensity fun ω ↦ κ ω {x}) = c • ν) :
    (κ†μ) x = ν := by
  have hmass : (κ ∘ₘ μ) {x} = c := by
    rw [Measure.bind_apply (measurableSet_singleton x) κ.aemeasurable]
    simpa [h] using (withDensity_apply (μ := μ) (fun ω ↦ κ ω {x}) .univ).symm
  ext s hs
  rw [posterior_apply_eq_setLIntegral_div (hmass ▸ hc) hs, ← withDensity_apply _ hs, h, hmass,
    smul_apply, smul_eq_mul, mul_comm,
    ENNReal.mul_div_cancel_right hc (hmass ▸ measure_ne_top _ _)]

section LikelihoodDensity

variable {ν : Measure X} [SFinite ν] {ℓ : Ω → X → ℝ≥0∞}

/-- **Bayes' formula with a likelihood density.** Let almost every likelihood `κ z` have density
`ℓ z` with respect to an s-finite measure `ν` on the observations, with `ℓ` jointly almost
everywhere measurable. For `(κ ∘ₘ μ)`-almost every observation `x`, the prior weighted by the
likelihood of `x`, the joint measure `μ.withDensity (ℓ · x)`, has positive finite total mass
`∫⁻ z, ℓ z x ∂μ` (the evidence of `x`, which is the density of `κ ∘ₘ μ` with respect to `ν` by
`Measure.bind_withDensity`), and the posterior at `x` is this joint measure normalized by its mass.

The statement holds only almost everywhere: at an observation where `ℓ · x` vanishes identically
the joint measure is `0`, while `(κ†μ) x` is a probability measure. Unlike Mathlib's
`posterior_eq_withDensity`, it needs neither absolute continuity of `κ z` with respect to
`κ ∘ₘ μ` nor a countability hypothesis on the parameter or observation space. -/
theorem posterior_ae_eq_smul_withDensity (hℓ : AEMeasurable (Function.uncurry ℓ) (μ.prod ν))
    (hκ : ∀ᵐ z ∂μ, κ z = ν.withDensity (ℓ z)) :
    ∀ᵐ x ∂(κ ∘ₘ μ), 0 < μ.withDensity (ℓ · x) Set.univ ∧ μ.withDensity (ℓ · x) Set.univ < ∞ ∧
      (κ†μ) x = (μ.withDensity (ℓ · x) Set.univ)⁻¹ • μ.withDensity (ℓ · x) := by
  set m : X → ℝ≥0∞ := fun x ↦ ∫⁻ z, ℓ z x ∂μ
  have hm : AEMeasurable m ν := hℓ.lintegral_prod_left
  have hmass (x : X) : μ.withDensity (ℓ · x) Set.univ = m x := by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
  -- The joint law has density `ℓ` with respect to `μ.prod ν`, so the reversed joint law has the
  -- swapped density, and its disintegration normalizes the sections `ℓ · x` by the evidence.
  have hjoint : μ ⊗ₘ κ = (μ.prod ν).withDensity (Function.uncurry ℓ) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.withDensity_prod_apply hℓ hs]
    refine lintegral_congr_ae (hκ.mono fun z hz ↦ ?_)
    simp only [hz, withDensity_apply _ (measurable_prodMk_left hs), Function.uncurry_apply_pair]
  have hℓs : AEMeasurable (fun p : X × Ω ↦ ℓ p.2 p.1) (ν.prod μ) := hℓ.prod_swap
  have hswap : (μ ⊗ₘ κ).map Prod.swap = (ν.prod μ).withDensity fun p ↦ ℓ p.2 p.1 := by
    rw [hjoint]
    exact (Measure.measurePreserving_swap.withDensity_comp hℓs).map_eq
  have hpost := Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod hswap hℓs
  rw [Measure.fst_map_swap, Measure.snd_compProd] at hpost
  -- The evidence is the density of `κ ∘ₘ μ` with respect to `ν`, so it is positive almost
  -- everywhere for `κ ∘ₘ μ`, and finite almost everywhere for `ν`, hence for `κ ∘ₘ μ`.
  have hcomp : κ ∘ₘ μ = ν.withDensity m := Measure.bind_eq_withDensity_of_ae_eq μ ν hℓ hκ
  have hpos : ∀ᵐ x ∂(κ ∘ₘ μ), 0 < m x := by
    rw [hcomp]
    exact (ae_withDensity_iff' hm).2 (.of_forall fun x hx ↦ pos_iff_ne_zero.2 hx)
  have hfin : ∀ᵐ x ∂(κ ∘ₘ μ), m x < ∞ := by
    have : IsFiniteMeasure (ν.withDensity m) := hcomp ▸ inferInstance
    rw [hcomp]
    exact (withDensity_absolutelyContinuous ν m).ae_le
      (ae_lt_top' hm (isFiniteMeasure_withDensity_iff.mp this))
  filter_upwards [hpost, hpos, hfin] with x hx hpx hfx
  rw [hmass, posterior, hx, ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hpx.ne')]
  refine ⟨hpx, hfx, congrArg _ (funext fun z ↦ ?_)⟩
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]

end LikelihoodDensity

/-- **Bayes' formula from densities.** Let the prior `μ` have density `p` with respect to `ν`,
almost every likelihood `κ θ` have density `L θ` with respect to `ρ`, and a Markov kernel `η` have
density `f x` with respect to `ν` at almost every observation `x`. If, at almost every observation
`x`, prior times likelihood is `ν`-almost everywhere a multiple `q x` of `f x`, then `η` is the
posterior `κ†μ` for almost every observation; all these almost-everywhere statements in the
observation are for the marginal law `κ ∘ₘ μ`. -/
theorem ae_eq_posterior_of_mul_eq_mul {η : Kernel X Ω} [IsMarkovKernel η]
    {ν : Measure Ω} {ρ : Measure X} [SFinite ρ]
    {p : Ω → ℝ≥0∞} {L : Ω → X → ℝ≥0∞} {f : X → Ω → ℝ≥0∞} {q : X → ℝ≥0∞}
    (hp : AEMeasurable p ν) (hL : AEMeasurable (Function.uncurry L) (μ.prod ρ))
    (hμ : μ = ν.withDensity p)
    (hκ : ∀ᵐ θ ∂μ, κ θ = ρ.withDensity (L θ)) (hη : ∀ᵐ x ∂(κ ∘ₘ μ), η x = ν.withDensity (f x))
    (h : ∀ᵐ x ∂(κ ∘ₘ μ), ∀ᵐ θ ∂ν, p θ * L θ x = q x * f x θ) :
    η =ᵐ[κ ∘ₘ μ] κ†μ := by
  -- Almost every section `L · x` is almost everywhere measurable for `μ`, first for `ρ`, and
  -- then for `κ ∘ₘ μ`, which has a density with respect to `ρ`.
  have hsec : ∀ᵐ x ∂ρ, AEMeasurable (L · x) μ := hL.prod_swap.prodMk_left
  replace hsec : ∀ᵐ x ∂(κ ∘ₘ μ), AEMeasurable (L · x) μ := by
    rw [Measure.bind_eq_withDensity_of_ae_eq μ ρ hL hκ]
    exact (withDensity_absolutelyContinuous ρ _).ae_le hsec
  filter_upwards [posterior_ae_eq_smul_withDensity hL hκ, hsec, hη, h]
    with x ⟨hpos, hfin, hx⟩ hLx hηx hpL
  -- The multiple `q x` is finite: `η x` is a probability measure, so `q x` is at most the
  -- integral of `q x * f x`, which is the finite evidence of `x`.
  have hqx : q x ≠ ∞ := by
    have hf1 : ∫⁻ θ, f x θ ∂ν = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hηx, measure_univ]
    have hint : ∫⁻ θ, q x * f x θ ∂ν = μ.withDensity (L · x) Set.univ := by
      rw [withDensity_apply _ .univ, Measure.restrict_univ, hμ,
        lintegral_withDensity_eq_lintegral_mul₀' hp (hμ ▸ hLx)]
      exact (lintegral_congr_ae hpL).symm
    refine ne_top_of_le_ne_top hfin.ne ?_
    calc q x = q x * ∫⁻ θ, f x θ ∂ν := by rw [hf1, mul_one]
      _ ≤ ∫⁻ θ, q x * f x θ ∂ν := lintegral_const_mul_le _ _
      _ = _ := hint
  -- Prior times likelihood of `x` is `q x • η x`, so `q x` is the evidence of `x`.
  have hjoint : μ.withDensity (L · x) = q x • η x := by
    ext s hs
    rw [withDensity_apply _ hs, hμ, setLIntegral_withDensity_eq_lintegral_mul₀' hp (hμ ▸ hLx) hs,
      hηx, smul_apply, withDensity_apply _ hs, smul_eq_mul, ← lintegral_const_mul' _ _ hqx]
    exact lintegral_congr_ae (ae_restrict_of_ae hpL)
  have hq : μ.withDensity (L · x) Set.univ = q x := by
    rw [hjoint, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [hq] at hpos hfin
  rw [hx, hq, hjoint, smul_smul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne, one_smul]

end ProbabilityTheory

open scoped ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E] {κ : Kernel E E} {π : Measure E}
  [IsFiniteMeasure π]

/-- The two-time law of the posterior of a finite kernel under an invariant finite measure
`π` is the coordinate swap of the original two-time law, with `π` again the initial law. -/
theorem Invariant.compProd_posterior_eq_map_swap [StandardBorelSpace E] [Nonempty E]
    [IsFiniteKernel κ] (h : κ.Invariant π) :
    π ⊗ₘ κ†π = (π ⊗ₘ κ).map Prod.swap := by
  have hj : (κ ∘ₘ π) ⊗ₘ κ†π = (π ⊗ₘ κ).map Prod.swap :=
    ProbabilityTheory.compProd_posterior_eq_map_swap
  rwa [h.def] at hj

/-- If a Markov kernel preserves the finite measure `π`, its posterior under `π` also
preserves `π`. -/
theorem Invariant.posterior [StandardBorelSpace E] [Nonempty E] [IsMarkovKernel κ]
    (h : κ.Invariant π) : (κ†π).Invariant π := by
  have hp : κ†π ∘ₘ κ ∘ₘ π = π := posterior_comp_self
  rw [h.def] at hp
  exact hp

/-- Reversing a Markov kernel twice under the same invariant finite measure `π` recovers
the original kernel `π`-almost everywhere. -/
theorem Invariant.posterior_posterior [StandardBorelSpace E] [Nonempty E] [IsMarkovKernel κ]
    (h : κ.Invariant π) : (κ†π)†π =ᵐ[π] κ := by
  simpa only [h.def] using (ProbabilityTheory.posterior_posterior (κ := κ) (μ := π))

/-- For a finite kernel preserving a finite measure `π`, the reverse transition probability
from a state `x` of positive mass to `y` is the forward joint mass divided by `π {x}`. -/
theorem Invariant.posterior_apply_singleton [StandardBorelSpace E] [IsFiniteKernel κ]
    (h : κ.Invariant π) {x : E} (hx : π {x} ≠ 0) (y : E) :
    letI : Nonempty E := ⟨x⟩
    (κ†π) x {y} = π {y} * κ y {x} / π {x} := by
  let : Nonempty E := ⟨x⟩
  rw [posterior_apply_singleton_eq_div (by rwa [h.def]), h.def]

/-- For a finite kernel preserving the uniform law on a finite space with measurable
singletons, the reverse transition mass from `x` to `y` is the forward mass from `y` to `x`. -/
theorem Invariant.posterior_uniformOn_apply_singleton [Finite E] [MeasurableSingletonClass E]
    [IsFiniteKernel κ] (h : κ.Invariant (uniformOn Set.univ)) (x y : E) :
    letI : Nonempty E := ⟨x⟩
    (κ†(uniformOn Set.univ)) x {y} = κ y {x} := by
  let : Nonempty E := ⟨x⟩
  let := Fintype.ofFinite E
  have hx : uniformOn Set.univ {x} ≠ 0 := by simp [uniformOn_univ]
  rw [h.posterior_apply_singleton hx, eq_comm, ENNReal.eq_div_iff hx (measure_ne_top _ _)]
  simp [uniformOn_univ]

end ProbabilityTheory.Kernel
