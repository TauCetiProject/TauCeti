/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Posterior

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

When prior and likelihood have densities, `ProbabilityTheory.ae_eq_posterior_of_mul_eq_mul`
identifies the posterior with a Markov kernel whose density is proportional to prior times
likelihood. The two joint laws of parameter and observation agree on rectangles by Tonelli's
theorem, and Mathlib's `ae_eq_posterior_of_compProd_eq` concludes. Conjugate updates are
instances of this.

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

/-- **Bayes' formula from densities.** Let the prior `μ` have density `p` with respect to `ν`,
each likelihood `κ θ` have density `L θ` with respect to `ρ`, and a Markov kernel `η` have density
`f x` with respect to `ν` at each observation `x`. If, at every observation `x`, prior times
likelihood is `ν`-almost everywhere a multiple `q x` of `f x`, then `η` is the posterior `κ†μ`
for almost every observation under the marginal law `κ ∘ₘ μ`. -/
theorem ae_eq_posterior_of_mul_eq_mul {η : Kernel X Ω} [IsMarkovKernel η]
    {ν : Measure Ω} [SFinite ν] {ρ : Measure X} [SFinite ρ]
    {p : Ω → ℝ≥0∞} {L : Ω → X → ℝ≥0∞} {f : X → Ω → ℝ≥0∞} {q : X → ℝ≥0∞}
    (hp : Measurable p) (hL : Measurable (Function.uncurry L)) (hf : ∀ x, Measurable (f x))
    (hμ : μ = ν.withDensity p) (hκ : ∀ θ, κ θ = ρ.withDensity (L θ))
    (hη : ∀ x, η x = ν.withDensity (f x)) (h : ∀ x, ∀ᵐ θ ∂ν, p θ * L θ x = q x * f x θ) :
    η =ᵐ[κ ∘ₘ μ] κ†μ := by
  refine ae_eq_posterior_of_compProd_eq <| Measure.ext_prod fun {B A} hB hA ↦ ?_
  have hηA : Measurable fun x ↦ η x A := η.measurable_coe hA
  have hpL : Measurable fun z : Ω × X ↦ p z.1 * L z.1 z.2 := (hp.comp measurable_fst).mul hL
  -- Bayes' formula at one observation: the evidence times the posterior mass of `A` is the
  -- integral of prior times likelihood over `A`.
  have hbayes (x : X) : (∫⁻ θ, p θ * L θ x ∂ν) * η x A = ∫⁻ θ in A, p θ * L θ x ∂ν := by
    have h1 : ∫⁻ θ, f x θ ∂ν = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hη, measure_univ]
    rw [lintegral_congr_ae (h x), setLIntegral_congr_fun_ae hA ((h x).mono fun θ hθ _ ↦ hθ),
      lintegral_const_mul _ (hf x), lintegral_const_mul _ (hf x), h1, mul_one, hη,
      withDensity_apply _ hA]
  rw [Measure.compProd_apply_prod hB hA, Measure.map_apply measurable_swap (hB.prod hA),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hA hB, ← lintegral_indicator hB,
    Measure.lintegral_bind κ.measurable.aemeasurable (hηA.indicator hB).aemeasurable]
  simp_rw [lintegral_indicator hB]
  rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hp (hηA.setLIntegral_kernel hB),
    setLIntegral_withDensity_eq_setLIntegral_mul _ hp (κ.measurable_coe hB) hA]
  have hLθ (θ : Ω) : Measurable (L θ) := hL.comp measurable_prodMk_left
  have hκη (θ : Ω) : ∫⁻ x in B, η x A ∂κ θ = ∫⁻ x in B, L θ x * η x A ∂ρ := by
    rw [hκ, setLIntegral_withDensity_eq_setLIntegral_mul _ (hLθ θ) hηA hB]
    rfl
  simp only [Pi.mul_apply, hκη]
  simp only [hκ, withDensity_apply _ hB]
  -- Both sides are the integral of prior times likelihood over `A × B`, by Tonelli's theorem and
  -- Bayes' formula at each observation.
  calc ∫⁻ θ, p θ * ∫⁻ x in B, L θ x * η x A ∂ρ ∂ν
      = ∫⁻ θ, ∫⁻ x in B, p θ * L θ x * η x A ∂ρ ∂ν := lintegral_congr fun θ ↦ by
        simp_rw [mul_assoc]
        exact (lintegral_const_mul _ ((hLθ θ).mul hηA)).symm
    _ = ∫⁻ x in B, ∫⁻ θ, p θ * L θ x * η x A ∂ν ∂ρ :=
        lintegral_lintegral_swap (hpL.mul (hηA.comp measurable_snd)).aemeasurable
    _ = ∫⁻ x in B, ∫⁻ θ in A, p θ * L θ x ∂ν ∂ρ := lintegral_congr fun x ↦ by
        rw [lintegral_mul_const (f := fun θ ↦ p θ * L θ x) _
          (hpL.comp measurable_prodMk_right), hbayes]
    _ = ∫⁻ θ in A, ∫⁻ x in B, p θ * L θ x ∂ρ ∂ν :=
        (lintegral_lintegral_swap hpL.aemeasurable).symm
    _ = ∫⁻ θ in A, p θ * ∫⁻ x in B, L θ x ∂ρ ∂ν :=
        lintegral_congr fun θ ↦ lintegral_const_mul _ (hLθ θ)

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
