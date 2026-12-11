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

Bayes' formula determines the posterior mass of each parameter atom at every observation
of positive marginal mass. Neither the parameter space nor the observation space needs to
be countable. In particular, the formula evaluates reverse transition probabilities of a
Markov chain at atoms of its marginal law.

When prior and likelihood have densities, `ProbabilityTheory.ae_eq_posterior_of_mul_eq_mul`
identifies the posterior with a Markov kernel whose density is proportional to prior times
likelihood. The two joint laws of parameter and observation agree on rectangles by Tonelli's
theorem, and Mathlib's `ae_eq_posterior_of_compProd_eq` concludes. Conjugate updates are
instances of this.

The proof uses Mathlib's joint-law identity `compProd_posterior_eq_map_swap`.
For a finite kernel preserving a finite measure, `Kernel.Invariant.compProd_posterior_eq_map_swap`
specializes this identity to the invariant measure. For a Markov kernel,
`Kernel.Invariant.posterior` shows that the posterior preserves the same measure, using
Mathlib's `posterior_comp_self`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [StandardBorelSpace Ω] [Nonempty Ω]
  {κ : Kernel Ω X} [IsFiniteKernel κ] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Bayes' formula at atoms.** At an observation with nonzero marginal mass, the posterior
mass of a parameter atom is its joint mass with the observation divided by the marginal mass.
At a zero-mass observation the joint-law identity does not determine the posterior, so that
case is excluded. -/
theorem posterior_apply_singleton_eq_div [MeasurableSingletonClass X] {x : X}
    (hx : (κ ∘ₘ μ) {x} ≠ 0) (ω : Ω) :
    (κ†μ) x {ω} = μ {ω} * κ ω {x} / (κ ∘ₘ μ) {x} := by
  apply (ENNReal.eq_div_iff hx (measure_ne_top _ _)).2
  have h := congrArg (fun ν : Measure (X × Ω) ↦ ν ({x} ×ˢ {ω}))
    (compProd_posterior_eq_map_swap (κ := κ) (μ := μ))
  simpa only [Measure.map_apply measurable_swap
    ((measurableSet_singleton x).prod (measurableSet_singleton ω)), Set.preimage_swap_prod,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton ω),
    Measure.compProd_apply_prod (measurableSet_singleton ω) (measurableSet_singleton x),
    lintegral_singleton, mul_comm] using h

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

end ProbabilityTheory.Kernel
