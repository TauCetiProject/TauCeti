/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.MeasureTheory.Measure.Mixture.Basic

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
The normalized joint measure is a finite kernel, though not a Markov one where the evidence
vanishes or is infinite; the two joint laws of parameter and observation agree on rectangles by
Tonelli's theorem, and Mathlib's `ae_eq_posterior_of_compProd_eq` concludes. When the prior has a
density too, `ProbabilityTheory.ae_eq_posterior_of_mul_eq_mul` identifies the posterior with a
Markov kernel whose density is proportional to prior times likelihood. Conjugate updates are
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

section LikelihoodDensity

variable {ν : Measure X} [SFinite ν] {ℓ : Ω → X → ℝ≥0∞}

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteKernel κ] in
/-- If each likelihood `κ z` has density `ℓ z` with respect to `ν`, the marginal law of the
observation has density the evidence `x ↦ ∫⁻ z, ℓ z x ∂μ` with respect to `ν`. -/
private theorem comp_eq_withDensity_lintegral (hℓ : Measurable (Function.uncurry ℓ))
    (hκ : ∀ z, κ z = ν.withDensity (ℓ z)) :
    κ ∘ₘ μ = ν.withDensity fun x ↦ ∫⁻ z, ℓ z x ∂μ := by
  rw [show (κ : Ω → Measure X) = fun z ↦ ν.withDensity (ℓ z) from funext hκ]
  exact Measure.bind_withDensity μ ν hℓ.aemeasurable

omit [StandardBorelSpace Ω] [Nonempty Ω] in
/-- If each likelihood `κ z` has density `ℓ z` with respect to `ν`, the evidence
`∫⁻ z, ℓ z x ∂μ` is finite for `ν`-almost every observation `x`. -/
private theorem ae_lintegral_lt_top_of_eq_withDensity (hℓ : Measurable (Function.uncurry ℓ))
    (hκ : ∀ z, κ z = ν.withDensity (ℓ z)) :
    ∀ᵐ x ∂ν, ∫⁻ z, ℓ z x ∂μ < ∞ := by
  refine ae_lt_top hℓ.lintegral_prod_left' ?_
  rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← comp_eq_withDensity_lintegral hℓ hκ]
  exact measure_ne_top _ _

omit [StandardBorelSpace Ω] [Nonempty Ω] in
/-- Bayes' formula on rectangles: a kernel that is, at every observation `x`, the joint measure
`μ.withDensity (ℓ · x)` divided by the evidence of `x` composes with the marginal law of the
observation to the reversed joint law of parameter and observation. -/
private theorem compProd_eq_map_swap_of_eq_smul_withDensity
    (hℓ : Measurable (Function.uncurry ℓ)) (hκ : ∀ z, κ z = ν.withDensity (ℓ z))
    {η : Kernel X Ω} [IsFiniteKernel η]
    (hη : ∀ x, η x = (∫⁻ z, ℓ z x ∂μ)⁻¹ • μ.withDensity (ℓ · x)) :
    (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap := by
  refine Measure.ext_prod fun {B A} hB hA ↦ ?_
  have hηA : Measurable fun x ↦ η x A := η.measurable_coe hA
  have hm : Measurable fun x ↦ ∫⁻ z, ℓ z x ∂μ := hℓ.lintegral_prod_left'
  rw [Measure.compProd_apply_prod hB hA, Measure.map_apply measurable_swap (hB.prod hA),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hA hB,
    comp_eq_withDensity_lintegral hℓ hκ,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hm hηA hB]
  simp_rw [hκ, withDensity_apply _ hB]
  -- Where the evidence is finite, evidence times posterior mass is the joint mass of `A`; both
  -- sides are then `∫⁻ x in B, ∫⁻ z in A, ℓ z x ∂μ ∂ν`, by Tonelli's theorem.
  calc ∫⁻ x in B, (∫⁻ z, ℓ z x ∂μ) * η x A ∂ν = ∫⁻ x in B, ∫⁻ z in A, ℓ z x ∂μ ∂ν := by
        refine lintegral_congr_ae <| ae_restrict_of_ae <|
          (ae_lintegral_lt_top_of_eq_withDensity (μ := μ) hℓ hκ).mono fun x hx ↦ ?_
        dsimp only
        rw [hη, smul_apply, smul_eq_mul, withDensity_apply _ hA, ← mul_assoc]
        rcases eq_or_ne (∫⁻ z, ℓ z x ∂μ) 0 with h0 | h0
        · rw [h0, zero_mul, zero_mul, eq_comm, ← nonpos_iff_eq_zero, ← h0]
          exact setLIntegral_le_lintegral A _
        · rw [ENNReal.mul_inv_cancel h0 hx.ne, one_mul]
    _ = ∫⁻ z in A, ∫⁻ x in B, ℓ z x ∂ν ∂μ :=
        lintegral_lintegral_swap (hℓ.comp measurable_swap).aemeasurable

/-- **Bayes' formula with a likelihood density.** Let each likelihood `κ z` have density `ℓ z`
with respect to an s-finite measure `ν` on the observations, with `ℓ` jointly measurable. For
`(κ ∘ₘ μ)`-almost every observation `x`, the prior weighted by the likelihood of `x`, the joint
measure `μ.withDensity (ℓ · x)`, has positive finite total mass `∫⁻ z, ℓ z x ∂μ` (the evidence of
`x`, which is the density of `κ ∘ₘ μ` with respect to `ν` by `Measure.bind_withDensity`), and the
posterior at `x` is this joint measure normalized by its mass.

The statement holds only almost everywhere: at an observation where `ℓ · x` vanishes identically
the joint measure is `0`, while `(κ†μ) x` is a probability measure. Unlike Mathlib's
`posterior_eq_withDensity`, it needs neither absolute continuity of `κ z` with respect to
`κ ∘ₘ μ` nor a countability hypothesis on the parameter or observation space. -/
theorem posterior_ae_eq_smul_withDensity (hℓ : Measurable (Function.uncurry ℓ))
    (hκ : ∀ z, κ z = ν.withDensity (ℓ z)) :
    ∀ᵐ x ∂(κ ∘ₘ μ), 0 < μ.withDensity (ℓ · x) Set.univ ∧ μ.withDensity (ℓ · x) Set.univ < ∞ ∧
      (κ†μ) x = (μ.withDensity (ℓ · x) Set.univ)⁻¹ • μ.withDensity (ℓ · x) := by
  set m : X → ℝ≥0∞ := fun x ↦ ∫⁻ z, ℓ z x ∂μ
  have hm : Measurable m := hℓ.lintegral_prod_left'
  have hmass (x : X) : μ.withDensity (ℓ · x) Set.univ = m x := by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
  -- The joint measure normalized by the evidence is a kernel `η` of total mass at most `1`.
  have hf : Measurable (Function.uncurry fun x z ↦ (m x)⁻¹ * ℓ z x) :=
    (hm.comp measurable_fst).inv.mul (hℓ.comp measurable_swap)
  let η : Kernel X Ω := Kernel.withDensity (Kernel.const X μ) fun x z ↦ (m x)⁻¹ * ℓ z x
  have hℓx (x : X) : Measurable (ℓ · x) := hℓ.comp measurable_prodMk_right
  have hη (x : X) : η x = (m x)⁻¹ • μ.withDensity (ℓ · x) := by
    rw [← withDensity_smul _ (hℓx x)]
    exact Kernel.withDensity_apply _ hf x
  have : IsFiniteKernel η := ⟨⟨1, ENNReal.one_lt_top, fun x ↦ by
    rw [hη, smul_apply, smul_eq_mul, hmass]
    rcases eq_or_ne (m x) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (m x) ∞ with ht | ht
    · simp [ht]
    · rw [ENNReal.inv_mul_cancel h0 ht]⟩⟩
  -- The evidence is the density of `κ ∘ₘ μ` with respect to `ν`, so it is positive almost
  -- everywhere for `κ ∘ₘ μ`, and finite almost everywhere for `ν`, hence for `κ ∘ₘ μ`.
  have hcomp := comp_eq_withDensity_lintegral (μ := μ) hℓ hκ
  have hpos : ∀ᵐ x ∂(κ ∘ₘ μ), 0 < m x := by
    rw [hcomp]
    exact (ae_withDensity_iff hm).2 (.of_forall fun x hx ↦ pos_iff_ne_zero.2 hx)
  have hfin : ∀ᵐ x ∂(κ ∘ₘ μ), m x < ∞ := by
    rw [hcomp]
    exact (withDensity_absolutelyContinuous ν m).ae_le
      (ae_lintegral_lt_top_of_eq_withDensity hℓ hκ)
  filter_upwards [ae_eq_posterior_of_compProd_eq
    (compProd_eq_map_swap_of_eq_smul_withDensity hℓ hκ hη), hpos, hfin] with x hx hpx hfx
  rw [hmass, ← hx, hη]
  exact ⟨hpx, hfx, rfl⟩

end LikelihoodDensity

/-- **Bayes' formula from densities.** Let the prior `μ` have density `p` with respect to `ν`,
each likelihood `κ θ` have density `L θ` with respect to `ρ`, and a Markov kernel `η` have density
`f x` with respect to `ν` at each observation `x`. If, at every observation `x`, prior times
likelihood is `ν`-almost everywhere a multiple `q x` of `f x`, then `η` is the posterior `κ†μ`
for almost every observation under the marginal law `κ ∘ₘ μ`. -/
theorem ae_eq_posterior_of_mul_eq_mul {η : Kernel X Ω} [IsMarkovKernel η]
    {ν : Measure Ω} {ρ : Measure X} [SFinite ρ]
    {p : Ω → ℝ≥0∞} {L : Ω → X → ℝ≥0∞} {f : X → Ω → ℝ≥0∞} {q : X → ℝ≥0∞}
    (hp : Measurable p) (hL : Measurable (Function.uncurry L)) (hf : ∀ x, Measurable (f x))
    (hμ : μ = ν.withDensity p) (hκ : ∀ θ, κ θ = ρ.withDensity (L θ))
    (hη : ∀ x, η x = ν.withDensity (f x)) (h : ∀ x, ∀ᵐ θ ∂ν, p θ * L θ x = q x * f x θ) :
    η =ᵐ[κ ∘ₘ μ] κ†μ := by
  filter_upwards [posterior_ae_eq_smul_withDensity hL hκ] with x ⟨hpos, hfin, hx⟩
  -- Prior times likelihood of `x` is `q x • η x`, so `q x` is the evidence of `x`.
  have hLx : Measurable (L · x) := hL.comp measurable_prodMk_right
  have hjoint : μ.withDensity (L · x) = q x • η x := by
    rw [hμ, ← withDensity_mul _ hp hLx, hη, ← withDensity_smul _ (hf x)]
    exact withDensity_congr_ae (h x)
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
