/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.RadonNikodym

import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.Probability.Kernel.Composition.LebesgueDecomposition
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# The conditional chain rule for relative entropy

Mathlib's chain rule `InformationTheory.klDiv_compProd_eq_add` writes the relative entropy of two
composition-products as
`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`,
leaving the conditional term as the relative entropy of two measures on the product. This file
identifies that term with the average of the relative entropies of the kernels,
`klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ`, which gives the conditional chain rule
`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ`.

The obstruction is measurability of `a ↦ klDiv (κ a) (η a)`. When the target `β` is countably
generated (or the source `α` is countable), Mathlib's kernel Radon–Nikodym derivative
`ProbabilityTheory.Kernel.rnDeriv κ η` is jointly measurable and is a version of each
`∂(κ a)/∂(η a)`, and the set of `a` with `κ a ≪ η a` is measurable. Writing `klDiv` as the
integral of `klFun` of that derivative gives the measurability. The identification of the
conditional term holds for finite kernels, since the mass corrections built into `klDiv` are
carried along by `klFun`; the chain rule itself inherits the Markov-kernel hypothesis of
Mathlib's `InformationTheory.klDiv_compProd_eq_add`.

Disintegrating a finite measure on `α × Ω` with standard Borel `Ω` along its first marginal gives
the form used for laws of pairs: the relative entropy of `ρ` against `σ` is that of their first
marginals plus the averaged relative entropy of their conditional laws, and, when the first term
is finite, it equals that term exactly when the conditional laws agree almost everywhere. In
entropic optimal transport this is the step that reduces an entropy minimization over laws of
paths, or of triples, to one over their endpoint couplings.

Against a reference measure `μ ⊗ₘ η` with `η` a Markov kernel, the chain rule needs no hypothesis on
the measurable spaces: the relative entropy of a finite measure `ρ` on `α × β` is that of its first
marginal against `μ` plus its relative entropy against `ρ.fst ⊗ₘ η`. This is the Pythagorean
identity for the relative-entropy projection of `μ ⊗ₘ η` onto the measures with first marginal
`ρ.fst`, which is `ρ.fst ⊗ₘ η` when `ρ.fst ≪ μ`. When `β` is countably generated
(or `α` is countable) and `ρ = ρ.fst ⊗ₘ κ` for a finite kernel `κ`, the second term is the average
`∫⁻ a, klDiv (κ a) (η a) ∂ρ.fst` by `TauCeti.klDiv_compProd_right`; in general it is left as a
relative entropy on the product. For a constant kernel the reference measure is a product
`μ.prod μ'` with `μ'` a probability measure. Such products arise, for instance, as a posterior law
times independent copies of a proposal law in importance-weighted variational inference, on latent
spaces that need not be standard Borel.

Relative entropy also tensorizes: for finite measures with `μ₂ univ = ν₂ univ`,
`klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = μ₂ univ * klDiv μ₁ ν₁ + μ₁ univ * klDiv μ₂ ν₂`.
For probability second factors the first coefficient is one. These identities need no
hypothesis on the measurable spaces.

## Main statements

* `ProbabilityTheory.Kernel.measurable_klDiv`: `a ↦ klDiv (κ a) (η a)` is measurable for finite
  kernels into a countably generated space.
* `TauCeti.klDiv_compProd_right`: `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ`.
* `TauCeti.klDiv_compProd_comap`: when both kernels read their input through the same map `f`,
  `klDiv (ρ ⊗ₘ κ.comap f) (ρ ⊗ₘ η.comap f) = klDiv (ρ.map f ⊗ₘ κ) (ρ.map f ⊗ₘ η)`.
* `TauCeti.klDiv_compProd_eq_add_lintegral`: the conditional chain rule
  `klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ`.
* `TauCeti.klDiv_compProd_eq_klDiv_iff`: when `klDiv μ ν` is finite, the chain rule loses nothing
  exactly when `κ a = η a` for `μ`-almost every `a`.
* `MeasureTheory.Measure.lintegral_klDiv_eq_lintegral_klDiv_comp_add`: the compensation identity
  `∫⁻ a, klDiv (κ a) ν ∂μ = ∫⁻ a, klDiv (κ a) (κ ∘ₘ μ) ∂μ + klDiv (κ ∘ₘ μ) ν` for a probability
  measure `μ`, and `MeasureTheory.Measure.klDiv_comp_le_lintegral`: the relative entropy of a
  mixture `κ ∘ₘ μ` against a fixed finite measure is at most the average of those of its components.
* `TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel` and `TauCeti.klDiv_eq_klDiv_fst_iff`: the
  same two statements for finite measures on `α × Ω`, through their conditional kernels.
* `TauCeti.klDiv_compProd_prodMkLeft_eq_add`: if `rev` is the conditional law of `g` given `b`
  under `ρ ⊗ₘ post`, where `ρ` is the law of `(a, b)`, then for every Markov kernel `κ`,
  `klDiv (ρ ⊗ₘ post) (ρ ⊗ₘ Kernel.prodMkLeft _ κ)` is `klDiv (ρ.snd ⊗ₘ rev) (ρ.snd ⊗ₘ κ)` plus
  the same divergence with `κ = rev`, which does not depend on `κ`.
* `TauCeti.klDiv_eq_klDiv_fst_add_klDiv_compProd`: the chain rule against a composition-product,
  `klDiv ρ (μ ⊗ₘ η) = klDiv ρ.fst μ + klDiv ρ (ρ.fst ⊗ₘ η)`, on arbitrary measurable spaces.
* `TauCeti.klDiv_eq_klDiv_fst_add_klDiv_prod`: its form for a product reference measure,
  `klDiv ρ (μ.prod μ') = klDiv ρ.fst μ + klDiv ρ (ρ.fst.prod μ')`.
* `TauCeti.klDiv_prod_prod_eq_add` and `TauCeti.klDiv_prod_prod`: tensorization of relative
  entropy over products.
* `MeasureTheory.Measure.klDiv_smul_left_of_measure_univ_eq`: for finite measures of the same mass,
  `klDiv (c • μ) ν = c * klDiv μ ν + ENNReal.ofReal (klFun c) * μ univ`.

## Implementation notes

The computation of `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)` follows Mathlib's proof of
`InformationTheory.klDiv_compProd_left`, with
`MeasureTheory.Measure.lintegral_comp_rnDeriv_compProd_right` for the integral of a function of the
density.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Theorem 2.5.3, for the chain rule for relative entropy.
* C. Léonard, *A survey of the Schrödinger problem and some of its connections with optimal
  transport*, Discrete Contin. Dyn. Syst. 34 (2014), for the disintegration of relative entropy
  along the endpoint marginal, which reduces the dynamic Schrödinger problem to the static one.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {κ η : Kernel α β}
  [MeasurableSpace.CountableOrCountablyGenerated α β] [IsFiniteKernel κ] [IsFiniteKernel η]

/-- Where `κ a ≪ η a`, the relative entropy of `κ a` against `η a` is the integral of `klFun` of
the jointly measurable kernel Radon–Nikodym derivative `κ.rnDeriv η`. -/
theorem klDiv_eq_lintegral_klFun_of_ac {a : α} (h : κ a ≪ η a) :
    klDiv (κ a) (η a) = ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂η a := by
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h]
  refine lintegral_congr_ae ?_
  filter_upwards [rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
  rw [hb]

variable (κ η) in
/-- The relative entropy `a ↦ klDiv (κ a) (η a)` of two finite kernels is measurable when the
target is countably generated or the source is countable. -/
@[fun_prop]
theorem measurable_klDiv : Measurable fun a ↦ klDiv (κ a) (η a) := by
  classical
  have h : (fun a ↦ klDiv (κ a) (η a)) = fun a ↦
      if κ a ≪ η a then ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂η a else ∞ := by
    ext a
    split_ifs with ha
    · exact klDiv_eq_lintegral_klFun_of_ac ha
    · exact klDiv_of_not_ac ha
  rw [h]
  refine Measurable.ite (measurableSet_absolutelyContinuous κ η) ?_ measurable_const
  exact Measurable.lintegral_kernel_prod_right
    (measurable_klFun.comp (measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal

end ProbabilityTheory.Kernel

namespace TauCeti

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ ν : Measure α}
  {κ η : Kernel α β}

/-- **Chain rule** against a composition-product: for a finite measure `ρ` on `α × β`, a finite
measure `μ` on `α` and a Markov kernel `η` from `α` to `β`,
`klDiv ρ (μ ⊗ₘ η) = klDiv ρ.fst μ + klDiv ρ (ρ.fst ⊗ₘ η)`. Unlike
`TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel`, this holds on arbitrary measurable spaces.
It is the Pythagorean identity `TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw` for the first
projection: when `ρ.fst ≪ μ`, fitting the first marginal of `μ ⊗ₘ η` to `ρ.fst` gives
`ρ.fst ⊗ₘ η`. -/
theorem klDiv_eq_klDiv_fst_add_klDiv_compProd {ρ : Measure (α × β)} [IsFiniteMeasure ρ]
    [IsFiniteMeasure μ] [IsMarkovKernel η] :
    klDiv ρ (μ ⊗ₘ η) = klDiv ρ.fst μ + klDiv ρ (ρ.fst ⊗ₘ η) := by
  -- This is the Pythagorean identity for the projection of `μ ⊗ₘ η` onto the first marginal of `ρ`.
  rw [klDiv_eq_klDiv_map_add_klDiv_fitLaw measurable_fst rfl, Measure.fitLaw_def, ← Measure.fst,
    ← Measure.fst, Measure.fst_compProd]
  by_cases h : ρ.fst ≪ μ
  · rw [← Measure.withDensity_compProd (Measure.measurable_rnDeriv _ _),
      Measure.withDensity_rnDeriv_eq _ _ h]
  · simp [klDiv_of_not_ac h]

section CompProd

variable [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- The relative entropy of two composition-products with the same first marginal is the
average of the relative entropies of the two kernels. -/
theorem klDiv_compProd_right [IsFiniteMeasure μ] [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  by_cases h : ∀ᵐ a ∂μ, κ a ≪ η a
  · rw [klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_compProd_right_iff.2 h)]
    rw [Measure.lintegral_comp_rnDeriv_compProd_right
      (g := fun x ↦ ENNReal.ofReal (klFun x.toReal)) (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with a ha
    rw [klDiv_eq_lintegral_klFun_of_ac ha]
  · -- Both sides are infinite: the kernels fail to be absolutely continuous on a set of
    -- positive `μ`-measure, where the integrand is `∞`.
    rw [klDiv_of_not_ac (mt Measure.absolutelyContinuous_compProd_right_iff.1 h), eq_comm]
    exact lintegral_eq_top_of_measure_eq_top_ne_zero (Kernel.measurable_klDiv κ η).aemeasurable
      fun h0 ↦ h (ae_iff.2 (measure_mono_null (fun a ha ↦ klDiv_of_not_ac ha) h0))

/-- The relative entropy of two composition-products whose kernels read their input through the
same measurable map `f` is computed on the image of the base measure under `f`. -/
theorem klDiv_compProd_comap {γ : Type*} {mγ : MeasurableSpace γ}
    [MeasurableSpace.CountableOrCountablyGenerated γ β] {ρ : Measure γ} [IsFiniteMeasure ρ]
    [IsFiniteKernel κ] [IsFiniteKernel η] {f : γ → α} (hf : Measurable f) :
    klDiv (ρ ⊗ₘ κ.comap f hf) (ρ ⊗ₘ η.comap f hf) = klDiv (ρ.map f ⊗ₘ κ) (ρ.map f ⊗ₘ η) := by
  rw [klDiv_compProd_right, klDiv_compProd_right,
    lintegral_map (Kernel.measurable_klDiv κ η) hf]
  simp only [Kernel.comap_apply]

/-- **Chain rule** for relative entropy, with the conditional term written as the average of the
relative entropies of the two kernels:
`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ`. -/
theorem klDiv_compProd_eq_add_lintegral [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ]
    [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_right]

/-- When `klDiv μ ν` is finite, the relative entropy of `μ ⊗ₘ κ` against `ν ⊗ₘ η` reduces to
`klDiv μ ν` exactly when the kernels agree `μ`-almost everywhere. -/
theorem klDiv_compProd_eq_klDiv_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ]
    [IsMarkovKernel η] (h : klDiv μ ν ≠ ∞) :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν ↔ ∀ᵐ a ∂μ, κ a = η a := by
  rw [klDiv_compProd_eq_add_lintegral]
  nth_rw 2 [← add_zero (klDiv μ ν)]
  rw [ENNReal.add_right_inj h, lintegral_eq_zero_iff (Kernel.measurable_klDiv κ η)]
  simp only [Filter.EventuallyEq, Pi.zero_apply, klDiv_eq_zero_iff]

end CompProd

section CondKernel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [Nonempty Ω]
  {ρ σ : Measure (α × Ω)} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]

/-- **Disintegration of relative entropy**: for finite measures on `α × Ω` with `Ω` standard
Borel, the relative entropy is that of the first marginals plus the averaged relative entropy of
the conditional laws. -/
theorem klDiv_eq_klDiv_fst_add_lintegral_condKernel :
    klDiv ρ σ = klDiv ρ.fst σ.fst + ∫⁻ a, klDiv (ρ.condKernel a) (σ.condKernel a) ∂ρ.fst := by
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel, ← σ.disintegrate σ.condKernel]
  exact klDiv_compProd_eq_add_lintegral

/-- When the first marginals have finite relative entropy, the relative entropy of finite
measures on `α × Ω` equals that of their first marginals exactly when their conditional laws
agree almost everywhere. -/
theorem klDiv_eq_klDiv_fst_iff (h : klDiv ρ.fst σ.fst ≠ ∞) :
    klDiv ρ σ = klDiv ρ.fst σ.fst ↔ ∀ᵐ a ∂ρ.fst, ρ.condKernel a = σ.condKernel a := by
  have key := klDiv_compProd_eq_klDiv_iff (κ := ρ.condKernel) (η := σ.condKernel) h
  rwa [ρ.disintegrate ρ.condKernel, σ.disintegrate σ.condKernel] at key

variable {γ : Type*} {mγ : MeasurableSpace γ}

/-- **The posterior-conditioned chain rule.** Let `ρ` be the law of a pair `(a, b)`, let `post`
be a kernel drawing `g` given `(a, b)`, and let `rev` be the conditional law of `g` given `b`
alone under `ρ ⊗ₘ post`. Then, for every Markov kernel `κ` from `b` to `g`, the relative
entropy of `ρ ⊗ₘ post` against the law in which `g` is drawn from `κ b` exceeds the relative
entropy of the reverse step, `klDiv (ρ.snd ⊗ₘ rev) (ρ.snd ⊗ₘ κ)`, by a term that does not
depend on `κ`: the conditional mutual information of `a` and `g` given `b`, which is the case
`κ = rev`. -/
theorem klDiv_compProd_prodMkLeft_eq_add (ρ : Measure (Ω × α)) [IsFiniteMeasure ρ]
    (post : Kernel (Ω × α) γ) [IsFiniteKernel post] (rev κ : Kernel α γ) [IsMarkovKernel rev]
    [IsMarkovKernel κ] (hrev : (ρ ⊗ₘ post).map (fun p ↦ (p.1.2, p.2)) = ρ.snd ⊗ₘ rev) :
    klDiv (ρ ⊗ₘ post) (ρ ⊗ₘ Kernel.prodMkLeft Ω κ) =
      klDiv (ρ.snd ⊗ₘ rev) (ρ.snd ⊗ₘ κ) + klDiv (ρ ⊗ₘ post) (ρ ⊗ₘ Kernel.prodMkLeft Ω rev) := by
  -- Reorder the coordinates as `((b, g), a)` and disintegrate over `(b, g)`.
  set e := (MeasurableEquiv.prodAssoc (α := Ω) (β := α) (γ := γ)).trans MeasurableEquiv.prodComm
  have hρ : (ρ.snd ⊗ₘ (ρ.map Prod.swap).condKernel).map Prod.swap = ρ := by
    rw [← Measure.fst_map_swap, Measure.disintegrate, Measure.map_map measurable_swap
      measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  generalize hXe : (ρ ⊗ₘ post).map e = X
  have : IsFiniteMeasure X := by rw [← hXe]; infer_instance
  have hX : X.fst = ρ.snd ⊗ₘ rev := by
    -- `Prod.fst ∘ e` sends `((a, b), g)` to `(b, g)`. Mathlib has no apply lemmas for
    -- `MeasurableEquiv.prodAssoc` and `MeasurableEquiv.prodComm`, so unfold them.
    have he : Prod.fst ∘ e = fun p ↦ (p.1.2, p.2) := by
      funext p
      simp [e, MeasurableEquiv.prodAssoc, MeasurableEquiv.prodComm]
    rw [← hXe, Measure.fst, Measure.map_map measurable_fst e.measurable, he, hrev]
  have key : ∀ (η : Kernel α γ) [IsMarkovKernel η],
      klDiv (ρ ⊗ₘ post) (ρ ⊗ₘ Kernel.prodMkLeft Ω η) =
        klDiv (ρ.snd ⊗ₘ rev) (ρ.snd ⊗ₘ η) +
          klDiv X (X.fst ⊗ₘ Kernel.prodMkRight γ (ρ.map Prod.swap).condKernel) := by
    intro η _
    -- Given `b`, `a` is drawn from a conditional kernel `c b` and `g` from `η b`, in either order.
    rw [← Measure.klDiv_map_measurableEquiv _ _ e]
    conv_lhs => enter [2, 2, 1]; rw [← hρ]
    rw [Measure.map_map_swap_compProd_prodMkLeft, hXe]
    rw [klDiv_eq_klDiv_fst_add_klDiv_compProd, hX]
  rw [key κ, key rev, klDiv_self, zero_add]

end CondKernel

section Prod

variable {μ' ν' : Measure β}

/-- Taking the product with a common finite measure on the right scales relative entropy by the
mass of that measure. -/
@[simp]
theorem _root_.MeasureTheory.Measure.klDiv_prod_left [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ρ : Measure β) [IsFiniteMeasure ρ] : klDiv (μ.prod ρ) (ν.prod ρ) = ρ univ * klDiv μ ν := by
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · simp
  -- Write `ρ` as a multiple of a probability measure, for which this is Mathlib's
  -- `klDiv_compProd_left` with a constant kernel.
  obtain ⟨c, ρ₁, _, rfl⟩ : ∃ (c : ℝ≥0) (ρ₁ : Measure β), IsProbabilityMeasure ρ₁ ∧ ρ = c • ρ₁ :=
    ⟨(ρ univ).toNNReal, (ρ univ)⁻¹ • ρ, inferInstance, by
      rw [← smul_assoc, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (measure_ne_top ρ univ),
        ENNReal.mul_inv_cancel (NeZero.ne (ρ univ)) (measure_ne_top ρ univ), one_smul]⟩
  rw [Measure.prod_smul_right, Measure.prod_smul_right, klDiv_smul_same, ← Measure.compProd_const,
    ← Measure.compProd_const, klDiv_compProd_left]
  simp

/-- Taking the product with a common finite measure on the left scales relative entropy by the
mass of that measure. -/
@[simp]
theorem _root_.MeasureTheory.Measure.klDiv_prod_right (ρ : Measure α) [IsFiniteMeasure ρ]
    [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] :
    klDiv (ρ.prod μ') (ρ.prod ν') = ρ univ * klDiv μ' ν' := by
  rw [← Measure.klDiv_prod_left (μ := μ') (ν := ν') ρ]
  -- Swapping the factors is a measurable involution, so data processing applies both ways.
  refine le_antisymm ?_ ?_
  · simpa [Measure.prod_swap] using klDiv_map_le (μ'.prod ρ) (ν'.prod ρ) measurable_swap
  · simpa [Measure.prod_swap] using klDiv_map_le (ρ.prod μ') (ρ.prod ν') measurable_swap

/-- **Chain rule** against a product reference measure: for a finite measure `ρ` on `α × β`, a
finite measure `μ` on `α` and a probability measure `μ'` on `β`,
`klDiv ρ (μ.prod μ') = klDiv ρ.fst μ + klDiv ρ (ρ.fst.prod μ')`. This is
`TauCeti.klDiv_eq_klDiv_fst_add_klDiv_compProd` for a constant kernel. -/
theorem klDiv_eq_klDiv_fst_add_klDiv_prod {ρ : Measure (α × β)} [IsFiniteMeasure ρ]
    [IsFiniteMeasure μ] [IsProbabilityMeasure μ'] :
    klDiv ρ (μ.prod μ') = klDiv ρ.fst μ + klDiv ρ (ρ.fst.prod μ') := by
  simpa only [Measure.compProd_const] using
    klDiv_eq_klDiv_fst_add_klDiv_compProd (ρ := ρ) (μ := μ) (η := Kernel.const α μ')

/-- **Compensation identity** for relative entropy. Let `κ` be a finite kernel and `μ` a probability
measure on its source. The average over `μ` of the relative entropies of the components `κ a` from
a finite measure `ν` is their average relative entropy from the mixture `κ ∘ₘ μ`, plus the relative
entropy of the mixture from `ν`. Both sides may be infinite. In particular the mixture is the
reference measure with the least average. -/
theorem _root_.MeasureTheory.Measure.lintegral_klDiv_eq_lintegral_klDiv_comp_add
    [MeasurableSpace.CountableOrCountablyGenerated α β] [IsProbabilityMeasure μ] [IsFiniteKernel κ]
    (ν : Measure β) [IsFiniteMeasure ν] :
    ∫⁻ a, klDiv (κ a) ν ∂μ = ∫⁻ a, klDiv (κ a) (κ ∘ₘ μ) ∂μ + klDiv (κ ∘ₘ μ) ν := by
  -- The average is a divergence from a product; the chain rule splits off its marginal on `β`.
  have key (ξ : Measure β) [IsFiniteMeasure ξ] :
      ∫⁻ a, klDiv (κ a) ξ ∂μ = klDiv ((μ ⊗ₘ κ).map Prod.swap) (ξ.prod μ) := by
    calc ∫⁻ a, klDiv (κ a) ξ ∂μ = klDiv (μ ⊗ₘ κ) (μ.prod ξ) := by
          rw [← Measure.compProd_const, klDiv_compProd_right]
          simp only [Kernel.const_apply]
      _ = klDiv ((μ ⊗ₘ κ).map Prod.swap) (ξ.prod μ) := by
          rw [← Measure.prod_swap (μ := μ) (ν := ξ)]
          simpa only [MeasurableEquiv.coe_prodComm] using
            (Measure.klDiv_map_measurableEquiv (μ ⊗ₘ κ) (μ.prod ξ) MeasurableEquiv.prodComm).symm
  rw [key ν, key (κ ∘ₘ μ), klDiv_eq_klDiv_fst_add_klDiv_prod, Measure.fst_map_swap,
    Measure.snd_compProd, add_comm]

/-- **Convexity of relative entropy along a mixture.** The relative entropy of the mixture
`κ ∘ₘ μ` against a fixed finite measure `ν` is at most the average of the relative entropies of
its components `κ a`. -/
theorem _root_.MeasureTheory.Measure.klDiv_comp_le_lintegral
    [MeasurableSpace.CountableOrCountablyGenerated α β] [IsProbabilityMeasure μ] [IsFiniteKernel κ]
    (ν : Measure β) [IsFiniteMeasure ν] :
    klDiv (κ ∘ₘ μ) ν ≤ ∫⁻ a, klDiv (κ a) ν ∂μ := by
  rw [ν.lintegral_klDiv_eq_lintegral_klDiv_comp_add (μ := μ) (κ := κ)]
  exact le_add_self

/-- **Tensorization** of relative entropy for finite measures whose second factors have the
same mass. The common mass scales the relative entropy of the first factors. -/
theorem klDiv_prod_prod_eq_add [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ']
    [IsFiniteMeasure ν'] (hmass : μ' univ = ν' univ) :
    klDiv (μ.prod μ') (ν.prod ν') = μ' univ * klDiv μ ν + μ univ * klDiv μ' ν' := by
  rcases eq_zero_or_neZero μ' with rfl | hμ'
  · have hν' : ν' = 0 := by simpa using hmass.symm
    simp [hν']
  have : NeZero ν' := ⟨fun h ↦ (NeZero.ne μ') (by simpa [h] using hmass)⟩
  -- Normalize both second factors by their common mass, then use the Markov chain rule.
  let μ₀ := (μ' univ)⁻¹ • μ'
  let ν₀ := (ν' univ)⁻¹ • ν'
  have hμ : μ' = (μ' univ).toNNReal • μ₀ := by
    simp [μ₀, ← smul_assoc, ENNReal.smul_def, ENNReal.coe_toNNReal,
      ENNReal.mul_inv_cancel (NeZero.ne (μ' univ)) (measure_ne_top μ' univ)]
  have hν : ν' = (μ' univ).toNNReal • ν₀ := by
    rw [hmass]
    simp [ν₀, ← smul_assoc, ENNReal.smul_def, ENNReal.coe_toNNReal,
      ENNReal.mul_inv_cancel (NeZero.ne (ν' univ)) (measure_ne_top ν' univ)]
  have hchain : klDiv (μ.prod μ₀) (ν.prod ν₀) =
      klDiv μ ν + μ univ * klDiv μ₀ ν₀ := by
    rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_eq_add,
      Measure.compProd_const, Measure.compProd_const, Measure.klDiv_prod_right]
  rw [hμ, hν, Measure.prod_smul_right, Measure.prod_smul_right (μ := ν),
    klDiv_smul_same, hchain, klDiv_smul_same]
  simp [mul_add, mul_left_comm]

/-- Scaling of the first argument of relative entropy, for finite measures of the same mass.
The second term is the relative entropy between measures of masses `c * μ univ` and `μ univ` on a
one-point space. -/
theorem _root_.MeasureTheory.Measure.klDiv_smul_left_of_measure_univ_eq (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ univ = ν univ) (c : ℝ≥0) :
    klDiv (c • μ) ν = c * klDiv μ ν + ENNReal.ofReal (klFun c) * μ univ := by
  -- Write `c • μ` and `ν` as products with measures on a one-point space.
  have key := klDiv_prod_prod_eq_add (μ := c • Measure.dirac ())
    (ν := Measure.dirac ()) hmass
  have hdirac : klDiv (c • Measure.dirac ()) (Measure.dirac ()) =
      ENNReal.ofReal (klFun c) := by
    rw [klDiv_eq_lintegral_klFun_of_ac (Measure.AbsolutelyContinuous.rfl.smul_left c),
      lintegral_congr_ae (g := fun _ ↦ ENNReal.ofReal (klFun c))]
    · simp
    filter_upwards [Measure.rnDeriv_smul_left (Measure.dirac ())
      (Measure.dirac ()) c, Measure.rnDeriv_self (Measure.dirac ())] with x hx hx'
    rw [hx, Pi.smul_apply, hx', ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_toReal]
  have he (ρ : Measure α) [IsFiniteMeasure ρ] : (Measure.dirac ()).prod ρ =
      ρ.map MeasurableEquiv.punitProd.symm := Measure.dirac_prod _
  rw [Measure.prod_smul_left, he, he,
    ← Measure.map_smul c MeasurableEquiv.punitProd.symm.measurable.aemeasurable,
    Measure.klDiv_map_measurableEquiv, hdirac] at key
  simpa [add_comm, mul_comm] using key

/-- **Tensorization** with probability first law and probability second factors; the first
reference measure may be any finite measure:
`klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν'`. -/
theorem klDiv_prod_prod [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν'] : klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν' := by
  rw [klDiv_prod_prod_eq_add (by simp), measure_univ, measure_univ, one_mul, one_mul]

end Prod

end TauCeti
