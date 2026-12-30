/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Randomizing probability measures and kernels by uniform variables

A probability measure on a standard Borel space is the law of a measurable function of a single
uniform variable, and the function can be chosen to depend measurably on the measure. Packaging
that choice once gives a **coding map**

```text
unitIntervalCoding α : ProbabilityMeasure α → I → α
```

which is jointly measurable and satisfies `volume.map (unitIntervalCoding α P) = P` for every `P`.
Feeding it independent uniform variables therefore realizes any product `P^{⊗ι}` as the law of a
coordinatewise transform of uniform noise, which is `map_infinitePi_volume_unitIntervalCoding`.

This is the "isolation of randomness" step: a random probability measure `ν` and an independent
uniform sequence `ϑ` together generate a sample from `ν`, with all the randomness of the sample
carried by `ϑ`. It is what turns a conditional-distribution statement into a *functional*
representation.

The conditional form starts from a Markov kernel `κ : Kernel β α`. Mathlib provides a jointly
measurable realization `f : β → I → α` of each conditional law `κ b`; this file proves that the
skew map `(b, u) ↦ (b, f b u)` sends `μ.prod volume` to the composition-product `μ ⊗ₘ κ`.
Applying this to the conditional kernel of a joint law gives a functional representation of the
pair by its first coordinate and a fresh independent uniform variable. This is the conditional
randomization step used when a probabilistic representation is converted into latent variables.

## Main definitions

* `TauCeti.Probability.unitIntervalCoding` — the coding map above.

## Main results

* `TauCeti.Probability.map_volume_unitIntervalCoding` — the coding map transports the uniform law
  on `I` to its parameter.
* `TauCeti.Probability.map_infinitePi_volume_unitIntervalCoding` — applying it coordinatewise to
  i.i.d. uniform noise produces the `ι`-fold power of the parameter for an arbitrary index type.
* `TauCeti.Probability.exists_kernel_of_ae_condExpKernel` — parametrizes conditional laws given
  an arbitrary sub-σ-algebra by a Markov kernel on the unit interval.
* `TauCeti.Probability.exists_coding_of_ae_condExpKernel` — samples those conditional laws using
  a second independent uniform variable.
* `TauCeti.Probability.exists_measurable_map_prod_volume_eq_compProd` — a Markov kernel and
  a base measure are jointly realized from the base point and independent uniform noise.
* `TauCeti.Probability.exists_measurable_map_prod_volume_eq` — every finite joint law has
  such a conditional functional representation.
* `TauCeti.Probability.exists_measurable_map_prod_volume_eq_map_prodMk` — the random-variable form,
  using fresh uniform noise on the original probability space.
* `TauCeti.Probability.measurable_pi_uncurry_prod` — coordinatewise coding of a parameter and a
  family of noises is jointly measurable.
* `TauCeti.Probability.map_prod_infinitePi_eq_of_ae_map_eq` — coordinatewise realizations fed by
  independent noises have a joint law determined by their almost-everywhere fibre laws.
* `TauCeti.Probability.ae_map_eq_of_map_prod_eq` — conversely, realizations with the same joint
  law with the base point have almost everywhere equal fibre laws.

## Implementation

Mathlib's `ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval` supplies the coding for
an arbitrary Markov kernel into a standard Borel space; the content here is applying it to the
tautological kernel, so that the parameter space is the space of probability measures itself and no
further choice has to be threaded through downstream statements. `unitIntervalCoding` is therefore
a choice: it has no properties beyond the two recorded below, and consumers should use those rather
than unfold it. The conditional results apply Mathlib's general kernel realization to an arbitrary
Markov kernel, identify the resulting skew-product law by the product-measure integral formula,
and use Mathlib's `Measure.condKernel` disintegration for the joint-law forms.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Lemma 4.22.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Theorem 8.5, for disintegration.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti

namespace Probability

variable {α : Type*} [MeasurableSpace α]

variable (α)

/-- **The coding map of a standard Borel space.** A jointly measurable
`ProbabilityMeasure α → I → α` transporting the uniform law on the unit interval to its parameter,
`map_volume_unitIntervalCoding`.

This is a choice among the maps with that property; the two lemmas below are its entire
specification. -/
def unitIntervalCoding [StandardBorelSpace α] [Nonempty α] : ProbabilityMeasure α → I → α :=
  (Kernel.exists_measurable_map_eq_unitInterval (samplingKernel α)).choose

variable [StandardBorelSpace α] [Nonempty α]

/-- The coding map is jointly measurable in the parameter and the uniform variable. -/
@[fun_prop]
theorem measurable_uncurry_unitIntervalCoding :
    Measurable (Function.uncurry (unitIntervalCoding α)) :=
  (Kernel.exists_measurable_map_eq_unitInterval (samplingKernel α)).choose_spec.1

variable {α}

/-- The coding map is measurable in the uniform variable, for each fixed parameter. -/
@[fun_prop]
theorem measurable_unitIntervalCoding (P : ProbabilityMeasure α) :
    Measurable (unitIntervalCoding α P) :=
  (measurable_uncurry_unitIntervalCoding α).of_uncurry_left

/-- **The defining property of the coding map:** it transports the uniform law on `I` to its
parameter. -/
@[simp]
theorem map_volume_unitIntervalCoding (P : ProbabilityMeasure α) :
    (volume : Measure I).map (unitIntervalCoding α P) = (P : Measure α) :=
  calc
    (volume : Measure I).map (unitIntervalCoding α P) = samplingKernel α P :=
      (Kernel.exists_measurable_map_eq_unitInterval (samplingKernel α)).choose_spec.2 P
    _ = (P : Measure α) := samplingKernel_apply P

/-- The coordinatewise coding of an `ι`-indexed uniform family is measurable. -/
theorem measurable_pi_unitIntervalCoding {ι : Type*} (P : ProbabilityMeasure α) :
    Measurable fun u : ι → I => fun i => unitIntervalCoding α P (u i) :=
  Measurable.of_eval fun i =>
    (measurable_unitIntervalCoding P).comp (measurable_pi_apply i)

/-- **Coding a product law by i.i.d. uniform noise.** Applying the coding map coordinatewise to an
i.i.d. uniform family produces the `ι`-fold power of the parameter, for an arbitrary index type. -/
@[simp]
theorem map_infinitePi_volume_unitIntervalCoding {ι : Type*} (P : ProbabilityMeasure α) :
    (Measure.infinitePi fun _ : ι => (volume : Measure I)).map
        (fun u i => unitIntervalCoding α P (u i))
      = Measure.infinitePi fun _ : ι => (P : Measure α) := by
  rw [Measure.infinitePi_map_pi (μ := fun _ : ι => (volume : Measure I))
    (f := fun _ : ι => unitIntervalCoding α P) fun _ => measurable_unitIntervalCoding P]
  simp

section Conditional

variable {β : Type*} [MeasurableSpace β]

omit [StandardBorelSpace α] [Nonempty α] in
/-- Pairing the base point with independent noise of law `ρ` and applying a measurable map `f`
gives, at `b`, the image of `ρ` under `f (b, ·)`. -/
theorem _root_.ProbabilityTheory.Kernel.map_id_prod_const_apply
    {ξ : Type*} [MeasurableSpace ξ] (ρ : Measure ξ) [SFinite ρ] (f : β × ξ → α)
    (hf : Measurable f) (b : β) :
    (Kernel.id ×ₖ Kernel.const β ρ).map f b = ρ.map (fun e => f (b, e)) := by
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

omit [StandardBorelSpace α] [Nonempty α] in
/-- Sampling the base point from `μ` before applying the randomized map gives the image
of the product measure under `f`. -/
theorem _root_.ProbabilityTheory.Kernel.map_id_prod_const_comp
    {ξ : Type*} [MeasurableSpace ξ] (μ : Measure β) (ρ : Measure ξ) [SFinite ρ]
    {f : β × ξ → α} (hf : Measurable f) :
    (Kernel.id ×ₖ Kernel.const β ρ).map f ∘ₘ μ = (μ.prod ρ).map f := by
  rw [← Measure.map_comp _ _ hf]
  congr 1
  ext s hs
  rw [Measure.bind_apply hs (Kernel.id ×ₖ Kernel.const β ρ).aemeasurable, Measure.prod_apply hs]
  exact lintegral_congr fun b ↦ Kernel.id_prod_apply' _ b hs

omit [StandardBorelSpace α] [Nonempty α] in
/-- A kernel whose fibres are the laws of a jointly measurable family under an s-finite noise
measure is s-finite. -/
theorem _root_.ProbabilityTheory.Kernel.isSFiniteKernel_of_map_eq
    {ξ : Type*} [MeasurableSpace ξ] (κ : Kernel β α) (ρ : Measure ξ) [SFinite ρ]
    (f : β → ξ → α) (hf : Measurable (Function.uncurry f)) (hmap : ∀ b, ρ.map (f b) = κ b) :
    IsSFiniteKernel κ := by
  have hκ : κ = Kernel.map (Kernel.id ×ₖ Kernel.const β ρ) (Function.uncurry f) := by
    ext1 b
    rw [Kernel.map_id_prod_const_apply ρ _ hf, ← hmap b]
    rfl
  exact hκ ▸ inferInstance

omit [StandardBorelSpace α] [Nonempty α] in
/-- A jointly measurable fibrewise realization of a kernel turns independent noise with law `ρ`
into the corresponding composition-product with any s-finite base measure. -/
theorem _root_.ProbabilityTheory.Kernel.map_prod_eq_compProd_of_map
    {ξ : Type*} [MeasurableSpace ξ]
    {μ : Measure β} [SFinite μ] (κ : Kernel β α)
    (ρ : Measure ξ) [SFinite ρ] (f : β → ξ → α) (hf : Measurable (Function.uncurry f))
    (hmap : ∀ b, ρ.map (f b) = κ b) :
    (μ.prod ρ).map (fun p => (p.1, f p.1 p.2)) = μ ⊗ₘ κ := by
  have := κ.isSFiniteKernel_of_map_eq ρ f hf hmap
  have hF : Measurable (fun p : β × ξ => (p.1, f p.1 p.2)) := by
    fun_prop
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hs.preimage hF), Measure.compProd_apply hs]
  congr with b
  rw [← hmap b, Measure.map_apply hf.of_uncurry_left (measurable_prodMk_left hs)]
  rfl

omit [StandardBorelSpace α] [Nonempty α] in
/-- A measurable update driven by independent noise with law `ρ` realizes the
composition-product of the parameter's law and the update kernel. -/
theorem _root_.ProbabilityTheory.IndepFun.map_prodMk_eq_compProd_of_map
    {Ω ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace ξ]
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → β} {U : Ω → ξ}
    (hindep : IndepFun W U P) (hW : AEMeasurable W P)
    {ρ : Measure ξ} (hlaw : HasLaw U ρ P)
    (κ : Kernel β α) (f : β → ξ → α)
    (hf : Measurable (Function.uncurry f)) (hmap : ∀ w, ρ.map (f w) = κ w) :
    P.map (fun ω => (W ω, f (W ω) (U ω))) = (P.map W) ⊗ₘ κ := by
  have : IsFiniteMeasure ρ := hlaw.isFiniteMeasure_iff.mp inferInstance
  have hpair := hindep.map_prod_eq_prod_map_map hW hlaw.aemeasurable
  rw [hlaw.map_eq] at hpair
  calc
    _ = ((P.map W).prod ρ).map (fun p => (p.1, f p.1 p.2)) := by
      rw [← hpair, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (hW.prodMk hlaw.aemeasurable)]
      rfl
    _ = _ := κ.map_prod_eq_compProd_of_map ρ f hf hmap

omit [StandardBorelSpace α] [Nonempty α] in
/-- **Separate randomizations realize a product kernel.** If `f b` and `g b` realize two kernels
from independent noise variables, then applying them to the two coordinates of the product noise
realizes the product kernel. The base point is retained in the output. -/
theorem _root_.ProbabilityTheory.Kernel.map_prod_prod_eq_compProd_prod_of_map
    {γ ξ ζ : Type*} [MeasurableSpace γ] [MeasurableSpace ξ] [MeasurableSpace ζ]
    (κ : Kernel β α) (η : Kernel β γ)
    {μ : Measure β} [SFinite μ] (ρ₁ : Measure ξ) (ρ₂ : Measure ζ)
    [SFinite ρ₁] [SFinite ρ₂] (f : β → ξ → α) (g : β → ζ → γ)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf_map : ∀ b, ρ₁.map (f b) = κ b) (hg_map : ∀ b, ρ₂.map (g b) = η b) :
    (μ.prod (ρ₁.prod ρ₂)).map
        (fun p => (p.1, f p.1 p.2.1, g p.1 p.2.2)) = μ ⊗ₘ (κ ×ₖ η) := by
  have := κ.isSFiniteKernel_of_map_eq ρ₁ f hf hf_map
  have := η.isSFiniteKernel_of_map_eq ρ₂ g hg hg_map
  let F : β → ξ × ζ → α × γ := fun b u => (f b u.1, g b u.2)
  have hF : Measurable (Function.uncurry F) := by
    fun_prop
  have hF_map (b : β) :
      (ρ₁.prod ρ₂).map (F b) = (κ ×ₖ η) b := by
    rw [Kernel.prod_apply, ← hf_map b, ← hg_map b]
    calc
      (ρ₁.prod ρ₂).map (F b) = (ρ₁.prod ρ₂).map (Prod.map (f b) (g b)) := by
        congr 1
      _ = (ρ₁.map (f b)).prod (ρ₂.map (g b)) :=
        (Measure.map_prod_map ρ₁ ρ₂ hf.of_uncurry_left hg.of_uncurry_left).symm
  exact (κ ×ₖ η).map_prod_eq_compProd_of_map
    (ρ₁.prod ρ₂) F hF hF_map

/-- **Coordinatewise coding is jointly measurable.** Applying jointly measurable maps `f i`
coordinatewise to a parameter and a family of noises is measurable in the parameter and the noises
together. -/
theorem measurable_pi_uncurry_prod {ι : Type*} {ξ γ : ι → Type*} [∀ i, MeasurableSpace (ξ i)]
    [∀ i, MeasurableSpace (γ i)] {f : ∀ i, β → ξ i → γ i}
    (hf : ∀ i, Measurable (Function.uncurry (f i))) :
    Measurable fun p : β × (∀ i, ξ i) => fun i => f i p.1 (p.2 i) :=
  Measurable.of_eval fun i =>
    (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- **Coordinatewise randomizations are determined by their fibre laws.** Feed a countable family
of independent noises, the `i`-th with law `P i`, into jointly measurable realizations `f i b`
of the base point `b`. If, for each `i` and almost every `b`, the realization `g i b` has the same
law as `f i b`, then the two families of realizations have the same joint law with the base point,
although they may differ pathwise. -/
theorem map_prod_infinitePi_eq_of_ae_map_eq {ι : Type*} [Countable ι]
    {ξ γ : ι → Type*} [∀ i, MeasurableSpace (ξ i)] [∀ i, MeasurableSpace (γ i)]
    {μ : Measure β} [SFinite μ] (P : ∀ i, Measure (ξ i)) [∀ i, IsProbabilityMeasure (P i)]
    {f g : ∀ i, β → ξ i → γ i} (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hfg : ∀ i, ∀ᵐ b ∂μ, (P i).map (f i b) = (P i).map (g i b)) :
    (μ.prod (Measure.infinitePi P)).map (fun p => (p.1, fun i => f i p.1 (p.2 i))) =
      (μ.prod (Measure.infinitePi P)).map (fun p => (p.1, fun i => g i p.1 (p.2 i))) := by
  -- Both sides are composition-products of `μ` with the kernels of the coordinatewise
  -- realizations, and these kernels are products of the `μ`-a.e. equal fibre laws.
  have hcode {h : ∀ i, β → ξ i → γ i} (hh : ∀ i, Measurable (Function.uncurry (h i))) :
      Measurable (Function.uncurry fun b (u : ∀ i, ξ i) i => h i b (u i)) :=
    measurable_pi_uncurry_prod hh
  let κ (h : ∀ i, β → ξ i → γ i) (hh : ∀ i, Measurable (Function.uncurry (h i))) :
      Kernel β (∀ i, γ i) :=
    ⟨fun b => (Measure.infinitePi P).map fun u i => h i b (u i),
      TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry (hcode hh)⟩
  have hκ {h : ∀ i, β → ξ i → γ i} (hh : ∀ i, Measurable (Function.uncurry (h i))) :
      IsMarkovKernel (κ h hh) :=
    ⟨fun b => inferInstanceAs
      (IsProbabilityMeasure ((Measure.infinitePi P).map fun u i => h i b (u i)))⟩
  have := hκ hf
  have := hκ hg
  rw [(κ f hf).map_prod_eq_compProd_of_map _ _ (hcode hf) fun _ => rfl,
    (κ g hg).map_prod_eq_compProd_of_map _ _ (hcode hg) fun _ => rfl]
  refine Measure.compProd_congr ?_
  filter_upwards [ae_all_iff.2 hfg] with b hb
  simp only [κ, Kernel.coe_mk]
  rw [Measure.infinitePi_map_pi (μ := P) fun i => (hf i).of_uncurry_left,
    Measure.infinitePi_map_pi (μ := P) fun i => (hg i).of_uncurry_left]
  simp_rw [hb]

/-- **Randomizations with the same joint law have almost everywhere equal fibre laws.** If two
jointly measurable realizations `f b` and `g b` of the base point `b`, fed with the same noise of
law `ρ`, have the same joint law with the base point, then for almost every `b` the realizations
`f b` and `g b` have the same law. This is the converse of
`map_prod_infinitePi_eq_of_ae_map_eq` for a single noise. -/
theorem ae_map_eq_of_map_prod_eq {ξ γ : Type*} [MeasurableSpace ξ] [MeasurableSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated β γ] {μ : Measure β} [IsFiniteMeasure μ]
    (ρ : Measure ξ) [IsFiniteMeasure ρ] {f g : β → ξ → γ} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (hfg : (μ.prod ρ).map (fun p => (p.1, f p.1 p.2)) =
      (μ.prod ρ).map (fun p => (p.1, g p.1 p.2))) :
    ∀ᵐ b ∂μ, ρ.map (f b) = ρ.map (g b) := by
  -- Both joint laws are composition-products of `μ` with the kernels of the fibre laws, which are
  -- therefore `μ`-almost everywhere equal.
  let κ (h : β → ξ → γ) (hh : Measurable (Function.uncurry h)) : Kernel β γ :=
    ⟨fun b => ρ.map (h b), TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hh⟩
  have hκ {h : β → ξ → γ} (hh : Measurable (Function.uncurry h)) : IsFiniteKernel (κ h hh) :=
    ⟨⟨ρ Set.univ, measure_lt_top ρ _, fun b =>
      (Measure.map_apply hh.of_uncurry_left MeasurableSet.univ).le⟩⟩
  have := hκ hf
  have := hκ hg
  rw [(κ f hf).map_prod_eq_compProd_of_map ρ f hf fun _ => rfl,
    (κ g hg).map_prod_eq_compProd_of_map ρ g hg fun _ => rfl] at hfg
  exact Kernel.ae_eq_of_compProd_eq hfg

omit [Nonempty α] in
/-- **Conditional randomization of a Markov kernel.** There is a jointly measurable function of
the kernel parameter and one uniform variable whose skew-product law over any s-finite base
measure is the corresponding composition-product. -/
theorem exists_measurable_map_prod_volume_eq_compProd (κ : Kernel β α)
    [IsMarkovKernel κ] {μ : Measure β} [SFinite μ] :
    ∃ f : β → I → α, Measurable (Function.uncurry f) ∧
      (μ.prod (volume : Measure I)).map (fun p => (p.1, f p.1 p.2)) = μ ⊗ₘ κ := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b⟩⟩
  · -- over an empty parameter space every map is measurable and all measures vanish
    refine ⟨fun b => isEmptyElim b, fun s _ => ?_, Subsingleton.elim _ _⟩
    convert MeasurableSet.empty
    exact Set.eq_empty_of_isEmpty _
  · have : Nonempty α := nonempty_of_isProbabilityMeasure (κ b)
    obtain ⟨f, hf, hmap⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
    exact ⟨f, hf, κ.map_prod_eq_compProd_of_map volume f hf hmap⟩

/-- **Conditional randomization of a joint law.** Every finite measure on `β × α` is obtained by
first drawing its first marginal and then applying a jointly measurable function to that point
and a fresh independent uniform variable. -/
theorem exists_measurable_map_prod_volume_eq (ρ : Measure (β × α))
    [IsFiniteMeasure ρ] :
    ∃ f : β → I → α, Measurable (Function.uncurry f) ∧
      (ρ.fst.prod (volume : Measure I)).map (fun p => (p.1, f p.1 p.2)) = ρ := by
  obtain ⟨f, hf, hcode⟩ :=
    exists_measurable_map_prod_volume_eq_compProd ρ.condKernel (μ := ρ.fst)
  exact ⟨f, hf, hcode.trans (Measure.disintegrate ρ ρ.condKernel)⟩

/-- **Conditional randomization of a pair of random variables.** The joint law of `X` and `Y` is
generated by first drawing the law of `X`, then applying a jointly measurable function of that
value and fresh independent uniform noise. -/
theorem exists_measurable_map_map_prod_volume_eq_map_prodMk
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : Ω → β) (Y : Ω → α) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    ∃ f : β → I → α, Measurable (Function.uncurry f) ∧
      ((μ.map X).prod (volume : Measure I)).map (fun p => (p.1, f p.1 p.2)) =
        μ.map fun ω => (X ω, Y ω) := by
  obtain ⟨f, hf, hcode⟩ :=
    exists_measurable_map_prod_volume_eq_compProd
      (condDistrib Y X μ) (μ := μ.map X)
  refine ⟨f, hf, hcode.trans ?_⟩
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY) hs,
    compProd_map_condDistrib hX hY, Measure.map_apply_of_aemeasurable (hX.prodMk hY) hs]

/-- **Functional representation with fresh independent noise.** A pair `(X, Y)` on a finite
measure space has the same law as `(X, f(X, U))`, where `U` is an independent uniform variable
and `f` is jointly measurable. -/
theorem exists_measurable_map_prod_volume_eq_map_prodMk
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : Ω → β) (Y : Ω → α) (hX : Measurable X) (hY : AEMeasurable Y μ) :
    ∃ f : β → I → α, Measurable (Function.uncurry f) ∧
      (μ.prod (volume : Measure I)).map (fun p => (X p.1, f (X p.1) p.2)) =
        μ.map fun ω => (X ω, Y ω) := by
  obtain ⟨f, hf, hcode⟩ :=
    exists_measurable_map_map_prod_volume_eq_map_prodMk X Y hX.aemeasurable hY
  let F : β × I → β × α := fun p => (p.1, f p.1 p.2)
  let G : Ω × I → β × I := Prod.map X id
  have hF : Measurable F := by fun_prop
  have hG : Measurable G := hX.prodMap measurable_id
  have hprod : (μ.map X).prod (volume : Measure I) =
      (μ.prod (volume : Measure I)).map G := by
    simpa only [G, Measure.map_id] using
      Measure.map_prod_map μ (volume : Measure I) hX measurable_id
  refine ⟨f, hf, ?_⟩
  calc
    (μ.prod (volume : Measure I)).map (fun p => (X p.1, f (X p.1) p.2)) =
        ((μ.prod (volume : Measure I)).map G).map F := by
          rw [Measure.map_map hF hG]
          rfl
    _ = ((μ.map X).prod (volume : Measure I)).map F :=
      congrArg (Measure.map F) hprod.symm
    _ = μ.map fun ω => (X ω, Y ω) := hcode

end Conditional

section ConditionalLaw

variable {β : Type*} [mβ : MeasurableSpace β] [StandardBorelSpace β]
  {ρ : @Measure β mβ} [IsProbabilityMeasure ρ] {P : @Measure β mβ → Prop}
  {m : MeasurableSpace β}

/-- **Conditional laws given a sub-σ-algebra, sampled by a uniform variable.** Drawing the
conditioning variable through the canonical uniform coding presents the conditional laws as a
Markov kernel from the unit interval whose composition with the uniform law is the original law.
Any supplied almost-sure property of the conditional laws holds for almost every component. -/
theorem exists_kernel_of_ae_condExpKernel
    (hP : ∀ᵐ x ∂ρ, P (condExpKernel (mΩ := mβ) ρ m x)) :
    ∃ κ : @Kernel I β _ mβ, IsMarkovKernel κ ∧
      (∀ᵐ u ∂(volume : Measure I), P (κ u)) ∧ κ ∘ₘ (volume : Measure I) = ρ := by
  -- `condExpKernel ρ m` only depends on `m ⊓ mβ`, so reduce to a sub-σ-algebra
  wlog hm : m ≤ mβ generalizing m
  · have key (x : β) :
        condExpKernel (mΩ := mβ) ρ (m ⊓ mβ) x = condExpKernel (mΩ := mβ) ρ m x := by
      have : Nonempty β := nonempty_of_isProbabilityMeasure ρ
      rw [condExpKernel_apply_eq_condDistrib (mΩ := mβ) (μ := ρ) (m := m ⊓ mβ),
        condExpKernel_apply_eq_condDistrib (mΩ := mβ) (μ := ρ) (m := m), inf_assoc, inf_idem]
    exact this (hP.mono fun x hx => by rwa [key]) inf_le_right
  let _ : MeasurableSpace β := mβ
  have : Nonempty β := nonempty_of_isProbabilityMeasure ρ
  let Q : @ProbabilityMeasure β mβ := ⟨ρ, inferInstance⟩
  let f := unitIntervalCoding β Q
  have hf : @Measurable I β _ mβ f := measurable_unitIntervalCoding Q
  have hpres : @MeasurePreserving I β _ mβ f (volume : Measure I) ρ :=
    ⟨hf, map_volume_unitIntervalCoding Q⟩
  let K := condExpKernel (mΩ := mβ) ρ m
  let κ := K.comap f (hf.mono le_rfl hm)
  refine ⟨κ, inferInstance, hpres.quasiMeasurePreserving.ae hP, ?_⟩
  -- Integrating the conditional law uses the trimmed measure; the coding map samples the
  -- ambient law, so pass between them only for sub-σ-algebra-measurable integrands.
  rw [← condExpKernel_comp_trim (μ := ρ) hm]
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs K.aemeasurable]
  simp only [κ, Kernel.comap_apply]
  rw [lintegral_trim hm (K.measurable_coe hs)]
  exact hpres.lintegral_comp ((K.measurable_coe hs).mono hm le_rfl)

/-- **A probability law is sampled by two independent uniform variables**, the first selecting a
conditional law given a sub-σ-algebra and the second sampling from it. The coding is jointly
measurable, and one almost-sure set of first variables works for the supplied property. -/
theorem exists_coding_of_ae_condExpKernel
    (hP : ∀ᵐ x ∂ρ, P (condExpKernel (mΩ := mβ) ρ m x)) :
    ∃ f : I → I → β, @Measurable (I × I) β _ mβ (Function.uncurry f) ∧
      (∀ᵐ u ∂(volume : Measure I),
        P (@Measure.map I β _ mβ (f u) (volume : Measure I))) ∧
      @Measure.map (I × I) β _ mβ (Function.uncurry f)
        ((volume : Measure I).prod volume) = ρ := by
  let _ : MeasurableSpace β := mβ
  have : Nonempty β := nonempty_of_isProbabilityMeasure ρ
  obtain ⟨κ, hκ, hgood, hmix⟩ := exists_kernel_of_ae_condExpKernel hP
  obtain ⟨f, hf, hmap⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  refine ⟨f, hf, ?_, ?_⟩
  · simpa only [hmap] using hgood
  · have hjoint := κ.map_prod_eq_compProd_of_map
      (μ := (volume : Measure I)) volume f hf hmap
    have hsnd := congrArg Measure.snd hjoint
    rw [Measure.snd_compProd, hmix] at hsnd
    have hpair : Measurable (fun p : I × I => (p.1, f p.1 p.2)) :=
      measurable_fst.prodMk hf
    rw [Measure.snd, Measure.map_map measurable_snd hpair] at hsnd
    exact hsnd

end ConditionalLaw

end Probability

end TauCeti
