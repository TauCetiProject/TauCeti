/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.PartitionEntropy.Kernel

/-!
# Conditional partition entropy and kernels

The conditional entropy of a countable label of the second coordinate given the first
coordinate of a joint law `ρ ⊗ₘ κ` is the integral of its entropy under the kernel measures.
On a standard Borel space, the analogous formula for a sub-σ-algebra integrates
the entropy of the label under the conditional-expectation kernel. For the sub-σ-algebra
`f⁻¹𝔅` pulled back by a measurable map `f : X → Y`, the conditional entropy is the integral
against `μ.map f` of the label entropy under the conditional laws `condDistrib id f μ y` of the
points over `y` (`TauCeti.condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib`).
-/

public section

open MeasureTheory ProbabilityTheory Set Function Real
open scoped ENNReal ProbabilityTheory

namespace TauCeti

variable {S X ι : Type*} [mS : MeasurableSpace S] [MeasurableSpace X]
  (ρ : Measure S) [IsFiniteMeasure ρ] (κ : Kernel S X) [IsMarkovKernel κ]

/-- Conditional atom probabilities for a kernel-product law are given by evaluating the kernel
on the atom at the first coordinate. -/
theorem _root_.MeasureTheory.Measure.condAtomProb_comp_snd_ae_eq {a : X → ι} {i : ι}
    (ha : MeasurableSet (a ⁻¹' {i})) :
    condAtomProb (ρ ⊗ₘ κ) (mS.comap Prod.fst) (a ∘ Prod.snd) i =ᵐ[ρ ⊗ₘ κ]
      fun z ↦ (κ z.1).real (a ⁻¹' {i}) := by
  have hκ : Measurable fun s ↦ (κ s).real (a ⁻¹' {i}) := (κ.measurable_coe ha).ennreal_toReal
  have hint : Integrable (fun z : S × X ↦ (κ z.1).real (a ⁻¹' {i})) (ρ ⊗ₘ κ) :=
    .of_bound (hκ.comp measurable_fst).aestronglyMeasurable 1
      (.of_forall fun z ↦ by simp [abs_of_nonneg measureReal_nonneg])
  have hind : Integrable (((a ∘ Prod.snd) ⁻¹' {i}).indicator (1 : S × X → ℝ)) (ρ ⊗ₘ κ) :=
    (integrable_const 1).indicator (measurable_snd ha)
  rw [condAtomProb_def]
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hind
    (fun _ _ _ ↦ hint.integrableOn) ?_
    (hκ.comp (comap_measurable Prod.fst)).aestronglyMeasurable).symm
  -- Over a measurable set of parameters, both sides integrate `(κ s).real (a ⁻¹' {i})`.
  rintro _ ⟨t, ht, rfl⟩ -
  rw [← prod_univ, Measure.setIntegral_compProd ht .univ hint.integrableOn,
    Measure.setIntegral_compProd ht .univ hind.integrableOn]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have h : (fun x ↦ ((a ∘ Prod.snd) ⁻¹' {i}).indicator (1 : S × X → ℝ) (s, x)) =
      (a ⁻¹' {i}).indicator 1 := rfl
  simp [h, integral_indicator_one ha]

/-- Conditional entropy given the parameter in a joint kernel law is the integral of the fiber
entropies. -/
theorem _root_.MeasureTheory.Measure.condExpCountablePartitionEntropy_comp_snd
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {a : X → ι}
    (ha : Measurable a) :
    condExpCountablePartitionEntropy (ρ ⊗ₘ κ) (mS.comap Prod.fst) (a ∘ Prod.snd) =
      ∫⁻ s, countablePartitionEntropy (κ s) a ∂ρ := by
  rw [condExpCountablePartitionEntropy_congr (fun i ↦
    (ρ.condAtomProb_comp_snd_ae_eq κ (ha (measurableSet_singleton i))).symm)]
  calc
    _ = ∫⁻ s, countablePartitionEntropy (κ s) a ∂((ρ ⊗ₘ κ).map Prod.fst) := by
      rw [lintegral_map (κ.measurable_countablePartitionEntropy ha) measurable_fst]
      simp only [countablePartitionEntropy_def]
    _ = _ := by rw [← Measure.fst, Measure.fst_compProd]

section CondExp

variable {X ι : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [Countable ι] {a : X → ι}

/-- The entropy under the conditional law agrees almost everywhere with the sum computed from
conditional probabilities, for a countable label with measurable atoms. -/
theorem ae_countablePartitionEntropy_condExpKernel_eq (hm : m ≤ mX)
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    (fun x ↦ countablePartitionEntropy (condExpKernel μ m x) a) =ᵐ[μ]
      fun x ↦ ∑' i, ENNReal.ofReal (negMulLog (condAtomProb μ m a i x)) := by
  have ha' (i : ι) : (fun x ↦ (condExpKernel μ m x).real (a ⁻¹' {i})) =ᵐ[μ]
      condAtomProb μ m a i := by
    rw [condAtomProb_def]
    exact condExpKernel_ae_eq_condExp hm (ha i)
  filter_upwards [ae_all_iff.2 ha'] with x hx
  rw [countablePartitionEntropy_def]
  exact tsum_congr fun i ↦ by rw [hx i]

/-- The conditional entropy given a sub-σ-algebra is the integral of the label entropy under
its conditional law. -/
theorem condExpCountablePartitionEntropy_eq_lintegral_condExpKernel (hm : m ≤ mX)
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    condExpCountablePartitionEntropy μ m a =
      ∫⁻ x, countablePartitionEntropy (condExpKernel μ m x) a ∂μ := by
  rw [condExpCountablePartitionEntropy_def]
  exact lintegral_congr_ae (ae_countablePartitionEntropy_condExpKernel_eq hm ha).symm

/-- **Fibre formula.** On a standard Borel space, the conditional entropy of a measurable
countable label given `f⁻¹𝔅` for a measurable map `f` is the average, against the image measure
`μ.map f`, of its entropies under the conditional laws `condDistrib id f μ y` of the points over
`y`. -/
theorem condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib [Nonempty X]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Y : Type*} [mY : MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (ha : Measurable a) :
    condExpCountablePartitionEntropy μ (mY.comap f) a =
      ∫⁻ y, countablePartitionEntropy (condDistrib id f μ y) a ∂(μ.map f) := by
  have hp (i : ι) : (fun x ↦ (condDistrib id f μ (f x)).real (a ⁻¹' {i})) =ᵐ[μ]
      condAtomProb μ (mY.comap f) a i := by
    rw [condAtomProb_def]
    exact condDistrib_ae_eq_condExp hf measurable_id (ha (measurableSet_singleton i))
  rw [condExpCountablePartitionEntropy_congr hp]
  simp only [← countablePartitionEntropy_def]
  exact (lintegral_map ((condDistrib id f μ).measurable_countablePartitionEntropy ha) hf).symm

end CondExp

end TauCeti
