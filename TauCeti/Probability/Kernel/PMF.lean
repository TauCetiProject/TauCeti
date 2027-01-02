/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Discrete transition kernels and probability mass functions

`Kernel.ofPMF` turns a family of probability mass functions on a discrete measurable source
(in particular, any countable space with measurable singletons) into a Markov kernel. Conversely,
`Kernel.toPMF` reads the singleton masses of a Markov kernel with countable target. These
operations are inverse when the source is discrete and the target is countable with measurable
singletons. Even for uncountable targets with measurable singletons, normalized transition
weights determine a unique Markov kernel by `Kernel.existsUnique_isMarkovKernel_of_tsum_eq_one`.

The measure of a PMF is the sum of the point masses at all points, weighted by the PMF
(`PMF.toMeasure_eq_sum_smul_dirac`), so propagating a PMF through an arbitrary kernel yields the
weighted sum of its rows (`Kernel.comp_toMeasure_eq_sum`). Consequently, kernel composition and
propagation of an initial law agree with `PMF.bind`. Mapping the target agrees with `PMF.map`.

The constructions use Mathlib's `PMF.toMeasure` and `Measure.toPMF`.
For the transition-weight interpretation, see J. R. Norris, *Markov Chains* (1997), §1.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

section OfPMF

variable [DiscreteMeasurableSpace α]

/-- The Markov kernel whose row at `a` is the probability mass function `p a`. -/
def ofPMF (p : α → PMF β) : Kernel α β where
  toFun a := (p a).toMeasure
  measurable' := .of_discrete

/-- The row of `ofPMF p` at `a` is the measure of the PMF `p a`. -/
theorem ofPMF_apply (p : α → PMF β) (a : α) : ofPMF p a = (p a).toMeasure := (rfl)

instance (p : α → PMF β) : IsMarkovKernel (ofPMF p) :=
  ⟨fun a => by rw [ofPMF_apply]; infer_instance⟩

/-- The singleton masses of `ofPMF p` are the transition weights of `p`. -/
@[simp]
theorem ofPMF_apply_singleton [MeasurableSingletonClass β] (p : α → PMF β) (a : α)
    (b : β) : ofPMF p a {b} = p a b := by
  rw [ofPMF_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- On a target with measurable singletons, `ofPMF` is injective. -/
theorem ofPMF_injective [MeasurableSingletonClass β] :
    Function.Injective (ofPMF : (α → PMF β) → Kernel α β) := by
  intro p q h
  funext a
  exact PMF.toMeasure_injective congr($h a)

/-- Families of PMFs determine the same kernel iff they agree pointwise. -/
@[simp]
theorem ofPMF_inj [MeasurableSingletonClass β] {p q : α → PMF β} :
    ofPMF p = ofPMF q ↔ p = q :=
  ofPMF_injective.eq_iff

/-- Mapping the states sampled by a kernel agrees with mapping each row PMF. -/
@[simp]
theorem map_ofPMF (p : α → PMF β) {f : β → γ} (hf : Measurable f) :
    (ofPMF p).map f = ofPMF (fun a => (p a).map f) := by
  ext a : 1
  simp only [map_apply _ hf, ofPMF_apply, PMF.toMeasure_map _ _ hf]

/-- A family of point masses gives the corresponding deterministic kernel. -/
@[simp]
theorem ofPMF_pure (f : α → β) :
    ofPMF (fun a => PMF.pure (f a)) = deterministic f .of_discrete := by
  ext a : 1
  simp only [ofPMF_apply, PMF.toMeasure_pure, deterministic_apply]

/-- Nonnegative transition weights with row sums one determine a unique Markov kernel. -/
theorem existsUnique_isMarkovKernel_of_tsum_eq_one [MeasurableSingletonClass β]
    (p : α → β → ℝ≥0∞) (hp : ∀ a, ∑' b, p a b = 1) :
    ∃! κ : Kernel α β, IsMarkovKernel κ ∧ ∀ a b, κ a {b} = p a b := by
  let q : α → PMF β := fun a => ⟨p a, CompleteLattice.summable.hasSum_iff.mpr (hp a)⟩
  refine ⟨ofPMF q, ⟨inferInstance, fun a b => ofPMF_apply_singleton q a b⟩, ?_⟩
  intro κ hκ
  have := hκ.1
  refine Kernel.ext fun a => ?_
  exact Measure.ext_of_singleton_of_tsum_eq_one (hp a) (hκ.2 a) (ofPMF_apply_singleton q a)

end OfPMF

section ToPMF

variable [Countable β] [MeasurableSingletonClass β]

/-- The row PMF of a Markov kernel with countable target, given by its singleton masses. -/
def toPMF (κ : Kernel α β) [IsMarkovKernel κ] (a : α) : PMF β := (κ a).toPMF

/-- The row PMF of `κ` at `a` assigns to `b` the mass `κ a {b}`. -/
@[simp]
theorem toPMF_apply (κ : Kernel α β) [IsMarkovKernel κ] (a : α) (b : β) :
    κ.toPMF a b = κ a {b} := (rfl)

/-- The measure of the row PMF of a Markov kernel recovers the original row measure. -/
@[simp]
theorem toPMF_toMeasure (κ : Kernel α β) [IsMarkovKernel κ] (a : α) :
    (κ.toPMF a).toMeasure = κ a :=
  Measure.toPMF_toMeasure (κ a)

/-- Markov kernels with countable target are determined by their row PMFs. -/
@[simp]
theorem toPMF_inj {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η] :
    κ.toPMF = η.toPMF ↔ κ = η := by
  refine ⟨fun h => Kernel.ext fun a => ?_, fun h => by subst h; rfl⟩
  rw [← toPMF_toMeasure κ a, ← toPMF_toMeasure η a, h]

/-- Reading the row PMFs of `ofPMF p` recovers the original family `p`. -/
@[simp]
theorem toPMF_ofPMF [DiscreteMeasurableSpace α] (p : α → PMF β) :
    (ofPMF p).toPMF = p :=
  funext fun a ↦ PMF.toMeasure_toPMF (p a)

/-- A Markov kernel from a discrete source to a countable target is recovered from its row PMFs. -/
@[simp]
theorem ofPMF_toPMF [DiscreteMeasurableSpace α] (κ : Kernel α β)
    [IsMarkovKernel κ] : ofPMF κ.toPMF = κ :=
  Kernel.ext (toPMF_toMeasure κ)

end ToPMF

end ProbabilityTheory.Kernel

namespace PMF

/-- The measure of a PMF bind is the sum of the measures of the branches, weighted by the masses
of the first PMF. -/
theorem toMeasure_bind_eq_sum {α β : Type*} [MeasurableSpace β] (p : PMF α) (q : α → PMF β) :
    (p.bind q).toMeasure = Measure.sum fun a ↦ p a • (q a).toMeasure := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul]

/-- On every measurable space, the measure of a probability mass function `p` is the sum of the
point masses at all points `a`, with weights `p a`. -/
theorem toMeasure_eq_sum_smul_dirac {α : Type*} [MeasurableSpace α] (p : PMF α) :
    p.toMeasure = Measure.sum fun a => p a • Measure.dirac a := by
  simpa only [PMF.bind_pure, PMF.toMeasure_pure] using p.toMeasure_bind_eq_sum PMF.pure

end PMF

namespace ProbabilityTheory.Kernel

/-- Propagating a PMF through an arbitrary kernel gives the weighted sum of its rows. -/
theorem comp_toMeasure_eq_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (p : PMF α) :
    κ ∘ₘ p.toMeasure = Measure.sum fun a ↦ p a • κ a := by
  rw [p.toMeasure_eq_sum_smul_dirac, Measure.bind_sum _ _ κ.aemeasurable]
  simp_rw [Measure.bind_smul _ _ κ.aemeasurable, Measure.dirac_bind κ.measurable]

end ProbabilityTheory.Kernel

namespace PMF

/-- Propagating a discrete initial law through a kernel is PMF binding. -/
theorem toMeasure_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] (p : PMF α) (q : α → PMF β) :
    (p.bind q).toMeasure = Kernel.ofPMF q ∘ₘ p.toMeasure := by
  rw [toMeasure_bind_eq_sum, Kernel.comp_toMeasure_eq_sum]
  simp_rw [Kernel.ofPMF_apply]

end PMF

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Composition of discrete transition kernels is row-wise PMF binding. -/
@[simp]
theorem ofPMF_comp_ofPMF [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (p : α → PMF β) (q : β → PMF γ) :
    ofPMF q ∘ₖ ofPMF p = ofPMF (fun a => (p a).bind q) := by
  ext a : 1
  rw [comp_apply, ofPMF_apply, ofPMF_apply, PMF.toMeasure_bind]

/-- The row PMF of a composite kernel is the binding of its row PMFs. -/
@[simp]
theorem toPMF_comp [Countable β] [MeasurableSingletonClass β]
    [Countable γ] [MeasurableSingletonClass γ] (κ : Kernel α β)
    (η : Kernel β γ) [IsMarkovKernel κ] [IsMarkovKernel η] (a : α) :
    (η ∘ₖ κ).toPMF a = (κ.toPMF a).bind η.toPMF := by
  apply PMF.toMeasure_injective
  rw [toPMF_toMeasure, PMF.toMeasure_bind, ofPMF_toPMF, toPMF_toMeasure, comp_apply]

end ProbabilityTheory.Kernel
