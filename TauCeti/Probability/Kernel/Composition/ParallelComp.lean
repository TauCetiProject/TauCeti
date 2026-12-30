/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Composition.Power

/-!
# Powers and invariant measures of parallel kernels

Parallel composition evolves two coordinates independently. Its powers are the parallel
compositions of the coordinate powers, and pushing a product measure through it gives the
product of the pushed-forward measures. In particular, products of invariant measures are
invariant. These identities supply the transition and stationary laws of independent product
chains without introducing a second product-kernel construction. For a joint measure that is not a
product, the two marginals still evolve by the two kernels.

## Provenance

The marginals of a parallel composition, `MeasureTheory.Measure.fst_parallelComp_comp` and
`MeasureTheory.Measure.snd_parallelComp_comp`, are adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/ForMathlib/Probability/Kernel/Composition/Lemmas.lean` by Rémy Degenne.
-/

public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Independent coordinate evolution commutes with taking transition powers. -/
@[simp]
theorem parallelComp_pow (κ : Kernel α α) (η : Kernel β β)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] (n : ℕ) :
    (κ ∥ₖ η) ^ n = (κ ^ n) ∥ₖ (η ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, one_def] using (id_parallelComp_id (α := α) (β := β)).symm
  | succ n ih =>
    simpa only [Kernel.pow_add, pow_one, ih] using
      parallelComp_comp_parallelComp (κ := κ) (κ' := η) (η := κ ^ n) (η' := η ^ n)

/-- At any time, a product chain has the product of the two coordinate transition laws. -/
theorem parallelComp_pow_apply (κ : Kernel α α) (η : Kernel β β)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] (n : ℕ) (x : α × β) :
    ((κ ∥ₖ η) ^ n) x = ((κ ^ n) x.1).prod ((η ^ n) x.2) := by
  rw [parallelComp_pow, parallelComp_apply]

/-- Singleton transition masses of a product chain factor at each common time. -/
theorem parallelComp_pow_apply_singleton (κ : Kernel α α) (η : Kernel β β)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] (n : ℕ) (x y : α × β) :
    ((κ ∥ₖ η) ^ n) x {y} = (κ ^ n) x.1 {y.1} * (η ^ n) x.2 {y.2} := by
  rw [parallelComp_pow_apply, ← Set.singleton_prod_singleton, Measure.prod_prod]

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- Pushing independent coordinates through separate kernels preserves their product law. -/
theorem parallelComp_comp_prod (μ : Measure α) (ν : Measure β) [SFinite ν]
    (κ : Kernel α γ) (η : Kernel β δ) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    (κ ∥ₖ η) ∘ₘ (μ.prod ν) = (κ ∘ₘ μ).prod (η ∘ₘ ν) := by
  have key (x : α) : (κ ∥ₖ η) ∘ₘ ((dirac x).prod ν) = (κ x).prod (η ∘ₘ ν) := by
    have h : (κ ∥ₖ η) ∘ₘ ((dirac x).prod ν) = (κ ∘ₘ dirac x).prod (η ∘ₘ ν) := by
      rw [prod_comp_left, prod_comp_right, comp_assoc,
        Kernel.parallelComp_comp_parallelComp, Kernel.comp_id, Kernel.id_comp]
    simpa only [dirac_bind κ.measurable] using h
  have hprod : ∀ x : α, map (Prod.mk x) ν = (dirac x).prod ν := fun x => (dirac_prod x).symm
  rw [prod_eq_of_sfinite μ ν, prod_eq_of_sfinite (κ ∘ₘ μ) (η ∘ₘ ν),
    bind_bind (Measurable.map_prodMk_left (ν := ν)).aemeasurable (Kernel.aemeasurable _),
    bind_bind κ.aemeasurable (Measurable.map_prodMk_left (ν := η ∘ₘ ν)).aemeasurable]
  congr 1
  funext x
  rw [← prod_eq_of_sfinite (κ x) (η ∘ₘ ν), ← key x, hprod]

/-- The first marginal of the image of a joint measure by `κ ∥ₖ η` is the image of its first
marginal by `κ`, when `η` is a Markov kernel. -/
@[simp]
theorem fst_parallelComp_comp (ρ : Measure (α × β)) (κ : Kernel α γ) [IsSFiniteKernel κ]
    (η : Kernel β δ) [IsMarkovKernel η] : ((κ ∥ₖ η) ∘ₘ ρ).fst = κ ∘ₘ ρ.fst := by
  ext s hs
  rw [fst_apply hs, bind_apply (measurable_fst hs) (Kernel.aemeasurable _),
    bind_apply hs (Kernel.aemeasurable _), fst, lintegral_map (κ.measurable_coe hs) measurable_fst]
  simp [← Set.prod_univ, Kernel.parallelComp_apply_prod]

/-- The second marginal of the image of a joint measure by `κ ∥ₖ η` is the image of its second
marginal by `η`, when `κ` is a Markov kernel. -/
@[simp]
theorem snd_parallelComp_comp (ρ : Measure (α × β)) (κ : Kernel α γ) [IsMarkovKernel κ]
    (η : Kernel β δ) [IsSFiniteKernel η] : ((κ ∥ₖ η) ∘ₘ ρ).snd = η ∘ₘ ρ.snd := by
  ext s hs
  rw [snd_apply hs, bind_apply (measurable_snd hs) (Kernel.aemeasurable _),
    bind_apply hs (Kernel.aemeasurable _), snd, lintegral_map (η.measurable_coe hs) measurable_snd]
  simp [← Set.univ_prod, Kernel.parallelComp_apply_prod]

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {κ : Kernel α α} {η : Kernel β β} [IsSFiniteKernel κ] [IsSFiniteKernel η]
  {μ : Measure α} {ν : Measure β}

/-- The product of invariant measures is invariant for independent coordinate evolution. -/
theorem Invariant.parallelComp (hκ : κ.Invariant μ) (hη : η.Invariant ν) :
    (κ ∥ₖ η).Invariant (μ.prod ν) := by
  by_cases hν : SFinite ν
  · rw [Invariant, Measure.parallelComp_comp_prod, hκ.def, hη.def]
  · rw [Invariant, Measure.prod_eq_zero_of_not_sfinite hν, Measure.bind_zero_left]

end ProbabilityTheory.Kernel
