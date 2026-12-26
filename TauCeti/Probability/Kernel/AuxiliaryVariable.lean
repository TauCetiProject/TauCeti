/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Invariance

/-!
# Auxiliary-variable kernels

Many samplers enlarge the state space by an auxiliary variable: from `x` they draw `y` from a law
`ρ`, move from `(x, y)` by a kernel `K` on the product space, and forget the second coordinate.
`Kernel.auxiliaryVariable K ρ` is this kernel on the first factor. Its law at `x` gives a measurable
set `B` the mass `∫⁻ y, K (x, y) (B ×ˢ univ) ∂ρ`. It is s-finite when `K` is, finite when `K` and
`ρ` are, and Markov when `K` is Markov and `ρ` is a probability measure. It inherits
reversibility: if `K` is reversible with respect to `π.prod ρ`, then
`Kernel.auxiliaryVariable K ρ` is reversible with respect to `π`. With the momentum as auxiliary
variable and an involutive Metropolis–Hastings kernel on phase space, this is how Hamiltonian Monte
Carlo is assembled.

## Main statements

* `ProbabilityTheory.Kernel.auxiliaryVariable_apply'`: the mass of a measurable set.
* `ProbabilityTheory.Kernel.IsReversible.auxiliaryVariable`: reversibility passes from the
  product space to the first factor.

## References

* K. Neklyudov, M. Welling, E. Egorov and D. Vetrov, *Involutive MCMC: a unifying framework*,
  ICML 2020, Proposition 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The auxiliary-variable kernel: from `x`, draw `y` from `ρ`, move from `(x, y)` by `K`, and
keep the first coordinate. -/
noncomputable def auxiliaryVariable (K : Kernel (X × Y) (X × Y)) (ρ : Measure Y) : Kernel X X :=
  K.map Prod.fst ∘ₖ (Kernel.id ×ₖ Kernel.const X ρ)

/-- The auxiliary-variable kernel composes the first projection of `K` with the kernel that
pairs the current state with an independent draw from `ρ`. -/
theorem auxiliaryVariable_def (K : Kernel (X × Y) (X × Y)) (ρ : Measure Y) :
    K.auxiliaryVariable ρ = K.map Prod.fst ∘ₖ (Kernel.id ×ₖ Kernel.const X ρ) := (rfl)

/-- The auxiliary-variable kernel gives a measurable set `B` the `ρ`-average over `y` of the mass
that `K` gives `B ×ˢ univ` from `(x, y)`. -/
theorem auxiliaryVariable_apply' (K : Kernel (X × Y) (X × Y)) (ρ : Measure Y) [SFinite ρ]
    (x : X) {B : Set X} (hB : MeasurableSet B) :
    K.auxiliaryVariable ρ x B = ∫⁻ y, K (x, y) (B ×ˢ univ) ∂ρ :=
  calc K.auxiliaryVariable ρ x B = ∫⁻ z, K.map Prod.fst z B ∂(Measure.dirac x).prod ρ := by
        simp [auxiliaryVariable_def, comp_apply' _ _ _ hB, prod_apply, id_apply]
    _ = ∫⁻ y, K (x, y) (B ×ˢ univ) ∂ρ := by
        rw [Measure.dirac_prod,
          MeasureTheory.lintegral_map ((K.map Prod.fst).measurable_coe hB) measurable_prodMk_left]
        simp [map_apply' _ measurable_fst _ hB, prod_univ]

/-- If the kernel on the product stays put, so does the auxiliary-variable kernel. -/
@[simp]
theorem auxiliaryVariable_id (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    (Kernel.id : Kernel (X × Y) (X × Y)).auxiliaryVariable ρ = Kernel.id := by
  ext x B hB
  simp [auxiliaryVariable_apply' _ _ _ hB, id_apply, Measure.dirac_apply' _ hB,
    Measure.dirac_apply' _ (hB.prod .univ), Set.indicator_prod_one]

/-- An s-finite kernel on the product space gives an s-finite kernel, for every auxiliary law. -/
instance isSFiniteKernel_auxiliaryVariable (K : Kernel (X × Y) (X × Y)) [IsSFiniteKernel K]
    (ρ : Measure Y) : IsSFiniteKernel (K.auxiliaryVariable ρ) := by
  rw [auxiliaryVariable_def]
  infer_instance

/-- A finite kernel on the product space and a finite auxiliary law give a finite kernel. -/
instance isFiniteKernel_auxiliaryVariable (K : Kernel (X × Y) (X × Y)) [IsFiniteKernel K]
    (ρ : Measure Y) [IsFiniteMeasure ρ] : IsFiniteKernel (K.auxiliaryVariable ρ) := by
  rw [auxiliaryVariable_def]
  infer_instance

/-- A Markov kernel on the product space and a probability measure as auxiliary law give a Markov
kernel. -/
instance isMarkovKernel_auxiliaryVariable (K : Kernel (X × Y) (X × Y)) [IsMarkovKernel K]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] : IsMarkovKernel (K.auxiliaryVariable ρ) := by
  have := IsMarkovKernel.map K measurable_fst
  rw [auxiliaryVariable_def]
  infer_instance

/-- **Reversibility of auxiliary-variable kernels.** If `K` is reversible with respect to
`π.prod ρ`, then drawing the auxiliary variable from `ρ`, moving by `K` and forgetting the
auxiliary variable is reversible with respect to `π`. Neither measure needs to be finite. -/
theorem IsReversible.auxiliaryVariable {K : Kernel (X × Y) (X × Y)} {π : Measure X}
    {ρ : Measure Y} [SFinite ρ] (hK : K.IsReversible (π.prod ρ)) :
    (K.auxiliaryVariable ρ).IsReversible π := by
  -- The flow from `A` to `B` is the flow of `K` from `A ×ˢ univ` to `B ×ˢ univ`.
  have flow {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫⁻ x in A, K.auxiliaryVariable ρ x B ∂π =
        ∫⁻ z in A ×ˢ univ, K z (B ×ˢ univ) ∂π.prod ρ := by
    rw [← lintegral_indicator (hA.prod .univ), MeasureTheory.lintegral_prod _
      ((K.measurable_coe (hB.prod .univ)).indicator (hA.prod .univ)).aemeasurable,
      ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx, auxiliaryVariable_apply' _ _ _ hB]
  intro A B hA hB
  rw [flow hA hB, flow hB hA, hK (hA.prod .univ) (hB.prod .univ)]

end ProbabilityTheory.Kernel
