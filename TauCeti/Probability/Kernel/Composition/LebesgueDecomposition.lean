/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.Decomposition.SingularPart

/-!
# Lebesgue decomposition of composition-products

This file computes the Lebesgue decomposition of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ η`, that is, its
singular part and its density, from those of `μ` with respect to `ν` and of `κ` with respect to
`η`. No absolute continuity is assumed.

It then computes the integral of a function of the density. For a measurable `g : ℝ≥0∞ → ℝ≥0∞` and
a constant `c`, consider the quantity
`∫⁻ x, g (μ.rnDeriv ν x) ∂ν + c * μ.singularPart ν univ`,
which is the `f`-divergence of `μ` and `ν` for `f = g` if `g` is convex and continuous with
`g 1 = 0` and `c` is its slope at infinity. If one takes the product of both measures with a
σ-finite measure `ξ` on `β`, it is multiplied by the mass of `ξ`. It does not change if one takes
the composition-product of both measures with the same Markov kernel, and for `μ ⊗ₘ κ` and `μ ⊗ₘ η`
it is the average over `μ` of its values at `κ a` and `η a`.

Some statements hold on arbitrary measurable spaces. The others compare two kernels at every point
and use `MeasurableSpace.CountableOrCountablyGenerated α β`, which provides jointly measurable
densities `ProbabilityTheory.Kernel.rnDeriv κ η`.

## Main statements

On arbitrary measurable spaces:

* `MeasureTheory.Measure.singularPart_compProd_left`, `MeasureTheory.Measure.rnDeriv_compProd_left`:
  the singular part of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ κ` is `μ.singularPart ν ⊗ₘ κ`, and the
  density is that of `μ` with respect to `ν` at the first coordinate.
* `MeasureTheory.Measure.singularPart_prod_left`, `MeasureTheory.Measure.rnDeriv_prod_left`: the
  same for the products `μ.prod ξ` and `ν.prod ξ` with a measure `ξ`.
* `MeasureTheory.Measure.singularPart_compProd`, `MeasureTheory.Measure.rnDeriv_compProd`: the
  decomposition of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ η`, in terms of its decomposition with respect to
  `μ ⊗ₘ η`.
* `MeasureTheory.Measure.lintegral_comp_rnDeriv_add_singularPart_compProd_left`,
  `MeasureTheory.Measure.lintegral_comp_rnDeriv_add_singularPart_prod_left`: the effect on the
  quantity above of the composition-product with a Markov kernel and of the product with a σ-finite
  measure `ξ`.

If `α` is countable or `β` is countably generated:

* `MeasureTheory.Measure.singularPart_compProd_right`,
  `MeasureTheory.Measure.rnDeriv_compProd_right`: the singular part of `μ ⊗ₘ κ` with respect to
  `μ ⊗ₘ η` is `μ ⊗ₘ κ.singularPart η`, and the density is `κ.rnDeriv η`.
* `MeasureTheory.Measure.singularPart_measure_compProd`,
  `MeasureTheory.Measure.rnDeriv_measure_compProd`: the singular part and the density of `μ ⊗ₘ κ`
  with respect to `ν ⊗ₘ η`, in terms of `κ.singularPart η` and `κ.rnDeriv η`.
* `MeasureTheory.Measure.compProd_setOf_rnDeriv_pos`: the mass for `ν ⊗ₘ η` of the set where the
  density of `μ ⊗ₘ κ` is positive.
* `MeasureTheory.Measure.lintegral_comp_rnDeriv_add_singularPart_compProd_right`: the average over
  `μ` of the quantity above for `κ a` and `η a`.
* `ProbabilityTheory.Kernel.measurable_lintegral_comp_rnDeriv`,
  `ProbabilityTheory.Kernel.measurable_lintegral_comp_rnDeriv_add_singularPart`: this quantity is a
  measurable function of `a`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne, by Rémy
Degenne and Lorenzo Luccioli:

* `Statlib/ForMathlib/Probability/Kernel/Composition/MeasureCompProd.lean`, declarations
  `singularPart_compProd_left`, `singularPart_compProd`, `singularPart_compProd_right`,
  `setLIntegral_singularPart`;
* `Statlib/ForMathlib/Probability/Kernel/Composition/RadonNikodym.lean`, declarations
  `rnDeriv_compProd'`, `compProd_eq_compProd_singularPart_add_withDensity`,
  `rnDeriv_measure_compProd_right_of_sigmaFinite`;
* `Statlib/Divergence/FDiv/CompProd.lean`, `Statlib/Divergence/FDiv/CondFDiv.lean` and
  `Statlib/Divergence/FDiv/Measurable.lean`, declarations `fDiv_compProd_left`, `fDiv_prod_right`,
  `condFDiv_eq_lintegral` and `measurable_fDiv`, whose content is stated here for a measurable
  function in place of a divergence function.

These files are adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-! ### The same kernel on both sides -/

/-- Lebesgue decomposition of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ κ`. -/
theorem compProd_eq_singularPart_compProd_add_withDensity (μ ν : Measure α) [SFinite μ] [SFinite ν]
    [μ.HaveLebesgueDecomposition ν] (κ : Kernel α β) :
    μ ⊗ₘ κ = μ.singularPart ν ⊗ₘ κ + (ν ⊗ₘ κ).withDensity fun p ↦ μ.rnDeriv ν p.1 := by
  by_cases hκ : IsSFiniteKernel κ
  · conv_lhs => rw [μ.haveLebesgueDecomposition_add ν, compProd_add_left,
      withDensity_compProd (μ.measurable_rnDeriv ν)]
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]

/-- The singular part of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ κ` is `μ.singularPart ν ⊗ₘ κ`. -/
theorem singularPart_compProd_left (μ ν : Measure α) [SFinite μ] [SFinite ν]
    [μ.HaveLebesgueDecomposition ν] (κ : Kernel α β) :
    (μ ⊗ₘ κ).singularPart (ν ⊗ₘ κ) = μ.singularPart ν ⊗ₘ κ :=
  (eq_singularPart ((μ.measurable_rnDeriv ν).comp measurable_fst)
    ((μ.mutuallySingular_singularPart ν).compProd_of_left κ κ)
    (compProd_eq_singularPart_compProd_add_withDensity μ ν κ)).symm

/-- The density of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ κ` is that of `μ` with respect to `ν`. This is
`ProbabilityTheory.rnDeriv_measure_compProd_left` for measures that may be infinite. The measure
`ν ⊗ₘ κ` is σ-finite as soon as `ν` is σ-finite and every `κ a` is finite. -/
theorem rnDeriv_compProd_left (μ ν : Measure α) [SFinite μ] [SFinite ν]
    [μ.HaveLebesgueDecomposition ν] (κ : Kernel α β) [SigmaFinite (ν ⊗ₘ κ)] :
    (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ κ) =ᵐ[ν ⊗ₘ κ] fun p ↦ μ.rnDeriv ν p.1 :=
  (eq_rnDeriv ((μ.measurable_rnDeriv ν).comp measurable_fst)
    ((μ.mutuallySingular_singularPart ν).compProd_of_left κ κ)
    (compProd_eq_singularPart_compProd_add_withDensity μ ν κ)).symm

/-! ### Two kernels on arbitrary spaces -/

/-- The part of `μ ⊗ₘ κ` that is singular with respect to `μ ⊗ₘ η` is singular with respect to
`ν ⊗ₘ η` for every `ν`. -/
theorem mutuallySingular_singularPart_compProd (μ ν : Measure α) [SigmaFinite μ] [SFinite ν]
    (κ η : Kernel α β) :
    (μ ⊗ₘ κ).singularPart (μ ⊗ₘ η) ⟂ₘ ν ⊗ₘ η := by
  rw [ν.haveLebesgueDecomposition_add μ, compProd_add_left]
  refine .add_right ?_ ?_
  · exact ((mutuallySingular_singularPart ν μ).symm.compProd_of_left κ η).mono_ac
      (absolutelyContinuous_of_le (singularPart_le _ _)) .rfl
  · exact (mutuallySingular_singularPart _ _).mono_ac .rfl
      ((withDensity_absolutelyContinuous _ _).compProd_left η)

/-- Lebesgue decomposition of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ η`, in terms of its decomposition with
respect to `μ ⊗ₘ η`. -/
private lemma compProd_eq_singularPart_add_add_withDensity (μ ν : Measure α) [SigmaFinite μ]
    [SFinite ν] [μ.HaveLebesgueDecomposition ν] (κ η : Kernel α β) [∀ a, IsFiniteMeasure (η a)] :
    μ ⊗ₘ κ = (μ ⊗ₘ κ).singularPart (μ ⊗ₘ η)
        + (μ.singularPart ν ⊗ₘ η).withDensity ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η))
      + (ν ⊗ₘ η).withDensity
        fun p ↦ μ.rnDeriv ν p.1 * (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p := by
  have h (f : α × β → ℝ≥0∞) (hf : Measurable f) : (μ ⊗ₘ η).withDensity f
      = (μ.singularPart ν ⊗ₘ η).withDensity f
        + (ν ⊗ₘ η).withDensity fun p ↦ μ.rnDeriv ν p.1 * f p := by
    rw [compProd_eq_singularPart_compProd_add_withDensity μ ν η, withDensity_add_measure,
      ← withDensity_mul _ (by fun_prop) hf]
    simp only [Pi.mul_def]
  rw [add_assoc, ← h _ (measurable_rnDeriv _ _)]
  exact haveLebesgueDecomposition_add _ _

private lemma mutuallySingular_add_withDensity (μ ν : Measure α) [SigmaFinite μ] [SFinite ν]
    (κ η : Kernel α β) :
    (μ ⊗ₘ κ).singularPart (μ ⊗ₘ η)
      + (μ.singularPart ν ⊗ₘ η).withDensity ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η)) ⟂ₘ ν ⊗ₘ η :=
  .add_left (mutuallySingular_singularPart_compProd μ ν κ η)
    (((mutuallySingular_singularPart μ ν).compProd_of_left η η).mono_ac
      (withDensity_absolutelyContinuous _ _) .rfl)

/-- The singular part of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ η` is the sum of its singular part with
respect to `μ ⊗ₘ η` and of a part that lies over the singular part of `μ` with respect to `ν`. See
`MeasureTheory.Measure.singularPart_measure_compProd` for a version with the singular part of the
kernel `κ` with respect to `η`. -/
theorem singularPart_compProd (μ ν : Measure α) [SigmaFinite μ] [SFinite ν]
    [μ.HaveLebesgueDecomposition ν] (κ η : Kernel α β) [∀ a, IsFiniteMeasure (η a)] :
    (μ ⊗ₘ κ).singularPart (ν ⊗ₘ η) = (μ ⊗ₘ κ).singularPart (μ ⊗ₘ η)
      + (μ.singularPart ν ⊗ₘ η).withDensity ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η)) :=
  (eq_singularPart (by fun_prop) (mutuallySingular_add_withDensity μ ν κ η)
    (compProd_eq_singularPart_add_add_withDensity μ ν κ η)).symm

/-- The density of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ η` is the product of the density of `μ` with
respect to `ν` and of the density of `μ ⊗ₘ κ` with respect to `μ ⊗ₘ η`. This is
`ProbabilityTheory.rnDeriv_compProd` without absolute continuity and for measures that may be
infinite. See `MeasureTheory.Measure.rnDeriv_measure_compProd` for a version with the density of the
kernel `κ` with respect to `η`. -/
theorem rnDeriv_compProd (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (κ η : Kernel α β) [∀ a, IsFiniteMeasure (η a)] :
    (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) =ᵐ[ν ⊗ₘ η]
      fun p ↦ μ.rnDeriv ν p.1 * (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p :=
  (eq_rnDeriv (by fun_prop) (mutuallySingular_add_withDensity μ ν κ η)
    (compProd_eq_singularPart_add_add_withDensity μ ν κ η)).symm

/-- The singular part of `μ.prod ξ` with respect to `ν.prod ξ` is `(μ.singularPart ν).prod ξ`. -/
theorem singularPart_prod_left (μ ν : Measure α) [SFinite μ] [SFinite ν]
    [μ.HaveLebesgueDecomposition ν] (ξ : Measure β) [SFinite ξ] :
    (μ.prod ξ).singularPart (ν.prod ξ) = (μ.singularPart ν).prod ξ := by
  have h := singularPart_compProd_left μ ν (Kernel.const α ξ)
  rwa [compProd_const, compProd_const, compProd_const] at h

/-- The density of `μ.prod ξ` with respect to `ν.prod ξ` is that of `μ` with respect to `ν`. Unlike
in `MeasureTheory.Measure.rnDeriv_prod_ae_eq`, `μ` need not be absolutely continuous. -/
theorem rnDeriv_prod_left (μ ν : Measure α) [SFinite μ] [SigmaFinite ν] (ξ : Measure β)
    [SigmaFinite ξ] :
    (μ.prod ξ).rnDeriv (ν.prod ξ) =ᵐ[ν.prod ξ] fun p ↦ μ.rnDeriv ν p.1 := by
  have : SigmaFinite (ν ⊗ₘ Kernel.const α ξ) := by rw [compProd_const]; infer_instance
  have h := rnDeriv_compProd_left μ ν (Kernel.const α ξ)
  rwa [compProd_const, compProd_const] at h

/-! ### Two kernels with jointly measurable densities -/

section CountableOrCountablyGenerated

variable [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- Lebesgue decomposition of `μ ⊗ₘ κ` with respect to `μ ⊗ₘ η`. -/
theorem compProd_eq_compProd_singularPart_add_withDensity (μ : Measure α) (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    μ ⊗ₘ κ = μ ⊗ₘ κ.singularPart η
      + (μ ⊗ₘ η).withDensity fun p ↦ κ.rnDeriv η p.1 p.2 := by
  by_cases hμ : SFinite μ
  · conv_lhs => rw [← κ.rnDeriv_add_singularPart η, compProd_add_right, add_comm,
      compProd_withDensity (κ.measurable_rnDeriv η)]
  · simp [compProd_of_not_sfinite _ _ hμ]

/-- The singular part of `μ ⊗ₘ κ` with respect to `μ ⊗ₘ η` is `μ ⊗ₘ κ.singularPart η`. -/
theorem singularPart_compProd_right (μ : Measure α) (κ η : Kernel α β) [IsFiniteKernel κ]
    [IsFiniteKernel η] :
    (μ ⊗ₘ κ).singularPart (μ ⊗ₘ η) = μ ⊗ₘ κ.singularPart η :=
  (eq_singularPart (κ.measurable_rnDeriv η)
    (.compProd_of_right μ μ (.of_forall (κ.mutuallySingular_singularPart η)))
    (compProd_eq_compProd_singularPart_add_withDensity μ κ η)).symm

/-- The density of `μ ⊗ₘ κ` with respect to `μ ⊗ₘ η` is `κ.rnDeriv η`. This is
`ProbabilityTheory.rnDeriv_measure_compProd_right` for a measure that may be infinite. -/
theorem rnDeriv_compProd_right (μ : Measure α) [SigmaFinite μ] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) =ᵐ[μ ⊗ₘ η] fun p ↦ κ.rnDeriv η p.1 p.2 :=
  (eq_rnDeriv (κ.measurable_rnDeriv η)
    (.compProd_of_right μ μ (.of_forall (κ.mutuallySingular_singularPart η)))
    (compProd_eq_compProd_singularPart_add_withDensity μ κ η)).symm

/-- The mass of a set for the singular part of `μ ⊗ₘ κ` with respect to `μ ⊗ₘ η` is the integral
over `a` of the masses of its sections for the singular parts of `κ a` with respect to `η a`. -/
theorem singularPart_compProd_right_apply (μ : Measure α) [SFinite μ] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ ⊗ₘ κ).singularPart (μ ⊗ₘ η) s
      = ∫⁻ a, (κ a).singularPart (η a) (Prod.mk a ⁻¹' s) ∂μ := by
  simp_rw [singularPart_compProd_right, compProd_apply hs,
    Kernel.singularPart_eq_singularPart_measure]

/-- Lebesgue decomposition of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ η`. The singular part is the sum of a
part over the singular part of `μ` with respect to `ν` and of a part that comes from the singular
part of `κ` with respect to `η`. -/
private lemma compProd_eq_compProd_add_add_withDensity (μ ν : Measure α) [SFinite μ] [SFinite ν]
    [μ.HaveLebesgueDecomposition ν] (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    μ ⊗ₘ κ = μ.singularPart ν ⊗ₘ η.withDensity (κ.rnDeriv η) + μ ⊗ₘ κ.singularPart η
      + (ν ⊗ₘ η).withDensity fun p ↦ μ.rnDeriv ν p.1 * κ.rnDeriv η p.1 p.2 := by
  rw [← withDensity_compProd_withDensity (μ.measurable_rnDeriv ν) (κ.measurable_rnDeriv η),
    add_right_comm, ← compProd_add_left, ← μ.haveLebesgueDecomposition_add ν,
    ← compProd_add_right, κ.rnDeriv_add_singularPart η]

private lemma mutuallySingular_compProd_add_compProd (μ ν : Measure α) (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    μ.singularPart ν ⊗ₘ η.withDensity (κ.rnDeriv η) + μ ⊗ₘ κ.singularPart η ⟂ₘ ν ⊗ₘ η :=
  .add_left ((μ.mutuallySingular_singularPart ν).compProd_of_left _ _)
    (.compProd_of_right μ ν (.of_forall (κ.mutuallySingular_singularPart η)))

/-- The singular part of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ η` is the sum of two terms. The first lies
over the singular part of `μ` with respect to `ν`, and keeps from `κ` its absolutely continuous part
with respect to `η`. The second comes from the singular part of `κ` with respect to `η`. -/
theorem singularPart_measure_compProd (μ ν : Measure α) [SFinite μ] [SFinite ν]
    [μ.HaveLebesgueDecomposition ν] (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    (μ ⊗ₘ κ).singularPart (ν ⊗ₘ η)
      = μ.singularPart ν ⊗ₘ η.withDensity (κ.rnDeriv η) + μ ⊗ₘ κ.singularPart η :=
  (eq_singularPart (by fun_prop) (mutuallySingular_compProd_add_compProd μ ν κ η)
    (compProd_eq_compProd_add_add_withDensity μ ν κ η)).symm

/-- The density of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ η` is the product of the densities. This is
`ProbabilityTheory.rnDeriv_measure_compProd` for measures that may be infinite. -/
theorem rnDeriv_measure_compProd (μ ν : Measure α) [SFinite μ] [SigmaFinite ν] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) =ᵐ[ν ⊗ₘ η] fun p ↦ μ.rnDeriv ν p.1 * κ.rnDeriv η p.1 p.2 :=
  (eq_rnDeriv (by fun_prop) (mutuallySingular_compProd_add_compProd μ ν κ η)
    (compProd_eq_compProd_add_add_withDensity μ ν κ η)).symm

end CountableOrCountablyGenerated

/-! ### Integrals of a function of the density -/

section Integral

variable {g : ℝ≥0∞ → ℝ≥0∞}

/-- The integral of a function of the density of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ κ`. -/
theorem lintegral_comp_rnDeriv_compProd_left (hg : Measurable g) (μ ν : Measure α) [SFinite μ]
    [SFinite ν] [μ.HaveLebesgueDecomposition ν] (κ : Kernel α β) [IsSFiniteKernel κ]
    [SigmaFinite (ν ⊗ₘ κ)] :
    ∫⁻ p, g ((μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ κ) p) ∂(ν ⊗ₘ κ)
      = ∫⁻ a, g (μ.rnDeriv ν a) * κ a univ ∂ν := by
  calc ∫⁻ p, g ((μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ κ) p) ∂(ν ⊗ₘ κ)
      = ∫⁻ p, g (μ.rnDeriv ν p.1) ∂(ν ⊗ₘ κ) :=
        lintegral_congr_ae ((rnDeriv_compProd_left μ ν κ).fun_comp g)
    _ = ∫⁻ a, g (μ.rnDeriv ν a) * κ a univ ∂ν := by
        rw [lintegral_compProd (by fun_prop)]
        simp

/-- The quantity `∫⁻ x, g (μ.rnDeriv ν x) ∂ν + c * μ.singularPart ν univ` does not change if one
takes the composition-product of both measures with the same Markov kernel. -/
theorem lintegral_comp_rnDeriv_add_singularPart_compProd_left (hg : Measurable g) (c : ℝ≥0∞)
    (μ ν : Measure α) [SFinite μ] [SigmaFinite ν] (κ : Kernel α β) [IsMarkovKernel κ] :
    ∫⁻ p, g ((μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ κ) p) ∂(ν ⊗ₘ κ) + c * (μ ⊗ₘ κ).singularPart (ν ⊗ₘ κ) univ
      = ∫⁻ a, g (μ.rnDeriv ν a) ∂ν + c * μ.singularPart ν univ := by
  simp [lintegral_comp_rnDeriv_compProd_left hg, singularPart_compProd_left]

/-- The quantity `∫⁻ x, g (μ.rnDeriv ν x) ∂ν + c * μ.singularPart ν univ` is multiplied by the mass
of `ξ` if one takes the product of both measures with a σ-finite measure `ξ`. -/
theorem lintegral_comp_rnDeriv_add_singularPart_prod_left (hg : Measurable g) (c : ℝ≥0∞)
    (μ ν : Measure α) [SFinite μ] [SigmaFinite ν] (ξ : Measure β) [SigmaFinite ξ] :
    ∫⁻ p, g ((μ.prod ξ).rnDeriv (ν.prod ξ) p) ∂(ν.prod ξ)
        + c * (μ.prod ξ).singularPart (ν.prod ξ) univ
      = (∫⁻ a, g (μ.rnDeriv ν a) ∂ν + c * μ.singularPart ν univ) * ξ univ := by
  have : SigmaFinite (ν ⊗ₘ Kernel.const α ξ) := by rw [compProd_const]; infer_instance
  have h := lintegral_comp_rnDeriv_compProd_left hg μ ν (Kernel.const α ξ)
  simp only [compProd_const, Kernel.const_apply] at h
  rw [h, lintegral_mul_const _ (by fun_prop), singularPart_prod_left, ← univ_prod_univ, prod_prod]
  ring

variable [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- The integral of a function of the density of `μ ⊗ₘ κ` with respect to `ν ⊗ₘ η`, as an iterated
integral. -/
theorem lintegral_comp_rnDeriv_compProd (hg : Measurable g) (μ ν : Measure α) [SFinite μ]
    [SigmaFinite ν] (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    ∫⁻ p, g ((μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p) ∂(ν ⊗ₘ η)
      = ∫⁻ a, ∫⁻ b, g (μ.rnDeriv ν a * (κ a).rnDeriv (η a) b) ∂η a ∂ν := by
  calc ∫⁻ p, g ((μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p) ∂(ν ⊗ₘ η)
      = ∫⁻ p, g (μ.rnDeriv ν p.1 * κ.rnDeriv η p.1 p.2) ∂(ν ⊗ₘ η) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd μ ν κ η] with p hp
        rw [hp]
    _ = ∫⁻ a, ∫⁻ b, g (μ.rnDeriv ν a * κ.rnDeriv η a b) ∂η a ∂ν :=
        lintegral_compProd (hg.comp (((μ.measurable_rnDeriv ν).comp measurable_fst).mul
          (κ.measurable_rnDeriv η)))
    _ = ∫⁻ a, ∫⁻ b, g (μ.rnDeriv ν a * (κ a).rnDeriv (η a) b) ∂η a ∂ν := by
        refine lintegral_congr fun a ↦ lintegral_congr_ae ?_
        filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := a)] with b hb
        rw [hb]

/-- The mass that `ν ⊗ₘ η` gives to the set where the density of `μ ⊗ₘ κ` is positive is the
integral, over the set where `dμ/dν` is positive, of the mass that `η a` gives to the set where
`d(κ a)/d(η a)` is positive. -/
theorem compProd_setOf_rnDeriv_pos (μ ν : Measure α) [SFinite μ] [SigmaFinite ν]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    (ν ⊗ₘ η) {p | 0 < (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p}
      = ∫⁻ a in {a | 0 < μ.rnDeriv ν a}, η a {b | 0 < (κ a).rnDeriv (η a) b} ∂ν := by
  have hg : Measurable ((Ioi (0 : ℝ≥0∞)).indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Ioi
  -- Integrate the indicator of the positive values against the density. The set where a function
  -- `f` is positive is the preimage of `(0, ∞)` under `f`.
  refine ((one_mul _).symm.trans (lintegral_indicator_const_comp
    (Measure.measurable_rnDeriv _ _) measurableSet_Ioi 1).symm).trans
      ((lintegral_comp_rnDeriv_compProd hg μ ν κ η).trans ?_)
  rw [← lintegral_indicator (measurableSet_lt measurable_const (μ.measurable_rnDeriv ν))]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : 0 < μ.rnDeriv ν a
  · rw [indicator_of_mem (show a ∈ {a | 0 < μ.rnDeriv ν a} from ha)]
    refine (lintegral_congr fun b ↦ ?_).trans ((lintegral_indicator_const_comp
      (Measure.measurable_rnDeriv (κ a) (η a)) measurableSet_Ioi 1).trans (one_mul _))
    simp [indicator_apply, ha, CanonicallyOrderedAdd.mul_pos]
  · simp [nonpos_iff_eq_zero.mp (not_lt.mp ha)]

/-- The integral of a function of the density of `μ ⊗ₘ κ` with respect to `μ ⊗ₘ η` is the average
over `μ` of the integrals for `κ a` and `η a`. -/
theorem lintegral_comp_rnDeriv_compProd_right (hg : Measurable g) (μ : Measure α) [SigmaFinite μ]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    ∫⁻ p, g ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p) ∂(μ ⊗ₘ η)
      = ∫⁻ a, ∫⁻ b, g ((κ a).rnDeriv (η a) b) ∂η a ∂μ := by
  rw [lintegral_comp_rnDeriv_compProd hg]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.rnDeriv_self] with a ha
  simp [ha]

/-- The quantity `∫⁻ x, g (μ.rnDeriv ν x) ∂ν + c * μ.singularPart ν univ` for `μ ⊗ₘ κ` and
`μ ⊗ₘ η` is the average over `μ` of its values for `κ a` and `η a`. -/
theorem lintegral_comp_rnDeriv_add_singularPart_compProd_right (hg : Measurable g) (c : ℝ≥0∞)
    (μ : Measure α) [SigmaFinite μ] (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    ∫⁻ p, g ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p) ∂(μ ⊗ₘ η) + c * (μ ⊗ₘ κ).singularPart (μ ⊗ₘ η) univ
      = ∫⁻ a, (∫⁻ b, g ((κ a).rnDeriv (η a) b) ∂η a + c * (κ a).singularPart (η a) univ) ∂μ := by
  have h_meas : Measurable fun a ↦ (κ a).singularPart (η a) univ :=
    (measurable_coe .univ).comp (κ.measurable_singularPart η)
  rw [lintegral_comp_rnDeriv_compProd_right hg, singularPart_compProd_right_apply μ κ η .univ,
    lintegral_add_right _ (h_meas.const_mul c), lintegral_const_mul c h_meas]
  simp only [preimage_univ]

end Integral

end MeasureTheory.Measure

/-! ### Measurability along two kernels -/

namespace ProbabilityTheory.Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [MeasurableSpace.CountableOrCountablyGenerated α β] {g : ℝ≥0∞ → ℝ≥0∞}

/-- For two finite kernels, the integral of a function of the density of `κ a` with respect to
`η a` is a measurable function of `a`. -/
theorem measurable_lintegral_comp_rnDeriv (hg : Measurable g) (κ η : Kernel α β) [IsFiniteKernel κ]
    [IsFiniteKernel η] :
    Measurable fun a ↦ ∫⁻ b, g ((κ a).rnDeriv (η a) b) ∂η a := by
  have h (a : α) : ∫⁻ b, g ((κ a).rnDeriv (η a) b) ∂η a = ∫⁻ b, g (κ.rnDeriv η a b) ∂η a :=
    lintegral_congr_ae ((κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := a)).symm.fun_comp g)
  simp_rw [h]
  exact Measurable.lintegral_kernel_prod_right' (hg.comp (κ.measurable_rnDeriv η))

/-- For two finite kernels, the quantity `∫⁻ x, g (μ.rnDeriv ν x) ∂ν + c * μ.singularPart ν univ`
for `κ a` and `η a` is a measurable function of `a`. -/
theorem measurable_lintegral_comp_rnDeriv_add_singularPart (hg : Measurable g) (c : ℝ≥0∞)
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a ↦
      ∫⁻ b, g ((κ a).rnDeriv (η a) b) ∂η a + c * (κ a).singularPart (η a) univ :=
  (measurable_lintegral_comp_rnDeriv hg κ η).add
    (((Measure.measurable_coe .univ).comp (κ.measurable_singularPart η)).const_mul c)

end ProbabilityTheory.Kernel
