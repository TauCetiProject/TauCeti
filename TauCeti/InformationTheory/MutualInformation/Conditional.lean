/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.Prod
public import TauCeti.InformationTheory.MutualInformation.Basic
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditional mutual information

Let `κ : Kernel γ (α × β)` and let `ν` be a measure on `γ`. The conditional mutual information is

`condMutualInfo κ ν = klDiv (ν ⊗ₘ κ) (ν ⊗ₘ (κ.fst ×ₖ κ.snd))`.

If `Z` has law `ν` and `(X, Y)` has conditional law `κ Z` given `Z`, this is `I(X; Y | Z)`, the
divergence from the joint law of the three variables to the law under which `X` and `Y` are
conditionally independent given `Z` with the same conditional laws. This definition makes sense on
all measurable spaces. When `κ` is a finite kernel, `ν` is a finite measure, and `γ` is countable or
`α × β` is countably generated, it is the integral under `ν` of the mutual informations of the
measures `κ z`, which is their average if `ν` is a probability measure.

## Main definitions

* `ProbabilityTheory.Kernel.condMutualInfo κ ν`: the conditional mutual information.

## Main results

* `ProbabilityTheory.Kernel.condMutualInfo_eq_lintegral`:
  `condMutualInfo κ ν = ∫⁻ z, (κ z).mutualInfo ∂ν`, under the hypotheses above.
* `ProbabilityTheory.Kernel.condMutualInfo_eq_zero_iff`: for finite `κ` and `ν`, it is zero exactly
  under conditional independence.
* `ProbabilityTheory.Kernel.condMutualInfo_const`: for a constant kernel it is the mutual
  information, scaled by the mass of `ν`, if `ν` and the value of the kernel are finite.
* `ProbabilityTheory.Kernel.condMutualInfo_map_swap`: symmetry, for a finite kernel and a σ-finite
  measure.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/MutualInformation/Basic.lean` by Rémy Degenne, declarations
`condMutualInfo`, `condMutualInfo_eq_lintegral`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ}

/-- The conditional mutual information of a kernel `κ` into a product, for a measure `ν` on its
source: the divergence from `ν ⊗ₘ κ` to the measure in which `κ` is replaced by the product of its
marginals. -/
noncomputable def condMutualInfo (κ : Kernel γ (α × β)) (ν : Measure γ) : ℝ≥0∞ :=
  klDiv (ν ⊗ₘ κ) (ν ⊗ₘ (κ.fst ×ₖ κ.snd))

/-- The defining formula of the conditional mutual information. -/
theorem condMutualInfo_def (κ : Kernel γ (α × β)) (ν : Measure γ) :
    condMutualInfo κ ν = klDiv (ν ⊗ₘ κ) (ν ⊗ₘ (κ.fst ×ₖ κ.snd)) :=
  (rfl)

@[simp]
theorem condMutualInfo_zero_measure (κ : Kernel γ (α × β)) : condMutualInfo κ 0 = 0 := by
  simp [condMutualInfo_def]

/-- The conditional mutual information of a finite kernel `κ`, for a finite measure `ν`, is the
integral under `ν` of the mutual informations of the measures `κ z`, if `γ` is countable or `α × β`
is countably generated. If `ν` is a probability measure, this is an average. -/
theorem condMutualInfo_eq_lintegral [MeasurableSpace.CountableOrCountablyGenerated γ (α × β)]
    (κ : Kernel γ (α × β)) [IsFiniteKernel κ] (ν : Measure γ) [IsFiniteMeasure ν] :
    condMutualInfo κ ν = ∫⁻ z, (κ z).mutualInfo ∂ν := by
  simp_rw [condMutualInfo_def, TauCeti.klDiv_compProd_right, Measure.mutualInfo_def,
    Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply, Measure.fst, Measure.snd]

/-- The conditional mutual information of finite `κ` and `ν` is zero exactly when the joint measure
does not change if `κ` is replaced by the product of its marginals, that is, under conditional
independence. -/
theorem condMutualInfo_eq_zero_iff {κ : Kernel γ (α × β)} [IsFiniteKernel κ] {ν : Measure γ}
    [IsFiniteMeasure ν] :
    condMutualInfo κ ν = 0 ↔ ν ⊗ₘ κ = ν ⊗ₘ (κ.fst ×ₖ κ.snd) := by
  rw [condMutualInfo_def, klDiv_eq_zero_iff]

/-- Conditioning on a variable independent of the pair: the conditional mutual information of a
constant kernel is the mutual information of its value, scaled by the mass of `ν`. -/
@[simp]
theorem condMutualInfo_const (ν : Measure γ) [IsFiniteMeasure ν] (ρ : Measure (α × β))
    [IsFiniteMeasure ρ] : condMutualInfo (Kernel.const γ ρ) ν = ν Set.univ * ρ.mutualInfo := by
  have h : (Kernel.const γ ρ).fst ×ₖ (Kernel.const γ ρ).snd =
      Kernel.const γ (ρ.fst.prod ρ.snd) := by
    rw [Kernel.fst_const, Kernel.snd_eq, Kernel.map_const _ measurable_snd, ← Measure.snd,
      Kernel.prod_const]
  rw [condMutualInfo_def, h, Measure.compProd_const, Measure.compProd_const,
    Measure.klDiv_prod_right, Measure.mutualInfo_def]

/-- The conditional mutual information of a finite kernel, for a σ-finite measure, is symmetric. -/
@[simp]
theorem condMutualInfo_map_swap (κ : Kernel γ (α × β)) [IsFiniteKernel κ] (ν : Measure γ)
    [SigmaFinite ν] : condMutualInfo (κ.map Prod.swap) ν = condMutualInfo κ ν := by
  have hprod : (κ.map Prod.swap).fst ×ₖ (κ.map Prod.swap).snd =
      (κ.fst ×ₖ κ.snd).map Prod.swap := by
    rw [Kernel.map_prod_swap, ← Kernel.swapRight_eq, Kernel.fst_swapRight, Kernel.snd_swapRight]
  rw [condMutualInfo_def, condMutualInfo_def, hprod, Measure.compProd_map measurable_swap,
    Measure.compProd_map measurable_swap]
  simpa only [MeasurableEquiv.coe_prodCongr, MeasurableEquiv.coe_refl,
    MeasurableEquiv.coe_prodComm] using Measure.klDiv_map_measurableEquiv (ν ⊗ₘ κ)
      (ν ⊗ₘ (κ.fst ×ₖ κ.snd)) ((MeasurableEquiv.refl γ).prodCongr MeasurableEquiv.prodComm)

end ProbabilityTheory.Kernel
