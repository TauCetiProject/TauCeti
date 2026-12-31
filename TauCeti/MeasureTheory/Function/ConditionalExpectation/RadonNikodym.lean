/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Dynamics.Ergodic.MeasurePreserving

/-!
# Densities of images of s-finite measures

If `μ ≪ ν`, the density of the images of `μ` and `ν` by a measurable map `g`, composed with `g`, is
the conditional expectation of `dμ/dν` given `g`. Mathlib's `MeasureTheory.rnDeriv_map` is this
statement for a finite measure `μ`. Here `μ` is s-finite. The proof does not go through real-valued
functions: it compares the integrals of the two sides on the sets `g ⁻¹' t`, which are all equal to
`μ (g ⁻¹' t)`, finite or not.

## Main results

* `TauCeti.MeasureTheory.rnDeriv_map_ae_eq_condLExp`: the density of the images is a conditional
  expectation of the density.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace TauCeti.MeasureTheory

variable {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y} {μ ν : Measure X}

/-- Let `μ ≪ ν` with `μ` s-finite, and let `g` be a measurable map for which the image of `ν` is
σ-finite. The density of the images of `μ` and `ν` by `g`, evaluated at `g x`, is `ν`-almost
everywhere equal to the conditional expectation of `dμ/dν` given `g`. For `μ` finite this is
Mathlib's `MeasureTheory.rnDeriv_map`. -/
theorem rnDeriv_map_ae_eq_condLExp [SFinite μ] (hμν : μ ≪ ν) {g : X → Y} (hg : Measurable g)
    [hσ : SigmaFinite (ν.map g)] :
    (fun x ↦ (μ.map g).rnDeriv (ν.map g) (g x)) =ᵐ[ν] ν⁻[μ.rnDeriv ν | mY.comap g] := by
  have : SigmaFinite (ν.trim hg.comap_le) :=
    (hg.measurePreserving ν).sigmaFinite_trim_comap_iff.2 hσ
  have : SigmaFinite ν := .of_map _ hg.aemeasurable hσ
  have hmeas := Measure.measurable_rnDeriv (μ.map g) (ν.map g)
  refine ae_eq_condLExp hg.comap_le ν _ (hmeas.comp (comap_measurable g)) ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [← setLIntegral_map ht hmeas hg, Measure.setLIntegral_rnDeriv' (hμν.map hg) ht,
    Measure.setLIntegral_rnDeriv' hμν (hg ht), Measure.map_apply hg ht]

end TauCeti.MeasureTheory
