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
# Densities of images and restrictions of measures

If `μ ≪ ν` and the image of `ν` by a measurable map `g` is σ-finite, the density of the images of
`μ` and `ν` by `g`, composed with `g`, is `ν`-almost everywhere equal to the conditional expectation
of `dμ/dν` given `g`. Mathlib's `MeasureTheory.rnDeriv_map` is this statement for a finite measure
`μ`. Here `μ` need not be finite, nor σ-finite. The proof does not go through real-valued functions:
it compares the integrals of the two sides on the sets `g ⁻¹' t`, which are all equal to
`μ (g ⁻¹' t)`, finite or not.

It follows that the integral of a function of the density of the images, or of the restrictions to a
sub-σ-algebra on which `ν` is σ-finite, is the integral of the same function of a conditional
expectation of `dμ/dν`.

## Main results

* `TauCeti.MeasureTheory.rnDeriv_map_ae_eq_condLExp`: the density of the images is a conditional
  expectation of the density.
* `TauCeti.MeasureTheory.lintegral_comp_rnDeriv_map_eq`,
  `TauCeti.MeasureTheory.lintegral_comp_rnDeriv_trim_eq`: the integrals of a function of the density
  of the images and of the restrictions, in terms of a conditional expectation of `dμ/dν`.

## Provenance

`lintegral_comp_rnDeriv_map_eq` and `lintegral_comp_rnDeriv_trim_eq` are adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2024 Rémy Degenne: file `Statlib/Divergence/FDiv/Trim.lean` by
Rémy Degenne, declarations `fDiv_map_eq_lintegral_mixtureFun_condLExp` and
`fDiv_trim_eq_lintegral_mixtureFun_condLExp`, which are about `f`-divergences of finite measures.
The Statlib file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds), by Rémy Degenne and Lorenzo Luccioli.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace TauCeti.MeasureTheory

variable {X Y : Type*} {m mX : MeasurableSpace X} {mY : MeasurableSpace Y} {μ ν : Measure X}
  {φ : ℝ≥0∞ → ℝ≥0∞}

/-- Let `μ ≪ ν`, and let `g` be a measurable map for which the image of `ν` is σ-finite. The density
of the images of `μ` and `ν` by `g`, evaluated at `g x`, is `ν`-almost everywhere equal to the
conditional expectation of `dμ/dν` given `g`. For `μ` finite this is Mathlib's
`MeasureTheory.rnDeriv_map`. -/
theorem rnDeriv_map_ae_eq_condLExp (hμν : μ ≪ ν) {g : X → Y} (hg : Measurable g)
    [hσ : SigmaFinite (ν.map g)] :
    (fun x ↦ (μ.map g).rnDeriv (ν.map g) (g x)) =ᵐ[ν] ν⁻[μ.rnDeriv ν | mY.comap g] := by
  have : SigmaFinite (ν.trim hg.comap_le) :=
    (hg.measurePreserving ν).sigmaFinite_trim_comap_iff.2 hσ
  have : SigmaFinite ν := .of_map _ hg.aemeasurable hσ
  have : SFinite μ := sfinite_of_absolutelyContinuous hμν
  have hmeas := Measure.measurable_rnDeriv (μ.map g) (ν.map g)
  refine ae_eq_condLExp hg.comap_le ν _ (hmeas.comp (comap_measurable g)) ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [← setLIntegral_map ht hmeas hg, Measure.setLIntegral_rnDeriv' (hμν.map hg) ht,
    Measure.setLIntegral_rnDeriv' hμν (hg ht), Measure.map_apply hg ht]

/-- Let `μ ≪ ν`, and let `g` be a measurable map for which the image of `ν` is σ-finite. The
integral of a function `φ` of the density of the images of `μ` and `ν` by `g` is the integral of `φ`
of the conditional expectation of `dμ/dν` given `g`. The function `φ` only has to be almost
everywhere measurable for the image of `ν` by this conditional expectation. -/
theorem lintegral_comp_rnDeriv_map_eq (hμν : μ ≪ ν) {g : X → Y} (hg : Measurable g)
    [SigmaFinite (ν.map g)] (hφ : AEMeasurable φ (ν.map (ν⁻[μ.rnDeriv ν | mY.comap g]))) :
    ∫⁻ y, φ ((μ.map g).rnDeriv (ν.map g) y) ∂ν.map g =
      ∫⁻ x, φ (ν⁻[μ.rnDeriv ν | mY.comap g] x) ∂ν := by
  have hmeas := Measure.measurable_rnDeriv (μ.map g) (ν.map g)
  have hae : (μ.map g).rnDeriv (ν.map g) ∘ g =ᵐ[ν] ν⁻[μ.rnDeriv ν | mY.comap g] :=
    rnDeriv_map_ae_eq_condLExp hμν hg
  rw [← Measure.map_congr hae, ← Measure.map_map hmeas hg] at hφ
  exact (lintegral_map' (hφ.comp_aemeasurable hmeas.aemeasurable) hg.aemeasurable).trans
    (lintegral_congr_ae (hae.fun_comp φ))

/-- Let `μ ≪ ν`, and let `m` be a sub-σ-algebra on which `ν` is σ-finite. The integral of a function
`φ` of the density of the restrictions of `μ` and `ν` to `m` is the integral of `φ` of the
conditional expectation of `dμ/dν` given `m`. The function `φ` only has to be almost everywhere
measurable for the image of `ν` by this conditional expectation. -/
theorem lintegral_comp_rnDeriv_trim_eq (hμν : μ ≪ ν) (hm : m ≤ mX)
    [hσ : SigmaFinite (ν.trim hm)] (hφ : AEMeasurable φ (ν.map (ν⁻[μ.rnDeriv ν | m]))) :
    ∫⁻ x, φ ((μ.trim hm).rnDeriv (ν.trim hm) x) ∂ν.trim hm =
      ∫⁻ x, φ (ν⁻[μ.rnDeriv ν | m] x) ∂ν := by
  rw [trim_eq_map] at hσ
  simp_rw [trim_eq_map]
  rw [lintegral_comp_rnDeriv_map_eq hμν (measurable_id'' hm) (by rwa [MeasurableSpace.comap_id]),
    MeasurableSpace.comap_id]

end TauCeti.MeasureTheory
