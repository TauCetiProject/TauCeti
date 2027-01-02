/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import Mathlib.Probability.Kernel.Defs
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.BoundedDensity
import TauCeti.MeasureTheory.VectorMeasure.Random

/-!
# Densities of averages of random vector measures on a sub-σ-algebra

Let `μ : Ω → VectorMeasure X F` be a random vector measure, dominated by an s-finite kernel `κ` of
positive measures, and let `P` be a measure on `Ω`. Averaging gives the set function
`S ↦ ∫ ω, μ ω {x | (x, ω) ∈ S} ∂P` on the measurable subsets of `X × Ω`. Let `m` be a
sub-σ-algebra of the product σ-algebra, let `R` be a measurable region, and let `ρ` be a measure,
finite on `R`, which dominates the average of `κ` on the intersections with `R` of the sets of `m`.
If `F` has
the Radon–Nikodým property with respect to the restriction to `m` of `ρ.restrict R`, then the
average of `μ` has, on these intersections, an `m`-measurable density with respect to `ρ`, with
values in the closed unit ball. Neither `ρ` nor the average of `κ` needs to be finite outside
`R`, and `R` may be the whole space.

The measure `ρ` need not dominate the average of `κ` on the whole product σ-algebra. This is the
situation of compensators: `m` is the predictable σ-algebra on `time × Ω`, the `μ ω` are the
Stieltjes measures of the paths of a process of integrable variation, and `ρ` is the Doléans measure
of the compensator of its variation process.

## Main statement

* `TauCeti.HasRNPWith.exists_setIntegral_eq_integral_preimage_prodMk_right_inter`: existence of
  the density. For a space with the Radon–Nikodým property, `TauCeti.HasRNP.hasRNPWith` gives the
  assumption.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.

## Provenance

The construction follows the proof of `HasFiniteVariation.exists_isStronglyPredictable_density` in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/Banach.lean` by Rémy Degenne. There the statement is for the predictable
σ-algebra and the Stieltjes measures of the paths of a process.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X Ω F : Type*} {mX : MeasurableSpace X} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Density of the average of a random vector measure.** Let `μ` be a random `F`-valued vector
measure dominated, for `P`-almost every `ω`, by an s-finite kernel `κ`. Let `m` be a sub-σ-algebra
of the product σ-algebra, `R` a measurable set, which need not be in `m`, and `ρ` a measure, finite
on `R`, such that `∫⁻ ω, κ ω {x | (x, ω) ∈ S ∩ R} ∂P ≤ ρ (S ∩ R)` for every `S` in `m`. If `F` has
the Radon–Nikodým property with respect to the restriction to `m` of `ρ.restrict R`, then there is
an `m`-measurable function `g` with `‖g‖ ≤ 1` such that
`∫ p in S ∩ R, g p ∂ρ = ∫ ω, μ ω {x | (x, ω) ∈ S ∩ R} ∂P` for every `S` in `m`. -/
theorem HasRNPWith.exists_setIntegral_eq_integral_preimage_prodMk_right_inter {P : Measure Ω}
    {μ : Ω → VectorMeasure X F}
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s)
    {κ : Kernel Ω X} [IsSFiniteKernel κ]
    (hμκ : ∀ᵐ ω ∂P, ∀ s, MeasurableSet s → ‖μ ω s‖ₑ ≤ κ ω s)
    {m : MeasurableSpace (X × Ω)} (hm : m ≤ mX.prod mΩ)
    {ρ : @Measure (X × Ω) (mX.prod mΩ)} {R : Set (X × Ω)} [IsFiniteMeasure (ρ.restrict R)]
    (hR : MeasurableSet[mX.prod mΩ] R)
    (hρ : ∀ S, MeasurableSet[m] S → ∫⁻ ω, κ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P ≤ ρ (S ∩ R))
    (hF : HasRNPWith F ((ρ.restrict R).trim hm)) :
    ∃ g : X × Ω → F, StronglyMeasurable[m] g ∧ (∀ p, ‖g p‖ ≤ 1) ∧
      ∀ S, MeasurableSet[m] S →
        ∫ p in S ∩ R, g p ∂ρ = ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P := by
  have hρR : ρ R ≠ ∞ := by simpa using measure_ne_top (ρ.restrict R) univ
  obtain ⟨ν, hν, hν_le⟩ := VectorMeasure.exists_eq_integral_preimage_prodMk_right_inter hμ hμκ
    hR (ne_top_of_le_ne_top hρR (by simpa using hρ univ (@MeasurableSet.univ _ m)))
  have : IsFiniteMeasure ((ρ.restrict R).trim hm) := isFiniteMeasure_trim hm
  have hνρ (S : Set (X × Ω)) (hS : MeasurableSet[m] S) :
      ‖ν.trim hm S‖ₑ ≤ (ρ.restrict R).trim hm S := by
    rw [VectorMeasure.trim_measurableSet_eq hm hS, trim_measurableSet_eq hm hS,
      Measure.restrict_apply (hm S hS)]
    exact (hν_le S (hm S hS)).trans (hρ S hS)
  have : IsFiniteMeasure (ν.trim hm).variation :=
    isFiniteMeasure_of_le _ (VectorMeasure.variation_le_of_forall_eNorm_le hνρ)
  obtain ⟨g, hg, hg_le, hgν⟩ :=
    hF.exists_withDensityᵥ_eq_of_forall_eNorm_le (ν.trim hm) (C := 1) (by simpa using hνρ)
  replace hg_le (p : X × Ω) : ‖g p‖ ≤ 1 := by simpa using hg_le p
  refine ⟨g, hg, hg_le, fun S hS ↦ ?_⟩
  have hg_int : Integrable g ((ρ.restrict R).trim hm) :=
    .of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hg_le)
  rw [← Measure.restrict_restrict (hm S hS), setIntegral_trim hm hg hS,
    ← withDensityᵥ_apply hg_int hS, hgν, VectorMeasure.trim_measurableSet_eq hm hS, hν S (hm S hS)]

end TauCeti
