/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Finite representability and mask constants

An entrywise multiplier estimate for double random sums passes to a finitely representable
space with exactly the same constant. Every finite array lies in a finite-dimensional span,
so the existing Lᵖ comparison theorem for almost isometric embeddings applies to its
randomizations. This finite-test transfer allows any coefficient law and every moment,
including infinity.

For a sign-symmetric unimodular probability law, finite representability therefore decreases
both the full and triangular mask constants. In particular a triangular truncation obstruction
on finite-dimensional operator spaces also obstructs any space in which all those spaces are
finitely representable. This is the local stability principle used to connect triangular
truncation to finite cotype.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 97–98, and §7.5.c, pp. 137–140.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti

section NormedField

variable {𝕜 E F ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] [Fintype κ]
  {ν : Measure 𝕜} {s C : ℝ≥0∞}

/-- A fixed entrywise multiplier bound in double random norm passes to every finitely
representable space with the same constant. No assumptions on the law or moment are needed. -/
theorem FinitelyRepresentable.doubleNorm_smul_le (h : FinitelyRepresentable 𝕜 E F)
    (a : ι × κ → 𝕜)
    (hF : ∀ y : ι × κ → F, doubleNorm ν s (a • y) ≤ C * doubleNorm ν s y) (x : ι × κ → E) :
    doubleNorm ν s (a • x) ≤ C * doubleNorm ν s x := by
  classical
  let S := Submodule.span 𝕜 (Set.range x)
  let : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x)
  let y : ι × κ → S := fun ij ↦ ⟨x ij, Submodule.subset_span ⟨ij, rfl⟩⟩
  have hnorm (b : ι × κ → 𝕜) : doubleNorm ν s (b • y) = doubleNorm ν s (b • x) := by
    simpa [doubleNorm_def, Function.comp_def, y] using
      (S.subtypeₗᵢ.eLpNorm_comp
        (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • (b • y) (i, j))
        s ((Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν))).symm
  have htest : doubleNorm ν s (a • y) ≤ C * doubleNorm ν s y := by
    rw [doubleNorm_def, doubleNorm_def]
    apply (h.submodule S).eLpNorm_le_of_forall_comp
      (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) (a • y)).aestronglyMeasurable
      (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) y).aestronglyMeasurable
    intro T
    simpa only [Function.comp_def, _root_.map_sum, map_smul, Pi.smul_apply', doubleNorm_def] using
      hF (fun ij ↦ T (y ij))
  have hnorm_one : doubleNorm ν s y = doubleNorm ν s x := by
    simpa only [one_smul] using hnorm (1 : ι × κ → 𝕜)
  simpa only [hnorm a, hnorm_one] using htest

end NormedField

open TypeCotype

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant] {s : ℝ≥0∞} {M : Mask}

/-- Finite representability decreases both mask constants for a sign-symmetric unimodular
probability law, at every moment including infinity. -/
theorem FinitelyRepresentable.maskConst_le (h : FinitelyRepresentable 𝕜 E F)
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) : maskConst E M ν s ≤ maskConst F M ν s := by
  apply maskConst_le_of_forall
  intro n x a ha
  exact h.doubleNorm_smul_le a (fun y ↦ doubleNorm_smul_le_maskConst_mul hν y ha) x

end TauCeti
