/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Module

/-!
# Diagonal coordinate boxes over a local field

`TauCeti.uniformizerBox` scales each factor of the integer box by a power of a fixed scalar.
`MeasureTheory.Measure.measure_uniformizerBox` computes its normalized Haar volume
using `MeasureTheory.Measure.addHaar_image_mulVec_of_isNonarchimedeanLocalField`
and `Matrix.det_diagonal`.
-/

public section

open Set ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace TauCeti

variable {K ι : Type*} [Field K] [ValuativeRel K]

/-- The box with `i`-th factor `π ^ (e i) • 𝒪[K]`, typically for a uniformizer `π`.
Integer exponents allow both dilations and contractions. -/
noncomputable def uniformizerBox (π : K) (e : ι → ℤ) : Set (ι → K) :=
  univ.pi fun i ↦ (π ^ e i) • (𝒪[K] : Set K)

/-- Membership in `uniformizerBox π e` is membership in the scaled valuation ring at each
coordinate. -/
@[simp]
theorem uniformizerBox_mem_iff {π : K} {e : ι → ℤ} {x : ι → K} :
    x ∈ uniformizerBox π e ↔ ∀ i, x i ∈ (π ^ e i) • (𝒪[K] : Set K) :=
  mem_univ_pi

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {K ι : Type*} [Field K] [ValuativeRel K]

/-- The diagonal scaling map sends the integer box onto the corresponding uniformizer box. -/
theorem image_diagonal_mulVec_integerBox [Fintype ι] [DecidableEq ι] (π : K) (e : ι → ℤ) :
    (Matrix.diagonal fun i ↦ π ^ e i).mulVec '' integerBox K ι = uniformizerBox π e := by
  have hdiag : (Matrix.diagonal fun i ↦ π ^ e i).mulVec =
      Pi.map (fun i (x : K) ↦ (π ^ e i) * x) :=
    funext fun _ ↦ funext fun _ ↦ Matrix.mulVec_diagonal ..
  rw [hdiag, integerBox_def, Set.piMap_image_univ_pi]
  ext x
  simp only [mem_univ_pi, ← smul_eq_mul, Set.image_smul, uniformizerBox_mem_iff]

/-- For a translation-invariant measure `μ` giving the integer box mass one, the volume of
`uniformizerBox π e` is the product of the normalized absolute values of its scaling factors. -/
theorem measure_uniformizerBox [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype ι]
    [MeasurableSpace (ι → K)] [BorelSpace (ι → K)]
    (μ : Measure (ι → K)) [μ.IsAddLeftInvariant] (π : K) (e : ι → ℤ)
    (hμ : μ (integerBox K ι) = 1) :
    μ (uniformizerBox π e) =
      ∏ i, (normalizedAbsoluteValue K (π ^ e i) : ℝ≥0∞) := by
  classical
  have hpos : (interior (integerBox K ι)).Nonempty := by
    rw [isOpen_integerBox.interior_eq]
    exact ⟨0, by simp⟩
  have : μ.IsAddHaarMeasure :=
    isAddHaarMeasure_of_isCompact_nonempty_interior μ _ isCompact_integerBox hpos
      (by simp [hμ]) (by simp [hμ])
  let A : Matrix ι ι K := Matrix.diagonal fun i ↦ π ^ e i
  have hbox : A.mulVec '' integerBox K ι = uniformizerBox π e :=
    image_diagonal_mulVec_integerBox π e
  have hA : A.det = ∏ i, π ^ e i := Matrix.det_diagonal
  have hdet : ((normalizedAbsoluteValue K A.det : ℝ≥0) : ℝ≥0∞) =
      ∏ i, (normalizedAbsoluteValue K (π ^ e i) : ℝ≥0∞) := by
    rw [hA, map_prod]
    exact map_prod (ENNReal.ofNNRealHom.comp (NNRat.castHom ℝ≥0)) _ _
  calc
    μ (uniformizerBox π e) = μ (A.mulVec '' (integerBox K ι)) := congrArg μ hbox.symm
    _ = _ := by
      rw [addHaar_image_mulVec_of_isNonarchimedeanLocalField μ A, hμ, mul_one, hdet]

end MeasureTheory.Measure
