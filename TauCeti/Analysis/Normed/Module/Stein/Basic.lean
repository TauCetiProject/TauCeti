/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Coordinate Stein constants on finite probability spaces

For a family of vectors, the coordinate Stein test compares the L¹ norm after taking
successive scalar conditional expectations with the L∞ norm before conditioning.
Each experiment selects distinct family indices, in any order. Atom masses are arbitrary.
The optimal constant takes values in the extended nonnegative reals and is infinite when
no finite bound exists. Every finite optimal constant is attained. The infimum and
attainment argument follows `TauCeti.UMD.cubeBound_iff_beta_le`: every finite experiment
has a finite denominator.

These finite experiments are the coordinate tests used in tensor-product lower bounds
for iterated mixed norms. No reduction from arbitrary probability spaces is asserted here.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Definition 3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 315–318.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable (𝕜 : Type*) {ι E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : ι → E)

/-- A coordinate Stein bound tested on finite probability spaces with arbitrary atom masses.
The embedding selects distinct coordinates, with no restriction on their order. -/
def CoordinateSteinBound (C : ℝ≥0) : Prop :=
  ∀ (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (n : ℕ)
    (i : Fin n ↪ ι) (a : Fin n → Fin N → 𝕜),
    eLpNorm (fun ω ↦ ∑ j : Fin n, (μ[a j | F j] ω) • x (i j)) 1 μ ≤
      C * eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ

/-- The least finite-probability coordinate Stein bound, or infinity if none exists. -/
def coordinateSteinConstant : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // CoordinateSteinBound 𝕜 x C}, (C.val : ℝ≥0∞)

variable {𝕜 x} {C D : ℝ≥0}

/-- The finite-probability experiments defining a coordinate Stein bound. -/
theorem coordinateSteinBound_iff : CoordinateSteinBound 𝕜 x C ↔
    ∀ (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
      (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (n : ℕ)
      (i : Fin n ↪ ι) (a : Fin n → Fin N → 𝕜),
      eLpNorm (fun ω ↦ ∑ j : Fin n, (μ[a j | F j] ω) • x (i j)) 1 μ ≤
        C * eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ := Iff.rfl

/-- Increasing the constant preserves a coordinate Stein bound. -/
theorem CoordinateSteinBound.mono (h : CoordinateSteinBound 𝕜 x C) (hCD : C ≤ D) :
    CoordinateSteinBound 𝕜 x D := by
  intro N μ _ F n i a
  exact (h N μ F n i a).trans (mul_le_mul_left (by exact_mod_cast hCD) _)

/-- Every admissible bound bounds the coordinate Stein constant. -/
theorem CoordinateSteinBound.constant_le (h : CoordinateSteinBound 𝕜 x C) :
    coordinateSteinConstant 𝕜 x ≤ C :=
  iInf_le_of_le ⟨C, h⟩ le_rfl

/-- A lower bound on the constant is equivalent to a lower bound on every admissible bound. -/
theorem le_coordinateSteinConstant_iff {b : ℝ≥0∞} :
    b ≤ coordinateSteinConstant 𝕜 x ↔
      ∀ C : ℝ≥0, CoordinateSteinBound 𝕜 x C → b ≤ C := by
  simp only [coordinateSteinConstant, le_iInf_iff, Subtype.forall]

/-- Finite coordinate Stein constants are attained. -/
theorem coordinateSteinBound_iff_constant_le :
    CoordinateSteinBound 𝕜 x C ↔ coordinateSteinConstant 𝕜 x ≤ C := by
  refine ⟨CoordinateSteinBound.constant_le, fun h ↦ ?_⟩
  obtain ⟨D, _⟩ := iInf_lt_iff.mp (h.trans_lt ENNReal.coe_lt_top :
    (⨅ D : {D : ℝ≥0 // CoordinateSteinBound 𝕜 x D}, (D.val : ℝ≥0∞)) < ∞)
  have : Nonempty {D : ℝ≥0 // CoordinateSteinBound 𝕜 x D} := ⟨D⟩
  intro N μ _ F n i a
  have hfinite : eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ ≠ ∞ :=
    (eLpNorm_lt_top_of_finite .of_discrete).ne
  calc
    _ ≤ (⨅ D : {D : ℝ≥0 // CoordinateSteinBound 𝕜 x D}, (D.val : ℝ≥0∞)) *
        eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ := by
      rw [ENNReal.iInf_mul (by simp [hfinite])]
      exact le_iInf fun D ↦ D.property N μ F n i a
    _ ≤ C * eLpNorm (fun ω ↦ ∑ j, a j ω • x (i j)) ∞ μ := mul_le_mul_left h _

/-- A finite optimal constant provides a coordinate Stein bound. -/
theorem coordinateSteinBound_toNNReal (h : coordinateSteinConstant 𝕜 x ≠ ∞) :
    CoordinateSteinBound 𝕜 x (coordinateSteinConstant 𝕜 x).toNNReal := by
  rw [coordinateSteinBound_iff_constant_le, ENNReal.coe_toNNReal h]

end TauCeti
