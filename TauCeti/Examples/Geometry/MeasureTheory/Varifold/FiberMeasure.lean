/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Tangent.FiberMeasure

/-!
# Checks for the fibre measures of a varifold

All statements hold at almost every point for the weight of the varifold.

* *The varifold of a plane.* The fibre measure of `v(T, 1)`, for a `k`-plane `T`, is almost
  everywhere the Dirac mass at `T` (`ae_fiberMeasure_rectifiableVarifold_range`).
* *The weight does not determine the fibre measures.* The varifold of a line `a + ℝu` carrying the
  constant plane `P` has fibre measure `δ_P` almost everywhere, whatever the plane `P`
  (`ae_fiberMeasure_lineVarifold`), although its weight does not depend on `P`
  (`Euclidean.weight_lineVarifold`).
* *A fibre measure that is not a Dirac mass.* The sum of the varifolds of one line carrying the
  planes `P` and `Q` has fibre measure `½ δ_P + ½ δ_Q` almost everywhere
  (`ae_fiberMeasure_lineVarifold_add`). For `P ≠ Q` it therefore has a tangent space at almost no
  point of the line (`ae_not_hasTangentSpace_lineVarifold_add`).
-/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace Euclidean
open scoped ENNReal NNReal

namespace TauCeti.Examples.VarifoldFiberMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {a u : E}

/-- At almost every point for its weight, the fibre measure of the varifold of a plane `T` is the
Dirac mass at `T`. -/
theorem ae_fiberMeasure_rectifiableVarifold_range {W : Opens E} (T : grassmannian ℝ E k) :
    ∀ᵐ x ∂(rectifiableVarifold k W ((T : E →L[ℝ] E).range : Set E) 1).fst,
      fiberMeasure (rectifiableVarifold k W ((T : E →L[ℝ] E).range : Set E) 1) x =
        Measure.dirac T :=
  ae_fiberMeasure_eq_dirac_iff.2 (ae_snd_eq_rectifiableVarifold_range T)

/-- At almost every point of a line carrying the constant plane `P`, the fibre measure is the Dirac
mass at `P`. -/
theorem ae_fiberMeasure_lineVarifold (P : grassmannian ℝ E k)
    [SigmaFinite (lineVarifold a u P).fst] :
    ∀ᵐ x ∂(lineVarifold a u P).fst, fiberMeasure (lineVarifold a u P) x = Measure.dirac P :=
  ae_fiberMeasure_eq_dirac_iff.2 (ae_snd_eq_lineVarifold a u P)

/-- **A fibre measure that is not a Dirac mass.** At almost every point of a line carrying both `P`
and `Q`, the fibre measure is `½ δ_P + ½ δ_Q`. -/
theorem ae_fiberMeasure_lineVarifold_add (P Q : grassmannian ℝ E k)
    [SigmaFinite (lineVarifold a u P + lineVarifold a u Q).fst] :
    ∀ᵐ x ∂(lineVarifold a u P + lineVarifold a u Q).fst,
      fiberMeasure (lineVarifold a u P + lineVarifold a u Q) x =
        (2⁻¹ : ℝ≥0∞) • Measure.dirac P + (2⁻¹ : ℝ≥0∞) • Measure.dirac Q := by
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac P + (2⁻¹ : ℝ≥0∞) • Measure.dirac Q) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have h : (lineVarifold a u P + lineVarifold a u Q).fst ⊗ₘ
      Kernel.const _ ((2⁻¹ : ℝ≥0∞) • Measure.dirac P + (2⁻¹ : ℝ≥0∞) • Measure.dirac Q) =
        lineVarifold a u P + lineVarifold a u Q := by
    rw [Measure.compProd_const]
    simp only [lineVarifold_eq_prod]
    set μ := (volume : Measure ℝ).map fun t ↦ (⟨a + t • u, by simp⟩ : (⊤ : Opens E))
    have hfst : (μ.prod (Measure.dirac P) + μ.prod (Measure.dirac Q)).fst = (2 : ℝ≥0∞) • μ := by
      rw [Measure.fst_add, Measure.fst_prod, Measure.fst_prod, two_smul]
    rw [hfst, Measure.prod_smul_left, Measure.prod_add, Measure.prod_smul_right,
      Measure.prod_smul_right, smul_add, smul_smul, smul_smul,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul, one_smul]
  filter_upwards [compProd_eq_iff_ae_eq_fiberMeasure.1 h] with x hx
  rw [← hx, Kernel.const_apply]

/-- One line carrying two different planes has a tangent space at almost no point. -/
theorem ae_not_hasTangentSpace_lineVarifold_add (hu : u ≠ 0) {P Q : grassmannian ℝ E k}
    (hPQ : P ≠ Q) :
    ∀ᵐ x ∂weight (lineVarifold a u P + lineVarifold a u Q),
      ∀ T θ, ¬ HasTangentSpace (lineVarifold a u P + lineVarifold a u Q) x T θ := by
  have := isFiniteMeasureOnCompacts_lineVarifold (a := a) hu P
  have := isFiniteMeasureOnCompacts_lineVarifold (a := a) hu Q
  rw [ae_weight_iff]
  filter_upwards [ae_fiberMeasure_lineVarifold_add P Q,
    ae_fiberMeasure_eq_dirac_of_hasTangentSpace] with x hx hx' T θ hT
  -- A Dirac mass that charges both `P` and `Q` forces `P = T = Q`.
  have h := hx.symm.trans (hx' T θ hT)
  have hP : P = T := by
    by_contra hne
    have := congr($h {P})
    simp [Ne.symm hne] at this
  have hQ : Q = T := by
    by_contra hne
    have := congr($h {Q})
    simp [Ne.symm hne] at this
  exact hPQ (hP.trans hQ.symm)

end TauCeti.Examples.VarifoldFiberMeasure
