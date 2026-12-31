/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Tangent.FibreMeasure

/-!
# Checks for the fibre measures of a varifold

* *The varifold of a plane.* The fibre measures of `v(T, 1)`, for a `k`-plane `T`, are the Dirac
  mass at `T` (`ae_fibreMeasure_rectifiableVarifold_range`).
* *The weight does not determine the fibre measures.* The varifold of a line `a + ℝu` carrying the
  constant plane `P` has fibre measures `δ_P`, whatever the plane `P`
  (`ae_fibreMeasure_lineVarifold`), although its weight does not depend on `P`
  (`Euclidean.weight_lineVarifold`).
* *A fibre measure that is not a Dirac mass.* The sum of the varifolds of one line carrying the
  planes `P` and `Q` has fibre measures `½ δ_P + ½ δ_Q` (`ae_fibreMeasure_lineVarifold_add`). For
  `P ≠ Q` it therefore has a tangent space at almost no point of the line
  (`ae_not_hasTangentSpace_lineVarifold_add`).
-/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace Euclidean
open scoped ENNReal NNReal

namespace TauCeti.Examples.VarifoldFibreMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {a u : E}

/-- The fibre measures of the varifold of a plane `T` are the Dirac mass at `T`. -/
theorem ae_fibreMeasure_rectifiableVarifold_range (T : grassmannian ℝ E k)
    [SigmaFinite (rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1).fst] :
    ∀ᵐ x ∂(rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1).fst,
      fibreMeasure (rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) x =
        Measure.dirac T :=
  ae_fibreMeasure_eq_dirac_iff.2 (ae_snd_eq_rectifiableVarifold_range T)

/-- The fibre measures of a line carrying the constant plane `P` are the Dirac mass at `P`. -/
theorem ae_fibreMeasure_lineVarifold (P : grassmannian ℝ E k)
    [SigmaFinite (lineVarifold a u P).fst] :
    ∀ᵐ x ∂(lineVarifold a u P).fst, fibreMeasure (lineVarifold a u P) x = Measure.dirac P :=
  ae_fibreMeasure_eq_dirac_iff.2 (ae_snd_eq_lineVarifold a u P)

/-- The varifold of a line carrying the plane `P` is the product of a measure that does not depend
on `P` with the Dirac mass at `P`. -/
private theorem lineVarifold_eq_prod (P : grassmannian ℝ E k) :
    lineVarifold a u P =
      ((volume : Measure ℝ).map fun t ↦ (⟨a + t • u, by simp⟩ : (⊤ : Opens E))).prod
        (Measure.dirac P) := by
  rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop), lineVarifold_def]
  congr 1
  ext t : 1
  simp

/-- **A fibre measure that is not a Dirac mass.** One line carrying both `P` and `Q` has fibre
measures `½ δ_P + ½ δ_Q`. -/
theorem ae_fibreMeasure_lineVarifold_add (P Q : grassmannian ℝ E k)
    [SigmaFinite (lineVarifold a u P + lineVarifold a u Q).fst] :
    ∀ᵐ x ∂(lineVarifold a u P + lineVarifold a u Q).fst,
      fibreMeasure (lineVarifold a u P + lineVarifold a u Q) x =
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
  filter_upwards [fst_compProd_eq_iff.1 h] with x hx
  rw [← hx, Kernel.const_apply]

/-- One line carrying two different planes has a tangent space at almost no point. -/
theorem ae_not_hasTangentSpace_lineVarifold_add (hu : u ≠ 0) {P Q : grassmannian ℝ E k}
    (hPQ : P ≠ Q) :
    ∀ᵐ x ∂weight (lineVarifold a u P + lineVarifold a u Q),
      ∀ T θ, ¬ HasTangentSpace (lineVarifold a u P + lineVarifold a u Q) x T θ := by
  have := isFiniteMeasureOnCompacts_lineVarifold (a := a) hu P
  have := isFiniteMeasureOnCompacts_lineVarifold (a := a) hu Q
  rw [ae_weight_iff]
  filter_upwards [ae_fibreMeasure_lineVarifold_add P Q,
    ae_fibreMeasure_eq_dirac_of_hasTangentSpace] with x hx hx' T θ hT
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

end TauCeti.Examples.VarifoldFibreMeasure
