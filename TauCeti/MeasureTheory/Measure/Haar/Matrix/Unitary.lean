/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Cayley
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.GramDensity
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Haar probability on `U(n)` in Hermitian Cayley coordinates

The Cayley transform `H ↦ (1 + i H) (1 - i H)⁻¹` maps the Hermitian matrices to the unitary group
(`Matrix.UnitaryGroup.cayley`). In these coordinates the Haar probability of `U(n)` has the density
`(2 ^ n² / vol U(n)) |det (1 - i H)|^(-2 n)` with respect to Lebesgue measure on the Hermitian
matrices (`TauCeti.hermitianLebesgue`), where `vol U(n) = TauCeti.unitaryGroupVolume n`.

This is the case of the identity form of the Cayley measure
(`Matrix.unitaryGroupOf.cayleyMeasure`), whose total mass is `vol U(n)`, transferred from the
unitary group `Matrix.unitaryGroupOf 1` inside `GL n ℂ` to `Matrix.unitaryGroup (Fin n) ℂ`. The
chart of that measure at a skew-Hermitian matrix `S` is the Cayley transform of `H = -i S / 2`,
which gives the factor `2 ^ n²`.

## Main results

* `Matrix.UnitaryGroup.lintegral_haarProb_eq_lintegral_cayley`: integrals for the Haar probability
  of `U(n)` in Cayley coordinates.

## References

* L. K. Hua, *Harmonic Analysis of Functions of Several Complex Variables in the Classical Domains*,
  American Mathematical Society (1963), Chapter III.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Module Set
open scoped ENNReal TauCeti.SelfAdjointMatrix

namespace Matrix.UnitaryGroup

variable {n : ℕ}

/-- The Cayley chart of the unitary group of the identity form at a skew-Hermitian matrix `S`, with
its density, is the Cayley transform of the Hermitian matrix `-i S / 2`. -/
private theorem cayleyDensity_one_mul_cayleyChartUnitary_one (F : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞)
    (S : skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    unitaryGroupOf.cayleyDensity 1 S *
        F ((unitaryGroupOf.cayleyChartUnitary 1 S : unitaryGroupOf 1) : GL (Fin n) ℂ) =
      ENNReal.ofReal (normSq
        (1 - I • ((2 : ℝ)⁻¹ • (-I • (S : Matrix (Fin n) (Fin n) ℂ)))).det ^ n)⁻¹ *
        F (Matrix.cayley ((2 : ℝ)⁻¹ • (-I • (S : Matrix (Fin n) (Fin n) ℂ)))) := by
  have hI : I • ((2 : ℝ)⁻¹ • (-I • (S : Matrix (Fin n) (Fin n) ℂ))) =
      (2 : ℂ)⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (S : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [inv_one, Matrix.one_mul, smul_comm I, Complex.I_smul_neg_I_smul, ← Complex.coe_smul]
    simp
  have hH : ((2 : ℝ)⁻¹ • (-I • (S : Matrix (Fin n) (Fin n) ℂ))).IsHermitian := by
    have hIS : IsSelfAdjoint (I • (S : Matrix (Fin n) (Fin n) ℂ)) :=
      isSelfAdjoint_I_smul_iff_mem_skewAdjoint.2 S.property
    rw [isHermitian_iff_isSelfAdjoint, neg_smul]
    exact (IsSelfAdjoint.all (2 : ℝ)⁻¹).smul hIS.neg
  have hS : S ∈ unitaryGroupOf.cayleyChartSource (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [unitaryGroupOf.mem_cayleyChartSource_iff_det_ne_zero, ← hI]
    exact hH.isUnit_det_one_sub_I_smul.ne_zero
  rw [unitaryGroupOf.cayleyDensity_def, unitaryGroupOf.coe_cayleyChartUnitary isHermitian_one hS,
    unitaryGroupOf.cayleyChart_def, ← hI, ← Matrix.cayley_eq_cayleyCoord_one, Fintype.card_fin]

/-- **Haar probability on `U(n)` in Cayley coordinates.** Every integral for the Haar probability
of `U(n)` is an integral over Lebesgue measure `dH` on the Hermitian matrices, in the diagonal and
strict upper entries, through the Cayley transform `H ↦ (1 + i H) (1 - i H)⁻¹`:

`∫ f(U) dU = (2 ^ n² / vol U(n)) ∫ |det (1 - i H)|^(-2 n) f((1 + i H) (1 - i H)⁻¹) dH`,

where `vol U(n) = TauCeti.unitaryGroupVolume n`. The function `f` need not be measurable. -/
theorem lintegral_haarProb_eq_lintegral_cayley (f : unitaryGroup (Fin n) ℂ → ℝ≥0∞) :
    ∫⁻ U, f U ∂TauCeti.haarProb (unitaryGroup (Fin n) ℂ) =
      ENNReal.ofReal (2 ^ n ^ 2 / TauCeti.unitaryGroupVolume n) *
        ∫⁻ H, ENNReal.ofReal
          (normSq (1 - I • (H : Matrix (Fin n) (Fin n) ℂ)).det ^ n)⁻¹ * f (cayley H)
            ∂TauCeti.hermitianLebesgue n := by
  let _ : MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ)) := borel _
  have : BorelSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ)) := ⟨rfl⟩
  -- The two models of the compact unitary group are isomorphic topological groups.
  let e : unitaryGroup (Fin n) ℂ ≃ₜ* unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ) :=
    { toMulEquiv := (TauCeti.unitaryEquivOfEq unitaryGroupOf_one).symm
      continuous_toFun := TauCeti.continuous_unitaryEquivOfEq_symm _
      continuous_invFun := TauCeti.continuous_unitaryEquivOfEq _ }
  have he (U : unitaryGroup (Fin n) ℂ) : ((e U : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = U :=
    TauCeti.coe_unitaryEquivOfEq_symm _ U
  let μ := (TauCeti.haarProb (unitaryGroup (Fin n) ℂ)).map e
  have hμ : MeasurePreserving e (TauCeti.haarProb (unitaryGroup (Fin n) ℂ)) μ :=
    ⟨e.continuous.measurable, rfl⟩
  have : μ.IsHaarMeasure := e.isHaarMeasure_map _
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hμ.measurable.aemeasurable).2 inferInstance
  -- Extend `f` by zero to all matrices, to integrate it in the matrix-valued chart.
  let F : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞ := Function.extend Subtype.val f 0
  have hF (U : unitaryGroup (Fin n) ℂ) : F U = f U := Subtype.val_injective.extend_apply f 0 U
  let G (H : Matrix (Fin n) (Fin n) ℂ) : ℝ≥0∞ :=
    ENNReal.ofReal (normSq (1 - I • H).det ^ n)⁻¹ * F (Matrix.cayley H)
  have hV := TauCeti.unitaryGroupVolume_pos n
  calc ∫⁻ U, f U ∂TauCeti.haarProb (unitaryGroup (Fin n) ℂ)
      = ∫⁻ g, F ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∂μ := by
        rw [← hμ.lintegral_comp_emb e.toHomeomorph.measurableEmbedding]
        simp only [he, hF]
    _ = (ENNReal.ofReal (TauCeti.unitaryGroupVolume n))⁻¹ *
          ∫⁻ H, G ((2 : ℝ)⁻¹ • (H : Matrix (Fin n) (Fin n) ℂ)) ∂TauCeti.hermitianLebesgue n := by
        rw [unitaryGroupOf.eq_inv_smul_cayleyMeasure_one μ, lintegral_smul_measure, smul_eq_mul,
          unitaryGroupOf.lintegral_cayleyMeasure _ isHermitian_one]
        simp_rw [cayleyDensity_one_mul_cayleyChartUnitary_one F]
        rw [TauCeti.lintegral_skewHermitianLebesgue n fun S ↦ G ((2 : ℝ)⁻¹ • (-I • S))]
        simp only [Complex.neg_I_smul_I_smul]
    _ = _ := by
        have h2 := Measure.lintegral_comp_inv_smul (TauCeti.hermitianLebesgue n) (fun H ↦ G H)
          (two_ne_zero (α := ℝ))
        rw [TauCeti.finrank_hermitianMatrix, abs_of_pos (by positivity)] at h2
        simp only [Submodule.coe_smul] at h2
        rw [h2, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hV,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
        simp only [G, ← coe_cayley, hF]

end Matrix.UnitaryGroup
