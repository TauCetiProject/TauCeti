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
import TauCeti.Analysis.Matrix.UnitaryGroup.Weyl
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Haar probability on `U(n)`: Hermitian Cayley coordinates and torus conjugates

The Cayley transform `H ↦ (1 + i H) (1 - i H)⁻¹` maps the Hermitian matrices to the unitary group
(`selfAdjoint.cayley`). In these coordinates the Haar probability of `U(n)` has the density
`(2 ^ n² / vol U(n)) |det (1 - i H)|^(-2 n)` with respect to Lebesgue measure on the Hermitian
matrices (`TauCeti.hermitianLebesgue`), where `vol U(n) = TauCeti.unitaryGroupVolume n`.

This is the case of the identity form of the Cayley measure
(`Matrix.unitaryGroupOf.cayleyMeasure`), transferred from the unitary group
`Matrix.unitaryGroupOf 1` inside `GL n ℂ` to `Matrix.unitaryGroup (Fin n) ℂ`. The normalized Haar
measure is the Cayley measure divided by its total mass `vol U(n)`
(`Matrix.unitaryGroupOf.eq_compactDualMeasure_one`), and integrals for the Cayley measure are
integrals over the skew-Hermitian matrices (`Matrix.unitaryGroupOf.lintegral_cayleyMeasure`). The
chart of that measure at a skew-Hermitian matrix `S` is the Cayley transform of `H = -i S / 2`,
which gives the factor `2 ^ n²`.

The Haar average of a function over the conjugates of a diagonal unitary matrix is a symmetric
function of the diagonal entries, since permutation matrices are unitary.

## Main results

* `TauCeti.lintegral_haarProb_unitaryGroup_eq_lintegral_cayley`: nonnegative lower integrals for the
  Haar probability of `U(n)` in Cayley coordinates.
* `TauCeti.lintegral_conj_unitaryTorusHom_comp_perm`: the Haar average over the conjugates of a
  diagonal unitary matrix does not depend on the order of the diagonal entries.

## References

* L. K. Hua, *Harmonic Analysis of Functions of Several Complex Variables in the Classical Domains*,
  American Mathematical Society (1963), Chapter III.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Module Set selfAdjoint
open scoped ENNReal TauCeti.SelfAdjointMatrix

namespace TauCeti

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

/-- **Haar probability on `U(n)` in Cayley coordinates.** The nonnegative lower integral for the
Haar probability of `U(n)` is a lower integral over Lebesgue measure `dH` on the Hermitian matrices,
in the diagonal and strict upper entries, through the Cayley transform
`H ↦ (1 + i H) (1 - i H)⁻¹`:

`∫⁻ f(U) dU = (2 ^ n² / vol U(n)) ∫⁻ |det (1 - i H)|^(-2 n) f((1 + i H) (1 - i H)⁻¹) dH`,

where `vol U(n) = TauCeti.unitaryGroupVolume n`. The function `f` need not be measurable. -/
theorem lintegral_haarProb_unitaryGroup_eq_lintegral_cayley (f : unitaryGroup (Fin n) ℂ → ℝ≥0∞) :
    ∫⁻ U, f U ∂haarProb (unitaryGroup (Fin n) ℂ) =
      ENNReal.ofReal (2 ^ n ^ 2 / unitaryGroupVolume n) *
        ∫⁻ H, ENNReal.ofReal
          (normSq (1 - I • (H : Matrix (Fin n) (Fin n) ℂ)).det ^ n)⁻¹ * f (cayley H)
            ∂hermitianLebesgue n := by
  let _ : MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ)) := borel _
  have : BorelSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ)) := ⟨rfl⟩
  -- The two models of the compact unitary group are isomorphic topological groups.
  let e : unitaryGroup (Fin n) ℂ ≃ₜ* unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ) :=
    { toMulEquiv := (unitaryEquivOfEq unitaryGroupOf_one).symm
      continuous_toFun := continuous_unitaryEquivOfEq_symm _
      continuous_invFun := continuous_unitaryEquivOfEq _ }
  have he (U : unitaryGroup (Fin n) ℂ) : ((e U : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = U :=
    coe_unitaryEquivOfEq_symm _ U
  let μ := (haarProb (unitaryGroup (Fin n) ℂ)).map e
  have hμ : MeasurePreserving e (haarProb (unitaryGroup (Fin n) ℂ)) μ :=
    ⟨e.continuous.measurable, rfl⟩
  have : μ.IsHaarMeasure := e.isHaarMeasure_map _
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hμ.measurable.aemeasurable).2 inferInstance
  -- Extend `f` by zero to all matrices, to integrate it in the matrix-valued chart.
  let F : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞ := Function.extend Subtype.val f 0
  have hF (U : unitaryGroup (Fin n) ℂ) : F U = f U := Subtype.val_injective.extend_apply f 0 U
  let G (H : Matrix (Fin n) (Fin n) ℂ) : ℝ≥0∞ :=
    ENNReal.ofReal (normSq (1 - I • H).det ^ n)⁻¹ * F (Matrix.cayley H)
  have hV := unitaryGroupVolume_pos n
  calc ∫⁻ U, f U ∂haarProb (unitaryGroup (Fin n) ℂ)
      = ∫⁻ g, F ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∂μ := by
        rw [← hμ.lintegral_comp_emb e.toHomeomorph.measurableEmbedding]
        simp only [he, hF]
    _ = (ENNReal.ofReal (unitaryGroupVolume n))⁻¹ *
          ∫⁻ H, G ((2 : ℝ)⁻¹ • (H : Matrix (Fin n) (Fin n) ℂ)) ∂hermitianLebesgue n := by
        rw [unitaryGroupOf.eq_compactDualMeasure_one μ, unitaryGroupOf.compactDualMeasure_def,
          lintegral_smul_measure, smul_eq_mul,
          unitaryGroupOf.lintegral_cayleyMeasure _ isHermitian_one]
        simp_rw [cayleyDensity_one_mul_cayleyChartUnitary_one F]
        rw [lintegral_skewHermitianLebesgue n fun S ↦ G ((2 : ℝ)⁻¹ • (-I • S))]
        simp only [Complex.neg_I_smul_I_smul]
    _ = _ := by
        have h2 := Measure.lintegral_comp_inv_smul (hermitianLebesgue n) (fun H ↦ G H)
          (two_ne_zero (α := ℝ))
        rw [finrank_hermitianMatrix, abs_of_pos (by positivity)] at h2
        simp only [Submodule.coe_smul] at h2
        rw [h2, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hV,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
        simp only [G, ← coe_cayley, hF]

/-! ### Conjugates of diagonal unitary matrices -/

/-- The Haar average `∫⁻ f(V diag(z) V⁻¹) dV` over the conjugates of a diagonal unitary matrix does
not depend on the order of its diagonal entries `z`. -/
theorem lintegral_conj_unitaryTorusHom_comp_perm (f : unitaryGroup (Fin n) ℂ → ℝ≥0∞)
    (z : Fin n → Circle) (σ : Equiv.Perm (Fin n)) :
    ∫⁻ V, f (V * unitaryTorusHom (Fin n) (z ∘ σ) * V⁻¹) ∂haarProb (unitaryGroup (Fin n) ℂ) =
      ∫⁻ V, f (V * unitaryTorusHom (Fin n) z * V⁻¹) ∂haarProb (unitaryGroup (Fin n) ℂ) := by
  let P : unitaryGroup (Fin n) ℂ := permutationUnitary σ⁻¹
  have hP : P * unitaryTorusHom (Fin n) z * P⁻¹ = unitaryTorusHom (Fin n) (z ∘ σ) := by
    have h := unitaryTorusNormalizer_mul_unitaryTorusHom_mul_inv
      ⟨permutationUnitary σ⁻¹, permutationUnitary_mem_normalizer σ⁻¹⟩ z
    rw [unitaryTorusNormalizerPerm_permutationUnitary] at h
    refine h.trans ?_
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm_apply, Function.comp_def]
  rw [← lintegral_mul_right_eq_self
    (fun V ↦ f (V * unitaryTorusHom (Fin n) z * V⁻¹)) P]
  refine lintegral_congr fun V ↦ ?_
  rw [← hP]
  group

end TauCeti
