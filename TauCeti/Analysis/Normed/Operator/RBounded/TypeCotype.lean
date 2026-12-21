/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.ExponentTwo
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Data.ENNReal.Mul

/-!
# Family bounds from type and cotype

A uniform operator bound controls a randomized family bound through the type constant
of the output space and the cotype constant of the input space. The sequence exponent
is the same on both sides, while the two random moments may differ. The estimate applies
to arbitrary coefficient laws and includes infinite optimal constants.

For centered laws with finite nonzero second moment, a family between inner product
spaces has second-moment family bound exactly its uniform operator bound. In particular
this identifies both the R-bound and the Gaussian bound between Hilbert spaces, without
requiring completeness or excluding zero spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 8.6.1, pp. 234–235.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

section NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q r : ℝ≥0∞} {S : Set (X →L[𝕜] Y)}

/-- The output type and input cotype constants at a common sequence exponent bound
the two-moment family bound by their product times the uniform operator bound.
No symmetry, probability, or moment-finiteness assumption on the coefficient law is needed. -/
theorem familyBound_le_tau_mul_cot [Fact (1 ≤ r)] :
    familyBound ν p q S ≤
      TypeCotype.tau Y ν r p * TypeCotype.cot X ν r q * ⨆ T ∈ S, ‖T‖ₑ := by
  classical
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  let M : ℝ≥0 := Finset.univ.sup fun i ↦ ‖T i‖₊
  have hM (i : Fin k) : ‖T i‖₊ ≤ M := Finset.le_sup (f := fun i ↦ ‖T i‖₊) (by simp)
  have hMS : (M : ℝ≥0∞) ≤ ⨆ T ∈ S, ‖T‖ₑ := by
    simp only [M, ENNReal.coe_finset_sup]
    exact Finset.sup_le fun i _ ↦ le_iSup_of_le (T i) (le_iSup_of_le (hT i) le_rfl)
  let L := ENNReal.ofReal ‖WithLp.toLp r x‖
  by_cases hL : L = 0
  · have hx : x = 0 := by
      simpa using PiLp.norm_eq_zero_iff.mp
        ((ENNReal.ofReal_eq_zero.mp hL).antisymm (norm_nonneg _))
    have hz : (fun i ↦ T i (x i)) = 0 := by ext i; simp [hx]
    rw [hz, lawNorm_zero, ENNReal.zero_div]
    exact zero_le
  have hseq : ENNReal.ofReal ‖WithLp.toLp r (fun i ↦ T i (x i))‖ ≤ (M : ℝ≥0∞) * L :=
    (ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _)).mpr
      (PiLp.norm_le_mul_of_forall_norm_le_mul fun i ↦
        ((T i).le_opNorm (x i)).trans
          (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _)))
  have hout : lawNorm ν p (fun i ↦ T i (x i)) ≤
      (TypeCotype.tau Y ν r p * M) * L := by
    simpa only [mul_assoc] using (TypeCotype.lawNorm_le_tau_mul
      (fun i ↦ T i (x i))).trans (mul_le_mul_right hseq _)
  calc
    _ = (lawNorm ν p (fun i ↦ T i (x i)) / L) * (L / lawNorm ν q x) := by
      rw [ENNReal.div_mul_div_cancel hL ENNReal.ofReal_ne_top]
    _ ≤ (TypeCotype.tau Y ν r p * M) * TypeCotype.cot X ν r q :=
      mul_le_mul' (ENNReal.div_le_of_le_mul hout)
        ((TypeCotype.div_le_cotypeAt x).trans (TypeCotype.cotypeAt_le_cot k))
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_right hMS _

end NormedField

section InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {S : Set (X →L[𝕜] Y)}

/-- Between inner product spaces, a centered law with finite nonzero second moment gives
family bound equal to the uniform operator bound. This includes empty families, unbounded
families, and zero domain or codomain. -/
theorem familyBound_two_eq_iSup_eNorm
    (hν : MemLp id 2 ν) (hcenter : ∫ z, z ∂ν = 0) (h0 : eLpNorm id 2 ν ≠ 0) :
    familyBound ν 2 2 S = ⨆ T ∈ S, ‖T‖ₑ := by
  have ht : TypeCotype.tau Y ν 2 2 ≤ eLpNorm id 2 ν := by
    rw [TypeCotype.tau_def]
    exact iSup_le fun _ ↦ TypeCotype.typeAt_two_two_le hν hcenter
  have hc : TypeCotype.cot X ν 2 2 ≤ (eLpNorm id 2 ν)⁻¹ := by
    rw [TypeCotype.cot_def]
    exact iSup_le fun _ ↦ TypeCotype.cotypeAt_two_two_le hν hcenter
  refine le_antisymm ?_ (iSup_eNorm_le_familyBound h0 hν.eLpNorm_ne_top)
  calc
    familyBound ν 2 2 S ≤
        TypeCotype.tau Y ν 2 2 * TypeCotype.cot X ν 2 2 * ⨆ T ∈ S, ‖T‖ₑ :=
      familyBound_le_tau_mul_cot
    _ ≤ eLpNorm id 2 ν * (eLpNorm id 2 ν)⁻¹ * ⨆ T ∈ S, ‖T‖ₑ := by gcongr
    _ = _ := by rw [ENNReal.mul_inv_cancel h0 hν.eLpNorm_ne_top, one_mul]

end InnerProductSpace

end TauCeti.RBounded
