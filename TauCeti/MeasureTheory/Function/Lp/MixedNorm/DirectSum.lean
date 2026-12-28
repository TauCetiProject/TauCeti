/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
public import TauCeti.Analysis.Normed.Lp.PiLp.LpEquiv
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Finite random-sum bounds in direct sums

A common finite random-sum estimate on the fibres passes to their countable ℓʳ sum
without changing the constant. The sequence exponent, spatial exponent and random
moment must be increasing for the type estimate, and decreasing for cotype.
Finite ℓʳ products satisfy the same estimates. Keeping the random moment fixed lets
these statements be iterated without multiplying constants at every spatial layer.

The proofs adapt the homogeneous mixed-norm transfers
`TauCeti.eLpNorm_eLpNorm_sum_smul_le_of_type_bound` and
`TauCeti.eLpNorm_count_eLpNorm_le_of_cotype_bound` from
`TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum` to dependent fibres.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.4–7.1.5.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {ι κ Ω 𝕜 : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Countable κ] [MeasurableSpace Ω]
  [NormedField 𝕜] {E : κ → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, NormedSpace 𝕜 (E j)] {P : Measure Ω} [SFinite P]
  {p q r s : ℝ≥0∞} [Fact (1 ≤ r)] {C : ℝ≥0∞}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [SFinite P] [Fact (1 ≤ r)] in
private theorem aestronglyMeasurable_directSum_sum_norm
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (f : ι → lp E r) :
    AEStronglyMeasurable (fun z : κ × Ω ↦ ‖∑ i, ξ i z.2 • f i z.1‖)
      (Measure.count.prod P) :=
  aestronglyMeasurable_uncurry_of_countable fun j ↦
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hξ i).smul_const (f i j)).norm

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [SFinite P] in
private theorem eLpNorm_directSum_sum_eq
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (f : ι → lp E r) :
    eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) s P =
      eLpNorm (fun ω ↦ eLpNorm (fun j ↦ ‖∑ i, ξ i ω • f i j‖) r Measure.count) s P := by
  have hsum (ω : Ω) :
      eLpNorm (fun j ↦ ‖∑ i, ξ i ω • f i j‖) r Measure.count = ‖∑ i, ξ i ω • f i‖ₑ := by
    simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
      using lp.eLpNorm_count_norm (∑ i, ξ i ω • f i)
  simp_rw [hsum]
  exact (eLpNorm_eNorm _ (Finset.aestronglyMeasurable_fun_sum _
    fun i _ ↦ (hξ i).smul_const (f i))).symm

/-- Uniform fibre type estimates pass to a countable direct sum with the same constant,
when the sequence, spatial and random exponents are increasing. -/
theorem eLpNorm_sum_smul_directSum_le_of_type_bound
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ j (x : ι → E j), eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) s P ≤
      C * eLpNorm x p Measure.count)
    (f : ι → lp E r) (hpr : p ≤ r) (hrs : r ≤ s) :
    eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) s P ≤ C * eLpNorm f p Measure.count := by
  let : MeasurableSpace κ := ⊤
  have hF := aestronglyMeasurable_directSum_sum_norm hξ f
  have hG : AEStronglyMeasurable (fun z : ι × κ ↦ ‖f z.1 z.2‖)
      (Measure.count.prod Measure.count) := .of_discrete
  rw [eLpNorm_directSum_sum_eq hξ f]
  calc
    _ ≤ eLpNorm (fun j ↦ eLpNorm (fun ω ↦ ‖∑ i, ξ i ω • f i j‖) s P) r Measure.count :=
      eLpNorm_eLpNorm_swap_le hF hrs
    _ ≤ C * eLpNorm (fun j ↦ eLpNorm (fun i ↦ ‖f i j‖) p Measure.count) r Measure.count := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r .of_discrete
      refine .of_forall fun j ↦ ?_
      rw [eLpNorm_norm _ (Finset.aestronglyMeasurable_fun_sum _
        fun i _ ↦ (hξ i).smul_const (f i j)), eLpNorm_norm _ .of_discrete]
      exact h j (fun i ↦ f i j)
    _ ≤ C * eLpNorm (fun i ↦ eLpNorm (fun j ↦ ‖f i j‖) r Measure.count) p Measure.count :=
      mul_le_mul_right (eLpNorm_eLpNorm_swap_le hG hpr) C
    _ = _ := by
      simp_rw [lp.eLpNorm_count_norm]
      exact congrArg (C * ·) (eLpNorm_eNorm f .of_discrete)

/-- Uniform fibre cotype estimates pass to a countable direct sum with the same constant,
when the random, spatial and sequence exponents are increasing. -/
theorem eLpNorm_directSum_le_of_cotype_bound
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ j (x : ι → E j), eLpNorm x q Measure.count ≤
      C * eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) s P)
    (f : ι → lp E r) (hsr : s ≤ r) (hrq : r ≤ q) :
    eLpNorm f q Measure.count ≤ C * eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) s P := by
  let : MeasurableSpace κ := ⊤
  have hF := aestronglyMeasurable_directSum_sum_norm hξ f
  have hG : AEStronglyMeasurable (fun z : ι × κ ↦ ‖f z.1 z.2‖)
      (Measure.count.prod Measure.count) := .of_discrete
  have hnorm : eLpNorm f q Measure.count =
      eLpNorm (fun i ↦ eLpNorm (fun j ↦ ‖f i j‖) r Measure.count) q Measure.count := by
    simp_rw [lp.eLpNorm_count_norm]
    exact (eLpNorm_eNorm f .of_discrete).symm
  rw [hnorm]
  calc
    _ ≤ eLpNorm (fun j ↦ eLpNorm (fun i ↦ ‖f i j‖) q Measure.count) r Measure.count :=
      eLpNorm_eLpNorm_swap_le hG.prod_swap hrq
    _ ≤ C * eLpNorm (fun j ↦ eLpNorm (fun ω ↦ ‖∑ i, ξ i ω • f i j‖) s P) r Measure.count := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r .of_discrete
      refine .of_forall fun j ↦ ?_
      rw [eLpNorm_norm _ (Finset.aestronglyMeasurable_fun_sum _
        fun i _ ↦ (hξ i).smul_const (f i j)), eLpNorm_norm _ .of_discrete]
      exact h j (fun i ↦ f i j)
    _ ≤ C * eLpNorm (fun ω ↦ eLpNorm (fun j ↦ ‖∑ i, ξ i ω • f i j‖) r Measure.count) s P :=
      mul_le_mul_right (eLpNorm_eLpNorm_swap_le hF.prod_swap hsr) C
    _ = _ := congrArg (C * ·) (eLpNorm_directSum_sum_eq hξ f).symm

end TauCeti

namespace TauCeti

variable {ι κ Ω 𝕜 : Type*} [Fintype ι] [Fintype κ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]
  [NormedField 𝕜] {E : κ → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, NormedSpace 𝕜 (E j)] {P : Measure Ω} [SFinite P]
  {p q r s : ℝ≥0∞} [Fact (1 ≤ r)] {C : ℝ≥0∞}

/-- Uniform fibre type estimates pass to a finite ℓʳ product without changing the constant. -/
theorem eLpNorm_sum_smul_piLp_le_of_type_bound
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ j (x : ι → E j), eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) s P ≤
      C * eLpNorm x p Measure.count)
    (f : ι → PiLp r E) (hpr : p ≤ r) (hrs : r ≤ s) :
    eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) s P ≤ C * eLpNorm f p Measure.count := by
  let L := (lpPiLpₗᵢ E 𝕜 (p := r)).symm
  have ht := eLpNorm_sum_smul_directSum_le_of_type_bound hξ h (fun i ↦ L (f i)) hpr hrs
  simpa only [← map_smul, ← map_sum, LinearIsometryEquiv.eLpNorm_comp] using ht

/-- Uniform fibre cotype estimates pass to a finite ℓʳ product without changing the constant. -/
theorem eLpNorm_piLp_le_of_cotype_bound
    {ξ : ι → Ω → 𝕜} (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (h : ∀ j (x : ι → E j), eLpNorm x q Measure.count ≤
      C * eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) s P)
    (f : ι → PiLp r E) (hsr : s ≤ r) (hrq : r ≤ q) :
    eLpNorm f q Measure.count ≤ C * eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i) s P := by
  let L := (lpPiLpₗᵢ E 𝕜 (p := r)).symm
  have ht := eLpNorm_directSum_le_of_cotype_bound hξ h (fun i ↦ L (f i)) hsr hrq
  simpa only [← map_smul, ← map_sum, LinearIsometryEquiv.eLpNorm_comp] using ht

end TauCeti
