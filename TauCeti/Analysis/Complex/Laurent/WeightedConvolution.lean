/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.Expansion
public import TauCeti.Analysis.Normed.Lp.WeightedConvolution
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Laurent evaluation of weighted matrix convolution

On a reciprocal annulus, `evalAnnulus` evaluates the Laurent series of an unweighted sequence.
Evaluation intertwines weighted convolution with right multiplication by the matrix Laurent sum.
If two matrix Laurent sums multiply to the identity, coefficient uniqueness shows that
the corresponding convolution operators compose to the identity in the matching order.
-/

public noncomputable section

open Complex Matrix Metric Set
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace TauCeti.WeightedConvolution

variable {ι : Type*} [Fintype ι]

/-- Evaluate the Laurent series of the unweighted coefficients at `z`. -/
def evalAnnulus (ρ' : ℝ) (x : SeqSpace ι) (z : ℂ) : ι → ℂ :=
  ∑' k : ℤ, z ^ k • unweight ρ' x k

/-- Evaluation sums the unweighted coefficients multiplied by the Laurent monomials. -/
theorem evalAnnulus_def (ρ' : ℝ) (x : SeqSpace ι) (z : ℂ) :
    evalAnnulus ρ' x z = ∑' k : ℤ, z ^ k • unweight ρ' x k := (rfl)

/-- Multiply each unweighted coefficient by the corresponding power of `z`. -/
private def evalAnnulusMapCLM {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    SeqSpace ι →L[ℂ] SeqSpace ι :=
  lp.mapCLM 1
    (fun k : ℤ ↦ z ^ k • (((ρ' ^ (-|k|) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)))
    zero_le_one fun k ↦ by
      have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
      simp only [norm_smul, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg (zpow_nonneg hρ'_pos.le _), ← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity)
        (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := ι → ℂ))).trans
        (Complex.norm_zpow_mul_zpow_neg_abs_le_one hρ' hz k)

/-- The `k`-th coordinate is the `k`-th summand of the Laurent series at `z`. -/
private theorem evalAnnulusMapCLM_apply {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹)
    (x : SeqSpace ι) (k : ℤ) :
    evalAnnulusMapCLM hρ' hz x k = z ^ k • unweight ρ' x k := by
  simp only [evalAnnulusMapCLM, lp.coe_mapCLM_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, unweight_def]

/-- Laurent evaluation at a point of the reciprocal annulus is continuous linear. -/
def evalAnnulusCLM {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    SeqSpace ι →L[ℂ] (ι → ℂ) :=
  (lp.tsumCLM ℂ ℤ (ι → ℂ)).comp (evalAnnulusMapCLM hρ' hz)

/-- The bundled map evaluates the Laurent series at its chosen point. -/
@[simp] theorem evalAnnulusCLM_apply {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) (x : SeqSpace ι) :
    evalAnnulusCLM hρ' hz x = evalAnnulus ρ' x z := by
  simp only [evalAnnulusCLM, ContinuousLinearMap.comp_apply, lp.tsumCLM_apply,
    evalAnnulusMapCLM_apply, evalAnnulus_def]

/-- Laurent evaluation on the annulus preserves addition of sequences. -/
theorem evalAnnulus_add {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹)
    (x y : SeqSpace ι) :
    evalAnnulus ρ' (x + y) z = evalAnnulus ρ' x z + evalAnnulus ρ' y z := by
  simpa only [evalAnnulusCLM_apply] using map_add (evalAnnulusCLM hρ' hz) x y

/-- Laurent evaluation on the annulus preserves scalar multiplication of sequences. -/
theorem evalAnnulus_smul {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹)
    (c : ℂ) (x : SeqSpace ι) :
    evalAnnulus ρ' (c • x) z = c • evalAnnulus ρ' x z := by
  simpa only [evalAnnulusCLM_apply] using map_smul (evalAnnulusCLM hρ' hz) c x

/-- Laurent evaluation on the annulus commutes with finite sums of sequences. -/
theorem evalAnnulus_sum {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹)
    {κ : Type*} (s : Finset κ) (x : κ → SeqSpace ι) :
    evalAnnulus ρ' (∑ k ∈ s, x k) z = ∑ k ∈ s, evalAnnulus ρ' (x k) z := by
  simpa only [evalAnnulusCLM_apply] using map_sum (evalAnnulusCLM hρ' hz) x s

/-- Evaluation of a sequence supported at one degree is its corresponding weighted monomial. -/
@[simp] theorem evalAnnulus_single (ρ' : ℝ) (k : ℤ) (v : ι → ℂ) (z : ℂ) :
    evalAnnulus ρ' (lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 k v) z =
      (z ^ k * ((ρ' ^ (-|k|) : ℝ) : ℂ)) • v := by
  rw [evalAnnulus_def, tsum_eq_single k]
  · simp only [unweight_single, ite_true, smul_smul]
  · intro j hj
    simp only [unweight_single, ite_eq_right hj, smul_zero]

private theorem summable_zpow_smul_unweight {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι)
    {z : ℂ} (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    Summable fun k : ℤ ↦ z ^ k • unweight ρ' x k := by
  exact (evalAnnulusMapCLM hρ' hz x).memℓp.summable_of_one.congr (evalAnnulusMapCLM_apply hρ' hz x)

/-- Evaluation has the Laurent series given by the unweighted coefficients. -/
theorem hasLaurentSeriesOnAnnulus_evalAnnulus {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) :
    HasLaurentSeriesOnAnnulus (evalAnnulus ρ' x) (unweight ρ' x) 0 ρ'⁻¹ (ENNReal.ofReal ρ') where
  r_nonneg := inv_nonneg.2 (zero_lt_one.trans hρ').le
  r_lt := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hρ')).2
    ((inv_lt_one_of_one_lt₀ hρ').trans hρ')
  hasSum {z} hz := by
    simpa only [sub_zero, evalAnnulus] using
      (summable_zpow_smul_unweight hρ' x hz).hasSum

/-- Evaluating the nonnegative degrees gives the nonnegative Laurent part. -/
theorem evalAnnulus_filterCLM_nonneg {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (lp.filterCLM (𝕜 := ℂ) (0 ≤ ·) x) z =
      laurentPosPart (unweight ρ' (lp.filterCLM (𝕜 := ℂ) (0 ≤ ·) x)) 0 z := by
  exact (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' _).eqOn_laurentPosPart_of_neg_eq_zero
    (fun n ↦ by rw [unweight_filterCLM, ite_eq_right (by omega)]) hz

/-- Evaluating the negative degrees gives the power series in the reciprocal variable. -/
theorem evalAnnulus_filterCLM_neg {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (lp.filterCLM (𝕜 := ℂ) (· < 0) x) z =
      ∑' n : ℕ, z⁻¹ ^ (n + 1) • unweight ρ' (lp.filterCLM (𝕜 := ℂ) (· < 0) x) (-((n : ℤ) + 1)) := by
  have hs := (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (lp.filterCLM (𝕜 := ℂ) (· < 0) x))
    |>.eq_laurentPosPart_add_laurentNegPart hz
  have hpos : laurentPosPart (unweight ρ' (lp.filterCLM (𝕜 := ℂ) (· < 0) x)) 0 z = 0 := by
    rw [laurentPosPart_def]
    exact (tsum_congr fun n ↦ by
      rw [unweight_filterCLM, ite_eq_right (by omega), smul_zero]).trans
      tsum_zero
  rw [hs, hpos, zero_add, laurentNegPart_def]
  exact tsum_congr fun n ↦ by
    rw [sub_zero, inv_pow, ← _root_.zpow_natCast z (n + 1), ← _root_.zpow_neg,
      show -((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) by omega]

private theorem evalAnnulus_coord {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) (i : ι) :
    evalAnnulus ρ' x z i = ∑' k : ℤ, z ^ k * unweight ρ' x k i := by
  exact Pi.tsum_apply (summable_zpow_smul_unweight hρ' x hz)

/-- Evaluating a weighted convolution agrees with right multiplication by the matrix sum. -/
theorem evalAnnulus_weightedVecMulCLM {ρ' : ℝ} (hρ' : 1 < ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    {fA : ℂ → Matrix ι ι ℂ} (hfA : HasLaurentSeriesOnAnnulus fA A 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (weightedVecMulCLM ρ' hρ'.le A hA x) z = evalAnnulus ρ' x z ᵥ* fA z := by
  have hz0 : z ≠ 0 :=
    (ne_of_mem_of_not_mem (mem_closedBall_self (inv_nonneg.2 (zero_lt_one.trans hρ').le)) hz.2).symm
  ext j
  have hx (i : ι) : Summable fun k : ℤ ↦ ‖z ^ k * unweight ρ' x k i‖ :=
    (Pi.summable.mp (summable_zpow_smul_unweight hρ' x hz) i).norm
  have ha (i : ι) : Summable fun r : ℤ ↦ ‖z ^ r * A r i j‖ := by
    simpa only [sub_zero, Matrix.smul_apply, smul_eq_mul] using
      (Matrix.hasSum_iff.mp (hfA.hasSum hz) i j).summable.norm
  have hinner (m : ℤ) : z ^ m * (∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k)) j =
      ∑ i : ι, ∑' k : ℤ, (z ^ k * unweight ρ' x k i) * (z ^ (m - k) * A (m - k) i j) := by
    rw [Pi.tsum_apply (summable_unweight_vecMul hρ'.le hA x m), ← tsum_mul_left,
      ← (Summable.tsum_finsetSum fun i _ ↦ (hx i).mul_sub_of_summable_norm (ha i) m)]
    refine tsum_congr fun k ↦ ?_
    rw [vecMul_apply_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show z ^ m = z ^ k * z ^ (m - k) by rw [← zpow_add₀ hz0]; congr 1; ring]; ring
  rw [evalAnnulus_coord hρ' _ hz j]; simp_rw [unweight_weightedVecMulCLM hρ'.le hA, hinner]
  rw [Summable.tsum_finsetSum fun i _ ↦
    (DiscreteConvolution.hasSum_tsum_mul_sub (hx i) (ha i)).summable, vecMul_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha_i : fA z i j = ∑' r : ℤ, z ^ r * A r i j := by
    simpa only [sub_zero, Matrix.smul_apply, smul_eq_mul] using
      (Matrix.hasSum_iff.mp (hfA.hasSum hz) i j).tsum_eq.symm
  rw [evalAnnulus_coord hρ' x hz i, ha_i]
  exact (DiscreteConvolution.hasSum_tsum_mul_sub (hx i) (ha i)).tsum_eq

/-- If the evaluated matrix product is the identity, the corresponding convolution
operators compose to the identity. -/
theorem weightedVecMulCLM_comp_eq_one [DecidableEq ι] {ρ' : ℝ} (hρ' : 1 < ρ')
    {A B : ℤ → Matrix ι ι ℂ}
    (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|)
    {fA fB : ℂ → Matrix ι ι ℂ}
    (hfA : HasLaurentSeriesOnAnnulus fA A 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    (hfB : HasLaurentSeriesOnAnnulus fB B 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    (hBA : ∀ z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹, fB z * fA z = 1) :
    (weightedVecMulCLM ρ' hρ'.le A hA).comp (weightedVecMulCLM ρ' hρ'.le B hB) = 1 := by
  ext1 x
  have heq : EqOn (evalAnnulus ρ' ((weightedVecMulCLM ρ' hρ'.le A hA)
      ((weightedVecMulCLM ρ' hρ'.le B hB) x))) (evalAnnulus ρ' x)
      (eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) := fun z hz ↦ by
    rw [evalAnnulus_weightedVecMulCLM hρ' hA hfA _ hz,
      evalAnnulus_weightedVecMulCLM hρ' hB hfB x hz, Matrix.vecMul_vecMul, hBA z hz,
      Matrix.vecMul_one]
  have hcoeff := ((hasLaurentSeriesOnAnnulus_evalAnnulus hρ' _).congr heq).coeff_unique
    (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' x)
  exact lp.ext <| funext fun k ↦ smul_right_injective (ι → ℂ) (r := ((ρ' ^ (-|k|) : ℝ) : ℂ))
    (by exact_mod_cast (zpow_pos (zero_lt_one.trans hρ') (-|k|)).ne')
    (by simpa only [unweight_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]
      using congrFun hcoeff k)

end TauCeti.WeightedConvolution
