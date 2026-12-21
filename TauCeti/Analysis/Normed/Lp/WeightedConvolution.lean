/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Weighted matrix convolution and Hankel operators

The operator `weightedVecMulCLM` acts on a stored ℓ¹ sequence by dividing each input
coordinate by its weight, convolving with a matrix Laurent sequence, and weighting each
output coordinate. The operator `hankelCLM` restricts the input to negative degrees and the
output to nonnegative degrees. Truncating the coefficient sequence gives finite-rank
approximations and yields compactness.
-/

public noncomputable section

open Filter Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace TauCeti.WeightedConvolution

variable {ι : Type*} [Fintype ι]

/-- The weighted sequence construction stores its coordinates in this ordinary ℓ¹ space. -/
abbrev SeqSpace (ι : Type*) [Fintype ι] := lp (fun _ : ℤ ↦ ι → ℂ) 1

/-- Divide a coefficient by its Laurent weight `ρ ^ |k|`. -/
def unweight (ρ' : ℝ) (x : SeqSpace ι) (k : ℤ) : ι → ℂ :=
  ((ρ' ^ (-|k|) : ℝ) : ℂ) • x k

/-- Unweight a coefficient by multiplying it by the inverse Laurent weight. -/
theorem unweight_def (ρ' : ℝ) (x : SeqSpace ι) (k : ℤ) :
    unweight ρ' x k = ((ρ' ^ (-|k|) : ℝ) : ℂ) • x k := (rfl)

/-- For nonnegative radius, the norm is scaled by the inverse Laurent weight. -/
@[simp] theorem norm_unweight {ρ' : ℝ} (hρ' : 0 ≤ ρ') (x : SeqSpace ι) (k : ℤ) :
    ‖unweight ρ' x k‖ = ρ' ^ (-|k|) * ‖x k‖ := by
  simp only [unweight_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (zpow_nonneg hρ' _)]

/-- Unweighting commutes with addition. -/
@[simp] theorem unweight_add (ρ' : ℝ) (x y : SeqSpace ι) (k : ℤ) :
    unweight ρ' (x + y) k = unweight ρ' x k + unweight ρ' y k := by
  simp only [unweight_def, FunLike.coe_add, Pi.add_apply, smul_add]

/-- Unweighting commutes with scalar multiplication. -/
@[simp] theorem unweight_smul (ρ' : ℝ) (c : ℂ) (x : SeqSpace ι) (k : ℤ) :
    unweight ρ' (c • x) k = c • unweight ρ' x k := by
  simp only [unweight_def, FunLike.coe_smul, Pi.smul_apply, smul_comm _ c]

/-- Unweighting a sequence supported in one degree preserves its support restriction. -/
@[simp] theorem unweight_single (ρ' : ℝ) (j k : ℤ) (v : ι → ℂ) :
    unweight ρ' (lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 k v) j =
      if j = k then ((ρ' ^ (-|k|) : ℝ) : ℂ) • v else 0 := by
  by_cases h : j = k
  · subst j
    simp only [unweight_def, lp.single_apply_self, ite_true]
  · simp only [unweight_def, lp.single_apply_ne _ _ _ h, smul_zero, ite_eq_right h]

/-- Unweighting a filtered sequence vanishes on the excluded degrees. -/
@[simp] theorem unweight_filterCLM (ρ' : ℝ) (p : ℤ → Prop) [DecidablePred p]
    (x : SeqSpace ι) (k : ℤ) :
    unweight ρ' (lp.filterCLM (𝕜 := ℂ) p x) k = if p k then unweight ρ' x k else 0 := by
  rw [unweight_def, lp.filterCLM_apply]
  split
  · rw [unweight_def]
  · rw [smul_zero]

/-! ### Weighted convolution operator on `SeqSpace ι` -/

private def weightedVecMulFun (ρ' : ℝ) (A : ℤ → Matrix ι ι ℂ) (x : SeqSpace ι) : ℤ → ι → ℂ :=
  fun m ↦ ((ρ' ^ |m| : ℝ) : ℂ) • ∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k)

private theorem norm_weightedVecMul_term_le {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    (A : ℤ → Matrix ι ι ℂ) (x : SeqSpace ι) (m k : ℤ) :
    ‖((ρ' ^ |m| : ℝ) : ℂ) • (unweight ρ' x k ᵥ* A (m - k))‖ ≤
      (Fintype.card ι : ℝ) * (‖x k‖ * (‖A (m - k)‖ * ρ' ^ |m - k|)) := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans_le hρ'
  have htri : ρ' ^ |m| * ρ' ^ (-|k|) ≤ ρ' ^ |m - k| := by
    rw [← zpow_add₀ hρ'_pos.ne']
    exact zpow_le_zpow_right₀ hρ' (by
      have := abs_add_le (m - k) k; rw [sub_add_cancel] at this; omega)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hρ'_pos.le _)]
  calc ρ' ^ |m| * ‖unweight ρ' x k ᵥ* A (m - k)‖
      ≤ ρ' ^ |m| * ((Fintype.card ι : ℝ) * (ρ' ^ (-|k|) * ‖x k‖) * ‖A (m - k)‖) := by
        gcongr
        rw [← norm_unweight hρ'_pos.le]
        simpa only [← replicateRow_vecMul, norm_replicateRow] using
          norm_mul_le_card_mul_norm (replicateRow Unit (unweight ρ' x k)) (A (m - k))
    _ = (Fintype.card ι : ℝ) * (‖x k‖ * (‖A (m - k)‖ * (ρ' ^ |m| * ρ' ^ (-|k|)))) := by ring
    _ ≤ (Fintype.card ι : ℝ) * (‖x k‖ * (‖A (m - k)‖ * ρ' ^ |m - k|)) := by gcongr

/-- For each output degree, the unweighted convolution series is summable. -/
theorem summable_weightedVecMul_inner {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    (x : SeqSpace ι) (m : ℤ) : Summable fun k : ℤ ↦ unweight ρ' x k ᵥ* A (m - k) := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans_le hρ'
  have hscaled := Summable.of_norm_bounded
    ((((lp.hasSum_norm_one x).summable).norm.mul_sub_of_summable_norm hA.norm m).mul_left
      (Fintype.card ι : ℝ))
    (norm_weightedVecMul_term_le hρ' A x m)
  have hne : ((ρ' ^ |m| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (zpow_pos hρ'_pos |m|).ne'
  exact (hscaled.const_smul ((ρ' ^ |m| : ℝ) : ℂ)⁻¹).congr fun k ↦ inv_smul_smul₀ hne _

private theorem tsum_norm_weightedVecMulFun_le {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) (x : SeqSpace ι) :
    Summable (fun m : ℤ ↦ ‖weightedVecMulFun ρ' A x m‖) ∧
      (∑' m : ℤ, ‖weightedVecMulFun ρ' A x m‖) ≤
        ((Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r|) * ‖x‖ := by
  let g : ℤ × ℤ → ℝ := fun p ↦
    (Fintype.card ι : ℝ) * (‖x p.2‖ * (‖A (p.1 - p.2)‖ * ρ' ^ |p.1 - p.2|))
  have hg (m : ℤ) : Summable fun k ↦ g (m, k) :=
    (((lp.hasSum_norm_one x).summable).norm.mul_sub_of_summable_norm hA.norm m).mul_left _
  have hle (m : ℤ) : ‖weightedVecMulFun ρ' A x m‖ ≤ ∑' k : ℤ, g (m, k) := by
    have hsmul : weightedVecMulFun ρ' A x m =
        ∑' k : ℤ, ((ρ' ^ |m| : ℝ) : ℂ) • (unweight ρ' x k ᵥ* A (m - k)) := by
      rw [weightedVecMulFun, tsum_const_smul'']
    rw [hsmul]
    exact tsum_of_norm_bounded (hg m).hasSum (norm_weightedVecMul_term_le hρ' A x m)
  have hc := (DiscreteConvolution.hasSum_tsum_mul_sub ((lp.hasSum_norm_one x).summable).norm
    hA.norm).mul_left (Fintype.card ι : ℝ)
  have hsum : HasSum (fun m ↦ ∑' k, g (m, k))
      (((Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r|) * ‖x‖) := by
    simp only [g, tsum_mul_left, (lp.hasSum_norm_one x).tsum_eq.symm]
    convert hc using 1
    ring
  have ht := hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact ⟨ht, hasSum_le hle ht.hasSum hsum⟩

private theorem weightedVecMulFun_add {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    (A : ℤ → Matrix ι ι ℂ) (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) (x y : SeqSpace ι)
    (m : ℤ) : weightedVecMulFun ρ' A (x + y) m =
      weightedVecMulFun ρ' A x m + weightedVecMulFun ρ' A y m := by
  simp only [weightedVecMulFun, ← smul_add]; congr 1
  rw [← (summable_weightedVecMul_inner hρ' hA x m).tsum_add
    (summable_weightedVecMul_inner hρ' hA y m)]
  exact tsum_congr fun k ↦ by
    simp only [unweight_add, add_vecMul]

private theorem weightedVecMulFun_smul {ρ' : ℝ}
    (A : ℤ → Matrix ι ι ℂ) (c : ℂ) (x : SeqSpace ι)
    (m : ℤ) : weightedVecMulFun ρ' A (c • x) m = c • weightedVecMulFun ρ' A x m := by
  simp only [weightedVecMulFun]; rw [smul_comm c]; congr 1
  rw [← tsum_const_smul'' c]
  exact tsum_congr fun k ↦ by
    simp only [unweight_smul, smul_vecMul]

/-- Right convolution by matrix coefficients on the weighted ℓ¹ sequence space. -/
def weightedVecMulCLM (ρ' : ℝ) (hρ' : 1 ≤ ρ')
    (A : ℤ → Matrix ι ι ℂ) (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) :
    SeqSpace ι →L[ℂ] SeqSpace ι :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨weightedVecMulFun ρ' A x,
        memℓp_gen (by simpa using (tsum_norm_weightedVecMulFun_le hρ' hA x).1)⟩
      map_add' := fun x y ↦ lp.ext (funext (weightedVecMulFun_add hρ' A hA x y))
      map_smul' := fun c x ↦ lp.ext (funext (weightedVecMulFun_smul A c x)) }
    ((Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r|)
    fun x ↦ by
      rw [(lp.hasSum_norm_one _).tsum_eq.symm]
      exact (tsum_norm_weightedVecMulFun_le hρ' hA x).2

/-- The convolution operator norm is bounded by the weighted matrix sum times the matrix size. -/
theorem norm_weightedVecMulCLM_le {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    (A : ℤ → Matrix ι ι ℂ) (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) :
    ‖weightedVecMulCLM ρ' hρ' A hA‖ ≤ (Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r| := by
  unfold weightedVecMulCLM
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Evaluate the convolution of a sequence with matrix coefficients at one degree. -/
@[simp] theorem weightedVecMulCLM_apply {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    (x : SeqSpace ι) (m : ℤ) :
    weightedVecMulCLM ρ' hρ' A hA x m =
      ((ρ' ^ |m| : ℝ) : ℂ) • ∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k) := (rfl)

/-- Unweighting an output coefficient cancels its Laurent weight. -/
@[simp] theorem unweight_weightedVecMulCLM {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    (x : SeqSpace ι) (m : ℤ) :
    unweight ρ' (weightedVecMulCLM ρ' hρ' A hA x) m =
      ∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k) := by
  have h1 : ((ρ' ^ (-|m|) : ℝ) : ℂ) * ((ρ' ^ |m| : ℝ) : ℂ) = 1 := by
    norm_cast; rw [← zpow_add₀ (zero_lt_one.trans_le hρ').ne', neg_add_cancel, zpow_zero]
  simp only [unweight_def, weightedVecMulCLM_apply, smul_smul, h1, one_smul]

/-! ### Compactness of the Hankel operator -/

/-- The Hankel operator convolves negative degrees and retains the nonnegative output. -/
def hankelCLM (ρ' : ℝ) (hρ' : 1 ≤ ρ') (B : ℤ → Matrix ι ι ℂ)
    (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) : SeqSpace ι →L[ℂ] SeqSpace ι :=
  (lp.filterCLM (0 ≤ ·)).comp
    ((weightedVecMulCLM ρ' hρ' B hB).comp (lp.filterCLM (· < 0)))

/-- The Hankel operator is convolution between the negative-input and nonnegative-output filters. -/
theorem hankelCLM_def (ρ' : ℝ) (hρ' : 1 ≤ ρ') (B : ℤ → Matrix ι ι ℂ)
    (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) :
    hankelCLM ρ' hρ' B hB =
      (lp.filterCLM (0 ≤ ·)).comp
        ((weightedVecMulCLM ρ' hρ' B hB).comp (lp.filterCLM (· < 0))) := (rfl)

/-- Evaluate the Hankel operator by restricting the input and output degrees of the convolution. -/
theorem hankelCLM_apply {ρ' : ℝ} (hρ' : 1 ≤ ρ') {B : ℤ → Matrix ι ι ℂ}
    (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) (x : SeqSpace ι) (m : ℤ) :
    hankelCLM ρ' hρ' B hB x m = if 0 ≤ m then
      ((ρ' ^ |m| : ℝ) : ℂ) • ∑' k : ℤ, if k < 0 then unweight ρ' x k ᵥ* B (m - k) else 0
      else 0 := by
  simp only [hankelCLM_def, ContinuousLinearMap.comp_apply, lp.filterCLM_apply]
  split
  · rw [weightedVecMulCLM_apply]
    congr 1
    exact tsum_congr fun k ↦ by
      by_cases hk : k < 0 <;> simp [hk]
  · rfl

private theorem summable_weighted_ite {ρ' : ℝ} {B : ℤ → Matrix ι ι ℂ}
    (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) (p : ℤ → Prop) [DecidablePred p] :
    Summable fun r : ℤ ↦ ‖(if p r then B r else 0)‖ * ρ' ^ |r| :=
  hB.summable_of_eq_zero_or_self fun r ↦ by
    split_ifs <;> simp

private theorem isCompactOperator_trunc_hankel {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {B : ℤ → Matrix ι ι ℂ} (L : ℕ)
    (hBtr : Summable fun r : ℤ ↦ ‖(if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)‖ * ρ' ^ |r|) :
    IsCompactOperator (hankelCLM ρ' hρ' (fun r ↦ if 0 < r ∧ r ≤ (L : ℤ) then B r else 0) hBtr) := by
  classical
  let Ktr := hankelCLM ρ' hρ' (fun r ↦ if 0 < r ∧ r ≤ (L : ℤ) then B r else 0) hBtr
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  let I := Finset.Ico (0 : ℤ) (L : ℤ)
  let N (m : ℤ) : Submodule ℂ (SeqSpace ι) := LinearMap.range (lp.lsingle (𝕜 := ℂ) 1 m)
  have hsub : LinearMap.range (Ktr : SeqSpace ι →ₗ[ℂ] SeqSpace ι) ≤ ⨆ m ∈ I, N m := by
    rintro _ ⟨x, rfl⟩
    have hsupp (m : ℤ) (hm : ¬(0 ≤ m ∧ m < (L : ℤ))) : Ktr x m = 0 := by
      rw [hankelCLM_apply]
      split
      · refine smul_eq_zero_of_right _ ((tsum_congr fun k ↦ ?_).trans tsum_zero)
        split_ifs <;> first | exact vecMul_zero _ | rfl | omega
      · rfl
    have hz (m : ℤ) (hm : m ∉ I) : lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 m (Ktr x m) = 0 := by
      rw [hsupp m (by simpa only [I, Finset.mem_Ico] using hm), lp.single_zero]
    have hsum_eq : Ktr x = ∑ m ∈ I, lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 m (Ktr x m) :=
      (lp.hasSum_single ENNReal.one_ne_top (Ktr x)).unique (hasSum_sum_of_ne_finset_zero hz)
    rw [ContinuousLinearMap.coe_coe, hsum_eq]
    exact Submodule.sum_mem_biSup fun m _ ↦ LinearMap.mem_range_self _ _
  exact Submodule.FG.of_le (Submodule.fg_biSup I N fun m _ ↦ Submodule.fg_range _) hsub

private theorem tsum_hankel_diff_eq {ρ' : ℝ} {B : ℤ → Matrix ι ι ℂ} (L : ℕ) :
    (∑' r : ℤ, ‖(if 0 < r then B r else 0) - (if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)‖ * ρ' ^ |r|) =
      ∑' n : ℕ, ‖B ((n + (L + 1) : ℕ) : ℤ)‖ * ρ' ^ ((n + (L + 1) : ℕ) : ℤ) := by
  let f : ℕ → ℤ := fun n ↦ ((n + (L + 1) : ℕ) : ℤ)
  have hf : Function.Injective f := fun i j h ↦ by dsimp [f] at h; omega
  rw [← hf.tsum_eq]
  · dsimp only [f]
    exact tsum_congr fun n ↦ by
      rw [ite_eq_left (by omega), ite_eq_right (by omega), sub_zero,
        abs_of_nonneg (Int.natCast_nonneg _)]
  · intro r hr
    by_cases hL : r ≤ L
    · exact (hr (by simp [hL])).elim
    · exact ⟨(r - L - 1).toNat, by dsimp [f]; omega⟩

private theorem opNorm_hankel_sub_trunc_le {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {B : ℤ → Matrix ι ι ℂ} (L : ℕ)
    (hBpos : Summable fun r : ℤ ↦ ‖(if 0 < r then B r else 0)‖ * ρ' ^ |r|)
    (hBtr : Summable fun r : ℤ ↦ ‖(if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)‖ * ρ' ^ |r|) :
    ‖hankelCLM ρ' hρ' (fun r ↦ if 0 < r ∧ r ≤ (L : ℤ) then B r else 0) hBtr -
      hankelCLM ρ' hρ' (fun r ↦ if 0 < r then B r else 0) hBpos‖ ≤
      (Fintype.card ι : ℝ) *
        ∑' n : ℕ, ‖B ((n + (L + 1) : ℕ) : ℤ)‖ * ρ' ^ ((n + (L + 1) : ℕ) : ℤ) := by
  let Bdiff : ℤ → Matrix ι ι ℂ :=
    fun r ↦ (if 0 < r then B r else 0) - (if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)
  have hBdiff : Summable fun r : ℤ ↦ ‖Bdiff r‖ * ρ' ^ |r| :=
    hBpos.summable_of_eq_zero_or_self fun r ↦ by
      by_cases h : 0 < r ∧ r ≤ (L : ℤ)
      · simp [Bdiff, h.1, h.2]
      · simp [Bdiff, h]
  have hdiff : hankelCLM ρ' hρ' _ hBpos - hankelCLM ρ' hρ' _ hBtr =
      hankelCLM ρ' hρ' Bdiff hBdiff :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun m ↦ by
      simp only [hankelCLM_def, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        lp.filterCLM_apply]
      split_ifs with hm
      · simp only [weightedVecMulCLM_apply, ← smul_sub]; congr 1
        rw [← (summable_weightedVecMul_inner hρ' hBpos _ m).tsum_sub
          (summable_weightedVecMul_inner hρ' hBtr _ m)]
        exact tsum_congr fun k ↦ (vecMul_sub _ _ _).symm
      · simp
  rw [norm_sub_rev, hdiff, hankelCLM_def]
  let P : SeqSpace ι →L[ℂ] SeqSpace ι := lp.filterCLM (0 ≤ ·)
  let Q : SeqSpace ι →L[ℂ] SeqSpace ι := lp.filterCLM (· < 0)
  have hp1 : ‖P‖ ≤ 1 := lp.norm_filterCLM_le _
  have hn1 : ‖Q‖ ≤ 1 := lp.norm_filterCLM_le _
  have hW : ‖weightedVecMulCLM ρ' hρ' Bdiff hBdiff‖ ≤
      (Fintype.card ι : ℝ) * ∑' r : ℤ, ‖Bdiff r‖ * ρ' ^ |r| :=
    norm_weightedVecMulCLM_le hρ' Bdiff hBdiff
  let W := weightedVecMulCLM ρ' hρ' Bdiff hBdiff
  calc
    _ ≤ ‖P‖ * (‖W‖ * ‖Q‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖W‖ * 1) := by gcongr
    _ = ‖W‖ := by simp
    _ ≤ _ := hW.trans_eq (congrArg _ (tsum_hankel_diff_eq (B := B) (ρ' := ρ') L))

/-- A weighted ℓ¹ matrix convolution from negative to nonnegative degrees is compact. -/
theorem isCompactOperator_hankelCLM {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {B : ℤ → Matrix ι ι ℂ} (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) :
    IsCompactOperator (hankelCLM ρ' hρ' B hB) := by
  have hBpos := summable_weighted_ite hB (fun r ↦ 0 < r)
  have hBtr (L : ℕ) := summable_weighted_ite hB (fun r ↦ 0 < r ∧ r ≤ (L : ℤ))
  have hKeq : hankelCLM ρ' hρ' B hB = hankelCLM ρ' hρ' _ hBpos :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun m ↦ by
      rw [hankelCLM_apply, hankelCLM_apply]
      split
      · next hm =>
        congr 1
        exact tsum_congr fun k ↦ by
          by_cases hk : k < 0
          · simp only [ite_eq_left hk, ite_eq_left (show 0 < m - k by omega)]
          · simp only [ite_eq_right hk]
      · rfl
  rw [hKeq]
  have htail0 : Tendsto (fun L : ℕ ↦ ∑' n : ℕ, ‖B ((n + L : ℕ) : ℤ)‖ * ρ' ^ ((n + L : ℕ) : ℤ))
      atTop (𝓝 0) := tendsto_sum_nat_add fun n ↦ ‖B (n : ℤ)‖ * ρ' ^ (n : ℤ)
  refine isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun L ↦ opNorm_hankel_sub_trunc_le hρ' L hBpos (hBtr L))
      (by simpa only [mul_zero, Function.comp_def] using
        (htail0.comp (tendsto_add_atTop_nat 1)).const_mul (Fintype.card ι : ℝ)))
    (Eventually.of_forall fun L ↦ isCompactOperator_trunc_hankel hρ' L (hBtr L))

end TauCeti.WeightedConvolution
