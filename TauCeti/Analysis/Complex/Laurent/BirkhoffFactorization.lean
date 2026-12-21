/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Weak left factorization of holomorphic matrices on an annulus

For an invertible holomorphic matrix on an annulus, `exists_annulus_weakLeftFactorization`
constructs a left gauge on any smaller concentric annulus. The inner factor is invertible
at zero. The outer factor is meromorphic at infinity, with no assertion that its holomorphic
part is invertible there. Rescaling by the geometric mean reduces to reciprocal radii.

The proof uses the Banach-space Fredholm method on the weighted `ℓ¹` space of `ι → ℂ`-valued
Laurent sequences (`lp (fun _ : ℤ ↦ ι → ℂ) 1` with weights `ρ' ^ |k|`). Splitting into
nonnegative and negative degrees gives bounded projections `P₊, P₋`. The operator
`Φ = P₊ + R_M ∘ P₋` admits the right parametrix `Ψ = P₊ + P₋ ∘ R_N ∘ P₋` with `Φ ∘ Ψ = 1 - K`
for a compact Hankel-type operator `K`. By Riesz theory
(`IsCompactOperator.finiteDimensional_quotient_range_one_sub`), `Φ` has finite codimension, and
linear dependence of finitely many negative-degree basis vectors modulo `range Φ` yields each row
of `G₀`, `HInf`, and `m`.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §§2.2–2.3.
* J. Sauloy, *Galois theory of Fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Supér. **36**
  (2003), Proposition 3.1.1.3.
* I. Gohberg, M. A. Kaashoek, and I. M. Spitkovsky, *An overview of matrix factorization theory
  and operator applications*, Oper. Theory Adv. Appl. **141** (2003), 1–102.
-/

public noncomputable section

open Complex Filter Matrix Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section Helpers

open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι]

private abbrev SeqSpace (ι : Type*) [Fintype ι] := lp (fun _ : ℤ ↦ ι → ℂ) 1

private theorem norm_zpow_mul_zpow_neg_abs_le_one {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) (k : ℤ) :
    ‖z‖ ^ k * ρ' ^ (-|k|) ≤ 1 := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  have hz_lt : ‖z‖ < ρ' := by
    simpa only [Metric.eball_ofReal, mem_ball_zero_iff] using hz.1
  have hz_gt : ρ'⁻¹ < ‖z‖ := not_le.1 (by simpa [mem_closedBall, dist_zero_right] using hz.2)
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, abs_of_nonneg (Int.natCast_nonneg n),
      _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos hρ'_pos n)).2 (pow_le_pow_left₀ (norm_nonneg _) hz_lt.le n)
  | negSucc n =>
    have habs : |Int.negSucc n| = ((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq, abs_neg, Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)]
    rw [habs, zpow_negSucc, _root_.zpow_neg, zpow_natCast, ← mul_inv, inv_le_one_iff₀]
    refine Or.inr ?_
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith [(inv_lt_iff_one_lt_mul₀ hρ'_pos).1 hz_gt])

private theorem summable_weighted_ite {ρ' : ℝ} (hρ' : 0 ≤ ρ') {B : ℤ → Matrix ι ι ℂ}
    (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) (p : ℤ → Prop) [DecidablePred p] :
    Summable fun r : ℤ ↦ ‖(if p r then B r else 0)‖ * ρ' ^ |r| :=
  hB.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hρ' _)) fun r ↦ by
    split_ifs <;> simp [mul_nonneg (norm_nonneg _) (zpow_nonneg hρ' _)]

/-! ### Frequency projections on `SeqSpace ι` -/

private abbrev posProjCLM (ι : Type*) [Fintype ι] : SeqSpace ι →L[ℂ] SeqSpace ι :=
  lp.filterCLM (fun k ↦ 0 ≤ k)

private abbrev negProjCLM (ι : Type*) [Fintype ι] : SeqSpace ι →L[ℂ] SeqSpace ι :=
  lp.filterCLM (fun k ↦ k < 0)

/-! ### Unweighting and evaluation on the annulus -/

private def unweight (ρ' : ℝ) (x : SeqSpace ι) (k : ℤ) : ι → ℂ :=
  ((ρ' ^ (-|k|) : ℝ) : ℂ) • x k

private def evalAnnulus (ρ' : ℝ) (x : SeqSpace ι) (z : ℂ) : ι → ℂ :=
  ∑' k : ℤ, z ^ k • unweight ρ' x k

private theorem norm_zpow_smul_unweight_le {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι)
    {z : ℂ} (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) (k : ℤ) :
    ‖z ^ k • unweight ρ' x k‖ ≤ ‖x k‖ := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  simp only [unweight, norm_smul, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg (zpow_nonneg hρ'_pos.le _), ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_zpow_mul_zpow_neg_abs_le_one hρ' hz k)

private theorem summable_zpow_smul_unweight {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι)
    {z : ℂ} (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    Summable fun k : ℤ ↦ z ^ k • unweight ρ' x k :=
  Summable.of_norm_bounded (lp.hasSum_norm_one x).summable (norm_zpow_smul_unweight_le hρ' x hz)

private theorem ne_zero_of_mem_annulus {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) : z ≠ 0 := by
  rintro rfl
  exact hz.2 (mem_closedBall_self (inv_nonneg.2 (zero_lt_one.trans hρ').le))

private theorem hasLaurentSeriesOnAnnulus_evalAnnulus {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) :
    HasLaurentSeriesOnAnnulus (evalAnnulus ρ' x) (unweight ρ' x) 0 ρ'⁻¹ (ENNReal.ofReal ρ') where
  r_nonneg := inv_nonneg.2 (zero_lt_one.trans hρ').le
  r_lt := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hρ')).2
    ((inv_lt_one_of_one_lt₀ hρ').trans hρ')
  hasSum {z} hz := by
    simpa only [sub_zero, evalAnnulus] using
      (summable_zpow_smul_unweight hρ' x hz).hasSum

private theorem evalAnnulus_coord {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) (i : ι) :
    evalAnnulus ρ' x z i = ∑' k : ℤ, z ^ k * unweight ρ' x k i := by
  have hs := summable_zpow_smul_unweight hρ' x hz
  exact (Pi.hasSum.mp hs.hasSum i).tsum_eq.symm

private theorem evalAnnulus_posProj {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (posProjCLM ι x) z = laurentPosPart (unweight ρ' (posProjCLM ι x)) 0 z := by
  exact (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (posProjCLM ι x)
    ).eqOn_laurentPosPart_of_neg_eq_zero (fun n ↦ by
      rw [unweight, lp.filterCLM_apply, ite_eq_right (by omega), smul_zero]) hz

private theorem evalAnnulus_negProj {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (negProjCLM ι x) z =
      ∑' n : ℕ, z⁻¹ ^ (n + 1) • unweight ρ' (negProjCLM ι x) (-((n : ℤ) + 1)) := by
  have hs := (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (negProjCLM ι x))
    |>.eq_laurentPosPart_add_laurentNegPart hz
  have hpos : laurentPosPart (unweight ρ' (negProjCLM ι x)) 0 z = 0 := by
    rw [laurentPosPart_def]
    exact (tsum_congr fun n ↦ by
      rw [unweight, lp.filterCLM_apply, ite_eq_right (by omega), smul_zero, smul_zero]).trans
      tsum_zero
  rw [hs, hpos, zero_add, laurentNegPart_def]
  exact tsum_congr fun n ↦ by
    rw [sub_zero, inv_pow, ← _root_.zpow_natCast z (n + 1), ← _root_.zpow_neg,
      show -((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) by omega]

private noncomputable def negBasisVec [DecidableEq ι] (ρ' : ℝ) (i : ι) (k : ℕ) : SeqSpace ι :=
  ((ρ' ^ (k + 1) : ℝ) : ℂ) •
    lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 (-((k + 1 : ℕ) : ℤ)) (Pi.single i 1)

private theorem evalAnnulus_negBasisVec [DecidableEq ι] {ρ' : ℝ} (hρ' : 1 < ρ')
    (i : ι) (k : ℕ) (z : ℂ) :
    evalAnnulus ρ' (negBasisVec ρ' i k) z = z ^ (-((k + 1 : ℕ) : ℤ)) • Pi.single i 1 := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  rw [evalAnnulus, negBasisVec, tsum_eq_single (-((k + 1 : ℕ) : ℤ))]
  · have habs : |-((k + 1 : ℕ) : ℤ)| = ((k + 1 : ℕ) : ℤ) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have h1 : ((ρ' ^ (-((k + 1 : ℕ) : ℤ)) : ℝ) : ℂ) * ((ρ' ^ (k + 1) : ℝ) : ℂ) = 1 := by
      norm_cast; rw [zpow_negSucc, inv_mul_cancel₀ (pow_pos hρ'_pos _).ne']
    simp only [unweight, FunLike.coe_smul, Pi.smul_apply, lp.single_apply_self, habs,
      smul_smul, h1, mul_one]
  · intro r hr
    simp only [unweight, FunLike.coe_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ hr, smul_zero]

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
  have h2 : ‖unweight ρ' x k‖ = ρ' ^ (-|k|) * ‖x k‖ := by
    simp only [unweight, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (zpow_nonneg hρ'_pos.le _)]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hρ'_pos.le _)]
  calc ρ' ^ |m| * ‖unweight ρ' x k ᵥ* A (m - k)‖
      ≤ ρ' ^ |m| * ((Fintype.card ι : ℝ) * (ρ' ^ (-|k|) * ‖x k‖) * ‖A (m - k)‖) := by
        gcongr
        rw [← h2]
        simpa only [← replicateRow_vecMul, norm_replicateRow] using
          norm_mul_le_card_mul_norm (replicateRow Unit (unweight ρ' x k)) (A (m - k))
    _ = (Fintype.card ι : ℝ) * (‖x k‖ * (‖A (m - k)‖ * (ρ' ^ |m| * ρ' ^ (-|k|)))) := by ring
    _ ≤ (Fintype.card ι : ℝ) * (‖x k‖ * (‖A (m - k)‖ * ρ' ^ |m - k|)) := by gcongr

private theorem summable_weightedVecMul_inner {ρ' : ℝ} (hρ' : 1 ≤ ρ')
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
      rw [weightedVecMulFun, ← ((summable_weightedVecMul_inner hρ' hA x m).hasSum.const_smul
        ((ρ' ^ |m| : ℝ) : ℂ)).tsum_eq]
    rw [hsmul]
    have hterm := Summable.of_norm_bounded (hg m)
      (norm_weightedVecMul_term_le hρ' A x m)
    exact (norm_tsum_le_tsum_norm hterm.norm).trans
      (hterm.norm.tsum_le_tsum (norm_weightedVecMul_term_le hρ' A x m) (hg m))
  have hc := (DiscreteConvolution.hasSum_tsum_mul_sub ((lp.hasSum_norm_one x).summable).norm
    hA.norm).mul_left (Fintype.card ι : ℝ)
  have hsum : HasSum (fun m ↦ ∑' k, g (m, k))
      (((Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r|) * ‖x‖) := by
    simp only [g, tsum_mul_left, (lp.hasSum_norm_one x).tsum_eq.symm]
    convert hc using 1
    ring
  have ht := hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact ⟨ht, (ht.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq⟩

private theorem weightedVecMulFun_add {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    (A : ℤ → Matrix ι ι ℂ) (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) (x y : SeqSpace ι)
    (m : ℤ) : weightedVecMulFun ρ' A (x + y) m =
      weightedVecMulFun ρ' A x m + weightedVecMulFun ρ' A y m := by
  simp only [weightedVecMulFun, ← smul_add]; congr 1
  rw [← (summable_weightedVecMul_inner hρ' hA x m).tsum_add
    (summable_weightedVecMul_inner hρ' hA y m)]
  exact tsum_congr fun k ↦ by
    simp only [unweight, FunLike.coe_add, Pi.add_apply, smul_add, add_vecMul]

private theorem weightedVecMulFun_smul {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    (A : ℤ → Matrix ι ι ℂ) (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) (c : ℂ) (x : SeqSpace ι)
    (m : ℤ) : weightedVecMulFun ρ' A (c • x) m = c • weightedVecMulFun ρ' A x m := by
  simp only [weightedVecMulFun]; rw [smul_comm c]; congr 1
  rw [← ((summable_weightedVecMul_inner hρ' hA x m).hasSum.const_smul c).tsum_eq]
  exact tsum_congr fun k ↦ by
    simp only [unweight, FunLike.coe_smul, Pi.smul_apply, smul_comm _ c, smul_vecMul]

private def weightedVecMulCLM (ρ' : ℝ) (hρ' : 1 ≤ ρ')
    (A : ℤ → Matrix ι ι ℂ) (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) :
    SeqSpace ι →L[ℂ] SeqSpace ι :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨weightedVecMulFun ρ' A x,
        TauCeti.memℓp_one_iff_summable_norm.mpr (tsum_norm_weightedVecMulFun_le hρ' hA x).1⟩
      map_add' := fun x y ↦ lp.ext (funext (weightedVecMulFun_add hρ' A hA x y))
      map_smul' := fun c x ↦ lp.ext (funext (weightedVecMulFun_smul hρ' A hA c x)) }
    ((Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r|)
    fun x ↦ by
      rw [(lp.hasSum_norm_one _).tsum_eq.symm]
      exact (tsum_norm_weightedVecMulFun_le hρ' hA x).2

private theorem norm_weightedVecMulCLM_le {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    (A : ℤ → Matrix ι ι ℂ) (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) :
    ‖weightedVecMulCLM ρ' hρ' A hA‖ ≤ (Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r| := by
  unfold weightedVecMulCLM
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

@[simp]
private theorem weightedVecMulCLM_apply {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    (x : SeqSpace ι) (m : ℤ) :
    weightedVecMulCLM ρ' hρ' A hA x m =
      ((ρ' ^ |m| : ℝ) : ℂ) • ∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k) := (rfl)

private theorem unweight_weightedVecMulCLM {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    (x : SeqSpace ι) (m : ℤ) :
    unweight ρ' (weightedVecMulCLM ρ' hρ' A hA x) m =
      ∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k) := by
  have h1 : ((ρ' ^ (-|m|) : ℝ) : ℂ) * ((ρ' ^ |m| : ℝ) : ℂ) = 1 := by
    norm_cast; rw [← zpow_add₀ (zero_lt_one.trans_le hρ').ne', neg_add_cancel, zpow_zero]
  simp only [unweight, weightedVecMulCLM_apply, smul_smul, h1, one_smul]

private theorem summable_entry_prod {ρ' : ℝ} (hρ' : 1 < ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) (i j : ι) :
    Summable (fun k : ℤ ↦ ‖z ^ k * unweight ρ' x k i‖) ∧
    Summable (fun r : ℤ ↦ ‖z ^ r * A r i j‖) := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  have hfx : Summable fun k : ℤ ↦ ‖z ^ k * unweight ρ' x k i‖ :=
    ((lp.hasSum_norm_one x).summable).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
      (norm_le_pi_norm (z ^ k • unweight ρ' x k) i).trans (norm_zpow_smul_unweight_le hρ' x hz k)
  have hfa : Summable fun r : ℤ ↦ ‖z ^ r * A r i j‖ :=
    (hA.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ by
      rw [norm_smul, norm_zpow, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖z‖ ^ r = (‖z‖ ^ r * ρ' ^ (-|r|)) * ρ' ^ |r| := by
              rw [mul_assoc, ← zpow_add₀ hρ'_pos.ne', neg_add_cancel, zpow_zero, mul_one]
        _ ≤ 1 * ρ' ^ |r| := mul_le_mul_of_nonneg_right
              (norm_zpow_mul_zpow_neg_abs_le_one hρ' hz r) (zpow_nonneg hρ'_pos.le |r|)
        _ = ρ' ^ |r| := one_mul _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun r ↦ Matrix.norm_apply_le_norm (z ^ r • A r)
  exact ⟨hfx, hfa⟩

private theorem evalAnnulus_weightedVecMulCLM {ρ' : ℝ} (hρ' : 1 < ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    {fA : ℂ → Matrix ι ι ℂ} (hfA : HasLaurentSeriesOnAnnulus fA A 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (weightedVecMulCLM ρ' hρ'.le A hA x) z = evalAnnulus ρ' x z ᵥ* fA z := by
  have hz0 := ne_zero_of_mem_annulus hρ' hz
  ext j
  have hsp (i : ι) := summable_entry_prod hρ' hA x hz i j
  have hinner (m : ℤ) : z ^ m * (∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k)) j =
      ∑ i : ι, ∑' k : ℤ, (z ^ k * unweight ρ' x k i) * (z ^ (m - k) * A (m - k) i j) := by
    have hsm := Pi.hasSum.mp (summable_weightedVecMul_inner hρ'.le hA x m).hasSum j
    have hcoord : (∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k)) j =
        ∑' k : ℤ, (unweight ρ' x k ᵥ* A (m - k)) j := hsm.tsum_eq.symm
    have hsm_mul : HasSum (fun k : ℤ ↦ z ^ m * (unweight ρ' x k ᵥ* A (m - k)) j)
        (z ^ m * ∑' k : ℤ, (unweight ρ' x k ᵥ* A (m - k)) j) := by
      simpa only [hcoord] using hsm.mul_left (z ^ m)
    rw [hcoord, ← hsm_mul.tsum_eq,
      ← (Summable.tsum_finsetSum fun i _ ↦ (hsp i).1.mul_sub_of_summable_norm (hsp i).2 m)]
    refine tsum_congr fun k ↦ ?_
    rw [vecMul_apply_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show z ^ m = z ^ k * z ^ (m - k) by rw [← zpow_add₀ hz0]; congr 1; ring]; ring
  rw [evalAnnulus_coord hρ' _ hz j]; simp_rw [unweight_weightedVecMulCLM hρ'.le hA, hinner]
  rw [Summable.tsum_finsetSum fun i _ ↦
    (DiscreteConvolution.hasSum_tsum_mul_sub (hsp i).1 (hsp i).2).summable, vecMul_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha_i : fA z i j = ∑' r : ℤ, z ^ r * A r i j := by
    simpa only [sub_zero, Matrix.smul_apply, smul_eq_mul] using
      (Matrix.hasSum_iff.mp (hfA.hasSum hz) i j).tsum_eq.symm
  rw [evalAnnulus_coord hρ' x hz i, ha_i]
  exact (DiscreteConvolution.hasSum_tsum_mul_sub (hsp i).1 (hsp i).2).tsum_eq

private theorem weightedVecMulCLM_comp_eq_one [DecidableEq ι] {ρ' : ℝ} (hρ' : 1 < ρ')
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
  exact lp.ext <| funext fun k ↦ smul_right_injective (ι → ℂ)
    (by exact_mod_cast (zpow_pos (zero_lt_one.trans hρ') (-|k|)).ne') (congrFun hcoeff k)

/-! ### Compactness of the Hankel operator -/

private abbrev hankelCLM (ρ' : ℝ) (hρ' : 1 ≤ ρ') (B : ℤ → Matrix ι ι ℂ)
    (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) : SeqSpace ι →L[ℂ] SeqSpace ι :=
  (posProjCLM ι).comp ((weightedVecMulCLM ρ' hρ' B hB).comp (negProjCLM ι))

private theorem hankelCLM_apply {ρ' : ℝ} (hρ' : 1 ≤ ρ') {B : ℤ → Matrix ι ι ℂ}
    (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) (x : SeqSpace ι) (m : ℤ) :
    hankelCLM ρ' hρ' B hB x m = if 0 ≤ m then
      ((ρ' ^ |m| : ℝ) : ℂ) • ∑' k : ℤ, if k < 0 then unweight ρ' x k ᵥ* B (m - k) else 0
      else 0 := by
  simp only [hankelCLM, ContinuousLinearMap.comp_apply, lp.filterCLM_apply]
  split
  · rw [weightedVecMulCLM_apply]
    congr 1
    exact tsum_congr fun k ↦ by
      by_cases hk : k < 0 <;> simp [unweight, lp.filterCLM_apply, hk]
  · rfl

private theorem isCompactOperator_trunc_hankel {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {B : ℤ → Matrix ι ι ℂ} (L : ℕ)
    (hBtr : Summable fun r : ℤ ↦ ‖(if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)‖ * ρ' ^ |r|) :
    IsCompactOperator (hankelCLM ρ' hρ' (fun r ↦ if 0 < r ∧ r ≤ (L : ℤ) then B r else 0) hBtr) := by
  classical
  let Ktr := hankelCLM ρ' hρ' (fun r ↦ if 0 < r ∧ r ≤ (L : ℤ) then B r else 0) hBtr
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  let S : Set (SeqSpace ι) :=
    (fun p : ℕ × ι ↦ lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 (p.1 : ℤ) (Pi.single p.2 1)) ''
      (↑(Finset.range L) ×ˢ univ)
  have hsub : LinearMap.range (Ktr : SeqSpace ι →ₗ[ℂ] SeqSpace ι) ≤ Submodule.span ℂ S := by
    rintro _ ⟨x, rfl⟩
    have hsupp (m : ℤ) (hm : ¬(0 ≤ m ∧ m < (L : ℤ))) : Ktr x m = 0 := by
      rw [hankelCLM_apply]
      split
      · refine smul_eq_zero_of_right _ ((tsum_congr fun k ↦ ?_).trans tsum_zero)
        split_ifs <;> first | exact vecMul_zero _ | rfl | omega
      · rfl
    let e : ℕ ↪ ℤ := Nat.castEmbedding
    have hz (m : ℤ) (hm : m ∉ (Finset.range L).map e) :
        lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 m (Ktr x m) = 0 := by
      rw [hsupp m ?_, lp.single_zero]
      intro h
      exact hm (Finset.mem_map.mpr ⟨m.toNat, Finset.mem_range.mpr (by omega),
        Int.toNat_of_nonneg h.1⟩)
    have hsum_eq : Ktr x = ∑ n ∈ Finset.range L, ∑ i : ι,
        (Ktr x n i) • lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 (n : ℤ) (Pi.single i 1) := by
      nth_rw 1 [(lp.hasSum_single ENNReal.one_ne_top (Ktr x)).unique
        (hasSum_sum_of_ne_finset_zero hz)]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc
        _ = lp.lsingle (𝕜 := ℂ) 1 (n : ℤ) (∑ i : ι, (Ktr x n i) • Pi.single i 1) := by
          simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single,
            lp.lsingle_apply, e, Nat.castEmbedding_apply]
        _ = _ := by simp only [map_sum, map_smul, lp.lsingle_apply]
    rw [ContinuousLinearMap.coe_coe, hsum_eq]
    exact Submodule.sum_mem _ fun n hn ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(n, i), ⟨hn, mem_univ i⟩, rfl⟩)
  exact Submodule.FG.of_le
    (Submodule.fg_span (((Finset.range L).finite_toSet.prod finite_univ).image _)) hsub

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
    {B : ℤ → Matrix ι ι ℂ} (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) (L : ℕ)
    (hBpos : Summable fun r : ℤ ↦ ‖(if 0 < r then B r else 0)‖ * ρ' ^ |r|)
    (hBtr : Summable fun r : ℤ ↦ ‖(if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)‖ * ρ' ^ |r|) :
    ‖hankelCLM ρ' hρ' (fun r ↦ if 0 < r ∧ r ≤ (L : ℤ) then B r else 0) hBtr -
      hankelCLM ρ' hρ' (fun r ↦ if 0 < r then B r else 0) hBpos‖ ≤
      (Fintype.card ι : ℝ) *
        ∑' n : ℕ, ‖B ((n + (L + 1) : ℕ) : ℤ)‖ * ρ' ^ ((n + (L + 1) : ℕ) : ℤ) := by
  have hρ'_nn : 0 ≤ ρ' := (zero_lt_one.trans_le hρ').le
  let Bdiff : ℤ → Matrix ι ι ℂ :=
    fun r ↦ (if 0 < r then B r else 0) - (if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)
  have hBdiff : Summable fun r : ℤ ↦ ‖Bdiff r‖ * ρ' ^ |r| :=
    hB.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hρ'_nn _)) fun r ↦ by
      dsimp only [Bdiff]; split_ifs <;> simp [mul_nonneg (norm_nonneg _) (zpow_nonneg hρ'_nn _)]
  have hdiff : hankelCLM ρ' hρ' _ hBpos - hankelCLM ρ' hρ' _ hBtr =
      hankelCLM ρ' hρ' Bdiff hBdiff :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun m ↦ by
      simp only [hankelCLM, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        lp.filterCLM_apply]
      split_ifs with hm
      · simp only [weightedVecMulCLM_apply, ← smul_sub]; congr 1
        rw [← (summable_weightedVecMul_inner hρ' hBpos _ m).tsum_sub
          (summable_weightedVecMul_inner hρ' hBtr _ m)]
        exact tsum_congr fun k ↦ (vecMul_sub _ _ _).symm
      · simp
  rw [norm_sub_rev, hdiff]
  have hp1 : ‖posProjCLM ι‖ ≤ 1 := lp.norm_filterCLM_le _
  have hn1 : ‖negProjCLM ι‖ ≤ 1 := lp.norm_filterCLM_le _
  have hW : ‖weightedVecMulCLM ρ' hρ' Bdiff hBdiff‖ ≤
      (Fintype.card ι : ℝ) * ∑' r : ℤ, ‖Bdiff r‖ * ρ' ^ |r| :=
    norm_weightedVecMulCLM_le hρ' Bdiff hBdiff
  let W := weightedVecMulCLM ρ' hρ' Bdiff hBdiff
  calc
    _ ≤ ‖posProjCLM ι‖ * (‖W‖ * ‖negProjCLM ι‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖W‖ * 1) := by gcongr
    _ = ‖W‖ := by simp
    _ ≤ _ := hW.trans_eq (congrArg _ (tsum_hankel_diff_eq (B := B) (ρ' := ρ') L))

private theorem isCompactOperator_pos_weightedVecMul_neg {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {B : ℤ → Matrix ι ι ℂ} (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) :
    IsCompactOperator (hankelCLM ρ' hρ' B hB) := by
  have hρ'_nn : 0 ≤ ρ' := (zero_lt_one.trans_le hρ').le
  have hBpos := summable_weighted_ite hρ'_nn hB (fun r ↦ 0 < r)
  have hBtr (L : ℕ) := summable_weighted_ite hρ'_nn hB (fun r ↦ 0 < r ∧ r ≤ (L : ℤ))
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
      (fun L ↦ opNorm_hankel_sub_trunc_le hρ' hB L hBpos (hBtr L))
      (by simpa only [mul_zero, Function.comp_def] using
        (htail0.comp (tendsto_add_atTop_nat 1)).const_mul (Fintype.card ι : ℝ)))
    (Eventually.of_forall fun L ↦ isCompactOperator_trunc_hankel hρ' L (hBtr L))

/-! ### Row construction from finite codimension -/

private theorem birkhoffOp_comp_parametrix {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {aM aN : ℤ → Matrix ι ι ℂ}
    (haM : Summable fun r : ℤ ↦ ‖aM r‖ * ρ' ^ |r|) (haN : Summable fun r : ℤ ↦ ‖aN r‖ * ρ' ^ |r|)
    (hRMRN : (weightedVecMulCLM ρ' hρ' aM haM).comp (weightedVecMulCLM ρ' hρ' aN haN) = 1) :
    (posProjCLM ι + (weightedVecMulCLM ρ' hρ' aM haM).comp (negProjCLM ι)).comp
        (posProjCLM ι + (negProjCLM ι).comp ((weightedVecMulCLM ρ' hρ' aN haN).comp
          (negProjCLM ι))) =
      1 - (weightedVecMulCLM ρ' hρ' aM haM).comp ((posProjCLM ι).comp
        ((weightedVecMulCLM ρ' hρ' aN haN).comp (negProjCLM ι))) := by
  set P := posProjCLM ι
  set Q := negProjCLM ι
  set RM := weightedVecMulCLM ρ' hρ' aM haM
  set RN := weightedVecMulCLM ρ' hρ' aN haN
  have hQP0 : Q.comp P = 0 := lp.filterCLM_comp_eq_zero _ _ fun k hk hp ↦ hk.not_ge hp
  have hPQ0 : P.comp Q = 0 := lp.filterCLM_comp_eq_zero _ _ fun k hk hq ↦ hq.not_ge hk
  have hQP (x) : Q (P x) = 0 := DFunLike.congr_fun hQP0 x
  have hPQ (x) : P (Q x) = 0 := DFunLike.congr_fun hPQ0 x
  have hPP (x) : P (P x) = P x := DFunLike.congr_fun (lp.filterCLM_idem _) x
  have hQQ (x) : Q (Q x) = Q x := DFunLike.congr_fun (lp.filterCLM_idem _) x
  have hpq₀ : P + Q = 1 := by
    have hQ : lp.filterCLM (𝕜 := ℂ) (F := fun _ : ℤ ↦ ι → ℂ) (q := 1)
        (fun k : ℤ ↦ ¬ 0 ≤ k) = Q :=
      lp.filterCLM_congr (fun k : ℤ ↦ ¬ 0 ≤ k) (fun k : ℤ ↦ k < 0) fun _ ↦ not_le
    rw [← hQ]
    exact lp.filterCLM_add_filterCLM_not (0 ≤ ·)
  have hpq (y) : P y + Q y = y := DFunLike.congr_fun hpq₀ y
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 : Q (RN (Q x)) = RN (Q x) - P (RN (Q x)) := eq_sub_of_add_eq' (hpq _)
  have hx : RM (RN (Q x)) = Q x := congrArg (· (Q x)) hRMRN
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply,
    Pi.sub_apply, one_apply_eq_self]
  rw [map_add, map_add, hQP, hPP, hQQ, hPQ, h1, add_zero, zero_add, map_sub, hx]
  calc P x + (Q x - RM (P (RN (Q x)))) = (P x + Q x) - RM (P (RN (Q x))) := by abel
    _ = x - RM (P (RN (Q x))) := by rw [hpq x]

private theorem differentiableOn_negSeries {ρ' : ℝ} (hρ' : 1 < ρ') (y : SeqSpace ι) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, w ^ (n + 1) • unweight ρ' y (-((n : ℤ) + 1)))
      (ball 0 ρ') := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  have hsum_neg : Summable fun n : ℕ ↦ ‖y (-((n : ℤ) + 1))‖ :=
    ((lp.hasSum_norm_one y).summable).comp_injective (fun _ _ h ↦ by omega)
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) ρ') :
      ‖w ^ (n + 1) • unweight ρ' y (-((n : ℤ) + 1))‖ ≤ ‖y (-((n : ℤ) + 1))‖ := by
    have habs : |-((n : ℤ) + 1)| = ((n + 1 : ℕ) : ℤ) := by
      rw [abs_neg, Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)]
    simp only [unweight, norm_smul, norm_pow, Complex.norm_real, habs,
      _root_.zpow_neg, zpow_natCast, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hρ'_pos.le _)),
      ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [← div_eq_mul_inv, div_le_one (pow_pos hρ'_pos _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _)
  refine differentiableOn_pi.2 fun i ↦ (differentiableOn_tsum_of_summable_norm hsum_neg
    (fun _ ↦ ((differentiable_pow _).mul_const _).differentiableOn) isOpen_ball
    fun n w hw ↦ (norm_le_pi_norm _ i).trans (hbound n w hw)).congr fun w hw ↦ ?_
  exact (Pi.hasSum.mp (Summable.of_norm_bounded hsum_neg
    (fun n ↦ hbound n w hw)).hasSum i).tsum_eq.symm

private theorem evalAnnulus_sum_smul_single_neg [DecidableEq ι] {ρ' : ℝ} (hρ' : 1 < ρ')
    {d : ℕ} (c : Fin (d + 1) → ℂ) (S : Finset (Fin (d + 1)))
    (hS : ∀ k, k ∉ S → c k = 0) (i : ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (∑ k : Fin (d + 1), c k • negBasisVec ρ' i k.val) z =
      (∑ k ∈ S, c k * z ^ (-((k.val + 1 : ℕ) : ℤ))) • Pi.single i 1 := by
  have hsu (k : Fin (d + 1)) :
      Summable fun r : ℤ ↦ c k • (z ^ r • unweight ρ' (negBasisVec ρ' i k.val) r) :=
    (summable_zpow_smul_unweight hρ' (negBasisVec ρ' i k.val) hz).const_smul (c k)
  have hlhs' : evalAnnulus ρ' (∑ k : Fin (d + 1), c k • negBasisVec ρ' i k.val) z =
      ∑' r : ℤ, ∑ k : Fin (d + 1), c k • (z ^ r • unweight ρ' (negBasisVec ρ' i k.val) r) :=
    tsum_congr fun r ↦ by
      simp only [unweight, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [smul_comm (c k)]
  rw [hlhs', Summable.tsum_finsetSum fun k _ ↦ hsu k]
  have hterm :
      (∑ k : Fin (d + 1), ∑' r : ℤ, c k • (z ^ r • unweight ρ' (negBasisVec ρ' i k.val) r)) =
        ∑ k : Fin (d + 1), c k • evalAnnulus ρ' (negBasisVec ρ' i k.val) z :=
    Finset.sum_congr rfl fun k _ ↦ (by
      simpa only [sub_zero, evalAnnulus] using
        (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (negBasisVec ρ' i k.val)).hasSum hz :
      HasSum _ (evalAnnulus ρ' (negBasisVec ρ' i k.val) z)).const_smul (c k) |>.tsum_eq
  rw [hterm, ← Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by simp [hS k hk],
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [evalAnnulus_negBasisVec hρ' i k.val z, smul_smul]

private theorem row_factorization_eq [DecidableEq ι] {ρ' : ℝ} (hρ' : 1 < ρ')
    {aM : ℤ → Matrix ι ι ℂ} (haM : Summable fun r : ℤ ↦ ‖aM r‖ * ρ' ^ |r|)
    {M : ℂ → Matrix ι ι ℂ} (hLM' : HasLaurentSeriesOnAnnulus M aM 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    {d : ℕ} {c : Fin (d + 1) → ℂ} {S : Finset (Fin (d + 1))} (hS : ∀ k, k ∉ S → c k = 0)
    {kmax : Fin (d + 1)} (hmax : ∀ k ∈ S, k.val ≤ kmax.val) (i : ι) (a : SeqSpace ι)
    (ha : (posProjCLM ι + (weightedVecMulCLM ρ' hρ'.le aM haM).comp (negProjCLM ι)) a =
      ∑ k : Fin (d + 1), c k • negBasisVec ρ' i k.val)
    {z : ℂ} (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    (z ^ (kmax.val + 1) •
      (∑' n : ℕ, z⁻¹ ^ (n + 1) • unweight ρ' (negProjCLM ι a) (-((n : ℤ) + 1)))) ᵥ* M z =
      (∑ k ∈ S, c k * z ^ (kmax.val - k.val)) • Pi.single i 1 -
        z ^ (kmax.val + 1) • laurentPosPart (unweight ρ' (posProjCLM ι a)) 0 z := by
  have hz0 := ne_zero_of_mem_annulus hρ' hz
  let P := posProjCLM ι; let Q := negProjCLM ι; let RM := weightedVecMulCLM ρ' hρ'.le aM haM
  have h1 := summable_zpow_smul_unweight hρ' (P a) hz
  have h2 := summable_zpow_smul_unweight hρ' (RM (Q a)) hz
  have hadd : evalAnnulus ρ' ((P + RM.comp Q) a) z =
      evalAnnulus ρ' (P a) z + evalAnnulus ρ' (RM (Q a)) z := by
    simp only [evalAnnulus, ← h1.tsum_add h2]
    exact tsum_congr fun k ↦ by
      dsimp only [unweight]
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply, smul_add]
  have hLHS : evalAnnulus ρ' ((P + RM.comp Q) a) z =
      laurentPosPart (unweight ρ' (P a)) 0 z +
        (∑' n : ℕ, z⁻¹ ^ (n + 1) • unweight ρ' (Q a) (-((n : ℤ) + 1))) ᵥ* M z := by
    rw [hadd, evalAnnulus_posProj hρ' a hz, evalAnnulus_weightedVecMulCLM hρ' haM hLM' (Q a) hz,
      evalAnnulus_negProj hρ' a hz]
  have hmul := congrArg (fun v : ι → ℂ ↦ z ^ (kmax.val + 1) • v)
    (hLHS.symm.trans ((congrArg (evalAnnulus ρ' · z) ha).trans
      (evalAnnulus_sum_smul_single_neg hρ' c S hS i hz)))
  rw [smul_add, ← smul_vecMul, smul_smul] at hmul
  have hpow_sum : z ^ (kmax.val + 1) * ∑ k ∈ S, c k * z ^ (-((k.val + 1 : ℕ) : ℤ)) =
      ∑ k ∈ S, c k * z ^ (kmax.val - k.val) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle := hmax k hk
    rw [mul_left_comm, ← zpow_natCast z (kmax.val + 1), ← zpow_add₀ hz0,
      ← zpow_natCast z (kmax.val - k.val)]; congr 2; omega
  rw [hpow_sum] at hmul; exact eq_sub_of_add_eq' hmul

private theorem exists_row_factorization [DecidableEq ι] {ρ' : ℝ} (hρ' : 1 < ρ')
    {aM : ℤ → Matrix ι ι ℂ} (haM : Summable fun r : ℤ ↦ ‖aM r‖ * ρ' ^ |r|)
    {M : ℂ → Matrix ι ι ℂ} (hLM' : HasLaurentSeriesOnAnnulus M aM 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    (hfin_cod : FiniteDimensional ℂ (SeqSpace ι ⧸ LinearMap.range
      ((posProjCLM ι + (weightedVecMulCLM ρ' hρ'.le aM haM).comp (negProjCLM ι) :
        SeqSpace ι →L[ℂ] SeqSpace ι) : SeqSpace ι →ₗ[ℂ] SeqSpace ι))) (i : ι) :
    ∃ (g₀ hInf : ℂ → ι → ℂ) (mi : ℕ),
      DifferentiableOn ℂ g₀ (ball 0 ρ') ∧ DifferentiableOn ℂ hInf (ball 0 ρ') ∧
      g₀ 0 = Pi.single i (g₀ 0 i) ∧ g₀ 0 i ≠ 0 ∧
      ∀ z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹,
        (z ^ mi • hInf z⁻¹) ᵥ* M z = g₀ z := by
  let Φ : SeqSpace ι →L[ℂ] SeqSpace ι :=
    posProjCLM ι + (weightedVecMulCLM ρ' hρ'.le aM haM).comp (negProjCLM ι)
  let d := Module.finrank ℂ (SeqSpace ι ⧸ LinearMap.range (Φ : SeqSpace ι →ₗ[ℂ] SeqSpace ι))
  have hdep : ¬LinearIndependent ℂ ((LinearMap.range (Φ : SeqSpace ι →ₗ[ℂ] SeqSpace ι)).mkQ ∘
      (fun k : Fin (d + 1) ↦ negBasisVec ρ' i k.val)) :=
    fun hli ↦ by have := hli.fintype_card_le_finrank; simp only [Fintype.card_fin] at this; omega
  obtain ⟨c, hcsum, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨a, ha⟩ : ∑ k : Fin (d + 1), c k • negBasisVec ρ' i k.val ∈
      LinearMap.range (Φ : SeqSpace ι →ₗ[ℂ] SeqSpace ι) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul, Function.comp_apply] using hcsum
  let S : Finset (Fin (d + 1)) := Finset.univ.filter fun k ↦ c k ≠ 0
  have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀⟩⟩
  let kmax : Fin (d + 1) := S.max' hSne
  have hkmax : kmax ∈ S := Finset.max'_mem S hSne
  let g₀ (z : ℂ) : ι → ℂ := (∑ k ∈ S, c k * z ^ (kmax.val - k.val)) • Pi.single i 1 -
    z ^ (kmax.val + 1) • laurentPosPart (unweight ρ' (posProjCLM ι a)) 0 z
  have hg₀_zero : g₀ 0 = c kmax • Pi.single i 1 := by
    dsimp only [g₀]; rw [zero_pow (Nat.succ_ne_zero kmax.val), zero_smul, sub_zero]; congr 1
    rw [Finset.sum_eq_single kmax (fun k hk hkne ↦ by
      have hlt := (Finset.le_max' S k hk).lt_of_ne hkne
      simp [zero_pow (by omega : kmax.val - k.val ≠ 0)]) (fun h ↦ absurd hkmax h),
      Nat.sub_self, pow_zero, mul_one]
  refine ⟨g₀, fun w ↦ ∑' n : ℕ, w ^ (n + 1) • unweight ρ' (negProjCLM ι a) (-((n : ℤ) + 1)),
    kmax.val + 1, ?_, differentiableOn_negSeries hρ' (negProjCLM ι a),
    by rw [hg₀_zero]; ext j; simp [Pi.single_apply],
    by simpa [hg₀_zero] using (Finset.mem_filter.1 hkmax).2,
    fun z hz ↦ row_factorization_eq hρ' haM hLM' (fun k hk ↦ by simpa [S] using hk)
      (fun k hk ↦ Fin.le_def.1 (Finset.le_max' S k hk)) i a ha hz⟩
  have hpos := (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (posProjCLM ι a))
    |>.differentiableOn_laurentPosPart
  have hsub : ball (0 : ℂ) ρ' ⊆ eball (0 : ℂ) (ENNReal.ofReal ρ') := by
    rw [Metric.eball_ofReal]
  exact ((Differentiable.fun_sum fun _ _ ↦ (differentiable_pow _).const_mul _).smul_const _
    |>.differentiableOn).sub ((differentiableOn_pow _).smul (hpos.mono hsub))

private theorem finiteDimensional_quotient_range_birkhoffOp [DecidableEq ι] {ρ' : ℝ} (hρ' : 1 < ρ')
    {aM aN : ℤ → Matrix ι ι ℂ}
    (haM : Summable fun r : ℤ ↦ ‖aM r‖ * ρ' ^ |r|) (haN : Summable fun r : ℤ ↦ ‖aN r‖ * ρ' ^ |r|)
    {M N : ℂ → Matrix ι ι ℂ}
    (hLM' : HasLaurentSeriesOnAnnulus M aM 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    (hLN' : HasLaurentSeriesOnAnnulus N aN 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    (hNM : ∀ z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹, N z * M z = 1) :
    FiniteDimensional ℂ (SeqSpace ι ⧸ LinearMap.range
      ((posProjCLM ι + (weightedVecMulCLM ρ' hρ'.le aM haM).comp (negProjCLM ι) :
        SeqSpace ι →L[ℂ] SeqSpace ι) : SeqSpace ι →ₗ[ℂ] SeqSpace ι)) := by
  have hΦΨ := birkhoffOp_comp_parametrix hρ'.le haM haN
    (weightedVecMulCLM_comp_eq_one hρ' haM haN hLM' hLN' hNM)
  have hK : IsCompactOperator ((weightedVecMulCLM ρ' hρ'.le aM haM).comp ((posProjCLM ι).comp
      ((weightedVecMulCLM ρ' hρ'.le aN haN).comp (negProjCLM ι)))) :=
    (isCompactOperator_pos_weightedVecMul_neg hρ'.le haN).clm_comp
      (weightedVecMulCLM ρ' hρ'.le aM haM)
  refine ContinuousLinearMap.cofg_range_of_isCompactOperator_comp_sub_one
    (T := posProjCLM ι + (weightedVecMulCLM ρ' hρ'.le aM haM).comp (negProjCLM ι))
    (S := posProjCLM ι + (negProjCLM ι).comp ((weightedVecMulCLM ρ' hρ'.le aN haN).comp
      (negProjCLM ι))) ?_
  rw [hΦΨ, sub_right_comm, sub_self, zero_sub]
  exact hK.neg

private theorem exists_annulus_birkhoffFactorization_normed [DecidableEq ι]
    {ρ ρ' : ℝ} (hρ' : 1 < ρ') (hρ'ρ : ρ' < ρ) {M N : ℂ → Matrix ι ι ℂ}
    (hM : DifferentiableOn ℂ M (eball (0 : ℂ) (ENNReal.ofReal ρ) \ closedBall (0 : ℂ) ρ⁻¹))
    (hN : DifferentiableOn ℂ N (eball (0 : ℂ) (ENNReal.ofReal ρ) \ closedBall (0 : ℂ) ρ⁻¹))
    (hNM : ∀ z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ) \ closedBall (0 : ℂ) ρ⁻¹, N z * M z = 1) :
    ∃ (G₀ HInf : ℂ → Matrix ι ι ℂ) (m : ι → ℕ),
      (∀ i j, DifferentiableOn ℂ (fun z ↦ G₀ z i j) (ball 0 ρ')) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ HInf z i j) (ball 0 ρ')) ∧
      IsUnit (G₀ 0).det ∧
      ∀ z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹,
        (diagonal (fun i ↦ z ^ m i) * HInf z⁻¹) * M z = G₀ z := by
  have hρ_gt1 : 1 < ρ := hρ'.trans hρ'ρ
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  have hLM := hM.hasLaurentSeriesOnAnnulus (inv_nonneg.2 hρ_pos.le)
    (inv_lt_one_of_one_lt₀ hρ_gt1) ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).2 hρ_gt1)
  have hLN := hN.hasLaurentSeriesOnAnnulus (inv_nonneg.2 hρ_pos.le)
    (inv_lt_one_of_one_lt₀ hρ_gt1) ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).2 hρ_gt1)
  have hsub : eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹ ⊆
      eball (0 : ℂ) (ENNReal.ofReal ρ) \ closedBall (0 : ℂ) ρ⁻¹ := fun _ hz ↦
    ⟨eball_subset_eball (ENNReal.ofReal_le_ofReal hρ'ρ.le) hz.1,
      fun h ↦ hz.2 (closedBall_subset_closedBall (inv_anti₀ hρ'_pos hρ'ρ.le) h)⟩
  have hLM' := hLM.mono (inv_anti₀ hρ'_pos hρ'ρ.le) (ENNReal.ofReal_le_ofReal hρ'ρ.le)
    ((ENNReal.ofReal_lt_ofReal_iff hρ'_pos).2 ((inv_lt_one_of_one_lt₀ hρ').trans hρ'))
  have hLN' := hLN.mono (inv_anti₀ hρ'_pos hρ'ρ.le) (ENNReal.ofReal_le_ofReal hρ'ρ.le)
    ((ENNReal.ofReal_lt_ofReal_iff hρ'_pos).2 ((inv_lt_one_of_one_lt₀ hρ').trans hρ'))
  have hr := inv_strictAnti₀ hρ'_pos hρ'ρ
  have hR := (ENNReal.ofReal_lt_ofReal_iff hρ_pos).2 hρ'ρ
  have haM := hLM.summable_norm_mul_zpow_abs hρ'.le hr hR
  have haN := hLN.summable_norm_mul_zpow_abs hρ'.le hr hR
  have hfin_cod := finiteDimensional_quotient_range_birkhoffOp hρ' haM
    haN hLM' hLN' (fun z hz ↦ hNM z (hsub hz))
  choose g₀ hInf mi hg₀ hhInf hg₀_diag hg₀_ne heq using fun i ↦
    exists_row_factorization hρ' haM hLM' hfin_cod i
  refine ⟨fun z ↦ Matrix.of fun i j ↦ g₀ i z j, fun w ↦ Matrix.of fun i j ↦ hInf i w j, mi,
    fun i j ↦ (differentiableOn_pi.1 (hg₀ i)) j, fun i j ↦ (differentiableOn_pi.1 (hhInf i)) j,
    ?_, fun z hz ↦ Matrix.ext fun i j ↦ by
      dsimp only; rw [Matrix.mul_apply, Matrix.of_apply]
      have hi := congrFun (heq i z hz) j
      simp only [vecMul_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at hi
      simpa only [diagonal_mul, Matrix.of_apply, mul_assoc] using hi⟩
  dsimp only
  rw [show (Matrix.of fun i j ↦ g₀ i 0 j) = diagonal fun i ↦ g₀ i 0 i from Matrix.ext fun i j ↦ by
      rw [Matrix.of_apply, hg₀_diag i, Pi.single_apply, diagonal_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm], det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hg₀_ne i

end Helpers

/-! ### Main theorem -/

/-- **Weak annulus left factorization (symmetric radii).** Let `1 < ρ' < ρ` and let
`M : ℂ → Matrix ι ι ℂ` be an
entrywise holomorphic matrix function on the open annulus `ρ⁻¹ < ‖z‖ < ρ` with invertible
determinant there. Then there exist entrywise holomorphic matrix functions
`G₀, HInf : ℂ → Matrix ι ι ℂ` on `Metric.ball 0 ρ'` and natural number exponents `m : ι → ℕ`
such that `G₀ 0` is invertible and
`(Matrix.diagonal (fun i ↦ z ^ m i) * HInf z⁻¹) * M z = G₀ z`
for all `z` in the smaller annulus `ρ'⁻¹ < ‖z‖ < ρ'`. -/
private theorem exists_symmetricAnnulus_leftFactorization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ρ' : ℝ} (hρ' : 1 < ρ') (hρ'ρ : ρ' < ρ)
    {M : ℂ → Matrix ι ι ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z ↦ M z i j)
      (ball (0 : ℂ) ρ \ closedBall (0 : ℂ) ρ⁻¹))
    (hdet : ∀ z ∈ ball (0 : ℂ) ρ \ closedBall (0 : ℂ) ρ⁻¹, IsUnit (M z).det) :
    ∃ (G₀ HInf : ℂ → Matrix ι ι ℂ) (m : ι → ℕ),
      (∀ i j, DifferentiableOn ℂ (fun z ↦ G₀ z i j) (ball 0 ρ')) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ HInf z i j) (ball 0 ρ')) ∧
      IsUnit (G₀ 0).det ∧
      ∀ z ∈ ball (0 : ℂ) ρ' \ closedBall (0 : ℂ) ρ'⁻¹,
        (diagonal (fun i ↦ z ^ m i) * HInf z⁻¹) * M z = G₀ z := by
  have hN (i j : ι) := (ContDiffOn.matrix_inv_apply (M := M) (n := 1)
    (fun k l ↦ (hM k l).contDiffOn (isOpen_ball.sdiff isClosed_closedBall))
    (fun z hz ↦ (hdet z hz).ne_zero) i j).differentiableOn one_ne_zero
  open scoped Matrix.Norms.Elementwise in
  simpa only [Metric.eball_ofReal] using
    exists_annulus_birkhoffFactorization_normed (N := fun z ↦ (M z)⁻¹) hρ' hρ'ρ
      (differentiableOn_pi.2 fun i ↦ differentiableOn_pi.2 fun j ↦ by
        simpa only [Metric.eball_ofReal] using hM i j)
      (differentiableOn_pi.2 fun i ↦ differentiableOn_pi.2 fun j ↦ by
        simpa only [Metric.eball_ofReal] using hN i j)
      (fun z hz ↦ Matrix.nonsing_inv_mul (M z)
        (hdet z (by simpa only [Metric.eball_ofReal] using hz)))

private theorem exists_symmetric_radii {r r' R' R : ℝ} (hr : 0 < r)
    (hrr' : r < r') (hr'R' : r' < R') (hR'R : R' < R) :
    ∃ s q ρ : ℝ, 0 < s ∧ 1 < q ∧ q < ρ ∧ s * q = R' ∧ s / q = r' ∧
      s * ρ ≤ R ∧ r * ρ ≤ s := by
  have hr' := hr.trans hrr'
  have hR' := hr'.trans hr'R'
  let s := Real.sqrt (r' * R')
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have he : s * s = r' * R' := Real.mul_self_sqrt (by positivity)
  have hq : s / r' = R' / s := (div_eq_div_iff hr'.ne' hs.ne').mpr (he.trans (mul_comm _ _))
  refine ⟨s, s / r', min (R / s) (s / r), hs, (one_lt_div hr').mpr ?_, lt_min ?_ ?_,
    ?_, ?_, ?_, ?_⟩
  · nlinarith
  · rw [hq]; exact (div_lt_div_iff_of_pos_right hs).mpr hR'R
  · exact div_lt_div_of_pos_left hs hr hrr'
  · rw [hq, mul_div_cancel₀ _ hs.ne']
  · field_simp
  · rw [mul_comm]; exact (le_div_iff₀ hs).mp (min_le_left _ _)
  · rw [mul_comm]; exact (le_div_iff₀ hr).mp (min_le_right _ _)

private theorem mapsTo_scaled_annulus {r R s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hu : s * ρ ≤ R) (hl : r * ρ ≤ s) :
    MapsTo (fun z : ℂ ↦ s * z) (ball 0 ρ \ closedBall 0 ρ⁻¹) (ball 0 R \ closedBall 0 r) := by
  intro z hz
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs.le] at hz ⊢
  exact ⟨(mul_lt_mul_of_pos_left hz.1 hs).trans_le hu,
    ((le_div_iff₀ hρ).mpr hl).trans_lt (by
      rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_left hz.2 hs)⟩

/-- **Weak annulus left factorization.** Suppose `0 ≤ r < r' < R' < R` and `M` is
holomorphic with invertible determinant on `r < ‖z‖ < R`. Then there are holomorphic matrices
`G₀` on `ball 0 R'` and `HInf` on `ball 0 r'⁻¹`, and natural exponents `m i`, with
`G₀` invertible at zero and
`(diagonal (fun i ↦ z ^ m i) * HInf z⁻¹) * M z = G₀ z` on `r' < ‖z‖ < R'`.
Invertibility of `HInf` at zero is not asserted. -/
theorem exists_annulus_weakLeftFactorization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r r' R' R : ℝ} (hr : 0 ≤ r) (hrr' : r < r') (hr'R' : r' < R') (hR'R : R' < R)
    {M : ℂ → Matrix ι ι ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z ↦ M z i j) (ball 0 R \ closedBall 0 r))
    (hdet : ∀ z ∈ ball (0 : ℂ) R \ closedBall 0 r, IsUnit (M z).det) :
    ∃ (G₀ HInf : ℂ → Matrix ι ι ℂ) (m : ι → ℕ),
      (∀ i j, DifferentiableOn ℂ (fun z ↦ G₀ z i j) (ball 0 R')) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ HInf z i j) (ball 0 r'⁻¹)) ∧
      IsUnit (G₀ 0).det ∧
      ∀ z ∈ ball (0 : ℂ) R' \ closedBall 0 r',
        (diagonal (fun i ↦ z ^ m i) * HInf z⁻¹) * M z = G₀ z := by
  have hr' := hr.trans_lt hrr'
  let r₀ := max r (r' / 2)
  have hr₀ : 0 < r₀ := (half_pos hr').trans_le (le_max_right _ _)
  have hr₀' : r₀ < r' := max_lt hrr' (half_lt_self hr')
  obtain ⟨s, q, ρ, hs, hq, hρ, hu, hl, hR, hrr⟩ :=
    exists_symmetric_radii hr₀ hr₀' hr'R' hR'R
  have hqpos := zero_lt_one.trans hq
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hmap := mapsTo_scaled_annulus hs (hqpos.trans hρ) hR
    ((mul_le_mul_of_nonneg_right (le_max_left r (r' / 2)) (hqpos.trans hρ).le).trans hrr)
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ s * z) (ball 0 ρ \ closedBall 0 ρ⁻¹) :=
    (differentiable_id.const_mul _).differentiableOn
  obtain ⟨G, H, m, hG, hH, hG0, h⟩ := exists_symmetricAnnulus_leftFactorization
    (M := fun z ↦ M (s * z)) hq hρ (fun i j ↦ (hM i j).comp hd hmap)
      (fun z hz ↦ hdet _ (hmap hz))
  have hg : MapsTo (fun z : ℂ ↦ z / s) (ball 0 R') (ball 0 q) := by
    intro z hz
    simp only [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le] at hz ⊢
    exact (div_lt_iff₀ hs).mpr (by simpa only [mul_comm q s, hu] using hz)
  refine ⟨fun z ↦ G (z / s), fun w ↦ diagonal (fun i ↦ (s : ℂ)⁻¹ ^ m i) * H (s * w), m,
    fun i j ↦ (hG i j).comp (differentiable_id.div_const _).differentiableOn hg,
    fun i j ↦ ?_, by simpa using hG0, fun z hz ↦ ?_⟩
  · simp only [diagonal_mul]
    refine DifferentiableOn.const_mul ((hH i j).comp
      (differentiable_id.const_mul _).differentiableOn ?_) _
    intro w hw
    simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at hw ⊢
    rw [← hl, inv_div] at hw
    simpa only [mul_comm ‖w‖ s] using (lt_div_iff₀ hs).mp hw
  · have hz' : z / (s : ℂ) ∉ closedBall 0 q⁻¹ := by
      have hinner := hz.2
      simp only [mem_closedBall, dist_zero_right, not_le, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hs.le] at hinner ⊢
      apply (lt_div_iff₀ hs).mpr
      rw [mul_comm q⁻¹ s, ← div_eq_mul_inv, hl]
      exact hinner
    have he := h _ ⟨hg hz.1, hz'⟩
    rw [mul_div_cancel₀ _ hs0, inv_div, div_eq_mul_inv (s : ℂ)] at he
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    simpa only [div_eq_mul_inv, mul_pow, inv_pow] using he

end TauCeti
