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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.Topology.MetricSpace.EBall

/-!
# Birkhoff factorization of holomorphic matrix functions on an annulus

Let `1 < ρ' < ρ` and let `M : ℂ → Matrix ι ι ℂ` be an entrywise holomorphic matrix function on
the open concentric annulus `ρ⁻¹ < ‖z‖ < ρ` with invertible determinant there. This file proves
the annulus Birkhoff factorization theorem: there exist entrywise holomorphic matrix functions
`G₀, HInf : ℂ → Matrix ι ι ℂ` on `Metric.ball 0 ρ'` and exponents `m : ι → ℕ` such that `G₀ 0` is
invertible and `(Matrix.diagonal (fun i ↦ z ^ m i) * HInf z⁻¹) * M z = G₀ z` for all `z` in the
smaller annulus `ρ'⁻¹ < ‖z‖ < ρ'` (`exists_annulus_birkhoffFactorization`).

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

private theorem fact_one_le_one_ennreal : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
attribute [local instance] fact_one_le_one_ennreal

variable {ι : Type*} [Fintype ι]

private abbrev SeqSpace (ι : Type*) [Fintype ι] := lp (fun _ : ℤ ↦ ι → ℂ) 1

private theorem norm_lp_one_eq_tsum (x : SeqSpace ι) : ‖x‖ = ∑' k : ℤ, ‖x k‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] using
    lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by norm_num) x

private theorem summable_norm_lp_one (x : SeqSpace ι) : Summable fun k : ℤ ↦ ‖x k‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp x).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)

private theorem memℓp_one_of_summable_norm {f : ℤ → ι → ℂ} (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    Memℓp f 1 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_one, Real.rpow_one] using hf

private theorem abs_neg_nat_add_one (n : ℕ) : |-((n : ℤ) + 1)| = ((n + 1 : ℕ) : ℤ) := by
  rw [abs_neg, abs_of_nonneg (by positivity)]; omega

private theorem norm_vecMul_le_card_mul (v : ι → ℂ) (A : Matrix ι ι ℂ) :
    ‖v ᵥ* A‖ ≤ (Fintype.card ι : ℝ) * ‖v‖ * ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦
    calc ‖∑ i : ι, v i * A i j‖
        ≤ ∑ i : ι, ‖v i * A i j‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖v‖ * ‖A‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm v i) (Matrix.norm_apply_le_norm A)
            (norm_nonneg _) (norm_nonneg _)
      _ = (Fintype.card ι : ℝ) * ‖v‖ * ‖A‖ := by simp [mul_assoc]

private theorem norm_zpow_mul_rpow_neg_abs_le_one {ρ' : ℝ} (hρ' : 1 < ρ') {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) (k : ℤ) :
    ‖z‖ ^ k * ρ' ^ (-|k|) ≤ 1 := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  have hz_lt : ‖z‖ < ρ' := by
    simpa [mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hρ'_pos]
      using hz.1
  have hz_gt : ρ'⁻¹ < ‖z‖ := not_le.1 (by simpa [mem_closedBall, dist_zero_right] using hz.2)
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, abs_of_nonneg (Int.natCast_nonneg n),
      _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos hρ'_pos n)).2 (pow_le_pow_left₀ (norm_nonneg _) hz_lt.le n)
  | negSucc n =>
    have habs : |Int.negSucc n| = ((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; exact abs_neg_nat_add_one n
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

private def maskProjCLM (p : ℤ → Prop) [DecidablePred p] : SeqSpace ι →L[ℂ] SeqSpace ι :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ if p k then x k else 0, memℓp_one_of_summable_norm <|
        (summable_norm_lp_one x).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          fun k ↦ by by_cases hk : p k <;> simp [hk]⟩
      map_add' := fun x y ↦ lp.ext <| funext fun k ↦ by
        simp only [FunLike.coe_add, Pi.add_apply]; by_cases hk : p k <;> simp [hk]
      map_smul' := fun c x ↦ lp.ext <| funext fun k ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases hk : p k <;> simp [hk] }
    1 fun x ↦ by
      rw [one_mul, norm_lp_one_eq_tsum, norm_lp_one_eq_tsum]
      exact Summable.tsum_le_tsum (fun k ↦ by by_cases hk : p k <;> simp [hk])
        ((summable_norm_lp_one x).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          fun k ↦ by by_cases hk : p k <;> simp [hk]) (summable_norm_lp_one x)

@[simp]
private theorem maskProjCLM_apply (p : ℤ → Prop) [DecidablePred p] (x : SeqSpace ι) (k : ℤ) :
    maskProjCLM p x k = if p k then x k else 0 := (rfl)

private abbrev posProjCLM (ι : Type*) [Fintype ι] : SeqSpace ι →L[ℂ] SeqSpace ι :=
  maskProjCLM (fun k ↦ 0 ≤ k)

private abbrev negProjCLM (ι : Type*) [Fintype ι] : SeqSpace ι →L[ℂ] SeqSpace ι :=
  maskProjCLM (fun k ↦ k < 0)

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
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_zpow_mul_rpow_neg_abs_le_one hρ' hz k)

private theorem hasLaurentSeriesOnAnnulus_evalAnnulus {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) :
    HasLaurentSeriesOnAnnulus (evalAnnulus ρ' x) (unweight ρ' x) 0 ρ'⁻¹ (ENNReal.ofReal ρ') where
  r_nonneg := inv_nonneg.2 (zero_lt_one.trans hρ').le
  r_lt := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hρ')).2
    ((inv_lt_one_of_one_lt₀ hρ').trans hρ')
  hasSum {z} hz := by
    simpa only [sub_zero, evalAnnulus] using
      (Summable.of_norm_bounded (summable_norm_lp_one x)
        (norm_zpow_smul_unweight_le hρ' x hz)).hasSum

private theorem evalAnnulus_coord {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) (i : ι) :
    evalAnnulus ρ' x z i = ∑' k : ℤ, z ^ k * unweight ρ' x k i := by
  have hs : Summable fun k : ℤ ↦ z ^ k • unweight ρ' x k := by
    simpa only [sub_zero] using ((hasLaurentSeriesOnAnnulus_evalAnnulus hρ' x).hasSum hz).summable
  exact ((hs.hasSum.map (LinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i)
    (continuous_apply i)).tsum_eq).symm

private theorem evalAnnulus_posProj {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (posProjCLM ι x) z = laurentPosPart (unweight ρ' (posProjCLM ι x)) 0 z := by
  have hs := (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (posProjCLM ι x))
    |>.eq_laurentPosPart_add_laurentNegPart hz
  have hneg : laurentNegPart (unweight ρ' (posProjCLM ι x)) 0 z = 0 :=
    laurentNegPart_eq_zero_of_neg_eq_zero (fun n ↦ by
      rw [unweight, maskProjCLM_apply, ite_eq_right (by omega), smul_zero]) 0 z
  rw [hs, hneg, add_zero]

private theorem evalAnnulus_negProj {ρ' : ℝ} (hρ' : 1 < ρ') (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (negProjCLM ι x) z =
      ∑' n : ℕ, z⁻¹ ^ (n + 1) • unweight ρ' (negProjCLM ι x) (-((n : ℤ) + 1)) := by
  have hs := (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (negProjCLM ι x))
    |>.eq_laurentPosPart_add_laurentNegPart hz
  have hpos : laurentPosPart (unweight ρ' (negProjCLM ι x)) 0 z = 0 := by
    rw [laurentPosPart_def]
    exact (tsum_congr fun n ↦ by
      rw [unweight, maskProjCLM_apply, ite_eq_right (by omega), smul_zero, smul_zero]).trans
      tsum_zero
  rw [hs, hpos, zero_add, laurentNegPart_def]
  exact tsum_congr fun n ↦ by
    rw [sub_zero, inv_pow, ← _root_.zpow_natCast z (n + 1), ← _root_.zpow_neg,
      show -((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) by omega]

private theorem evalAnnulus_single_neg {ρ' : ℝ} (hρ' : 1 < ρ') (i : ι) (k : ℕ) (z : ℂ)
    [DecidableEq ι] :
    evalAnnulus ρ' (((ρ' ^ (k + 1) : ℝ) : ℂ) •
      lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 (-((k + 1 : ℕ) : ℤ)) (Pi.single i 1)) z =
      z ^ (-((k + 1 : ℕ) : ℤ)) • Pi.single i 1 := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  rw [evalAnnulus, tsum_eq_single (-((k + 1 : ℕ) : ℤ))]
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
        gcongr; exact h2 ▸ norm_vecMul_le_card_mul _ _
    _ = (Fintype.card ι : ℝ) * (‖x k‖ * (‖A (m - k)‖ * (ρ' ^ |m| * ρ' ^ (-|k|)))) := by ring
    _ ≤ (Fintype.card ι : ℝ) * (‖x k‖ * (‖A (m - k)‖ * ρ' ^ |m - k|)) := by gcongr

private theorem summable_weightedVecMul_bound {ρ' : ℝ} (hρ' : 0 ≤ ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) (x : SeqSpace ι) :
    Summable fun p : ℤ × ℤ ↦
      (Fintype.card ι : ℝ) * (‖x p.2‖ * (‖A (p.1 - p.2)‖ * ρ' ^ |p.1 - p.2|)) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (p.2 + p.1, p.2), fun p ↦ (p.1 - p.2, p.2),
    fun ⟨_, _⟩ ↦ by ext <;> simp, fun ⟨_, _⟩ ↦ by ext <;> simp⟩
  rw [← e.summable_iff]
  exact ((hA.mul_of_nonneg (summable_norm_lp_one x)
    (fun r ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hρ' _)) (fun _ ↦ norm_nonneg _)).mul_left
    (Fintype.card ι : ℝ)).congr fun ⟨_, _⟩ ↦ by
      simp only [Function.comp_def, e, Equiv.coe_fn_mk, add_sub_cancel_left]; ring

private theorem summable_weightedVecMul_inner {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    (x : SeqSpace ι) (m : ℤ) : Summable fun k : ℤ ↦ unweight ρ' x k ᵥ* A (m - k) := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans_le hρ'
  have hscaled := Summable.of_norm_bounded
    ((summable_weightedVecMul_bound hρ'_pos.le hA x).prod_factor m)
    (norm_weightedVecMul_term_le hρ' A x m)
  have hne : ((ρ' ^ |m| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (zpow_pos hρ'_pos |m|).ne'
  exact (hscaled.const_smul ((ρ' ^ |m| : ℝ) : ℂ)⁻¹).congr fun k ↦ inv_smul_smul₀ hne _

private theorem tsum_norm_weightedVecMulFun_le {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) (x : SeqSpace ι) :
    Summable (fun m : ℤ ↦ ‖weightedVecMulFun ρ' A x m‖) ∧
      (∑' m : ℤ, ‖weightedVecMulFun ρ' A x m‖) ≤
        ((Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r|) * ‖x‖ := by
  have hρ'_nn : 0 ≤ ρ' := (zero_lt_one.trans_le hρ').le
  let g : ℤ × ℤ → ℝ := fun p ↦
    (Fintype.card ι : ℝ) * (‖x p.2‖ * (‖A (p.1 - p.2)‖ * ρ' ^ |p.1 - p.2|))
  have hg : Summable g := summable_weightedVecMul_bound hρ'_nn hA x
  have hle (m : ℤ) : ‖weightedVecMulFun ρ' A x m‖ ≤ ∑' k : ℤ, g (m, k) := by
    have hsmul : weightedVecMulFun ρ' A x m =
        ∑' k : ℤ, ((ρ' ^ |m| : ℝ) : ℂ) • (unweight ρ' x k ᵥ* A (m - k)) := by
      rw [weightedVecMulFun, ← ((summable_weightedVecMul_inner hρ' hA x m).hasSum.const_smul
        ((ρ' ^ |m| : ℝ) : ℂ)).tsum_eq]
    rw [hsmul]
    have hterm := Summable.of_norm_bounded (hg.prod_factor m)
      (norm_weightedVecMul_term_le hρ' A x m)
    exact (norm_tsum_le_tsum_norm hterm.norm).trans
      (hterm.norm.tsum_le_tsum (norm_weightedVecMul_term_le hρ' A x m) (hg.prod_factor m))
  have hsum := hg.prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hg.prod).trans_eq ?_⟩
  rw [Summable.tsum_comm (f := fun k m ↦ g (m, k)) hg.prod_symm]
  have hinner (k : ℤ) : (∑' m : ℤ, g (m, k)) =
      ((Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r|) * ‖x k‖ := by
    have hshift := (Equiv.subRight k).tsum_eq (fun r ↦ ‖A r‖ * ρ' ^ |r|)
    simp only [Equiv.subRight_apply] at hshift
    simp only [g, tsum_mul_left, hshift]; ring
  simp_rw [hinner, tsum_mul_left, norm_lp_one_eq_tsum]

private def weightedVecMulCLM (ρ' : ℝ) (hρ' : 1 ≤ ρ')
    (A : ℤ → Matrix ι ι ℂ) (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|) :
    SeqSpace ι →L[ℂ] SeqSpace ι :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨weightedVecMulFun ρ' A x,
        memℓp_one_of_summable_norm (tsum_norm_weightedVecMulFun_le hρ' hA x).1⟩
      map_add' := fun x y ↦ lp.ext <| funext fun m ↦ by
        change weightedVecMulFun ρ' A (x + y) m =
          weightedVecMulFun ρ' A x m + weightedVecMulFun ρ' A y m
        simp only [weightedVecMulFun, ← smul_add]; congr 1
        rw [← (summable_weightedVecMul_inner hρ' hA x m).tsum_add
          (summable_weightedVecMul_inner hρ' hA y m)]
        exact tsum_congr fun k ↦ by
          simp only [unweight, FunLike.coe_add, Pi.add_apply, smul_add, add_vecMul]
      map_smul' := fun c x ↦ lp.ext <| funext fun m ↦ by
        change weightedVecMulFun ρ' A (c • x) m = c • weightedVecMulFun ρ' A x m
        simp only [weightedVecMulFun]; rw [smul_comm c]; congr 1
        rw [← ((summable_weightedVecMul_inner hρ' hA x m).hasSum.const_smul c).tsum_eq]
        exact tsum_congr fun k ↦ by
          simp only [unweight, FunLike.coe_smul, Pi.smul_apply, smul_comm _ c, smul_vecMul] }
    ((Fintype.card ι : ℝ) * ∑' r : ℤ, ‖A r‖ * ρ' ^ |r|)
    fun x ↦ by rw [norm_lp_one_eq_tsum]; exact (tsum_norm_weightedVecMulFun_le hρ' hA x).2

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
    Summable (fun r : ℤ ↦ ‖z ^ r * A r i j‖) ∧
    Summable (fun p : ℤ × ℤ ↦
      (z ^ p.2 * unweight ρ' x p.2 i) * (z ^ (p.1 - p.2) * A (p.1 - p.2) i j)) := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  have hfx : Summable fun k : ℤ ↦ ‖z ^ k * unweight ρ' x k i‖ :=
    (summable_norm_lp_one x).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
      (norm_le_pi_norm (z ^ k • unweight ρ' x k) i).trans (norm_zpow_smul_unweight_le hρ' x hz k)
  have hfa : Summable fun r : ℤ ↦ ‖z ^ r * A r i j‖ :=
    (hA.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ by
      rw [norm_smul, norm_zpow, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖z‖ ^ r = (‖z‖ ^ r * ρ' ^ (-|r|)) * ρ' ^ |r| := by
              rw [mul_assoc, ← zpow_add₀ hρ'_pos.ne', neg_add_cancel, zpow_zero, mul_one]
        _ ≤ 1 * ρ' ^ |r| := mul_le_mul_of_nonneg_right
              (norm_zpow_mul_rpow_neg_abs_le_one hρ' hz r) (zpow_nonneg hρ'_pos.le |r|)
        _ = ρ' ^ |r| := one_mul _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun r ↦ Matrix.norm_apply_le_norm (z ^ r • A r)
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (p.2 + p.1, p.2), fun p ↦ (p.1 - p.2, p.2),
    fun ⟨_, _⟩ ↦ by ext <;> simp, fun ⟨_, _⟩ ↦ by ext <;> simp⟩
  exact ⟨hfx, hfa, by
    rw [← e.summable_iff]
    exact (summable_mul_of_summable_norm hfa hfx).congr fun ⟨_, _⟩ ↦ by
      simp only [Function.comp_def, e, Equiv.coe_fn_mk, add_sub_cancel_left, mul_comm]⟩

private theorem evalAnnulus_weightedVecMulCLM {ρ' : ℝ} (hρ' : 1 < ρ')
    {A : ℤ → Matrix ι ι ℂ} (hA : Summable fun r : ℤ ↦ ‖A r‖ * ρ' ^ |r|)
    {fA : ℂ → Matrix ι ι ℂ} (hfA : HasLaurentSeriesOnAnnulus fA A 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    (x : SeqSpace ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    evalAnnulus ρ' (weightedVecMulCLM ρ' hρ'.le A hA x) z = evalAnnulus ρ' x z ᵥ* fA z := by
  have hz0 : z ≠ 0 := fun h0 ↦ by
    subst h0; exact hz.2 (mem_closedBall_self (inv_nonneg.2 (zero_lt_one.trans hρ').le))
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (p.2 + p.1, p.2), fun p ↦ (p.1 - p.2, p.2),
    fun ⟨_, _⟩ ↦ by ext <;> simp, fun ⟨_, _⟩ ↦ by ext <;> simp⟩
  ext j
  have hsp (i : ι) := summable_entry_prod hρ' hA x hz i j
  have hinner (m : ℤ) : z ^ m * (∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k)) j =
      ∑ i : ι, ∑' k : ℤ, (z ^ k * unweight ρ' x k i) * (z ^ (m - k) * A (m - k) i j) := by
    have hsm := (summable_weightedVecMul_inner hρ'.le hA x m).hasSum.map
      (LinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j) (continuous_apply j)
    have hcoord : (∑' k : ℤ, unweight ρ' x k ᵥ* A (m - k)) j =
        ∑' k : ℤ, (unweight ρ' x k ᵥ* A (m - k)) j := hsm.tsum_eq.symm
    have hsm_mul : HasSum (fun k : ℤ ↦ z ^ m * (unweight ρ' x k ᵥ* A (m - k)) j)
        (z ^ m * ∑' k : ℤ, (unweight ρ' x k ᵥ* A (m - k)) j) := by
      simpa only [Function.comp_def, LinearMap.proj_apply, hcoord] using hsm.mul_left (z ^ m)
    rw [hcoord, ← hsm_mul.tsum_eq,
      ← (Summable.tsum_finsetSum fun i _ ↦ (hsp i).2.2.prod_factor m)]
    refine tsum_congr fun k ↦ ?_
    change z ^ m * ∑ i : ι, unweight ρ' x k i * A (m - k) i j =
      ∑ i : ι, z ^ k * unweight ρ' x k i * (z ^ (m - k) * A (m - k) i j)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show z ^ m = z ^ k * z ^ (m - k) by rw [← zpow_add₀ hz0]; congr 1; ring]; ring
  rw [evalAnnulus_coord hρ' _ hz j]; simp_rw [unweight_weightedVecMulCLM hρ'.le hA, hinner]
  rw [Summable.tsum_finsetSum fun i _ ↦ (hsp i).2.2.prod, vecMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let hev : Matrix ι ι ℂ →+ ℂ := ⟨⟨fun M ↦ M i j, rfl⟩, fun _ _ ↦ rfl⟩
  have ha_i : fA z i j = ∑' r : ℤ, z ^ r * A r i j := by
    have hcont : Continuous fun M : Matrix ι ι ℂ ↦ M i j :=
      (continuous_apply j).comp (continuous_apply i)
    have h1 := ((hfA.hasSum hz).map hev hcont).tsum_eq.symm
    exact h1.trans (tsum_congr fun r ↦ by
      change (z - 0) ^ r * A r i j = z ^ r * A r i j; rw [sub_zero])
  change (∑' m : ℤ, ∑' k : ℤ, (z ^ k * unweight ρ' x k i) * (z ^ (m - k) * A (m - k) i j)) =
    evalAnnulus ρ' x z i * fA z i j
  rw [evalAnnulus_coord hρ' x hz i, ha_i, tsum_mul_tsum_of_summable_norm (hsp i).1 (hsp i).2.1,
    ← (hsp i).2.2.tsum_prod, ← e.tsum_eq]
  exact (tsum_congr fun ⟨_, _⟩ ↦ by simp [e]).trans
    ((Equiv.prodComm ℤ ℤ).tsum_eq
      (fun p : ℤ × ℤ ↦ (z ^ p.1 * unweight ρ' x p.1 i) * (z ^ p.2 * A p.2 i j)))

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
      simp only [Ktr, hankelCLM, ContinuousLinearMap.comp_apply, maskProjCLM_apply]
      split_ifs with hm0
      · simp only [weightedVecMulCLM_apply]
        exact (smul_eq_zero_of_right _ <| (tsum_congr fun k ↦ by
          by_cases hk : k < 0
          · simp only [unweight, maskProjCLM_apply, ite_eq_left hk,
              ite_eq_right (show ¬(0 < m - k ∧ m - k ≤ (L : ℤ)) by omega), vecMul_zero]
          · simp [unweight, maskProjCLM_apply, hk]).trans tsum_zero)
      · rfl
    have hsum_eq : Ktr x = ∑ n ∈ Finset.range L, ∑ i : ι,
        (Ktr x n i) • lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 (n : ℤ) (Pi.single i 1) := by
      refine lp.ext <| funext fun m ↦ ?_; rw [FunLike.coe_sum, Finset.sum_apply]
      by_cases hm : 0 ≤ m ∧ m < (L : ℤ)
      · lift m to ℕ using hm.1
        rw [Finset.sum_eq_single m (fun n _ hnm ↦ by
          rw [FunLike.coe_sum, Finset.sum_apply]; ext i; simp [lp.single_apply, hnm.symm])
          (fun h ↦ absurd (Finset.mem_range.2 (by exact_mod_cast hm.2)) h)]
        rw [FunLike.coe_sum, Finset.sum_apply]; ext i; simp [lp.single_apply, Pi.single_apply]
      · rw [hsupp m hm]; refine (Finset.sum_eq_zero fun n hn ↦ ?_).symm
        rw [FunLike.coe_sum, Finset.sum_apply]; ext i
        simp [lp.single_apply, show m ≠ (n : ℤ) by have := Finset.mem_range.1 hn; omega]
    change Ktr x ∈ Submodule.span ℂ S; rw [hsum_eq]
    exact Submodule.sum_mem _ fun n hn ↦ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(n, i), ⟨hn, mem_univ i⟩, rfl⟩)
  have : Module.Finite ℂ (Submodule.span ℂ S) :=
    Module.Finite.span_of_finite ℂ (((Finset.range L).finite_toSet.prod finite_univ).image _)
  exact Module.Finite.iff_fg.1 (Module.Finite.of_injective
    (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub))

private theorem tsum_hankel_diff_eq {ρ' : ℝ} {B : ℤ → Matrix ι ι ℂ} (L : ℕ)
    (hBdiff : Summable fun r : ℤ ↦
      ‖(if 0 < r then B r else 0) - (if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)‖ * ρ' ^ |r|) :
    (∑' r : ℤ, ‖(if 0 < r then B r else 0) - (if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)‖ * ρ' ^ |r|) =
      ∑' n : ℕ, ‖B ((n + (L + 1) : ℕ) : ℤ)‖ * ρ' ^ ((n + (L + 1) : ℕ) : ℤ) := by
  have hsp := tsum_of_nat_of_neg_add_one
    (f := fun r : ℤ ↦
      ‖(if 0 < r then B r else 0) - (if 0 < r ∧ r ≤ (L : ℤ) then B r else 0)‖ * ρ' ^ |r|)
    (hBdiff.comp_injective Nat.cast_injective) (hBdiff.comp_injective fun _ _ h ↦ by omega)
  have h0 : ∑' n : ℕ, ‖(if 0 < -((n : ℤ) + 1) then B (-((n : ℤ) + 1)) else 0) -
      (if 0 < -((n : ℤ) + 1) ∧ -((n : ℤ) + 1) ≤ (L : ℤ) then B (-((n : ℤ) + 1)) else 0)‖ *
      ρ' ^ |-((n : ℤ) + 1)| = 0 :=
    (tsum_congr fun n ↦ by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self, norm_zero, zero_mul]).trans
      tsum_zero
  have hsplit := (hBdiff.comp_injective Nat.cast_injective).sum_add_tsum_nat_add (L + 1)
  dsimp only [Function.comp_def] at hsplit
  have hfin0 : ∑ n ∈ Finset.range (L + 1), ‖(if 0 < (n : ℤ) then B n else 0) -
      (if 0 < (n : ℤ) ∧ (n : ℤ) ≤ (L : ℤ) then B n else 0)‖ * ρ' ^ |(n : ℤ)| = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hnL : (n : ℤ) ≤ (L : ℤ) := by have := Finset.mem_range.1 hn; omega
      by_cases h0' : (0 : ℤ) < (n : ℤ)
      · rw [ite_eq_left h0', ite_eq_left ⟨h0', hnL⟩, sub_self, norm_zero, zero_mul]
      · rw [ite_eq_right h0', ite_eq_right (fun h ↦ h0' h.1), sub_self, norm_zero, zero_mul]
  rw [hsp, h0, add_zero, ← hsplit, hfin0, zero_add]
  exact tsum_congr fun n ↦ by
    rw [ite_eq_left (by omega), ite_eq_right (by omega), sub_zero,
      abs_of_nonneg (Int.natCast_nonneg _)]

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
        maskProjCLM_apply]
      split_ifs with hm
      · simp only [weightedVecMulCLM_apply, ← smul_sub]; congr 1
        rw [← (summable_weightedVecMul_inner hρ' hBpos _ m).tsum_sub
          (summable_weightedVecMul_inner hρ' hBtr _ m)]
        exact tsum_congr fun k ↦ (vecMul_sub _ _ _).symm
      · simp
  rw [norm_sub_rev, hdiff]
  have hp1 : ‖posProjCLM ι‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hn1 : ‖negProjCLM ι‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hW : ‖weightedVecMulCLM ρ' hρ' Bdiff hBdiff‖ ≤
      (Fintype.card ι : ℝ) * ∑' r : ℤ, ‖Bdiff r‖ * ρ' ^ |r| :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  exact (((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
    ((mul_le_mul hp1 (mul_le_mul_of_nonneg_left hn1 (norm_nonneg _))
      (by positivity) zero_le_one).trans_eq (by ring))).trans
    (hW.trans_eq (congrArg _ (tsum_hankel_diff_eq L hBdiff)))

private theorem isCompactOperator_pos_weightedVecMul_neg {ρ' : ℝ} (hρ' : 1 ≤ ρ')
    {B : ℤ → Matrix ι ι ℂ} (hB : Summable fun r : ℤ ↦ ‖B r‖ * ρ' ^ |r|) :
    IsCompactOperator (hankelCLM ρ' hρ' B hB) := by
  have hρ'_nn : 0 ≤ ρ' := (zero_lt_one.trans_le hρ').le
  have hBpos := summable_weighted_ite hρ'_nn hB (fun r ↦ 0 < r)
  have hBtr (L : ℕ) := summable_weighted_ite hρ'_nn hB (fun r ↦ 0 < r ∧ r ≤ (L : ℤ))
  have hKeq : hankelCLM ρ' hρ' B hB = hankelCLM ρ' hρ' _ hBpos :=
    ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun m ↦ by
      simp only [hankelCLM, ContinuousLinearMap.comp_apply, maskProjCLM_apply]
      split_ifs with hm
      · simp only [weightedVecMulCLM_apply]; congr 1
        exact tsum_congr fun k ↦ by
          by_cases hk : k < 0
          · simp only [unweight, maskProjCLM_apply, ite_eq_left hk,
              ite_eq_left (show 0 < m - k by omega)]
          · simp [unweight, maskProjCLM_apply, hk]
      · rfl
  rw [hKeq]
  have hnat : Summable fun n : ℕ ↦ ‖B (n : ℤ)‖ * ρ' ^ (n : ℤ) :=
    (hB.comp_injective Nat.cast_injective).congr fun n ↦ by
      simp [abs_of_nonneg (Int.natCast_nonneg n)]
  have htail0 : Tendsto (fun L : ℕ ↦ ∑' n : ℕ, ‖B ((n + L : ℕ) : ℤ)‖ * ρ' ^ ((n + L : ℕ) : ℤ))
      atTop (𝓝 0) := by
    have hsub := hnat.hasSum.tendsto_sum_nat.sub_const (∑' n : ℕ, ‖B (n : ℤ)‖ * ρ' ^ (n : ℤ))
    rw [sub_self] at hsub
    simpa only [neg_zero] using hsub.neg.congr fun L ↦ by
      have hL := hnat.sum_add_tsum_nat_add L; linarith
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
    let P := posProjCLM ι; let Q := negProjCLM ι
    let RM := weightedVecMulCLM ρ' hρ' aM haM; let RN := weightedVecMulCLM ρ' hρ' aN haN
    (P + RM.comp Q).comp (P + Q.comp (RN.comp Q)) = 1 - RM.comp (P.comp (RN.comp Q)) := by
  intro P Q RM RN
  have hQP : ∀ x, Q (P x) = 0 := fun x ↦ lp.ext <| funext fun k ↦ by
    simp only [P, Q, maskProjCLM_apply, FunLike.coe_zero, Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  have hPQ : ∀ x, P (Q x) = 0 := fun x ↦ lp.ext <| funext fun k ↦ by
    simp only [P, Q, maskProjCLM_apply, FunLike.coe_zero, Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  have hPP : ∀ x, P (P x) = P x := fun x ↦ lp.ext <| funext fun k ↦ by
    simp only [P, maskProjCLM_apply]; split_ifs <;> rfl
  have hQQ : ∀ x, Q (Q x) = Q x := fun x ↦ lp.ext <| funext fun k ↦ by
    simp only [Q, maskProjCLM_apply]; split_ifs <;> rfl
  have hpq : ∀ y, P y + Q y = y := fun y ↦ lp.ext <| funext fun k ↦ by
    simp only [P, Q, FunLike.coe_add, Pi.add_apply, maskProjCLM_apply]
    by_cases hk : 0 ≤ k <;> simp [hk, show k < 0 ↔ ¬0 ≤ k by omega]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 : Q (RN (Q x)) = RN (Q x) - P (RN (Q x)) := eq_sub_of_add_eq' (hpq _)
  have hx : RM (RN (Q x)) = Q x := congrArg (· (Q x)) hRMRN
  rw [ContinuousLinearMap.comp_apply, show (P + Q.comp (RN.comp Q)) x = P x + Q (RN (Q x)) from rfl,
    show (P + RM.comp Q) (P x + Q (RN (Q x))) =
      P (P x + Q (RN (Q x))) + RM (Q (P x + Q (RN (Q x)))) from rfl,
    show (1 - RM.comp (P.comp (RN.comp Q))) x = x - RM (P (RN (Q x))) from rfl,
    map_add, map_add, hQP, hPP, hQQ, hPQ, h1, add_zero, zero_add, map_sub, hx]
  calc P x + (Q x - RM (P (RN (Q x)))) = (P x + Q x) - RM (P (RN (Q x))) := by abel
    _ = x - RM (P (RN (Q x))) := by rw [hpq x]

private theorem differentiableOn_negSeries {ρ' : ℝ} (hρ' : 1 < ρ') (y : SeqSpace ι) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, w ^ (n + 1) • unweight ρ' y (-((n : ℤ) + 1)))
      (ball 0 ρ') := by
  have hρ'_pos : 0 < ρ' := zero_lt_one.trans hρ'
  have hsum_neg : Summable fun n : ℕ ↦ ‖y (-((n : ℤ) + 1))‖ :=
    (summable_norm_lp_one y).comp_injective (fun _ _ h ↦ by omega)
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) ρ') :
      ‖w ^ (n + 1) • unweight ρ' y (-((n : ℤ) + 1))‖ ≤ ‖y (-((n : ℤ) + 1))‖ := by
    simp only [unweight, norm_smul, norm_pow, Complex.norm_real, abs_neg_nat_add_one,
      _root_.zpow_neg, zpow_natCast, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hρ'_pos.le _)),
      ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [← div_eq_mul_inv, div_le_one (pow_pos hρ'_pos _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _)
  refine differentiableOn_pi.2 fun i ↦ (differentiableOn_tsum_of_summable_norm hsum_neg
    (fun _ ↦ ((differentiable_pow _).mul_const _).differentiableOn) isOpen_ball
    fun n w hw ↦ (norm_le_pi_norm _ i).trans (hbound n w hw)).congr fun w hw ↦ ?_
  exact ((Summable.of_norm_bounded hsum_neg (fun n ↦ hbound n w hw)).hasSum.map
    (LinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) (continuous_apply i)).tsum_eq.symm

private theorem evalAnnulus_sum_smul_single_neg [DecidableEq ι] {ρ' : ℝ} (hρ' : 1 < ρ')
    {d : ℕ} (c : Fin (d + 1) → ℂ) (S : Finset (Fin (d + 1)))
    (hS : ∀ k, k ∉ S → c k = 0) (i : ι) {z : ℂ}
    (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    let u (k : Fin (d + 1)) : SeqSpace ι := ((ρ' ^ (k.val + 1) : ℝ) : ℂ) •
      lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 (-((k.val + 1 : ℕ) : ℤ)) (Pi.single i 1)
    evalAnnulus ρ' (∑ k : Fin (d + 1), c k • u k) z =
      (∑ k ∈ S, c k * z ^ (-((k.val + 1 : ℕ) : ℤ))) • Pi.single i 1 := by
  intro u
  have hsu (k : Fin (d + 1)) : Summable fun r : ℤ ↦ c k • (z ^ r • unweight ρ' (u k) r) := by
    have hs : Summable fun r : ℤ ↦ z ^ r • unweight ρ' (u k) r := by
      simpa only [sub_zero] using
        ((hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (u k)).hasSum hz).summable
    exact hs.const_smul (c k)
  have hlhs' : evalAnnulus ρ' (∑ k : Fin (d + 1), c k • u k) z =
      ∑' r : ℤ, ∑ k : Fin (d + 1), c k • (z ^ r • unweight ρ' (u k) r) :=
    tsum_congr fun r ↦ by
      simp only [unweight, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [smul_comm (c k)]
  rw [hlhs', Summable.tsum_finsetSum fun k _ ↦ hsu k]
  have hterm : (∑ k : Fin (d + 1), ∑' r : ℤ, c k • (z ^ r • unweight ρ' (u k) r)) =
      ∑ k : Fin (d + 1), c k • evalAnnulus ρ' (u k) z :=
    Finset.sum_congr rfl fun k _ ↦ (by
      simpa only [sub_zero, evalAnnulus] using
        (hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (u k)).hasSum hz :
      HasSum _ (evalAnnulus ρ' (u k) z)).const_smul (c k) |>.tsum_eq
  rw [hterm, ← Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by simp [hS k hk],
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [evalAnnulus_single_neg hρ' i k.val z, smul_smul]

private theorem row_factorization_eq [DecidableEq ι] {ρ' : ℝ} (hρ' : 1 < ρ')
    {aM : ℤ → Matrix ι ι ℂ} (haM : Summable fun r : ℤ ↦ ‖aM r‖ * ρ' ^ |r|)
    {M : ℂ → Matrix ι ι ℂ} (hLM' : HasLaurentSeriesOnAnnulus M aM 0 ρ'⁻¹ (ENNReal.ofReal ρ'))
    {d : ℕ} {c : Fin (d + 1) → ℂ} {S : Finset (Fin (d + 1))} (hS : ∀ k, k ∉ S → c k = 0)
    {kmax : Fin (d + 1)} (hmax : ∀ k ∈ S, k.val ≤ kmax.val) (i : ι) (a : SeqSpace ι)
    (ha : (posProjCLM ι + (weightedVecMulCLM ρ' hρ'.le aM haM).comp (negProjCLM ι)) a =
      ∑ k : Fin (d + 1), c k • (((ρ' ^ (k.val + 1) : ℝ) : ℂ) •
        lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 (-((k.val + 1 : ℕ) : ℤ)) (Pi.single i 1)))
    {z : ℂ} (hz : z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ') \ closedBall (0 : ℂ) ρ'⁻¹) :
    (z ^ (kmax.val + 1) •
      (∑' n : ℕ, z⁻¹ ^ (n + 1) • unweight ρ' (negProjCLM ι a) (-((n : ℤ) + 1)))) ᵥ* M z =
      (∑ k ∈ S, c k * z ^ (kmax.val - k.val)) • Pi.single i 1 -
        z ^ (kmax.val + 1) • laurentPosPart (unweight ρ' (posProjCLM ι a)) 0 z := by
  have hz0 : z ≠ 0 := fun h0 ↦ by
    subst h0; exact hz.2 (mem_closedBall_self (inv_nonneg.2 (zero_lt_one.trans hρ').le))
  let P := posProjCLM ι; let Q := negProjCLM ι; let RM := weightedVecMulCLM ρ' hρ'.le aM haM
  have h1 : Summable fun k : ℤ ↦ z ^ k • unweight ρ' (P a) k := by
    simpa only [sub_zero] using
      ((hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (P a)).hasSum hz).summable
  have h2 : Summable fun k : ℤ ↦ z ^ k • unweight ρ' (RM (Q a)) k := by
    simpa only [sub_zero] using
      ((hasLaurentSeriesOnAnnulus_evalAnnulus hρ' (RM (Q a))).hasSum hz).summable
  have hadd : evalAnnulus ρ' ((P + RM.comp Q) a) z =
      evalAnnulus ρ' (P a) z + evalAnnulus ρ' (RM (Q a)) z := by
    simp only [evalAnnulus, ← h1.tsum_add h2]
    exact tsum_congr fun k ↦ by
      dsimp only [unweight]
      rw [show (P + RM.comp Q) a k = P a k + RM (Q a) k from rfl, smul_add, smul_add]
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
  let u (k : Fin (d + 1)) : SeqSpace ι := ((ρ' ^ (k.val + 1) : ℝ) : ℂ) •
    lp.single (E := fun _ : ℤ ↦ ι → ℂ) 1 (-((k.val + 1 : ℕ) : ℤ)) (Pi.single i 1)
  have hdep : ¬LinearIndependent ℂ ((LinearMap.range (Φ : SeqSpace ι →ₗ[ℂ] SeqSpace ι)).mkQ ∘ u) :=
    fun hli ↦ by have := hli.fintype_card_le_finrank; simp only [Fintype.card_fin] at this; omega
  obtain ⟨c, hcsum, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨a, ha⟩ : ∑ k : Fin (d + 1), c k • u k ∈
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
  have hsub : ball (0 : ℂ) ρ' ⊆ eball (0 : ℂ) (ENNReal.ofReal ρ') := fun z hz ↦ by
    rw [mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hρ')).2 (mem_ball_zero_iff.1 hz)
  exact ((Differentiable.fun_sum fun _ _ ↦ (differentiable_pow _).const_mul _).smul_const _
    |>.differentiableOn).sub ((differentiableOn_pow _).smul (hpos.mono hsub))

private theorem summable_abs_weight_of_hasLaurent {ρ ρ' : ℝ} (hρ' : 1 < ρ') (hρ'ρ : ρ' < ρ)
    {f : ℂ → Matrix ι ι ℂ}
    (hf : HasLaurentSeriesOnAnnulus f (circleLaurentCoeff f 0 1) 0 ρ⁻¹ (ENNReal.ofReal ρ)) :
    Summable fun r : ℤ ↦ ‖circleLaurentCoeff f 0 1 r‖ * ρ' ^ |r| := by
  have hρ_pos : 0 < ρ := (zero_lt_one.trans hρ').trans hρ'ρ
  have hpos := hf.summable_norm_mul_pow ((inv_lt_one_of_one_lt₀ (hρ'.trans hρ'ρ)).trans hρ')
    ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).2 hρ'ρ)
  have hneg := hf.summable_norm_mul_zpow_neg_add_one (inv_strictAnti₀ (zero_lt_one.trans hρ') hρ'ρ)
    ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).2 ((inv_lt_one_of_one_lt₀ hρ').trans (hρ'.trans hρ'ρ)))
  exact Summable.of_nat_of_neg_add_one
    (hpos.congr fun n ↦ by simp [abs_of_nonneg (Int.natCast_nonneg n), zpow_natCast])
    (hneg.congr fun n ↦ by
      rw [abs_neg_nat_add_one, _root_.inv_zpow, _root_.zpow_neg, inv_inv]; push_cast; rfl)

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
  let RM := weightedVecMulCLM ρ' hρ'.le aM haM; let RN := weightedVecMulCLM ρ' hρ'.le aN haN
  let P := posProjCLM ι; let Q := negProjCLM ι
  have hΦΨ := birkhoffOp_comp_parametrix hρ'.le haM haN
    (weightedVecMulCLM_comp_eq_one hρ' haM haN hLM' hLN' hNM)
  have hK : IsCompactOperator (RM.comp (P.comp (RN.comp Q))) :=
    (isCompactOperator_pos_weightedVecMul_neg hρ'.le haN).clm_comp RM
  have := hK.finiteDimensional_quotient_range_one_sub
  have hle : LinearMap.range ((1 - RM.comp (P.comp (RN.comp Q)) : SeqSpace ι →L[ℂ] SeqSpace ι) :
      SeqSpace ι →ₗ[ℂ] SeqSpace ι) ≤
      LinearMap.range
        ((P + RM.comp Q : SeqSpace ι →L[ℂ] SeqSpace ι) : SeqSpace ι →ₗ[ℂ] SeqSpace ι) :=
    fun _ ⟨x, hx⟩ ↦ ⟨(P + Q.comp (RN.comp Q)) x, by rw [← hx]; exact congrArg (· x) hΦΨ⟩
  exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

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
  have haM := summable_abs_weight_of_hasLaurent hρ' hρ'ρ hLM
  have hfin_cod := finiteDimensional_quotient_range_birkhoffOp hρ' haM
    (summable_abs_weight_of_hasLaurent hρ' hρ'ρ hLN) hLM' hLN' (fun z hz ↦ hNM z (hsub hz))
  choose g₀ hInf mi hg₀ hhInf hg₀_diag hg₀_ne heq using fun i ↦
    exists_row_factorization hρ' haM hLM' hfin_cod i
  refine ⟨fun z ↦ Matrix.of fun i j ↦ g₀ i z j, fun w ↦ Matrix.of fun i j ↦ hInf i w j, mi,
    fun i j ↦ (differentiableOn_pi.1 (hg₀ i)) j, fun i j ↦ (differentiableOn_pi.1 (hhInf i)) j,
    ?_, fun z hz ↦ Matrix.ext fun i j ↦ by
      dsimp only; rw [Matrix.mul_apply, Matrix.of_apply]
      have hi := congrFun (heq i z hz) j; rw [vecMul_apply] at hi
      change ∑ k : ι, (z ^ mi i * hInf i z⁻¹ k) * M z k j = g₀ i z j at hi
      simpa only [diagonal_mul, Matrix.of_apply, mul_assoc] using hi⟩
  dsimp only
  rw [show (Matrix.of fun i j ↦ g₀ i 0 j) = diagonal fun i ↦ g₀ i 0 i from Matrix.ext fun i j ↦ by
      rw [Matrix.of_apply, hg₀_diag i, Pi.single_apply, diagonal_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm], det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hg₀_ne i

private theorem differentiableOn_det [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ} {s : Set ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z ↦ M z i j) s) :
    DifferentiableOn ℂ (fun z ↦ (M z).det) s := by
  have heq : (fun z ↦ (M z).det) =
      fun z ↦ ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, M z (σ i) i :=
    funext fun z ↦ Matrix.det_apply (M z)
  rw [heq]
  exact DifferentiableOn.fun_sum fun σ _ ↦
    DifferentiableOn.const_smul
      (DifferentiableOn.fun_finsetProd fun i _ ↦ hM (σ i) i) _

private theorem differentiableOn_nonsing_inv [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ} {s : Set ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z ↦ M z i j) s)
    (hdet : ∀ z ∈ s, IsUnit (M z).det) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ (M z)⁻¹ i j) s := fun i j ↦ by
  have hdet_d := differentiableOn_det hM
  have hinv_d : DifferentiableOn ℂ (fun z ↦ (M z).det⁻¹) s :=
    hdet_d.inv fun z hz ↦ (isUnit_iff_ne_zero.1 (hdet z hz))
  have hadj_d : DifferentiableOn ℂ (fun z ↦ (M z).adjugate i j) s := by
    have heq : (fun z ↦ (M z).adjugate i j) =
        fun z ↦ (Matrix.updateRow (M z) j (Pi.single i 1)).det :=
      funext fun z ↦ Matrix.adjugate_apply (M z) i j
    rw [heq]
    refine differentiableOn_det fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne ha] using hM a b
  exact (hinv_d.mul hadj_d).congr fun z _ ↦ by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']

end Helpers

/-! ### Main theorem -/

/-- **Annulus Birkhoff factorization.** Let `1 < ρ' < ρ` and let `M : ℂ → Matrix ι ι ℂ` be an
entrywise holomorphic matrix function on the open annulus `ρ⁻¹ < ‖z‖ < ρ` with invertible
determinant there. Then there exist entrywise holomorphic matrix functions
`G₀, HInf : ℂ → Matrix ι ι ℂ` on `Metric.ball 0 ρ'` and natural number exponents `m : ι → ℕ`
such that `G₀ 0` is invertible and
`(Matrix.diagonal (fun i ↦ z ^ m i) * HInf z⁻¹) * M z = G₀ z`
for all `z` in the smaller annulus `ρ'⁻¹ < ‖z‖ < ρ'`. -/
theorem exists_annulus_birkhoffFactorization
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
  have hN := differentiableOn_nonsing_inv hM hdet
  open scoped Matrix.Norms.Elementwise in
  simpa only [Metric.eball_ofReal] using
    exists_annulus_birkhoffFactorization_normed (N := fun z ↦ (M z)⁻¹) hρ' hρ'ρ
      (differentiableOn_pi.2 fun i ↦ differentiableOn_pi.2 fun j ↦ by
        simpa only [Metric.eball_ofReal] using hM i j)
      (differentiableOn_pi.2 fun i ↦ differentiableOn_pi.2 fun j ↦ by
        simpa only [Metric.eball_ofReal] using hN i j)
      (fun z hz ↦ Matrix.nonsing_inv_mul (M z)
        (hdet z (by simpa only [Metric.eball_ofReal] using hz)))

end TauCeti
