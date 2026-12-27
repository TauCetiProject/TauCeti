/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Analytic.ConvergenceRadius
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Normed.Operator.Mul

/-!
# Nonresonant constant reduction for a contracting dilation

A system `Y(qz) = F(z) Y(z)` with `F` analytic at zero and `C = F(0)` invertible admits an
analytic gauge `H` from `C` to `F` when `‖q‖ < 1` and the coefficient operators
`X ↦ q ^ m • (X * C) - C * X` are bijective in every positive degree. The gauge with `H(0) = 1`
is unique as a germ. The proof applies to matrices and, more generally, to complete normed
algebras.

The coefficient operators converge to negative left multiplication by `C`. Their inverses are
therefore bounded uniformly in the degree. On a sufficiently small disc the weighted sum of
positive-degree coefficient norms of `F` is small enough to control the gauge recurrence.

The coefficient comparison uses `HasFPowerSeriesAt.coeff_mul` for the Cauchy product and
`TauCeti.taylorSeries_inj` to identify analytic germs from their coefficients.

## Main results

* `TauCeti.constantReductionOperatorCLM`, `TauCeti.constantReductionOperator`: the degree-`n + 1`
  constant-reduction coefficient operator and its linear dependence on `C`.
* `TauCeti.constantReductionCoeff` gives the normalized coefficient recurrence,
  `TauCeti.norm_constantReductionCoeff_mul_pow_le_of_sum_le` bounds its growth from weighted input
  partial sums. `FormalMultilinearSeries.le_radius_constantReductionCoeff` bounds its radius
  from below.
* `HasFPowerSeriesAt.eventually_comp_mul_mul_eq_mul_iff` and
  `HasFPowerSeriesAt.eventually_comp_mul_mul_eq_mul_of_constantReductionCoeff` characterize
  and verify the horizontal equation from its power series coefficients.
* `AnalyticAt.exists_comp_mul_mul_eq_mul` constructs the normalized gauge and shows that its
  inverse is analytic near zero.
* `AnalyticAt.eventuallyEq_of_comp_mul_mul_eq_mul` gives uniqueness for a fixed initial
  value.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier 50 (2000), §1.1.1,
  <https://www.numdam.org/item/AIF_2000__50_4_1021_0/>. The recurrence here uses a
  contracting shift.
-/

public noncomputable section

open Filter Finset Function
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- The operator `X ↦ a • (X * C) - C * X`, viewed as a continuous linear map in `C`. -/
def constantReductionOperatorCLMOfScalar (a : 𝕜) : A →L[𝕜] A →L[𝕜] A :=
  a • (ContinuousLinearMap.mul 𝕜 A).flip - ContinuousLinearMap.mul 𝕜 A

/-- Evaluation of the coefficient operator with scalar multiplier `a`. -/
@[simp]
theorem constantReductionOperatorCLMOfScalar_apply (a : 𝕜) (C X : A) :
    constantReductionOperatorCLMOfScalar a C X = a • (X * C) - C * X := by
  simp [constantReductionOperatorCLMOfScalar, ContinuousLinearMap.mul_apply']

/-- At scalar zero the coefficient operator is negative left multiplication. -/
@[simp]
theorem constantReductionOperatorCLMOfScalar_zero :
    constantReductionOperatorCLMOfScalar (A := A) (0 : 𝕜) = -ContinuousLinearMap.mul 𝕜 A := by
  ext C X
  simp

/-- The coefficient operator depends continuously on the scalar in the operator norm. -/
theorem continuous_constantReductionOperatorCLMOfScalar :
    Continuous (constantReductionOperatorCLMOfScalar (A := A) (𝕜 := 𝕜)) := by
  unfold constantReductionOperatorCLMOfScalar
  fun_prop

/-- The degree-`n + 1` constant-reduction coefficient operator as a continuous linear map in the
constant term `C`. -/
def constantReductionOperatorCLM (q : 𝕜) (n : ℕ) : A →L[𝕜] A →L[𝕜] A :=
  constantReductionOperatorCLMOfScalar (q ^ (n + 1))

/-- The degree-`n + 1` operator specializes the linear map at scalar `q ^ (n + 1)`. -/
theorem constantReductionOperatorCLM_eq (q : 𝕜) (n : ℕ) :
    constantReductionOperatorCLM (A := A) q n =
      constantReductionOperatorCLMOfScalar (q ^ (n + 1)) := by
  rw [constantReductionOperatorCLM]

/-- The coefficient operator in degree `n + 1` of the constant-reduction equation. -/
def constantReductionOperator (q : 𝕜) (C : A) (n : ℕ) : A →L[𝕜] A :=
  constantReductionOperatorCLM q n C

/-- Evaluation of `TauCeti.constantReductionOperatorCLM` recovers
`TauCeti.constantReductionOperator`. -/
@[simp]
theorem constantReductionOperatorCLM_apply (q : 𝕜) (n : ℕ) (C : A) :
    constantReductionOperatorCLM q n C = constantReductionOperator q C n := by
  rw [constantReductionOperator]

/-- Evaluation of the degree-`n + 1` constant-reduction coefficient operator. -/
@[simp]
theorem constantReductionOperator_apply (q : 𝕜) (C X : A) (n : ℕ) :
    constantReductionOperator q C n X = q ^ (n + 1) • (X * C) - C * X := by
  rw [constantReductionOperator, constantReductionOperatorCLM_eq,
    constantReductionOperatorCLMOfScalar_apply]

/-- For a contracting dilation the coefficient operators, viewed as maps in the constant term,
converge in operator norm to negative left multiplication. -/
theorem tendsto_constantReductionOperatorCLM {q : 𝕜} (hq : ‖q‖ < 1) :
    Tendsto (constantReductionOperatorCLM (A := A) q) atTop
      (𝓝 (-ContinuousLinearMap.mul 𝕜 A)) := by
  have hpow : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  rw [← constantReductionOperatorCLMOfScalar_zero,
    funext (constantReductionOperatorCLM_eq (A := A) q)]
  exact (continuous_constantReductionOperatorCLMOfScalar.tendsto 0).comp hpow

/-- The coefficient operators are units exactly when the coefficient maps are bijective in
every positive degree. -/
theorem forall_isUnit_constantReductionOperator_iff_bijective [CompleteSpace A] {q : 𝕜} {C : A} :
    (∀ n : ℕ, IsUnit (constantReductionOperator q C n)) ↔
      ∀ m : ℕ, 0 < m → Bijective (fun X ↦ q ^ m • (X * C) - C * X) := by
  constructor
  · intro h m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa only [Nat.succ_eq_add_one, ← constantReductionOperator_apply] using
      ContinuousLinearMap.isUnit_iff_bijective.mp (h n)
  · intro h n
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    simpa only [← constantReductionOperator_apply] using h (n + 1) (Nat.succ_pos n)

/-- For a contracting dilation with invertible constant term, the norms of the inverses of the
positive-degree coefficient operators are bounded uniformly in the degree. Here `Ring.inverse`
assigns zero at nonunits. -/
theorem bddAbove_norm_inverse_constantReductionOperator [CompleteSpace A] {q : 𝕜}
    (hq : ‖q‖ < 1) {C : A} (hC : IsUnit C) :
    BddAbove (Set.range fun n : ℕ ↦ ‖Ring.inverse (constantReductionOperator q C n)‖) := by
  let L : A →L[𝕜] A := -ContinuousLinearMap.mul 𝕜 A C
  have hL : IsUnit L := by
    simpa only [L, AlgHom.coe_Lmul] using (hC.map (AlgHom.Lmul 𝕜 A)).neg
  have hlim : Tendsto (constantReductionOperator q C) atTop (𝓝 L) := by
    let ev := ContinuousLinearMap.apply 𝕜 (A →L[𝕜] A) C
    simpa only [ev, Function.comp_def, ContinuousLinearMap.apply_apply, L, neg_apply,
      constantReductionOperatorCLM_apply] using
      (ev.continuous.tendsto _).comp (tendsto_constantReductionOperatorCLM (A := A) hq)
  have hlim' : Tendsto (constantReductionOperator q C) atTop (𝓝 (hL.unit : A →L[𝕜] A)) := by
    rwa [IsUnit.unit_spec]
  exact ((NormedRing.inverse_continuousAt hL.unit).tendsto.comp hlim').norm.bddAbove_range

/-- The normalized constant-reduction coefficients, with `a` the input coefficients and
`B n` the inverse operator used to compute the coefficient in degree `n + 1`. -/
def constantReductionCoeff (B : ℕ → A →L[𝕜] A) (a : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => B n (∑ j ∈ range (n + 1), a (j + 1) * constantReductionCoeff B a (n - j))
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- The normalized constant-reduction coefficient in degree zero is one. -/
@[simp]
theorem constantReductionCoeff_zero (B : ℕ → A →L[𝕜] A) (a : ℕ → A) :
    constantReductionCoeff B a 0 = 1 := by rw [constantReductionCoeff]

/-- The constant-reduction coefficient in degree `n + 1` is obtained by applying `B n` to the
convolution of the positive-degree input coefficients with the preceding gauge coefficients. -/
@[simp]
theorem constantReductionCoeff_succ (B : ℕ → A →L[𝕜] A) (a : ℕ → A) (n : ℕ) :
    constantReductionCoeff B a (n + 1) =
      B n (∑ j ∈ range (n + 1), a (j + 1) * constantReductionCoeff B a (n - j)) := by
  rw [constantReductionCoeff]

/-- If the operator norm bound times each weighted partial sum of positive-degree input
coefficients is at most one, the weighted gauge coefficients are bounded by `‖(1 : A)‖`. -/
theorem norm_constantReductionCoeff_mul_pow_le (B : ℕ → A →L[𝕜] A) {K : ℝ}
    (hB : ∀ n, ‖B n‖ ≤ K) (a : ℕ → A) (r : ℝ≥0)
    (ha : ∀ n : ℕ, K * (∑ j ∈ range (n + 1), ‖a (j + 1)‖ * (r : ℝ) ^ (j + 1)) ≤ 1)
    (n : ℕ) : ‖constantReductionCoeff B a n‖ * (r : ℝ) ^ n ≤ ‖(1 : A)‖ := by
  have hK : 0 ≤ K := (norm_nonneg (B 0)).trans (hB 0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp
    rw [constantReductionCoeff_succ]
    calc
      _ ≤ K * (∑ j ∈ range (n + 1), ‖a (j + 1) * constantReductionCoeff B a (n - j)‖) *
          (r : ℝ) ^ (n + 1) := by
        refine mul_le_mul_of_nonneg_right (((B n).le_opNorm _).trans ?_) (by positivity)
        exact mul_le_mul (hB n) (norm_sum_le _ _) (norm_nonneg _) hK
      _ ≤ K * ((∑ j ∈ range (n + 1), ‖a (j + 1)‖ * (r : ℝ) ^ (j + 1)) * ‖(1 : A)‖) := by
        rw [mul_assoc, sum_mul, sum_mul]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ ?_) hK
        have hj' := mem_range.mp hj
        calc
          _ ≤ (‖a (j + 1)‖ * ‖constantReductionCoeff B a (n - j)‖) * (r : ℝ) ^ (n + 1) := by
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)
          _ = (‖a (j + 1)‖ * (r : ℝ) ^ (j + 1)) *
              (‖constantReductionCoeff B a (n - j)‖ * (r : ℝ) ^ (n - j)) := by
            have hexponent : n + 1 = j + 1 + (n - j) := by omega
            conv_lhs => rw [hexponent, pow_add]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih (n - j) (by omega)) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha n) (norm_nonneg (1 : A))

/-- Given an operator norm bound `K` on `B` and a uniform bound `S` on the weighted partial sums
`∑ j ∈ range (n + 1), ‖a (j + 1)‖ * s ^ (j + 1)` at radius `s ≥ 0`, the gauge coefficients
satisfy `‖constantReductionCoeff B a n‖ * ((1 + K * S)⁻¹ * s) ^ n ≤ ‖(1 : A)‖`. -/
theorem norm_constantReductionCoeff_mul_pow_le_of_sum_le (B : ℕ → A →L[𝕜] A) {K : ℝ}
    (hB : ∀ n, ‖B n‖ ≤ K) (a : ℕ → A) {s S : ℝ} (hs : 0 ≤ s)
    (ha : ∀ n : ℕ, ∑ j ∈ range (n + 1), ‖a (j + 1)‖ * s ^ (j + 1) ≤ S) (n : ℕ) :
    ‖constantReductionCoeff B a n‖ * ((1 + K * S)⁻¹ * s) ^ n ≤ ‖(1 : A)‖ := by
  have hK : 0 ≤ K := (norm_nonneg (B 0)).trans (hB 0)
  have hS₀ : 0 ≤ S := (Finset.sum_nonneg fun _ _ ↦ by positivity).trans (ha 0)
  let t : ℝ≥0 := ⟨(1 + K * S)⁻¹, by positivity⟩
  let s₀ : ℝ≥0 := ⟨s, hs⟩
  have htval : (t : ℝ) = (1 + K * S)⁻¹ := rfl
  have hsval : (s₀ : ℝ) = s := rfl
  have ht₁ : (t : ℝ) ≤ 1 := by
    rw [htval]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hK hS₀))
  have hle (j : ℕ) : ‖a (j + 1)‖ * ((t * s₀ : ℝ≥0) : ℝ) ^ (j + 1) ≤
      (t : ℝ) * (‖a (j + 1)‖ * s ^ (j + 1)) := by
    rw [NNReal.coe_mul, hsval, mul_pow, mul_left_comm]
    have hpow : (t : ℝ) ^ (j + 1) ≤ t := by
      rw [pow_succ]
      exact mul_le_of_le_one_left t.coe_nonneg (pow_le_one₀ t.coe_nonneg ht₁)
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsmall (m : ℕ) : K * (∑ j ∈ range (m + 1),
      ‖a (j + 1)‖ * ((t * s₀ : ℝ≥0) : ℝ) ^ (j + 1)) ≤ 1 := by
    calc
      _ ≤ K * ∑ j ∈ range (m + 1), (t : ℝ) * (‖a (j + 1)‖ * s ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hle j) hK
      _ ≤ K * ((t : ℝ) * S) := by
        rw [← mul_sum]
        gcongr
        exact ha m
      _ ≤ 1 := by
        rw [htval]
        calc
          K * ((1 + K * S)⁻¹ * S) = (K * S) / (1 + K * S) := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  simpa only [NNReal.coe_mul, htval, hsval] using
    norm_constantReductionCoeff_mul_pow_le B hB a (t * s₀) hsmall n

/-- A bound `S` on the weighted sum of positive-degree input coefficients at radius `s`,
together with an operator norm bound `K`, gives the gauge radius lower bound
`(1 + K * S)⁻¹ * s`. The same bounds give a common radius for a family of inputs. -/
theorem _root_.FormalMultilinearSeries.le_radius_constantReductionCoeff
    (p : FormalMultilinearSeries 𝕜 𝕜 A)
    (B : ℕ → A →L[𝕜] A) {K : ℝ} (hB : ∀ n, ‖B n‖ ≤ K)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < p.radius) {S : ℝ}
    (hS : (∑' j : ℕ, ‖p.coeff (j + 1)‖ * (s : ℝ) ^ (j + 1)) ≤ S) :
    ENNReal.ofReal ((1 + K * S)⁻¹ * s) ≤
      (mkPiRingSeries 𝕜 (constantReductionCoeff B p.coeff)).radius := by
  have hK : 0 ≤ K := (norm_nonneg (B 0)).trans (hB 0)
  have hsum : Summable (fun j : ℕ ↦ ‖p.coeff (j + 1)‖ * (s : ℝ) ^ (j + 1)) := by
    simpa only [p.norm_apply_eq_norm_coef] using
      (summable_nat_add_iff 1).2 (p.summable_norm_mul_pow hs)
  have hS₀ : 0 ≤ S := (tsum_nonneg fun _ ↦ by positivity).trans hS
  have hr : 0 ≤ (1 + K * S)⁻¹ * (s : ℝ) := by positivity
  exact le_radius_mkPiRingSeries_of_bound _ hr
    (norm_constantReductionCoeff_mul_pow_le_of_sum_le B hB p.coeff s.coe_nonneg
      (fun m ↦ (hsum.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans hS))

/-- The constant-reduction coefficient recurrence preserves positivity of the convergence radius
when the operators used in the recurrence are uniformly bounded. -/
theorem _root_.FormalMultilinearSeries.radius_pos_constantReductionCoeff
    (p : FormalMultilinearSeries 𝕜 𝕜 A)
    (hp : 0 < p.radius) (B : ℕ → A →L[𝕜] A) {K : ℝ} (hB : ∀ n, ‖B n‖ ≤ K) :
    0 < (mkPiRingSeries 𝕜 (constantReductionCoeff B p.coeff)).radius := by
  obtain ⟨s, hs, hsp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  let S : ℝ := ∑' j : ℕ, ‖p.coeff (j + 1)‖ * (s : ℝ) ^ (j + 1)
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hK : 0 ≤ K := (norm_nonneg (B 0)).trans (hB 0)
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast hs
  have hr : 0 < ENNReal.ofReal ((1 + K * S)⁻¹ * s) :=
    ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (by linarith [mul_nonneg hK hS])) hs₀)
  exact hr.trans_le (p.le_radius_constantReductionCoeff B hB hsp (le_refl S))

variable {F H G : 𝕜 → A} {p u : FormalMultilinearSeries 𝕜 𝕜 A}

/-- The horizontal equation from the constant system `F(0)` to `F` holds near zero exactly when
`H(0)` commutes with `F(0)` and the positive-degree coefficient recurrence holds. -/
theorem _root_.HasFPowerSeriesAt.eventually_comp_mul_mul_eq_mul_iff
    (hF : HasFPowerSeriesAt F p 0) (hH : HasFPowerSeriesAt H u 0) (q : 𝕜) :
    (∀ᶠ z in 𝓝 0, H (q * z) * F 0 = F z * H z) ↔
      Commute (H 0) (F 0) ∧ ∀ n : ℕ,
        q ^ (n + 1) • (u.coeff (n + 1) * F 0) - F 0 * u.coeff (n + 1) =
        ∑ j ∈ range (n + 1), p.coeff (j + 1) * u.coeff (n - j) := by
  let dilate : 𝕜 →L[𝕜] 𝕜 := q • ContinuousLinearMap.id 𝕜 𝕜
  let rightMul := (ContinuousLinearMap.mul 𝕜 A).flip (F 0)
  let lhs := rightMul.compFormalMultilinearSeries (u.compContinuousLinearMap dilate)
  have hd : HasFPowerSeriesAt H u (dilate 0) := (map_zero dilate).symm ▸ hH
  obtain ⟨r, hr⟩ := hd.compContinuousLinearMap
  have hcomp : rightMul ∘ H ∘ dilate = fun z ↦ H (q * z) * F 0 := funext fun _ ↦ by
    simp only [Function.comp_apply, rightMul, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', dilate, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hL : HasFPowerSeriesAt (fun z ↦ H (q * z) * F 0) lhs 0 :=
    ⟨r, hcomp ▸ rightMul.comp_hasFPowerSeriesOnBall hr⟩
  obtain ⟨rhs, hR⟩ := hF.analyticAt.mul hH.analyticAt
  have hLcoeff (n : ℕ) : lhs.coeff n = q ^ n • (u.coeff n * F 0) := by
    simp only [lhs, ContinuousLinearMap.coeff_compFormalMultilinearSeries, dilate,
      FormalMultilinearSeries.coeff_compContinuousLinearMap_smul_id, map_smul,
      rightMul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  have hcoeff (n : ℕ) :
      PowerSeries.coeff n (taylorSeries (fun z ↦ H (q * z) * F 0) 0) =
        PowerSeries.coeff n (taylorSeries (F * H) 0) ↔
      q ^ n • (u.coeff n * F 0) = ∑ ij ∈ antidiagonal n, p.coeff ij.1 * u.coeff ij.2 := by
    rw [hL.coeff_taylorSeries, hR.coeff_taylorSeries, hLcoeff, hF.coeff_mul hH hR]
  -- The scalar coefficient `p.coeff n` is defined as `p n 1`.
  have hF₀ : p.coeff 0 = F 0 := hF.coeff_zero 1
  have hH₀ : u.coeff 0 = H 0 := hH.coeff_zero 1
  have hzero :
      (q ^ (0 : ℕ) • (u.coeff 0 * F 0) =
        ∑ ij ∈ antidiagonal 0, p.coeff ij.1 * u.coeff ij.2) ↔ Commute (H 0) (F 0) := by
    simp [hF₀, hH₀, Commute, SemiconjBy]
  have hsucc (n : ℕ) :
      (q ^ (n + 1) • (u.coeff (n + 1) * F 0) =
        ∑ ij ∈ antidiagonal (n + 1), p.coeff ij.1 * u.coeff ij.2) ↔
      (q ^ (n + 1) • (u.coeff (n + 1) * F 0) - F 0 * u.coeff (n + 1) =
        ∑ j ∈ range (n + 1), p.coeff (j + 1) * u.coeff (n - j)) := by
    simp only [Finset.Nat.sum_antidiagonal_succ, hF₀]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff (i + 1) * u.coeff j)]
    exact sub_eq_iff_eq_add'.symm
  refine (taylorSeries_inj hL.analyticAt hR.analyticAt).symm.trans ⟨?_, ?_⟩
  · intro h
    have hc (n : ℕ) := (hcoeff n).mp (congrArg (PowerSeries.coeff n) h)
    exact ⟨hzero.mp (hc 0), fun n ↦ (hsucc n).mp (hc (n + 1))⟩
  · exact fun ⟨hz, hs⟩ ↦ PowerSeries.ext fun
      | 0 => (hcoeff 0).mpr (hzero.mpr hz)
      | n + 1 => (hcoeff (n + 1)).mpr ((hsucc n).mpr (hs n))

/-- If `F` has power series `p` at `0`, every `constantReductionOperator q (F 0) n` is a unit,
and `H` has power series `mkPiRingSeries 𝕜 (constantReductionCoeff B p.coeff)` at `0` where
`B n = Ring.inverse (constantReductionOperator q (F 0) n)`, then `H` satisfies the horizontal
equation `H (q * z) * F 0 = F z * H z` near `0`. -/
theorem _root_.HasFPowerSeriesAt.eventually_comp_mul_mul_eq_mul_of_constantReductionCoeff
    (hF : HasFPowerSeriesAt F p 0) {q : 𝕜}
    (hunit : ∀ n : ℕ, IsUnit (constantReductionOperator q (F 0) n))
    (hH : HasFPowerSeriesAt H
      (mkPiRingSeries 𝕜 (constantReductionCoeff
        (fun n ↦ Ring.inverse (constantReductionOperator q (F 0) n)) p.coeff)) 0) :
    ∀ᶠ z in 𝓝 0, H (q * z) * F 0 = F z * H z := by
  have hH₀ : H 0 = 1 :=
    (hH.coeff_zero 1).symm.trans
      ((coeff_mkPiRingSeries _ 0).trans (constantReductionCoeff_zero _ _))
  refine (hF.eventually_comp_mul_mul_eq_mul_iff hH q).mpr ⟨hH₀ ▸ Commute.one_left _, fun n ↦ ?_⟩
  simp only [coeff_mkPiRingSeries, constantReductionCoeff_succ, ← constantReductionOperator_apply]
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hunit n), one_apply_eq_self]

/-- Under positive-degree nonresonance, two analytic solutions of the horizontal equation from
the constant system `F(0)` to `F` with the same initial value agree near zero. -/
theorem _root_.AnalyticAt.eventuallyEq_of_comp_mul_mul_eq_mul
    (hF : AnalyticAt 𝕜 F 0) (hH : AnalyticAt 𝕜 H 0) (hG : AnalyticAt 𝕜 G 0)
    {q : 𝕜} (hres : ∀ m : ℕ, 0 < m →
      Injective (fun X ↦ q ^ m • (X * F 0) - F 0 * X))
    (h₀ : H 0 = G 0)
    (hH_eq : ∀ᶠ z in 𝓝 0, H (q * z) * F 0 = F z * H z)
    (hG_eq : ∀ᶠ z in 𝓝 0, G (q * z) * F 0 = F z * G z) : H =ᶠ[𝓝 0] G := by
  obtain ⟨_, hp⟩ := hF
  obtain ⟨u, hu⟩ := hH
  obtain ⟨v, hv⟩ := hG
  have hHu := ((hp.eventually_comp_mul_mul_eq_mul_iff hu q).mp hH_eq).2
  have hGv := ((hp.eventually_comp_mul_mul_eq_mul_iff hv q).mp hG_eq).2
  refine (taylorSeries_inj hu.analyticAt hv.analyticAt).mp (PowerSeries.ext fun n ↦ ?_)
  rw [hu.coeff_taylorSeries, hv.coeff_taylorSeries]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact (hu.coeff_zero 1).trans (h₀.trans (hv.coeff_zero 1).symm)
    apply hres (n + 1) (Nat.succ_pos n)
    dsimp only
    rw [hHu n, hGv n]
    exact sum_congr rfl fun j _ ↦ by rw [ih (n - j) (Nat.lt_succ_of_le (Nat.sub_le _ _))]

/-- A contracting, nonresonant analytic system with invertible constant term `F 0` has a
normalized analytic gauge from its constant system at zero. The gauge is invertible near zero and
its inverse is analytic there. -/
theorem _root_.AnalyticAt.exists_comp_mul_mul_eq_mul [CompleteSpace A]
    (hF : AnalyticAt 𝕜 F 0) (hC : IsUnit (F 0)) {q : 𝕜} (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m → Bijective (fun X ↦ q ^ m • (X * F 0) - F 0 * X)) :
    ∃ H : 𝕜 → A, AnalyticAt 𝕜 H 0 ∧ H 0 = 1 ∧
      (∀ᶠ z in 𝓝 0, H (q * z) * F 0 = F z * H z) ∧
      (∀ᶠ z in 𝓝 0, IsUnit (H z)) ∧ AnalyticAt 𝕜 (Ring.inverse ∘ H) 0 := by
  obtain ⟨p, hp⟩ := hF
  let B (n : ℕ) := Ring.inverse (constantReductionOperator q (F 0) n)
  have hunit := forall_isUnit_constantReductionOperator_iff_bijective.mpr hres
  obtain ⟨K, hK⟩ := bddAbove_norm_inverse_constantReductionOperator hq hC
  have hB (n : ℕ) : ‖B n‖ ≤ K := hK ⟨n, rfl⟩
  let c := constantReductionCoeff B p.coeff
  let u := mkPiRingSeries 𝕜 c
  have hrad := p.radius_pos_constantReductionCoeff hp.radius_pos B hB
  have hu := (u.hasFPowerSeriesOnBall hrad).hasFPowerSeriesAt
  have hc₀ : u.coeff 0 = 1 :=
    (coeff_mkPiRingSeries c 0).trans (constantReductionCoeff_zero B p.coeff)
  have hH₀ : u.sum 0 = 1 := (hu.coeff_zero 1).symm.trans hc₀
  refine ⟨u.sum, hu.analyticAt, hH₀,
    hp.eventually_comp_mul_mul_eq_mul_of_constantReductionCoeff hunit hu,
    hu.analyticAt.continuousAt.eventually (Units.isOpen.mem_nhds (hH₀ ▸ isUnit_one)),
    (analyticAt_inverse (𝕜 := 𝕜) (1 : Aˣ)).comp_of_eq hu.analyticAt hH₀⟩

end TauCeti

end
