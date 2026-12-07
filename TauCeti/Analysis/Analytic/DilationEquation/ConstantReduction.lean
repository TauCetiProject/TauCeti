/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Calculus.FormalMultilinearSeries

/-!
# Nonresonant constant reduction for a contracting dilation

A system `Y(qz) = A(z) Y(z)` with `A` analytic at zero and `C = A(0)` invertible admits an
analytic gauge `H` from `C` to `A` when `‖q‖ < 1` and the coefficient operators
`X ↦ q ^ m • (X * C) - C * X` are bijective in every positive degree. The gauge with `H(0) = 1`
is unique as a germ. The proof applies to matrices and, more generally, to complete normed
algebras.

The coefficient operators converge to negative left multiplication by `C`. Their inverses are
therefore bounded uniformly in the degree. On a sufficiently small disc the weighted sum of
positive-degree coefficient norms of `A` is small enough to control the gauge recurrence.

The coefficient comparison uses `HasFPowerSeriesAt.coeff_mul` for the Cauchy product and
`TauCeti.taylorSeries_inj` to identify analytic germs from their coefficients.

## Main results

* `HasFPowerSeriesAt.eventually_gauge_comp_mul_eq_mul_iff` characterizes the horizontal equation
  by its coefficients.
* `AnalyticAt.exists_gauge_comp_mul_eq_mul` constructs the normalized gauge and shows that its
  inverse is analytic near zero.
* `AnalyticAt.eventuallyEq_of_gauge_comp_mul_eq_mul` gives uniqueness for a fixed initial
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

/-- The coefficient operator in degree `n + 1` of the constant-reduction equation. -/
private def gaugeOperator (q : 𝕜) (C : A) (n : ℕ) : A →L[𝕜] A :=
  q ^ (n + 1) • (ContinuousLinearMap.mul 𝕜 A).flip C - ContinuousLinearMap.mul 𝕜 A C

private theorem gaugeOperator_apply (q : 𝕜) (C X : A) (n : ℕ) :
    gaugeOperator q C n X = q ^ (n + 1) • (X * C) - C * X := by
  simp [gaugeOperator, ContinuousLinearMap.mul_apply']

/-- Uniformly bound the inverses of all positive-degree coefficient operators. -/
private theorem bddAbove_norm_inverse_gaugeOperator [CompleteSpace A] {q : 𝕜} (hq : ‖q‖ < 1)
    {C : A} (hC : IsUnit C) :
    BddAbove (Set.range fun n : ℕ ↦ ‖Ring.inverse (gaugeOperator q C n)‖) := by
  let L : A →L[𝕜] A := -ContinuousLinearMap.mul 𝕜 A C
  have hL : IsUnit L := by
    have hmul : IsUnit (ContinuousLinearMap.mul 𝕜 A C) := by
      apply ContinuousLinearMap.isUnit_iff_bijective.mpr
      have hcoe : ⇑(ContinuousLinearMap.mul 𝕜 A C) = (C * ·) :=
        funext (ContinuousLinearMap.mul_apply' 𝕜 A C)
      rw [hcoe]
      exact IsUnit.isUnit_iff_mulLeft_bijective.mp hC
    exact hmul.neg
  have hpow : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (gaugeOperator q C) atTop (𝓝 L) := by
    unfold gaugeOperator
    simpa [L] using
      (hpow.smul_const ((ContinuousLinearMap.mul 𝕜 A).flip C)).sub_const
        (ContinuousLinearMap.mul 𝕜 A C)
  have hlim' : Tendsto (gaugeOperator q C) atTop (𝓝 (hL.unit : A →L[𝕜] A)) := by
    rwa [IsUnit.unit_spec]
  exact ((NormedRing.inverse_continuousAt hL.unit).tendsto.comp hlim').norm.bddAbove_range

/-- Solve the coefficient recurrence using the inverse operators. -/
private def gaugeCoeff (B : ℕ → A →L[𝕜] A) (a : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => B n (∑ j ∈ range (n + 1), a (j + 1) * gaugeCoeff B a (n - j))
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- The small weighted coefficient sum majorizes the gauge recurrence. -/
private theorem norm_gaugeCoeff_mul_pow_le (B : ℕ → A →L[𝕜] A) {K : ℝ}
    (hB : ∀ n, ‖B n‖ ≤ K) (a : ℕ → A) (r : ℝ≥0)
    (ha : ∀ n : ℕ, K * (∑ j ∈ range (n + 1), ‖a (j + 1)‖ * (r : ℝ) ^ (j + 1)) ≤ 1)
    (n : ℕ) : ‖gaugeCoeff B a n‖ * (r : ℝ) ^ n ≤ ‖(1 : A)‖ := by
  have hK : 0 ≤ K := (norm_nonneg (B 0)).trans (hB 0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [gaugeCoeff]
    rw [gaugeCoeff]
    calc
      _ ≤ K * (∑ j ∈ range (n + 1), ‖a (j + 1) * gaugeCoeff B a (n - j)‖) *
          (r : ℝ) ^ (n + 1) := by
        refine mul_le_mul_of_nonneg_right (((B n).le_opNorm _).trans ?_) (by positivity)
        exact mul_le_mul (hB n) (norm_sum_le _ _) (norm_nonneg _) hK
      _ ≤ K * ((∑ j ∈ range (n + 1), ‖a (j + 1)‖ * (r : ℝ) ^ (j + 1)) * ‖(1 : A)‖) := by
        rw [mul_assoc, sum_mul, sum_mul]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ ?_) hK
        have hj' := mem_range.mp hj
        calc
          _ ≤ (‖a (j + 1)‖ * ‖gaugeCoeff B a (n - j)‖) * (r : ℝ) ^ (n + 1) := by
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)
          _ = (‖a (j + 1)‖ * (r : ℝ) ^ (j + 1)) *
              (‖gaugeCoeff B a (n - j)‖ * (r : ℝ) ^ (n - j)) := by
            have hexponent : n + 1 = j + 1 + (n - j) := by omega
            conv_lhs => rw [hexponent, pow_add]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih (n - j) (by omega)) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha n) (norm_nonneg (1 : A))

/-- The gauge recurrence has positive convergence radius. -/
private theorem radius_pos_gaugeCoeff (p : FormalMultilinearSeries 𝕜 𝕜 A) (hp : 0 < p.radius)
    (B : ℕ → A →L[𝕜] A) {K : ℝ} (hB : ∀ n, ‖B n‖ ≤ K) :
    0 < (mkPiRingSeries 𝕜 (gaugeCoeff B p.coeff)).radius := by
  have hK : 0 ≤ K := (norm_nonneg (B 0)).trans (hB 0)
  obtain ⟨s, hs, hsp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hsum : Summable (fun j : ℕ ↦ ‖p.coeff (j + 1)‖ * (s : ℝ) ^ (j + 1)) := by
    simpa only [p.norm_apply_eq_norm_coef] using
      (summable_nat_add_iff 1).2 (p.summable_norm_mul_pow hsp)
  let S : ℝ := ∑' j : ℕ, ‖p.coeff (j + 1)‖ * (s : ℝ) ^ (j + 1)
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let t : ℝ≥0 := ⟨(1 + K * S)⁻¹, by positivity⟩
  have htval : (t : ℝ) = (1 + K * S)⁻¹ := rfl
  have ht' : 0 < (t : ℝ) := by rw [htval]; positivity
  have ht : 0 < t := by exact_mod_cast ht'
  have ht₁ : (t : ℝ) ≤ 1 := by
    rw [htval]
    exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg hK hS])
  have hle (j : ℕ) : ‖p.coeff (j + 1)‖ * ((t * s : ℝ≥0) : ℝ) ^ (j + 1) ≤
      (t : ℝ) * (‖p.coeff (j + 1)‖ * (s : ℝ) ^ (j + 1)) := by
    rw [NNReal.coe_mul, mul_pow, mul_left_comm]
    have hpow : (t : ℝ) ^ (j + 1) ≤ t := by
      rw [pow_succ]
      exact mul_le_of_le_one_left ht'.le (pow_le_one₀ ht'.le ht₁)
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsmall (n : ℕ) : K * (∑ j ∈ range (n + 1),
      ‖p.coeff (j + 1)‖ * ((t * s : ℝ≥0) : ℝ) ^ (j + 1)) ≤ 1 := by
    calc
      _ ≤ K * ∑ j ∈ range (n + 1),
          (t : ℝ) * (‖p.coeff (j + 1)‖ * (s : ℝ) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hle j) hK
      _ ≤ K * ((t : ℝ) * S) := by
        rw [← mul_sum]
        gcongr
        exact hsum.sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ ≤ 1 := by
        rw [htval]
        calc
          K * ((1 + K * S)⁻¹ * S) = (K * S) / (1 + K * S) := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have hr : 0 < ((t * s : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast mul_pos ht (by exact_mod_cast hs)
  refine hr.trans_le (FormalMultilinearSeries.le_radius_of_bound _ ‖(1 : A)‖ fun n ↦ ?_)
  rw [norm_mkPiRingSeries]
  exact norm_gaugeCoeff_mul_pow_le B hB p.coeff (t * s) hsmall n

variable {F H G : 𝕜 → A} {p u : FormalMultilinearSeries 𝕜 𝕜 A}

/-- The horizontal equation from the constant system `F(0)` to `F` holds near zero exactly when
`H(0)` commutes with `F(0)` and the positive-degree coefficient recurrence holds. -/
theorem _root_.HasFPowerSeriesAt.eventually_gauge_comp_mul_eq_mul_iff
    (hF : HasFPowerSeriesAt F p 0) (hH : HasFPowerSeriesAt H u 0) (q : 𝕜) :
    (∀ᶠ z in 𝓝 0, H (q * z) * F 0 = F z * H z) ↔
      Commute (H 0) (F 0) ∧ ∀ n : ℕ,
        q ^ (n + 1) • (u.coeff (n + 1) * F 0) - F 0 * u.coeff (n + 1) =
        ∑ j ∈ range (n + 1), p.coeff (j + 1) * u.coeff (n - j) := by
  let dilate : 𝕜 →L[𝕜] 𝕜 := q • ContinuousLinearMap.id 𝕜 𝕜
  let rightMul := (ContinuousLinearMap.mul 𝕜 A).flip (F 0)
  let lhs := rightMul.compFormalMultilinearSeries (u.compContinuousLinearMap dilate)
  have hd : HasFPowerSeriesAt H u (dilate 0) := by simpa only [map_zero] using hH
  obtain ⟨r, hr⟩ := hd.compContinuousLinearMap
  have hL : HasFPowerSeriesAt (fun z ↦ H (q * z) * F 0) lhs 0 := by
    refine ⟨r, ?_⟩
    simpa [lhs, rightMul, dilate, Function.comp_def, ContinuousLinearMap.mul_apply',
      smul_eq_mul] using rightMul.comp_hasFPowerSeriesOnBall hr
  obtain ⟨rhs, hR⟩ := hF.analyticAt.mul hH.analyticAt
  have hLcoeff (n : ℕ) : lhs.coeff n = q ^ n • (u.coeff n * F 0) := by
    rw [ContinuousLinearMap.coeff_compFormalMultilinearSeries]
    simp only [FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap_apply,
      Function.comp_def, Pi.one_apply, dilate, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, map_smul]
    simp [rightMul, ContinuousLinearMap.mul_apply']
  have hcoeff (n : ℕ) :
      PowerSeries.coeff n (taylorSeries (fun z ↦ H (q * z) * F 0) 0) =
        PowerSeries.coeff n (taylorSeries (F * H) 0) ↔
      q ^ n • (u.coeff n * F 0) = ∑ ij ∈ antidiagonal n, p.coeff ij.1 * u.coeff ij.2 := by
    rw [hL.coeff_taylorSeries, hR.coeff_taylorSeries, hLcoeff, hF.coeff_mul hH hR]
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
  · rintro ⟨hz, hs⟩
    exact PowerSeries.ext fun
      | 0 => (hcoeff 0).mpr (hzero.mpr hz)
      | n + 1 => (hcoeff (n + 1)).mpr ((hsucc n).mpr (hs n))

/-- Under positive-degree nonresonance, two analytic solutions of the horizontal equation from
the constant system `F(0)` to `F` with the same initial value agree near zero. -/
theorem _root_.AnalyticAt.eventuallyEq_of_gauge_comp_mul_eq_mul
    (hF : AnalyticAt 𝕜 F 0) (hH : AnalyticAt 𝕜 H 0) (hG : AnalyticAt 𝕜 G 0)
    {q : 𝕜} (hres : ∀ m : ℕ, 0 < m →
      Injective (fun X ↦ q ^ m • (X * F 0) - F 0 * X))
    (h₀ : H 0 = G 0)
    (hH_eq : ∀ᶠ z in 𝓝 0, H (q * z) * F 0 = F z * H z)
    (hG_eq : ∀ᶠ z in 𝓝 0, G (q * z) * F 0 = F z * G z) : H =ᶠ[𝓝 0] G := by
  obtain ⟨_, hp⟩ := hF
  obtain ⟨u, hu⟩ := hH
  obtain ⟨v, hv⟩ := hG
  have hHu := ((hp.eventually_gauge_comp_mul_eq_mul_iff hu q).mp hH_eq).2
  have hGv := ((hp.eventually_gauge_comp_mul_eq_mul_iff hv q).mp hG_eq).2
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

/-- A contracting, nonresonant analytic system has a normalized analytic gauge from its constant
system at zero. The gauge is invertible near zero and its inverse is analytic there. -/
theorem _root_.AnalyticAt.exists_gauge_comp_mul_eq_mul [CompleteSpace A]
    (hF : AnalyticAt 𝕜 F 0) (hC : IsUnit (F 0)) {q : 𝕜} (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m → Bijective (fun X ↦ q ^ m • (X * F 0) - F 0 * X)) :
    ∃ H : 𝕜 → A, AnalyticAt 𝕜 H 0 ∧ H 0 = 1 ∧
      (∀ᶠ z in 𝓝 0, H (q * z) * F 0 = F z * H z) ∧
      (∀ᶠ z in 𝓝 0, IsUnit (H z)) ∧ AnalyticAt 𝕜 (Ring.inverse ∘ H) 0 := by
  obtain ⟨p, hp⟩ := hF
  let B (n : ℕ) := Ring.inverse (gaugeOperator q (F 0) n)
  have hunit (n : ℕ) : IsUnit (gaugeOperator q (F 0) n) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr (by
      convert hres (n + 1) (Nat.succ_pos n) using 1
      funext X
      exact gaugeOperator_apply q (F 0) X n)
  obtain ⟨K, hK⟩ := bddAbove_norm_inverse_gaugeOperator hq hC
  have hB (n : ℕ) : ‖B n‖ ≤ K := hK ⟨n, rfl⟩
  let c := gaugeCoeff B p.coeff
  let u := mkPiRingSeries 𝕜 c
  have hrad : 0 < p.radius := let ⟨_, h⟩ := hp; h.r_pos.trans_le h.r_le
  have hu := (u.hasFPowerSeriesOnBall (radius_pos_gaugeCoeff p hrad B hB)).hasFPowerSeriesAt
  have hH₀ : u.sum 0 = 1 := by
    rw [← hu.coeff_zero 1, ← FormalMultilinearSeries.coeff, coeff_mkPiRingSeries]
    simp [c, gaugeCoeff]
  refine ⟨u.sum, hu.analyticAt, hH₀, (hp.eventually_gauge_comp_mul_eq_mul_iff hu q).mpr
    ⟨hH₀ ▸ Commute.one_left _, ?_⟩,
    hu.analyticAt.continuousAt.eventually (Units.isOpen.mem_nhds (hH₀ ▸ isUnit_one)), ?_⟩
  · intro n
    simp only [u, coeff_mkPiRingSeries, ← gaugeOperator_apply]
    dsimp only [c]
    rw [gaugeCoeff]
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hunit n), one_apply_eq_self]
  · exact (analyticAt_inverse (𝕜 := 𝕜) (1 : Aˣ)).comp_of_eq hu.analyticAt hH₀

end TauCeti

end
