/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Matrix
import TauCeti.Probability.RandomMatrix.Determinant

/-!
# Uniform invertibility in bounded dimension

A single-entry anti-concentration bound gives a lower bound on the chance of a large
determinant, by induction on a principal minor. Together with the sub-Gaussian operator-norm
tail it gives a positive chance of a uniformly positive least singular value when the
dimension is bounded.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped Matrix.Norms.L2Operator NNReal

namespace TauCeti.Probability

private theorem exists_measureReal_l2_opNorm_gt_le_of_card_le (K : ℝ≥0) (N : ℕ)
    {p : ℝ} (hp : 0 < p) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {P : Measure Ω}
        {A : Ω → Matrix n n ℝ},
        iIndepFun (fun ij : n × n ↦ fun ω ↦ A ω ij.1 ij.2) P →
        (∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) K P) →
        Fintype.card n ≤ N → P.real {ω | R < ‖A ω‖} ≤ p := by
  let q := min p 1
  have hq : 0 < q := lt_min hp zero_lt_one
  let t := √(log (2 / q))
  have ht₂ : t ^ 2 = log (2 / q) := by
    apply sq_sqrt (log_nonneg ((le_div_iff₀ hq).2 ?_))
    rw [one_mul]
    exact (min_le_right p 1).trans (by norm_num)
  have htail : 2 * exp (-(t ^ 2)) = q := by
    rw [ht₂, exp_neg, exp_log (by positivity)]
    field_simp
  let R := max 1 (8 * ((K : ℝ) + 1) * (√N + √N + t))
  refine ⟨R, le_max_left _ _, ?_⟩
  intro Ω n _ _ _ P A hind hA hN
  have := hind.isProbabilityMeasure
  have hKReal : (K : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith [K.coe_nonneg]
  have hK : K ≤ (K + 1) ^ 2 := by exact_mod_cast hKReal
  have hdN : √(Fintype.card n : ℝ) ≤ √N := sqrt_le_sqrt (by exact_mod_cast hN)
  have hR : 8 * ((K : ℝ) + 1) * (√(Fintype.card n) + √(Fintype.card n) + t) ≤ R := by
    calc
      _ ≤ 8 * ((K : ℝ) + 1) * (√N + √N + t) := by gcongr
      _ ≤ R := le_max_right _ _
  have hnorm := hind.measureReal_matrix_l2_opNorm_gt_le (fun i j ↦ (hA i j).mono hK)
    (t := t) (sqrt_nonneg _)
  rw [NNReal.coe_add, NNReal.coe_one, htail] at hnorm
  exact ((measureReal_mono (fun _ hω ↦ hR.trans_lt hω) (measure_ne_top _ _)).trans
    hnorm).trans (min_le_left _ _)

/-- For independent real sub-Gaussian entries of second moments at least one, square matrices
of positive size at most `N` have a uniformly positive probability of a least singular value
bounded below by a positive constant. No equality of entry laws is required. -/
theorem exists_le_measureReal_singularValues_card_sub_one_ge_of_card_le (K : ℝ≥0) (N : ℕ) :
    ∃ u p : ℝ, 0 < u ∧ 0 < p ∧ p < 1 ∧
      ∀ {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n] {P : Measure Ω}
        {A : Ω → Matrix n n ℝ},
        iIndepFun (fun ij : n × n ↦ fun ω ↦ A ω ij.1 ij.2) P →
        (∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) K P) →
        (∀ i j, 1 ≤ ∫ ω, (A ω i j) ^ 2 ∂P) →
        0 < Fintype.card n → Fintype.card n ≤ N →
        p ≤ P.real {ω | u ≤ (toEuclideanLin (A ω)).singularValues (Fintype.card n - 1)} := by
  let b := min (1 / 2) ((1 - (1 / 2 : ℝ) ^ 2) ^ 2 / (256 * √2 * ((K : ℝ) + 1) ^ 2))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let p := b ^ N / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : p < 1 := by
    have h := pow_le_one₀ hb.le hb₁ (n := N)
    dsimp [p]
    linarith
  obtain ⟨R, hR, htail⟩ := exists_measureReal_l2_opNorm_gt_le_of_card_le K N hp
  let u := (1 / 2 : ℝ) ^ N / R ^ (N - 1)
  refine ⟨u, p, by dsimp [u]; positivity, hp, hp', ?_⟩
  intro Ω n _ _ _ P A hind hA hvar hn hN
  have := hind.isProbabilityMeasure
  let d := Fintype.card n
  let G : Set Ω := {ω | (1 / 2 : ℝ) ^ d ≤ |(A ω).det|}
  let E : Set Ω := {ω | R < ‖A ω‖}
  -- The operator-norm tail costs at most half the guaranteed determinant probability.
  have hG : b ^ d ≤ P.real G := hind.pow_le_measureReal_abs_det_ge_of_subgaussian hA hvar
  have hE : P.real E ≤ p := htail hind hA hN
  -- On the remaining event, replace the dimension in both power bounds by the cutoff.
  have hsmall : G \ E ⊆ {ω | u ≤ (toEuclideanLin (A ω)).singularValues (d - 1)} := by
    rintro ω ⟨hω, hωE⟩
    have hnorm : ‖A ω‖ ≤ R := le_of_not_gt hωE
    have hpow : ‖A ω‖ ^ (d - 1) ≤ R ^ (N - 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm _).trans
        (pow_le_pow_right₀ hR (Nat.sub_le_sub_right hN _))
    have hdet : (1 / 2 : ℝ) ^ N ≤ ‖(A ω).det‖ := by
      rw [Real.norm_eq_abs]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN).trans (mem_ofPred.mp hω)
    exact (A ω).div_le_singularValues_card_sub_one_of_le_norm_det hn hdet hpow
  refine le_trans ?_ ((le_measureReal_sdiff (s₁ := G) (s₂ := E)).trans
    (measureReal_mono hsmall))
  have hbd : b ^ N ≤ b ^ d := pow_le_pow_of_le_one hb.le hb₁ hN
  dsimp [p] at hE ⊢
  linarith

end TauCeti.Probability
