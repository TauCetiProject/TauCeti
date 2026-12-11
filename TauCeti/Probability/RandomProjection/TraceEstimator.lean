/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Pi

/-!
# The Gaussian estimator of the trace of a positive semidefinite matrix

Let `A` be a positive semidefinite real matrix and let `z₁, ..., z_k` be random vectors whose
coordinates are independent standard Gaussian variables. The average
`k⁻¹ ∑ᵢ zᵢ ⬝ᵥ A *ᵥ zᵢ` has mean `tr A`. This file proves an exponential tail bound for its
relative deviation from `tr A`.

## Main statements

* `TauCeti.Probability.gaussian_trace_estimator_tail`: with `g(ε) = ε² / 2 - ε³ / 3`, for every
  `ε ≥ 0`,
  `P(|k⁻¹ ∑ᵢ zᵢ ⬝ᵥ A *ᵥ zᵢ - tr A| > ε tr A) ≤ 2 exp (-k g(ε) / 2)`.

The moment-generating function of `∑ᵢ zᵢ ⬝ᵥ A *ᵥ zᵢ` is at most that of `tr A` times a
chi-squared variable with `k` degrees of freedom
(`TauCeti.Probability.mgf_sum_dotProduct_mulVec_pi_gaussianReal_le`), so the Chernoff bounds of
the chi-squared law at the rate `(1 - β⁻¹) / 2` apply with `β = 1 ± ε`.

The probes are indexed by an arbitrary finite type, `k` being its cardinality. The deviation
event is strict, so it is empty for `A = 0`. For `k = 0` the bound is `2`. For `ε ≥ 1` the lower
deviation event is empty, because the average is nonnegative.

## References

* Haim Avron and Sivan Toledo, *Randomized algorithms for estimating the trace of an implicit
  symmetric positive semi-definite matrix*, Journal of the ACM 58 (2011), Article 8; the preprint
  available from the second author's page. Compare Theorem 10, p. 6.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix

namespace TauCeti.Probability

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix n n ℝ}

/-- The value of the Chernoff bound at the rate `(1 - β⁻¹) / (2τ)` and the threshold `βkτ`
for a variable whose moment-generating function is that of `τ` times a chi-squared variable with
`k` degrees of freedom: it is `exp (-k (β - 1 - log β) / 2)`. -/
private theorem exp_mul_rpow_chernoff {k τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    exp (-((1 - β⁻¹) / 2 / τ) * (β * k * τ)) * (1 - 2 * ((1 - β⁻¹) / 2 / τ) * τ) ^ (-(k / 2)) =
      exp (-(k * (β - 1 - log β) / 2)) := by
  have h1 : 1 - 2 * ((1 - β⁻¹) / 2 / τ) * τ = β⁻¹ := by
    field_simp
    ring
  rw [h1, rpow_def_of_pos (inv_pos.2 hβ), log_inv, ← exp_add]
  congr 1
  field_simp
  ring

/-- Upper Chernoff bound for the sum of `k` Gaussian quadratic forms of a positive semidefinite
matrix `A` with `tr A > 0`: for `β ≥ 1`, it is at least `βk tr A` with probability at most
`exp (-k (β - 1 - log β) / 2)`. -/
private theorem measureReal_le_sum_dotProduct_mulVec (hA : A.PosSemidef) (hτ : 0 < A.trace)
    {β : ℝ} (hβ : 1 ≤ β) :
    (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1).real
        {W | β * Fintype.card m * A.trace ≤ ∑ i, W i ⬝ᵥ (A *ᵥ W i)} ≤
      exp (-(Fintype.card m * (β - 1 - log β) / 2)) := by
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hs : 0 ≤ (1 - β⁻¹) / 2 / A.trace := by
    have := inv_le_one_of_one_le₀ hβ
    exact div_nonneg (by linarith) hτ.le
  have ht : 2 * ((1 - β⁻¹) / 2 / A.trace) * A.trace < 1 := by
    field_simp
    linarith [inv_pos.2 hβ0]
  refine (measure_ge_le_exp_mul_mgf _ hs
    (mem_integrableExpSet_sum_dotProduct_mulVec_pi_gaussianReal hA ht)).trans ?_
  rw [← exp_mul_rpow_chernoff hτ hβ0]
  exact mul_le_mul_of_nonneg_left (mgf_sum_dotProduct_mulVec_pi_gaussianReal_le hA ht)
    (exp_pos _).le

/-- Lower Chernoff bound for the sum of `k` Gaussian quadratic forms of a positive semidefinite
matrix `A` with `tr A > 0`: for `0 < β ≤ 1`, it is at most `βk tr A` with probability at most
`exp (-k (β - 1 - log β) / 2)`. -/
private theorem measureReal_sum_dotProduct_mulVec_le (hA : A.PosSemidef) (hτ : 0 < A.trace)
    {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1) :
    (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1).real
        {W | ∑ i, W i ⬝ᵥ (A *ᵥ W i) ≤ β * Fintype.card m * A.trace} ≤
      exp (-(Fintype.card m * (β - 1 - log β) / 2)) := by
  have hs : (1 - β⁻¹) / 2 / A.trace ≤ 0 := by
    have := (one_le_inv₀ hβ0).2 hβ
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
  have ht : 2 * ((1 - β⁻¹) / 2 / A.trace) * A.trace < 1 := by
    field_simp
    linarith [inv_pos.2 hβ0]
  refine (measure_le_le_exp_mul_mgf _ hs
    (mem_integrableExpSet_sum_dotProduct_mulVec_pi_gaussianReal hA ht)).trans ?_
  rw [← exp_mul_rpow_chernoff hτ hβ0]
  exact mul_le_mul_of_nonneg_left (mgf_sum_dotProduct_mulVec_pi_gaussianReal_le hA ht)
    (exp_pos _).le

/-- The upper tail of the sum of `k` Gaussian quadratic forms of a positive semidefinite matrix
`A` with `tr A > 0`, with the Johnson-Lindenstrauss exponent: for `ε ≥ 0`, it is at least
`(1 + ε) k tr A` with probability at most `exp (-k (ε² / 2 - ε³ / 3) / 2)`. -/
private theorem measureReal_one_add_mul_le_sum_dotProduct_mulVec (hA : A.PosSemidef)
    (hτ : 0 < A.trace) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1).real
        {W | (1 + ε) * Fintype.card m * A.trace ≤ ∑ i, W i ⬝ᵥ (A *ᵥ W i)} ≤
      exp (-(Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  refine (measureReal_le_sum_dotProduct_mulVec hA hτ (by linarith)).trans (exp_le_exp.2 ?_)
  -- `ε - log (1 + ε) ≥ ε² / 2 - ε³ / 3`.
  have := log_one_add_le_cubic hε
  have : (Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) ≤
      Fintype.card m * ((1 + ε) - 1 - log (1 + ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

/-- The lower tail of the sum of `k` Gaussian quadratic forms of a positive semidefinite matrix
`A` with `tr A > 0`, with the Johnson-Lindenstrauss exponent: for `ε ≥ 0`, it is less than
`(1 - ε) k tr A` with probability at most `exp (-k (ε² / 2 - ε³ / 3) / 2)`. For `ε ≥ 1` the
event is empty. -/
private theorem measureReal_sum_dotProduct_mulVec_lt_one_sub_mul (hA : A.PosSemidef)
    (hτ : 0 < A.trace) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1).real
        {W | ∑ i, W i ⬝ᵥ (A *ᵥ W i) < (1 - ε) * Fintype.card m * A.trace} ≤
      exp (-(Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  rcases lt_or_ge ε 1 with hε1 | hε1
  · refine (measureReal_mono fun W hW ↦ le_of_lt hW.out).trans
      ((measureReal_sum_dotProduct_mulVec_le hA hτ (by linarith) (by linarith)).trans
        (exp_le_exp.2 ?_))
    -- `-ε - log (1 - ε) ≥ ε² / 2 ≥ ε² / 2 - ε³ / 3`.
    have := Real.neg_log_one_sub_sub_sum_Icc_nonneg hε hε1 2
    norm_num [Finset.sum_Icc_succ_top] at this
    have : (Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) ≤
        Fintype.card m * ((1 - ε) - 1 - log (1 - ε)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hε 3]) (Nat.cast_nonneg _)
    linarith
  · -- The sum is nonnegative and the threshold is not positive, so the event is empty.
    have hempty : {W : m → n → ℝ | ∑ i, W i ⬝ᵥ (A *ᵥ W i) <
        (1 - ε) * Fintype.card m * A.trace} = ∅ := by
      refine eq_empty_of_forall_notMem fun W hW ↦ ?_
      have h0 : 0 ≤ ∑ i, W i ⬝ᵥ (A *ᵥ W i) := Finset.sum_nonneg fun i _ ↦ by
        simpa using hA.dotProduct_mulVec_nonneg (W i)
      have : (1 - ε) * Fintype.card m * A.trace ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) hτ.le
      exact absurd hW.out (not_lt.2 (this.trans h0))
    rw [hempty, measureReal_empty]
    positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → m → n → ℝ}

/-- **The Gaussian trace estimator.** Let `A` be a positive semidefinite real matrix and let
`Z ω i`, for `i` in a finite type of cardinality `k`, be random vectors whose coordinates are
independent standard Gaussian variables. For every `ε ≥ 0`, the average
`k⁻¹ ∑ᵢ Z i ⬝ᵥ A *ᵥ Z i` differs from `tr A` by more than `ε tr A` with probability at most
`2 exp (-k (ε² / 2 - ε³ / 3) / 2)`. -/
theorem gaussian_trace_estimator_tail (hA : A.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    (hind : iIndepFun (fun (p : m × n) ω ↦ Z ω p.1 p.2) μ)
    (hlaw : ∀ p : m × n, HasLaw (fun ω ↦ Z ω p.1 p.2) (gaussianReal 0 1) μ) :
    μ.real {ω | ε * A.trace <
        |(Fintype.card m : ℝ)⁻¹ * ∑ i, Z ω i ⬝ᵥ (A *ᵥ Z ω i) - A.trace|} ≤
      2 * exp (-(Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  rcases hA.trace_nonneg.eq_or_lt with hτ | hτ
  · -- For `A = 0` the event is empty.
    obtain rfl : A = 0 := hA.trace_eq_zero_iff.1 hτ.symm
    simp only [Matrix.zero_mulVec, dotProduct_zero, Finset.sum_const_zero, mul_zero,
      Matrix.trace_zero, sub_zero, abs_zero, lt_self_iff_false, ofPred_false, measureReal_empty]
    positivity
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm | hm
  · -- For `k = 0` the bound is `2`.
    rw [hm, Nat.cast_zero, neg_zero, zero_mul, zero_div, exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  set k : ℝ := (Fintype.card m : ℝ)
  have hk : 0 < k := Nat.cast_pos.2 hm
  set τ := A.trace
  set X : (m → n → ℝ) → ℝ := fun W ↦ ∑ i, W i ⬝ᵥ (A *ᵥ W i)
  have hX : Measurable X := by
    simp only [X, dotProduct, Matrix.mulVec]
    fun_prop
  -- The probes have the law of a product of products of standard Gaussian laws.
  have hZ : HasLaw Z (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1) μ :=
    (measurePreserving_curry fun (_ : m) (_ : n) ↦ gaussianReal (0 : ℝ) 1).hasLaw.comp
      (iIndepFun.hasLaw_pi hlaw hind)
  have hup := hZ.measureReal_eq (p := fun W ↦ (1 + ε) * k * τ ≤ X W) (hX measurableSet_Ici)
  have hlow := hZ.measureReal_eq (p := fun W ↦ X W < (1 - ε) * k * τ) (hX measurableSet_Iio)
  -- The deviation event lies in the union of the two tails.
  have hsub : {ω | ε * τ < |k⁻¹ * X (Z ω) - τ|} ⊆
      {ω | (1 + ε) * k * τ ≤ X (Z ω)} ∪ {ω | X (Z ω) < (1 - ε) * k * τ} := by
    intro ω hω
    have hkS : k * (k⁻¹ * X (Z ω)) = X (Z ω) := by field_simp
    simp only [mem_union, mem_ofPred_eq]
    rcases lt_abs.1 hω.out with h | h
    · left
      nlinarith [mul_lt_mul_of_pos_left h hk]
    · right
      nlinarith [mul_lt_mul_of_pos_left h hk]
  calc μ.real {ω | ε * τ < |k⁻¹ * X (Z ω) - τ|}
      ≤ μ.real ({ω | (1 + ε) * k * τ ≤ X (Z ω)} ∪ {ω | X (Z ω) < (1 - ε) * k * τ}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
        rw [hup, hlow]
        exact add_le_add (measureReal_one_add_mul_le_sum_dotProduct_mulVec hA hτ hε)
          (measureReal_sum_dotProduct_mulVec_lt_one_sub_mul hA hτ hε)
    _ = 2 * exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := (two_mul _).symm

end TauCeti.Probability
