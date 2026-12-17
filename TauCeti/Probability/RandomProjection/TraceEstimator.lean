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
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.ChiSquared.Tail
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Pi

/-!
# The Gaussian estimator of the trace of a positive semidefinite matrix

Let `A` be a positive semidefinite real matrix and let `z₁, ..., z_k` be random vectors whose
coordinates are independent standard Gaussian variables. For `k > 0`, the average
`k⁻¹ ∑ᵢ zᵢ ⬝ᵥ A *ᵥ zᵢ` has mean `tr A`. This file proves an exponential tail bound for its
relative deviation from `tr A`.

## Main statements

* `TauCeti.Probability.gaussian_trace_estimator_tail`: with `g(ε) = ε² / 2 - ε³ / 3`, for every
  `ε ≥ 0`,
  `P(|k⁻¹ ∑ᵢ zᵢ ⬝ᵥ A *ᵥ zᵢ - tr A| > ε tr A) ≤ 2 exp (-k g(ε) / 2)`.
* `TauCeti.Probability.measureReal_lt_abs_sum_dotProduct_mulVec_sub_trace_le`: the same bound
  for the probes under the product of standard Gaussian laws.

The moment-generating function of `∑ᵢ zᵢ ⬝ᵥ A *ᵥ zᵢ` is at most that of `tr A` times a
chi-squared variable with `k` degrees of freedom
(`TauCeti.Probability.mgf_sum_dotProduct_mulVec_pi_gaussianReal_le`), so the tails of
`TauCeti.Probability.measureReal_one_add_mul_ge_le_exp_of_mgf_le` and
`TauCeti.Probability.measureReal_lt_one_sub_mul_le_exp_of_mgf_le` apply.

The probes are indexed by an arbitrary finite type, `k` being its cardinality. The deviation
event is strict, so it is empty for `A = 0`. For `k = 0` the bound is `2`. For `ε ≥ 1` the lower
deviation event is empty, because the average is nonnegative.

## References

* Haim Avron and Sivan Toledo, *Randomized algorithms for estimating the trace of an implicit
  symmetric positive semi-definite matrix*, Journal of the ACM 58 (2011), Article 8; the preprint
  available from the second author's page.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix

namespace TauCeti.Probability

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix n n ℝ}

/-- The Gaussian trace estimator on the space of probes: for a positive semidefinite real matrix
`A`, `k` probes `W i` under the product of standard Gaussian laws and `ε ≥ 0`, the average
`k⁻¹ ∑ᵢ W i ⬝ᵥ A *ᵥ W i` differs from `tr A` by more than `ε tr A` with probability at most
`2 exp (-k (ε² / 2 - ε³ / 3) / 2)`. -/
theorem measureReal_lt_abs_sum_dotProduct_mulVec_sub_trace_le (hA : A.PosSemidef) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1).real {W | ε * A.trace <
        |(Fintype.card m : ℝ)⁻¹ * ∑ i, W i ⬝ᵥ (A *ᵥ W i) - A.trace|} ≤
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
  -- The deviation event lies in the union of the two tails.
  have hsub : {W | ε * τ < |k⁻¹ * X W - τ|} ⊆
      {W | (1 + ε) * k * τ ≤ X W} ∪ {W | X W < (1 - ε) * k * τ} := by
    intro W hW
    have hkS : k * (k⁻¹ * X W) = X W := by field_simp
    simp only [mem_union, mem_ofPred_eq]
    rcases lt_abs.1 hW.out with h | h
    · left
      nlinarith [mul_lt_mul_of_pos_left h hk]
    · right
      nlinarith [mul_lt_mul_of_pos_left h hk]
  have hX0 : ∀ᵐ W ∂(Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1), 0 ≤ X W :=
    ae_of_all _ fun W ↦ Finset.sum_nonneg fun i _ ↦ by
      simpa using hA.dotProduct_mulVec_nonneg (W i)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add
    (measureReal_one_add_mul_ge_le_exp_of_mgf_le hk.le hτ
      (fun _ _ ↦ mem_integrableExpSet_sum_dotProduct_mulVec_pi_gaussianReal hA)
      (fun _ _ ↦ mgf_sum_dotProduct_mulVec_pi_gaussianReal_le hA) hε)
    (measureReal_lt_one_sub_mul_le_exp_of_mgf_le hk.le hτ
      (fun _ ht ↦ mem_integrableExpSet_sum_dotProduct_mulVec_pi_gaussianReal hA (by nlinarith))
      (fun _ ht ↦ mgf_sum_dotProduct_mulVec_pi_gaussianReal_le hA (by nlinarith)) hX0 hε)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → m → n → ℝ}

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
  -- The probes have the law of a product of products of standard Gaussian laws.
  have hZ : HasLaw Z (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1) μ :=
    (measurePreserving_curry fun (_ : m) (_ : n) ↦ gaussianReal (0 : ℝ) 1).hasLaw.comp
      (iIndepFun.hasLaw_pi hlaw hind)
  have hX : Measurable fun W : m → n → ℝ ↦
      (Fintype.card m : ℝ)⁻¹ * ∑ i, W i ⬝ᵥ (A *ᵥ W i) - A.trace := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  rw [hZ.measureReal_eq (p := fun W ↦ ε * A.trace <
    |(Fintype.card m : ℝ)⁻¹ * ∑ i, W i ⬝ᵥ (A *ᵥ W i) - A.trace|)
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hX))]
  exact measureReal_lt_abs_sum_dotProduct_mulVec_sub_trace_le hA hε

end TauCeti.Probability
