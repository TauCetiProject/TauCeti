/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.LawOfTheIteratedLogarithm.ClusterSet
import TauCeti.Probability.LawOfTheIteratedLogarithm.InfiniteMoment
import TauCeti.Probability.LawOfTheIteratedLogarithm.Khinchin
import TauCeti.Probability.LawOfTheIteratedLogarithm.LowerHalf

/-!
# Examples for the law of the iterated logarithm

The normalising function `TauCeti.iteratedLogScale v = √(2 * v * log (log v))` of the law of the
iterated logarithm is positive at `3` and at `exp (exp 1)`, vanishes at `2` and at `exp 1`, and
takes positive junk values at `1 / 100`, where `log (log v) > 0` although `v < 1`, and at `-2`,
where `v < 0` and `log (log v) = log (log 2) < 0`.

Let `S n = ∑ k < n, X k` be the partial sums of independent, identically distributed real random
variables, and let `a n = √(2 n log log n)`.

* For random signs, `0` is almost surely a cluster point of `S n / a n`, although the sequence
  returns infinitely often to every neighbourhood of `1` and of `-1`: the cluster set is an
  interval, not the pair of the two extreme limits. On the smaller scale `√n` the sums are almost
  surely unbounded in both directions.
* For centred Gaussian variables of variance `v` the cluster set is `[-√v, √v]`. For `v > 0`
  these variables are not bounded.
* For variables that vanish almost surely, the only cluster point is `0`.
* The Student t law with `3 / 2` degrees of freedom has mean `0` but `∫ |x| ^ (3 / 2) = ∞`, and for
  it `S n / a n` is almost surely unbounded: a finite first moment is not enough for the law of the
  iterated logarithm.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.LawOfTheIteratedLogarithm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-! ### The normalising function -/

/-- `iteratedLogScale 3 = √(6 * log (log 3))`, which is positive since `3 > exp 1`. -/
example : iteratedLogScale 3 = √(6 * log (log 3)) ∧ 0 < iteratedLogScale 3 :=
  ⟨by rw [iteratedLogScale_def]; norm_num,
    iteratedLogScale_pos (exp_one_lt_d9.trans (by norm_num))⟩

/-- `iteratedLogScale (exp (exp 1)) = √(2 * exp (exp 1))`, since `log (log (exp (exp 1))) = 1`. -/
example : iteratedLogScale (exp (exp 1)) = √(2 * exp (exp 1)) := by
  simp [iteratedLogScale_def]

/-- `iteratedLogScale` vanishes at `exp 1` and at `2`, which lie in `[exp (-1), exp 1]`. -/
example : iteratedLogScale (exp 1) = 0 ∧ iteratedLogScale 2 = 0 := by
  have h := exp_lt_exp.2 (show (-1 : ℝ) < 1 by norm_num)
  have h1 : exp (-1) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have h2 := exp_one_gt_d9
  exact ⟨(iteratedLogScale_eq_zero_iff (exp_pos 1).le).2 (Or.inr ⟨h.le, le_rfl⟩),
    (iteratedLogScale_eq_zero_iff zero_le_two).2 (Or.inr ⟨by linarith, by linarith⟩)⟩

/-- A junk value: `iteratedLogScale (1 / 100) > 0`, since `1 / 100 < exp (-1)`. -/
example : 0 < iteratedLogScale (1 / 100) := by
  refine (iteratedLogScale_pos_iff (by norm_num)).2 (Or.inl ⟨by norm_num, ?_⟩)
  rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos 1)]
  linarith [exp_one_lt_d9]

/-- On negative arguments `iteratedLogScale` is not identically `0`:
`iteratedLogScale (-2) = √(4 * log (log 2)⁻¹)`, which is positive since `log 2 < 1`. -/
example : iteratedLogScale (-2) = √(4 * log (log 2)⁻¹) ∧ 0 < iteratedLogScale (-2) := by
  have hL : log (log 2) < 0 := log_neg (log_pos one_lt_two) (by linarith [log_two_lt_d9])
  have heq : iteratedLogScale (-2) = √(4 * log (log 2)⁻¹) := by
    rw [iteratedLogScale_def, log_neg_eq_log, log_inv]
    ring_nf
  refine ⟨heq, heq ▸ sqrt_pos.2 ?_⟩
  rw [log_inv]
  linarith

/-! ### Random signs -/

/-- For sums of random signs, `0` is almost surely a cluster point of the normalised sums. -/
example (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P,
      MapClusterPt 0 atTop (fun n : ℕ ↦ (∑ k ∈ range n, X k ω) / √(2 * n * log (log n))) := by
  filter_upwards [khinchin_lil_clusterPt hlaw hindep] with ω hω
  exact (hω 0).2 (by norm_num)

/-- On the scale `√n` of the central limit theorem, sums of random signs are almost surely
unbounded in both directions. -/
example (hlaw : ∀ k, HasLaw (X k) rademacherMeasure P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P,
      limsup (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √n : ℝ) : EReal)) atTop = ⊤ ∧
        liminf (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √n : ℝ) : EReal)) atTop = ⊥ :=
  ae_limsup_sum_div_sqrt_eq_top_and_liminf_eq_bot_of_identDistrib
    (fun k ↦ (hlaw k).identDistrib (hlaw 0)) (hlaw 0).integral_rademacherMeasure hindep
    (by simp [(hlaw 0).integral_pow_rademacherMeasure])

/-! ### Gaussian and degenerate variables -/

/-- For independent centred Gaussian variables of variance `v`, the cluster set of the normalised
sums is almost surely `[-√v, √v]`. -/
example {v : ℝ≥0} (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ,
      MapClusterPt c atTop (fun n : ℕ ↦ (∑ k ∈ range n, X k ω) / √(2 * n * log (log n))) ↔
        c ∈ Set.Icc (-√v) √v := by
  have hvar : ∫ ω, X 0 ω ^ 2 ∂P = v := by simpa using (hlaw 0).integral_sq_gaussianReal
  have h := hartman_wintner_clusterPt (fun k ↦ (hlaw k).identDistrib (hlaw 0))
    ((hlaw 0).memLp (memLp_id_gaussianReal 2)) (hlaw 0).integral_gaussianReal hindep
  rwa [hvar] at h

/-- For independent variables that vanish almost surely, the only cluster point is `0`. -/
example (hX : ∀ k, HasLaw (X k) (Measure.dirac 0) P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ,
      MapClusterPt c atTop (fun n : ℕ ↦ (∑ k ∈ range n, X k ω) / √(2 * n * log (log n))) ↔
        c = 0 := by
  have h0 : X 0 =ᵐ[P] 0 := (hX 0).ae_eq_of_dirac
  have h := hartman_wintner_clusterPt (fun k ↦ (hX k).identDistrib (hX 0))
    ((memLp_congr_ae h0).2 MemLp.zero') (by simp [integral_congr_ae h0]) hindep
  have hsq : ∫ ω, X 0 ω ^ 2 ∂P = 0 := integral_eq_zero_of_ae (h0.mono fun ω hω ↦ by simp [hω])
  simpa [hsq] using h

/-! ### A law without moment of order `3 / 2` -/

/-- For independent variables with the Student t law of `3 / 2` degrees of freedom, which are
integrable with mean `0`, the normalised sums are almost surely unbounded. -/
example (hlaw : ∀ k, HasLaw (X k) (studentTMeasure (3 / 2)) P) (hindep : iIndepFun X P) :
    Integrable (X 0) P ∧ ∫ ω, X 0 ω ∂P = 0 ∧
      ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
        ((|(∑ k ∈ range n, X k ω) / √(2 * n * log (log n))| : ℝ) : EReal)) atTop = ⊤ :=
  ⟨((hlaw 0).integrable_studentTMeasure_iff (by norm_num)).2 (by norm_num),
    (hlaw 0).integral_studentTMeasure,
    ae_limsup_abs_sum_div_sqrt_two_mul_log_log_eq_top (p := 3 / 2)
      (fun k ↦ (hlaw k).identDistrib (hlaw 0)) hindep (by norm_num) (by norm_num) fun h ↦
        lt_irrefl (3 / 2 : ℝ) (((hlaw 0).integrable_abs_rpow_studentTMeasure_iff
          (by norm_num) (by norm_num)).1 h)⟩

end TauCeti.Examples.LawOfTheIteratedLogarithm
