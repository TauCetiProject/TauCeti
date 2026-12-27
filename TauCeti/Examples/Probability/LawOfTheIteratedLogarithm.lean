/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.LawOfTheIteratedLogarithm.ClusterSet
import TauCeti.Probability.LawOfTheIteratedLogarithm.InfiniteMoment
import TauCeti.Probability.LawOfTheIteratedLogarithm.Khinchin
import TauCeti.Probability.LawOfTheIteratedLogarithm.LowerHalf

/-!
# Examples for the law of the iterated logarithm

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
