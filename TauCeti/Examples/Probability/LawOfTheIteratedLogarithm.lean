/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.OddSymmetric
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
* The law `heavyTail` with density `(3 / 4) * |x| ^ (-5 / 2)` on `|x| > 1` has mean `0` but
  `∫ |x| ^ (3 / 2) = ∞`, and for it `S n / a n` is almost surely unbounded: a finite first moment
  is not enough for the law of the iterated logarithm.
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
    (fun k ↦ (hlaw k).identDistrib (hlaw 0)) ((hlaw 0).memLp_rademacherMeasure 2)
    (hlaw 0).integral_rademacherMeasure hindep
    (by simp [(hlaw 0).integral_pow_rademacherMeasure])

/-! ### Gaussian and degenerate variables -/

/-- For independent centred Gaussian variables of variance `v`, the cluster set of the normalised
sums is almost surely `[-√v, √v]`. -/
example {v : ℝ≥0} (hlaw : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ,
      MapClusterPt c atTop (fun n : ℕ ↦ (∑ k ∈ range n, X k ω) / √(2 * n * log (log n))) ↔
        c ∈ Set.Icc (-√v) √v := by
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by rw [(hlaw 0).integral_eq, integral_id_gaussianReal]
  have hvar : ∫ ω, X 0 ω ^ 2 ∂P = v := by
    rw [← variance_of_integral_eq_zero (hlaw 0).aemeasurable hmean, (hlaw 0).variance_eq,
      variance_id_gaussianReal]
  have h := hartman_wintner_clusterPt (fun k ↦ (hlaw k).identDistrib (hlaw 0))
    ((hlaw 0).memLp (memLp_id_gaussianReal 2)) hmean hindep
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

/-- The even function equal to `(3 / 4) * |x| ^ (-5 / 2)` for `|x| > 1` and to `0` elsewhere. -/
private noncomputable def heavyTailDensity (x : ℝ) : ℝ :=
  (Set.Ioi 1).indicator (fun t : ℝ ↦ 3 / 4 * t ^ (-5 / 2 : ℝ)) |x|

/-- The law on `ℝ` with density `(3 / 4) * |x| ^ (-5 / 2)` on `|x| > 1` and `0` elsewhere. -/
noncomputable def heavyTail : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (heavyTailDensity x)

/-- The density of `heavyTail`, written out. -/
theorem heavyTail_eq_withDensity : heavyTail = volume.withDensity fun x ↦
    ENNReal.ofReal ((Set.Ioi 1).indicator (fun t : ℝ ↦ 3 / 4 * t ^ (-5 / 2 : ℝ)) |x|) := by
  rfl

private theorem heavyTailDensity_nonneg (x : ℝ) : 0 ≤ heavyTailDensity x :=
  Set.indicator_nonneg (fun t (ht : 1 < t) ↦ by positivity) _

private theorem measurable_heavyTailDensity : Measurable heavyTailDensity :=
  ((by fun_prop : Measurable fun t : ℝ ↦ 3 / 4 * t ^ (-5 / 2 : ℝ)).indicator
    measurableSet_Ioi).comp (by fun_prop : Measurable fun x : ℝ ↦ |x|)

private theorem integrable_heavyTailDensity_mul_iff {r : ℝ} :
    Integrable (fun x : ℝ ↦ heavyTailDensity x * |x| ^ r) ↔ r < 3 / 2 := by
  have hind : (fun x : ℝ ↦ heavyTailDensity x * |x| ^ r) =
      (Metric.closedBall (0 : ℝ) 1)ᶜ.indicator fun x ↦ 3 / 4 * ‖x‖ ^ (r - 5 / 2) := by
    ext x
    by_cases hx : 1 < |x|
    · rw [heavyTailDensity, Set.indicator_of_mem (Set.mem_Ioi.2 hx),
        Set.indicator_of_mem (by simpa using hx), mul_assoc, ← rpow_add (one_pos.trans hx),
        Real.norm_eq_abs]
      ring_nf
    · rw [heavyTailDensity, Set.indicator_of_notMem (by simpa using hx),
        Set.indicator_of_notMem (by simpa using hx), zero_mul]
  rw [hind, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl, IntegrableOn,
    integrable_const_mul_iff (by norm_num), ← IntegrableOn,
    TauCeti.integrableOn_norm_rpow_compl_closedBall_iff one_pos, Module.finrank_self,
    Nat.cast_one]
  constructor <;> intro h <;> linarith

/-- The moment `∫ |x| ^ r` of `heavyTail` is finite exactly for `r < 3 / 2`. -/
theorem integrable_abs_rpow_heavyTail_iff {r : ℝ} :
    Integrable (fun x : ℝ ↦ |x| ^ r) heavyTail ↔ r < 3 / 2 := by
  rw [heavyTail, integrable_withDensity_iff_integrable_smul'
    measurable_heavyTailDensity.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integrable_heavyTailDensity_mul_iff]
  simp only [ENNReal.toReal_ofReal (heavyTailDensity_nonneg _), smul_eq_mul]

instance : IsProbabilityMeasure heavyTail := by
  have hint : Integrable heavyTailDensity := by
    simpa using (integrable_heavyTailDensity_mul_iff (r := 0)).2 (by norm_num)
  have h1 : ∫ x, heavyTailDensity x = 1 := by
    simp only [heavyTailDensity]
    rw [integral_comp_abs, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
      max_eq_right zero_le_one, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  refine ⟨?_⟩
  rw [heavyTail, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall heavyTailDensity_nonneg), h1,
    ENNReal.ofReal_one]

/-- The law `heavyTail` has mean `0`. -/
theorem integral_id_heavyTail : ∫ x, x ∂heavyTail = 0 := by
  rw [heavyTail, integral_withDensity_eq_integral_toReal_smul
    measurable_heavyTailDensity.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_eq_zero_of_odd (.of_forall fun x ↦ by simp [heavyTailDensity])

/-- For independent variables with the law `heavyTail`, which are integrable with mean `0`, the
normalised sums are almost surely unbounded. -/
example (hlaw : ∀ k, HasLaw (X k) heavyTail P) (hindep : iIndepFun X P) :
    Integrable (X 0) P ∧ ∫ ω, X 0 ω ∂P = 0 ∧
      ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
        ((|(∑ k ∈ range n, X k ω) / √(2 * n * log (log n))| : ℝ) : EReal)) atTop = ⊤ := by
  refine ⟨(hlaw 0).integrable ?_, by rw [(hlaw 0).integral_eq, integral_id_heavyTail],
    ae_limsup_abs_sum_div_sqrt_two_mul_log_log_eq_top (p := 3 / 2)
      (fun k ↦ (hlaw k).identDistrib (hlaw 0)) hindep (by norm_num) (by norm_num) fun h ↦ ?_⟩
  · refine (integrable_norm_iff aestronglyMeasurable_id).1 ?_
    simpa using (integrable_abs_rpow_heavyTail_iff (r := 1)).2 (by norm_num)
  · have hint := ((hlaw 0).identDistrib HasLaw.id).comp
      (by fun_prop : Measurable fun x : ℝ ↦ |x| ^ (3 / 2 : ℝ)) |>.integrable_iff.1 h
    exact lt_irrefl _ (integrable_abs_rpow_heavyTail_iff.1 hint)

end TauCeti.Examples.LawOfTheIteratedLogarithm
