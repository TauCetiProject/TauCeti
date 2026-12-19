/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.ControlVariates.Regression
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A bounded control and response with a nonintegrable regression estimate

A rare observation can determine the entire fitted line. On a sample consisting of a
single point with control value 4⁻⁽ᵏ⁺¹⁾ and response ±1 followed by zeros, the fitted
estimate is the population control mean times ±4^(k + 1). The event probability decreases
only as 2⁻ᵏ for each fixed sample size. Both tails therefore have infinite first moment,
even though the usual central limit theorem holds with positive limiting variance.
-/

namespace TauCeti.Examples

open MeasureTheory ProbabilityTheory Filter Real TauCeti.Probability
open scoped ENNReal Topology

namespace RareControl

private abbrev Atom := ℕ × Bool

private noncomputable def target : Measure Atom :=
  Measure.sum fun j : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (j + 2)) •
    (Measure.dirac (j, false) + Measure.dirac (j, true))

private noncomputable def control (a : Atom) : ℝ :=
  if a.1 = 0 then 1 else if a.1 = 1 then 0 else (4 : ℝ)⁻¹ ^ (a.1 - 1)

private def response (a : Atom) : ℝ :=
  if a.1 < 2 then 0 else if a.2 then 1 else -1

private theorem atom_mass (j : ℕ) (b : Bool) :
    target {(j, b)} = (2 : ℝ≥0∞)⁻¹ ^ (j + 2) := by
  rw [target, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single j]
  · cases b <;> simp
  · intro i hi
    simp [hi]

private instance : IsProbabilityMeasure target := by
  constructor
  rw [target, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, add_apply, measure_univ, smul_eq_mul, pow_add]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
    one_add_one_eq_two, sq]
  calc
    _ = ((2 : ℝ≥0∞) * 2⁻¹) * (2 * 2⁻¹) := by ac_rfl
    _ = 1 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

private theorem bounded_input (a : Atom) : ‖control a‖ ≤ 1 ∧ ‖response a‖ ≤ 1 := by
  constructor
  · unfold control
    split_ifs
    · simp
    · simp
    · rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  · unfold response
    split_ifs <;> simp

private theorem response_L2 : MemLp response 2 target :=
  memLp_of_bounded (ae_of_all _ fun a ↦ abs_le.mp (bounded_input a).2)
    (measurable_of_countable _).aestronglyMeasurable 2

private theorem control_L2 : MemLp control 2 target :=
  memLp_of_bounded (ae_of_all _ fun a ↦ abs_le.mp (bounded_input a).1)
    (measurable_of_countable _).aestronglyMeasurable 2

private theorem control_mean_pos : 0 < ∫ x, control x ∂target := by
  have hn : ∀ a, 0 ≤ control a := by
    intro a
    unfold control
    split_ifs <;> positivity
  rw [integral_pos_iff_support_of_nonneg hn (control_L2.integrable (by norm_num))]
  have hs : {(0, false)} ⊆ Function.support control := by
    simp [Function.mem_support, control]
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [atom_mass]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp)))

variable {Ω : Type*} {X : ℕ → Ω → Atom} {n : ℕ} {ω : Ω}

private def pattern (k : ℕ) (s : Bool) (i : ℕ) : Atom :=
  if i = 0 then (k + 2, s) else (1, false)

private theorem average_pattern {g : Atom → ℝ} (hg : g (1, false) = 0)
    {k : ℕ} {s : Bool} (hw : ∀ i < n + 1, X i ω = pattern k s i) :
    prefixAverage (fun i ↦ g ∘ X i) (n + 1) ω = g (k + 2, s) / (n + 1 : ℕ) := by
  rw [prefixAverage_apply, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Fin.sum_univ_succ]
  have hzero (i : Fin n) : (g ∘ X (i.succ : ℕ)) ω = 0 := by
    rw [Function.comp_apply, hw _ i.succ.isLt]
    simp [pattern, hg]
  simp only [hzero, Finset.sum_const_zero, add_zero, Fin.val_zero, Function.comp_apply,
    hw 0 (Nat.zero_lt_succ n), pattern, ite_true]

private theorem fit_algebra (v t u m : ℝ) (ht : 0 < t) (hm : 1 < m) :
    v / m - ((v * t⁻¹ / m - v / m * (t⁻¹ / m)) /
      ((t⁻¹) ^ 2 / m - (t⁻¹ / m) ^ 2)) * (t⁻¹ / m - u) = v * t * u := by
  have hm' : 0 < m := by linarith
  have hden : 0 < (t⁻¹) ^ 2 / m - (t⁻¹ / m) ^ 2 := by
    field_simp
    linarith
  have hs : (v * t⁻¹ / m - v / m * (t⁻¹ / m)) /
      ((t⁻¹) ^ 2 / m - (t⁻¹ / m) ^ 2) = v * t := by
    rw [div_eq_iff hden.ne']
    field_simp
  rw [hs]
  field_simp
  ring

private theorem fitted_on_pattern {k : ℕ} {s : Bool} (hn : 0 < n)
    (hw : ∀ i < n + 1, X i ω = pattern k s i) :
    regressionEstimator target response control X (n + 1) ω =
      (if s then 1 else -1) * 4 ^ (k + 1) * (∫ x, control x ∂target) := by
  have hh := average_pattern (g := control) (by simp [control]) hw
  have hy := average_pattern (g := response) (by simp [response]) hw
  have hprod := average_pattern (g := fun a ↦ response a * control a)
    (by simp [control]) hw
  have hsq := average_pattern (g := fun a ↦ control a ^ 2)
    (by simp [control]) hw
  rw [regressionEstimator_def target response control X (n + 1) ω,
    cvCoeffHat_def response control X (n + 1) ω, hh, hy, hprod, hsq]
  have hv : control (k + 2, s) = ((4 : ℝ) ^ (k + 1))⁻¹ := by simp [control, inv_pow]
  have hy' : response (k + 2, s) = if s then 1 else -1 := by simp [response]
  rw [hv, hy']
  exact fit_algebra _ _ _ _ (by positivity) (by exact_mod_cast Nat.succ_lt_succ hn)

variable [MeasurableSpace Ω] {P : Measure Ω}

private def event (X : ℕ → Ω → Atom) (n k : ℕ) (s : Bool) : Set Ω :=
  ⋂ i ∈ Finset.range (n + 1), X i ⁻¹' {pattern k s i}

private theorem event_mass (hX : ∀ i, HasLaw (X i) target P) (hind : iIndepFun X P)
    (n k : ℕ) (s : Bool) :
    P.real (event X n k s) = (2 : ℝ)⁻¹ ^ (k + 4) * ((2 : ℝ)⁻¹ ^ 3) ^ n := by
  have he (i : ℕ) : P (X i ⁻¹' {pattern k s i}) = target {pattern k s i} := by
    rw [← (hX i).map_eq, Measure.map_apply_of_aemeasurable (hX i).aemeasurable
      (measurableSet_singleton _)]
  rw [measureReal_def, event, hind.measure_inter_preimage_eq_mul
    (Finset.range (n + 1)) (fun i _ ↦ measurableSet_singleton (pattern k s i))]
  simp only [he]
  simp only [Finset.prod_range_succ', pattern, Nat.succ_ne_zero, ite_false, ite_true,
    Finset.prod_const, Finset.card_range, atom_mass, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private theorem nonintegrable_side (hX : ∀ i, HasLaw (X i) target P) (hind : iIndepFun X P)
    (hn : 0 < n) (s : Bool) :
    ¬ Integrable (fun ω ↦ max ((if s then (1 : ℝ) else -1) *
      regressionEstimator target response control X (n + 1) ω) 0) P := by
  let Z := fun ω ↦ max ((if s then (1 : ℝ) else -1) *
    regressionEstimator target response control X (n + 1) ω) 0
  let θ := ∫ x, control x ∂target
  have ht : 0 < θ := control_mean_pos
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure_iff.mpr inferInstance
  intro hi
  have bound (k : ℕ) : 4 ^ (k + 1) * θ * P.real (event X n k s) ≤ ∫ x, Z x ∂P := by
    have hs : event X n k s ⊆ {ω | 4 ^ (k + 1) * θ ≤ Z ω} := by
      intro ω hw
      have hh (i : ℕ) (hl : i < n + 1) : X i ω = pattern k s i :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hw i) (Finset.mem_range.mpr hl)
      rw [Set.mem_ofPred_eq]
      unfold Z
      apply le_max_of_le_left
      rw [fitted_on_pattern hn hh]
      cases s <;> simp [θ]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity)).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ le_max_right _ _) hi _)
  let c := θ / 4 * ((2 : ℝ)⁻¹ ^ 3) ^ n
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∫ x, Z x ∂P) / c) (by norm_num : (1 : ℝ) < 2)
  apply (not_lt_of_ge (bound k))
  rw [event_mass hX hind]
  have hid : (4 : ℝ) ^ (k + 1) * θ * (2⁻¹ ^ (k + 4) * (2⁻¹ ^ 3) ^ n) = 2 ^ k * c := by
    have hfour : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
      rw [← mul_pow]
      norm_num
    simp only [c, pow_add, hfour, inv_pow]
    field_simp
    ring
  rw [hid]
  exact (div_lt_iff₀ hc).mp hk

private theorem nonintegrable_estimator (hX : ∀ i, HasLaw (X i) target P)
    (hind : iIndepFun X P) (hn : 0 < n) :
    ¬ Integrable (regressionEstimator target response control X (n + 1)) P := by
  intro hi
  apply nonintegrable_side hX hind hn true
  simp only [ite_true, one_mul]
  exact hi.sup (integrable_zero Ω ℝ P)

private theorem integral_pairs {g : Atom → ℝ} (hg : Integrable g target) :
    (∫ x, g x ∂target) =
      ∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 2)) * (g (j, false) + g (j, true)) := by
  rw [target] at hg ⊢
  rw [integral_sum_measure hg]
  apply tsum_congr
  intro j
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by finiteness))
    (integrable_dirac (by finiteness))]
  simp

private theorem response_mean : (∫ x, response x ∂target) = 0 := by
  rw [integral_pairs (response_L2.integrable (by norm_num))]
  refine Eq.trans (b := ∑' _ : ℕ, (0 : ℝ)) ?_ (by simp)
  apply tsum_congr
  intro j
  by_cases hj : j < 2 <;> simp [response, hj]

private theorem response_cov : covariance response control target = 0 := by
  rw [covariance_eq_sub response_L2 control_L2, response_mean, zero_mul, sub_zero,
    integral_pairs (response_L2.integrable_mul control_L2)]
  refine Eq.trans (b := ∑' _ : ℕ, (0 : ℝ)) ?_ (by simp)
  apply tsum_congr
  intro j
  by_cases hj : j < 2 <;> simp [response, hj, control]
  split_ifs <;> simp

private theorem response_variance : variance response target = 1 / 4 := by
  rw [variance_eq_sub response_L2, response_mean, zero_pow (by decide : 2 ≠ 0), sub_zero]
  simp only [Pi.pow_apply]
  rw [integral_pairs response_L2.integrable_sq]
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 2]
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)).mul_right (1 / 8)
  convert hs using 1
  · funext j
    simp [response, pow_add]
    ring
  · norm_num [Finset.sum_range_succ, response]

private theorem gaussian_limit [IsProbabilityMeasure P] (hX : ∀ i, HasLaw (X i) target P)
    (hind : iIndepFun X P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * regressionEstimator target response control X n ω)
      atTop id (fun _ ↦ P) (gaussianReal 0 (1 / 4)) := by
  have ht := tendstoInDistribution_regressionEstimator response_L2 control_L2 hX hind
  rw [response_variance, response_cov] at ht
  have hv : ((1 : ℝ) / 4).toNNReal = 1 / 4 := by
    apply NNReal.eq
    norm_num [Real.toNNReal_of_nonneg]
  simpa only [response_mean, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div, hv] using ht

end RareControl
open RareControl

/-- Bounded observations can yield a regression estimator with neither a positive nor
a negative first moment at any sample size of at least two, even with a nondegenerate
Gaussian limit for the normalized errors. The samples are the coordinates of the
infinite product with common law `Q`. -/
public theorem exists_bounded_regressionEstimator_not_integrable :
    ∃ (Q : Measure (ℕ × Bool)) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      ∃ f h : ℕ × Bool → ℝ, (∀ a, ‖h a‖ ≤ 1 ∧ ‖f a‖ ≤ 1) ∧ (∫ x, f x ∂Q) = 0 ∧
        let P := Measure.infinitePi (fun _ : ℕ ↦ Q)
        let X := fun (i : ℕ) (ω : ℕ → ℕ × Bool) ↦ ω i
        (∀ n : ℕ, 0 < n → ¬ Integrable (regressionEstimator Q f h X (n + 1)) P) ∧
        (∀ n : ℕ, 0 < n → ∀ s : Bool, ¬ Integrable (fun ω ↦
          max ((if s then (1 : ℝ) else -1) * regressionEstimator Q f h X (n + 1) ω) 0) P) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √n * regressionEstimator Q f h X n ω)
          atTop id (fun _ ↦ P) (gaussianReal 0 (1 / 4)) := by
  let μ := fun _ : ℕ ↦ target
  let X := fun (i : ℕ) (ω : ℕ → Atom) ↦ ω i
  have hX (i : ℕ) : HasLaw (X i) target (Measure.infinitePi μ) :=
    (measurePreserving_eval_infinitePi μ i).hasLaw
  have hind : iIndepFun X (Measure.infinitePi μ) := by
    unfold X
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
    congr
    funext i
    exact ((measurePreserving_eval_infinitePi μ i).map_eq).symm
  exact ⟨target, inferInstance, response, control, bounded_input, response_mean,
    fun _ ↦ nonintegrable_estimator hX hind, fun _ ↦ nonintegrable_side hX hind,
    gaussian_limit hX hind⟩

end TauCeti.Examples
