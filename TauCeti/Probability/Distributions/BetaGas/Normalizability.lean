/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Probability.Distributions.BetaGas.Basic
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.MeasureTheory.Integral.Asymptotics

/-!
# Normalizability of the finite beta gas

For a lower semicontinuous potential, `0 < β ≤ β'`, and `1 < β'`, the weight is integrable if
`2 * β' / β < liminf_{|x| → ∞} V x / log |x|`, where the liminf is in the extended reals.
The Vandermonde product contributes a coordinate power `β * (n - 1)`; the growth assumption
dominates it by a power with exponent below `-1` for every positive `n`. The empty configuration
at `n = 0` is handled separately. The partition function is then positive and the beta-gas
measure is a probability. The Gaussian case is a specialization.
For a fixed `n`, a separate result requires only the corresponding exponent to be below `-1`,
allowing weaker growth than the uniform-in-size condition.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.1, (2.6.1)–(2.6.2). Their potential `V_AGZ` is `β V / 2`
  in our convention; their threshold `β'` therefore becomes `2 * β' / β`.
-/

public section
noncomputable section

open MeasureTheory Real Set

namespace TauCeti.Probability

/-- The Vandermonde factor `∏_{k<l} |x k - x l| ^ b` is at most its factor at one pair `i < j` times
the exponential of a multiple of `∑ k, |x k|`. -/
theorem prod_prod_abs_sub_rpow_le_mul_exp {M : ℕ} {b : ℝ} (hb : 0 ≤ b) {i j : Fin M} (hij : i < j)
    (x : Fin M → ℝ) :
    ∏ k, ∏ l ∈ Finset.Ioi k, |x k - x l| ^ b ≤
      |x i - x j| ^ b * Real.exp (b * (M * M) * ∑ k, |x k|) := by
  have hle (k l : Fin M) (hkl : k ≠ l) : |x k - x l| ^ b ≤ Real.exp (b * ∑ k, |x k|) := by
    rw [mul_comm, Real.exp_mul]
    gcongr
    calc |x k - x l| ≤ |x k| + |x l| := abs_sub _ _
      _ = ∑ a ∈ {k, l}, |x a| := by rw [Finset.sum_pair hkl]
      _ ≤ ∑ a, |x a| := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hmem : (⟨i, j⟩ : Σ _ : Fin M, Fin M) ∈ Finset.univ.sigma fun k ↦ Finset.Ioi k := by
    simp [hij]
  rw [Finset.prod_sigma' _ _ fun k l ↦ |x k - x l| ^ b, ← Finset.mul_prod_erase _ _ hmem]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∏ _a ∈ (Finset.univ.sigma fun k : Fin M ↦ Finset.Ioi k).erase ⟨i, j⟩,
        Real.exp (b * ∑ k, |x k|) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a ha ↦ hle _ _
          (Finset.mem_Ioi.1 (Finset.mem_sigma.1 (Finset.mem_of_mem_erase ha)).2).ne
    _ ≤ Real.exp (b * ∑ k, |x k|) ^ (M * M) := by
        rw [Finset.prod_const]
        have hs := Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ abs_nonneg (x k))
        refine pow_le_pow_right₀ (Real.one_le_exp (mul_nonneg hb hs)) ?_
        simpa using Finset.card_le_univ
          ((Finset.univ.sigma fun k : Fin M ↦ Finset.Ioi k).erase ⟨i, j⟩)
    _ = _ := by
        rw [← Real.exp_natCast_mul]
        push_cast
        ring_nf

/-- Bound the Vandermonde interaction by a product of one-coordinate powers. -/
theorem prod_abs_sub_rpow_le_coord_prod (n : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (x : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β) ≤
      ∏ i : Fin n, (1 + |x i|) ^ (β * ((n - 1 : ℕ) : ℝ)) := by
  classical
  let f : Fin n → ℝ := fun i => 1 + |x i|
  have hdiff (i j : Fin n) : |x i - x j| ≤ f i * f j := by
    dsimp [f]
    have h := abs_sub_le (x i) 0 (x j)
    simp only [sub_zero, zero_sub, abs_neg] at h
    nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
  calc
    _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (f i ^ β * f j ^ β) := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      intro i _
      apply Finset.prod_le_prod₀
      · intro j _
        positivity
      intro j _
      calc
        |x i - x j| ^ β ≤ (f i * f j) ^ β :=
          Real.rpow_le_rpow (abs_nonneg _) (hdiff i j) hβ
        _ = f i ^ β * f j ^ β :=
          Real.mul_rpow (by positivity) (by positivity)
    _ = ∏ i : Fin n, (f i ^ β) ^ (n - 1) := by
      rw [Finset.prod_prod_Ioi_mul, Fintype.card_fin, ← Finset.prod_pow]
    _ = ∏ i : Fin n, f i ^ (β * ((n - 1 : ℕ) : ℝ)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]

/-- Bound the beta-gas weight by a product of one-coordinate functions. -/
theorem betaGasWeight_le_coord_prod (n : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (V : ℝ → ℝ)
    (x : Fin n → ℝ) :
    betaGasWeight n β V x ≤
      ∏ i : Fin n, ((1 + |x i|) ^ (β * ((n - 1 : ℕ) : ℝ)) *
        exp (-(β * (n : ℝ) / 2) * V (x i))) := by
  classical
  let a : ℝ := β * (n : ℝ) / 2
  let p : ℝ := β * ((n - 1 : ℕ) : ℝ)
  have hvander : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β) ≤
      ∏ i : Fin n, (1 + |x i|) ^ p :=
    prod_abs_sub_rpow_le_coord_prod n hβ x
  have hexp : exp (-(β * (n : ℝ) / 2) * ∑ i : Fin n, V (x i)) =
      ∏ i : Fin n, exp (-a * V (x i)) := by
    have hdistrib : -(β * (n : ℝ) / 2) * ∑ i : Fin n, V (x i) =
        ∑ i : Fin n, (-a * V (x i)) := by simp [a, Finset.mul_sum]
    rw [hdistrib]
    exact Real.exp_sum _ _
  rw [betaGasWeight_def, hexp]
  calc
    _ ≤ (∏ i : Fin n, exp (-a * V (x i))) *
        (∏ i : Fin n, (1 + |x i|) ^ p) :=
      mul_le_mul_of_nonneg_left hvander (by positivity)
    _ = ∏ i : Fin n, ((1 + |x i|) ^ p * exp (-a * V (x i))) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      ring

/-- A measurable potential with a locally integrable coordinate majorant has an integrable
beta-gas weight when logarithmic growth makes the majorant's exponent smaller than `-1`. -/
theorem integrable_betaGasWeight_of_exponent_lt_neg_one_of_eventually_le_div_log
    (n : ℕ) {β c : ℝ} (hβ : 0 ≤ β)
    {V : ℝ → ℝ} (hV : Measurable V)
    (hloc : LocallyIntegrable (fun x : ℝ =>
      (1 + |x|) ^ (β * ((n - 1 : ℕ) : ℝ)) * exp (-(β * (n : ℝ) / 2) * V x)) volume)
    (hq : β * ((n - 1 : ℕ) : ℝ) - (β * (n : ℝ) / 2) * c < -1)
    (hRatio : ∀ᶠ x in Filter.comap (fun x : ℝ => |x|) Filter.atTop,
      c ≤ V x / log |x|) :
    Integrable (betaGasWeight n β V)
      (volume : Measure (Fin n → ℝ)) := by
  classical
  let a : ℝ := β * (n : ℝ) / 2
  let p : ℝ := β * ((n - 1 : ℕ) : ℝ)
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hGrowth := TauCeti.eventually_mul_log_abs_le_of_eventually_le_div_log
    Filter.tendsto_comap hRatio
  have hmajor : Integrable
      (fun x : Fin n → ℝ =>
        ∏ i, ((1 + |x i|) ^ p * exp (-a * V (x i))))
      (volume : Measure (Fin n → ℝ)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun _ =>
      integrable_one_add_abs_rpow_mul_exp_neg_of_log_growth
        ha hq hloc hGrowth
  apply Integrable.mono' hmajor
    ((measurable_betaGasWeight n β hV).aestronglyMeasurable)
  filter_upwards with x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (betaGasWeight_nonneg n β V x),
    abs_of_nonneg (by positivity :
      0 ≤ ∏ i : Fin n, ((1 + |x i|) ^ p * exp (-a * V (x i))))] using
    betaGasWeight_le_coord_prod n hβ V x

/-- For a lower semicontinuous potential and `0 < β ≤ β'` with `1 < β'`, the beta-gas weight is
integrable if eventually as `|x| → ∞`, `2 * β' / β ≤ V x / log |x|`. -/
theorem integrable_betaGasWeight_of_eventually_le_div_log (n : ℕ) {β β' : ℝ}
    (hβ : 0 < β)
    (hβ' : 1 < β') (hββ' : β ≤ β') {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    (hRatio : ∀ᶠ x in Filter.comap (fun x : ℝ => |x|) Filter.atTop,
      2 * β' / β ≤ V x / log |x|) :
    Integrable (betaGasWeight n β V)
      (volume : Measure (Fin n → ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnle : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    -- on a compact set `V` is bounded below, so the majorant is dominated by a continuous function
    have hcoord : LocallyIntegrable (fun x : ℝ =>
        (1 + |x|) ^ (β * ((n - 1 : ℕ) : ℝ)) *
          exp (-(β * (n : ℝ) / 2) * V x)) := by
      refine locallyIntegrable_iff.2 fun K hK ↦ ?_
      obtain ⟨m, hm⟩ := (hV.lowerSemicontinuousOn K).bddBelow_of_isCompact hK
      have hg : Continuous (fun x : ℝ =>
          (1 + |x|) ^ (β * ((n - 1 : ℕ) : ℝ)) * exp (-(β * (n : ℝ) / 2) * m)) :=
        ((continuous_const.add continuous_abs).rpow_const
          fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |x|).ne').mul continuous_const
      refine (hg.continuousOn.integrableOn_compact hK).mono' ?_
        (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
      · exact (Measurable.mul (by fun_prop)
          (measurable_exp.comp (hV.measurable.const_mul _))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonpos_left
          (hm ⟨x, hx, rfl⟩) (neg_nonpos.2 (by positivity)))) (by positivity)
    apply integrable_betaGasWeight_of_exponent_lt_neg_one_of_eventually_le_div_log n
      hβ.le hV.measurable hcoord _ hRatio
    have hq : β * ((n - 1 : ℕ) : ℝ) -
        (β * (n : ℝ) / 2) * (2 * β' / β) < -1 := by
      have hncast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hnle).symm
      have hformula : β * ((n - 1 : ℕ) : ℝ) -
          (β * (n : ℝ) / 2) * (2 * β' / β) =
          -β' + ((n - 1 : ℕ) : ℝ) * (β - β') := by
        rw [hncast]
        field_simp [hβ.ne']
        ring
      rw [hformula]
      have hdiff : β - β' ≤ 0 := sub_nonpos.mpr hββ'
      have hmul : ((n - 1 : ℕ) : ℝ) * (β - β') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
      linarith
    exact hq

/-- For positive inverse temperature the quadratic beta-gas weight is integrable at every size. -/
theorem integrable_betaGasWeight_quadratic (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    Integrable (betaGasWeight n β (fun t => t ^ 2 / 2))
      (volume : Measure (Fin n → ℝ)) := by
  let β' : ℝ := max β 2
  have hβ' : 1 < β' := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hββ' : β ≤ β' := le_max_left _ _
  have hlimit : Filter.Tendsto (fun x : ℝ => (x ^ 2 / 2) / log |x|)
      (Filter.comap (fun x : ℝ => |x|) Filter.atTop) Filter.atTop := by
    convert TauCeti.Real.tendsto_const_mul_abs_rpow_div_log_abs_atTop
      (c := 1 / 2) (r := 2) (by norm_num) (by norm_num) using 1
    funext x
    simp only [Real.rpow_two, sq_abs]
    ring
  apply integrable_betaGasWeight_of_eventually_le_div_log n hβ hβ' hββ'
    (by fun_prop : Continuous fun t : ℝ => t ^ 2 / 2).lowerSemicontinuous
  filter_upwards [hlimit.eventually_gt_atTop (2 * β' / β)] with x hx
  exact hx.le

/-- For a lower semicontinuous potential and `0 < β ≤ β'` with `1 < β'`, the beta-gas weight is
integrable if the liminf of `V x / log |x|` as `|x| → ∞` exceeds `2 * β' / β`.
The liminf is taken in the extended reals. -/
theorem integrable_betaGasWeight_of_lt_liminf_div_log (n : ℕ) {β β' : ℝ} (hβ : 0 < β)
    (hβ' : 1 < β') (hββ' : β ≤ β') {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    (hliminf :
      ((2 * β' / β : ℝ) : EReal) <
        Filter.liminf (fun x : ℝ => ((V x / log |x| : ℝ) : EReal))
          (Filter.comap (fun x : ℝ => |x|) Filter.atTop)) :
    Integrable (betaGasWeight n β V)
      (volume : Measure (Fin n → ℝ)) := by
  have hratioE : ∀ᶠ x in Filter.comap (fun x : ℝ => |x|) Filter.atTop,
      ((2 * β' / β : ℝ) : EReal) < ((V x / log |x| : ℝ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf hliminf
  have hRatio : ∀ᶠ x in Filter.comap (fun x : ℝ => |x|) Filter.atTop,
      2 * β' / β ≤ V x / log |x| := by
    filter_upwards [hratioE] with x hx
    exact (EReal.coe_lt_coe_iff.mp hx).le
  exact integrable_betaGasWeight_of_eventually_le_div_log n hβ hβ' hββ' hV hRatio

/-- For `0 < β ≤ β'`, `1 < β'`, and lower semicontinuous `V` with
`2 * β' / β < liminf_{|x| → ∞} V x / log |x|`, the partition function is positive. -/
theorem betaGasPartitionFunction_pos_of_lt_liminf_div_log (n : ℕ) {β β' : ℝ} (hβ : 0 < β)
    (hβ' : 1 < β') (hββ' : β ≤ β') {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    (hliminf :
      ((2 * β' / β : ℝ) : EReal) <
        Filter.liminf (fun x : ℝ => ((V x / log |x| : ℝ) : EReal))
          (Filter.comap (fun x : ℝ => |x|) Filter.atTop)) :
    0 < betaGasPartitionFunction n β V := by
  exact betaGasPartitionFunction_pos_of_integrable n β V
    (integrable_betaGasWeight_of_lt_liminf_div_log n hβ hβ' hββ' hV hliminf)

/-- The general-potential beta-gas measure is a probability under the logarithmic-growth
condition. -/
theorem isProbabilityMeasure_betaGasMeasure_of_lt_liminf_div_log (n : ℕ) {β β' : ℝ} (hβ : 0 < β)
    (hβ' : 1 < β') (hββ' : β ≤ β') {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    (hliminf :
      ((2 * β' / β : ℝ) : EReal) <
        Filter.liminf (fun x : ℝ => ((V x / log |x| : ℝ) : EReal))
          (Filter.comap (fun x : ℝ => |x|) Filter.atTop)) :
    IsProbabilityMeasure (betaGasMeasure n β V) :=
  isProbabilityMeasure_betaGasMeasure n β V
    (integrable_betaGasWeight_of_lt_liminf_div_log n hβ hβ' hββ' hV hliminf)

end TauCeti.Probability
