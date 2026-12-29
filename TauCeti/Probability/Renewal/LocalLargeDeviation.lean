/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.LocalLimit.UniformBound
import TauCeti.Probability.Moments.FukNagaev
import TauCeti.Probability.Renewal.StableLimit

/-!
# The local large deviation bound for sums with infinite mean

Let `F` be a probability measure on `ℝ≥0` whose tail `F((x, ∞))` is regularly varying with index
`-α`, `0 < α < 1`, let `S n` be the sum of `n` independent variables with law `F`, and let `a` be a
*quantile norming*, that is `n F((a n, ∞)) → 1`. Then `S n` is of the order of `a n`. For `x` much
larger than `a n` the event `S n ≥ x` is mostly due to a single large summand, and has probability
of the order `n F((x, ∞))`. This file proves the local form of that upper bound, due to Caravenna
and Doney: for some `C` and all `n`, `x > 0` and `h ≥ 0`,

`a n P(S n ∈ [x, x + h]) ≤ C (1 + h) n F((x, ∞))`.

No assumption is made on the local behaviour of `F`, which may be lattice or have atoms. When
`α > 1/2`, summing over `n` shows that the indices `n` for which `a n` is small compared with `x`
contribute little to the renewal mass `∑ n, P(S n ∈ [x, x + h])`, on the scale `1 / (x F((x, ∞)))`.
This is the estimate that turns a local limit theorem into a strong renewal theorem; for `α ≤ 1/2`
it can fail.

## Main results

* `ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_sum_range_mem_Icc_le_rpow`: the bound
  `C (1 + h) (n F((x, ∞)))^{1 / (2 γ)}` for `|a n| P(S n ∈ [x, x + h], max X i ≤ γ x)`.
* `ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_sum_range_mem_Icc_le_tailFn`: the local
  large deviation bound for independent identically distributed variables.
* `MeasureTheory.Measure.exists_abs_mul_measureReal_convolutionPower_Icc_le`: the same bound for
  the convolution powers of `F`.
* `MeasureTheory.Measure.exists_eventually_sum_convolutionPower_Icc_le_rpow`,
  `MeasureTheory.Measure.exists_sum_convolutionPower_Icc_le`: for `α > 1/2`, the indices
  `n ≤ 1 / F((δ x, ∞))` contribute at most `C (1 + h) δ ^ (2 α - 1)` to
  `x F((x, ∞)) ∑ n, F^{∗n}([x, x + h])`, for all large `x`.

## Implementation notes

The factor `1 + h` makes the constants independent of the length `h` of the window. The bounds are
stated for `|a n|`, so that nothing is assumed of the finitely many `a n` that may fail to be
positive.

By the stable limit theorem and the uniform bound in a domain of attraction, a window of length `h`
has mass at most `C (1 + h) / a m` under the law of a sum of `m` variables. If no summand exceeds
`γ x`, one of the two halves of the sum is at least `x / 2`, which the Fuk–Nagaev inequality makes
unlikely, and the other half has to fall into a window. If the summand `X i` exceeds `x / 2`, the
sum of the others has to fall into a window. In both cases the two conditions concern disjoint
blocks of variables, so their probabilities multiply.

The sum over the small indices is then at most a multiple of `F((x, ∞)) ∑ n / a n`, and
Karamata's theorem for the sequence `n / a n`, of index `1 - 1 / α > -1`, gives its order.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, Theorem 1.1, §3 and §4.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ≥0} {α : ℝ} {a : ℕ → ℝ}

/-! ### Windows of sums over disjoint blocks -/

/-- Let `s` and `t` be disjoint blocks of independent variables. If `c ≥ 0` times the mass of every
window of length `h` under the law of the sum over `t` is at most `Q`, then `c` times the
probability that the sum over `s ∪ t` lies in a given window of length `h`, jointly with an event
`E` of the block `s`, is at most `Q * P E`. -/
private theorem mul_measureReal_sum_union_mem_Icc_le (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {s t : Finset ℕ} (hst : Disjoint s t)
    {E : Set (s → ℝ≥0)} (hE : MeasurableSet E) {c Q h : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ y, c * P.real {ω | ∑ i ∈ t, (X i ω : ℝ) ∈ Icc y (y + h)} ≤ Q) (x : ℝ) :
    c * P.real {ω | ∑ i ∈ s ∪ t, (X i ω : ℝ) ∈ Icc x (x + h) ∧ (fun i : s ↦ X i ω) ∈ E} ≤
      Q * P.real {ω | (fun i : s ↦ X i ω) ∈ E} := by
  have := hindep.isProbabilityMeasure
  have hQ0 : 0 ≤ Q := (mul_nonneg hc measureReal_nonneg).trans (hQ 0)
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_mul]
    positivity
  have hY : AEMeasurable (fun ω (i : s) ↦ X i ω) P := aemeasurable_pi_iff.2 fun i ↦ hX i
  have hZ : AEMeasurable (fun ω (i : t) ↦ X i ω) P := aemeasurable_pi_iff.2 fun i ↦ hX i
  let S : Set ((s → ℝ≥0) × (t → ℝ≥0)) :=
    {p | ∑ i, (p.1 i : ℝ) + ∑ i, (p.2 i : ℝ) ∈ Icc x (x + h)}
  have hS : MeasurableSet S := measurableSet_preimage (by fun_prop) measurableSet_Icc
  have key := (hindep.indepFun_finset₀ s t hst hX).setLIntegral_comp_le_mul_lintegral hY hZ hS
    (f := E.indicator 1) (measurable_one.indicator hE) (b := ENNReal.ofReal (Q / c))
    (.of_forall fun y ↦ ?_)
  · have hEP : NullMeasurableSet {ω | (fun i : s ↦ X i ω) ∈ E} P := hY.nullMeasurable hE
    have hcomp : (fun ω ↦ E.indicator (1 : (s → ℝ≥0) → ℝ≥0∞) fun i : s ↦ X i ω) =
        {ω | (fun i : s ↦ X i ω) ∈ E}.indicator 1 := rfl
    have hEr (A : Set Ω) := hEP.mono_ac (Measure.absolutelyContinuous_of_le
      (Measure.restrict_le_self (μ := P) (s := A)))
    rw [hcomp, lintegral_indicator_one₀ hEP, lintegral_indicator_one₀ (hEr _),
      Measure.restrict_apply₀ (hEr _)] at key
    have hset : {ω | ∑ i ∈ s ∪ t, (X i ω : ℝ) ∈ Icc x (x + h) ∧ (fun i : s ↦ X i ω) ∈ E} =
        {ω | (fun i : s ↦ X i ω) ∈ E} ∩ (fun ω ↦ (fun i : s ↦ X i ω, fun i : t ↦ X i ω)) ⁻¹' S := by
      ext ω
      simp only [S, Finset.sum_union hst, mem_ofPred_eq, mem_inter_iff, mem_preimage,
        Finset.sum_coe_sort s fun i ↦ (X i ω : ℝ), Finset.sum_coe_sort t fun i ↦ (X i ω : ℝ),
        and_comm]
    have h := ENNReal.toReal_mono (by finiteness) key
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hset] at h
    calc _ ≤ c * (Q / c * P.real {ω | (fun i : s ↦ X i ω) ∈ E}) :=
          mul_le_mul_of_nonneg_left h hc.le
      _ = _ := by field_simp
  · rw [Measure.map_apply_of_aemeasurable hZ (measurable_prodMk_left hS)]
    refine (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)).2
      ((le_div_iff₀' hc).2 (le_of_eq_of_le ?_ (hQ (x - ∑ i, (y i : ℝ)))))
    congr 3
    ext ω
    simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc, Finset.sum_coe_sort t fun i ↦ (X i ω : ℝ)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### The uniform bound along quantile normings -/

/-- A quantile norming, made positive, is comparable to itself at indices whose ratio is bounded:
there are `b n ≥ |a n|` with `b n > 0` and `b n ≤ K b m` for `m ≤ n ≤ 2 m + 1`. -/
private theorem exists_norming_doubling {F : Measure ℝ≥0} [IsFiniteMeasure F] (hα : 0 < α)
    (hF : IsRegularlyVarying (-α) (tailFn F))
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ (∀ n, |a n| ≤ b n) ∧
      Tendsto (fun n : ℕ ↦ n * tailFn F (b n)) atTop (𝓝 1) ∧
      ∃ K > 0, ∀ m n : ℕ, m ≤ n → n ≤ 2 * m + 1 → b n ≤ K * b m := by
  have hatop := hF.tendsto_atTop_of_tendsto_mul (antitone_tailFn _) tendsto_natCast_atTop_atTop ha
  let b (n : ℕ) : ℝ := max |a n| 1
  have hpos (n : ℕ) : 0 < b n := by positivity
  have hb : Tendsto (fun n : ℕ ↦ n * tailFn F (b n)) atTop (𝓝 1) := by
    refine ha.congr' ?_
    filter_upwards [hatop.eventually_ge_atTop 1] with n hn
    simp only [b, abs_of_pos (one_pos.trans_le hn), max_eq_left hn]
  obtain ⟨C, hC0, hC⟩ := (hF.isRegularlyVarying_natCeil_of_tendsto_mul (antitone_tailFn _)
    (neg_neg_of_pos hα) one_ne_zero hb).exists_pos_forall_mem_Icc_le_mul_of_natCeil
      (fun n _ ↦ hpos n) (c := 3) one_pos
  have h0 := hpos 0
  have h1 := hpos 1
  refine ⟨b, hpos, fun n ↦ le_max_left _ _, hb, C + (b 0 + b 1) / b 0, by positivity,
    fun m n hmn hnm ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · rw [add_mul, div_mul_cancel₀ _ h0.ne']
    have : 0 < C * b 0 := by positivity
    interval_cases n <;> linarith
  · have hm' : (0 : ℝ) < m := by positivity
    refine (hC n m hm ⟨(one_le_div hm').2 (Nat.cast_le.2 hmn), (div_le_iff₀ hm').2 ?_⟩).trans ?_
    · exact_mod_cast (by omega : n ≤ 3 * m)
    · have := hpos m
      gcongr
      exact le_add_of_nonneg_right (by positivity)

/-- **The uniform bound for sums over blocks.** For a quantile norming `a`, the mass of a window
of length `h` under the law of the sum over a block `t` is at most of order `(1 + h) / |a n|`, for
every `n` with `|t| ≤ n ≤ 2 |t| + 1`. -/
private theorem exists_abs_mul_measureReal_sum_mem_Icc_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0))))
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1)) :
    ∃ C ≥ 0, ∀ (n : ℕ) (t : Finset ℕ), t.card ≤ n → n ≤ 2 * t.card + 1 → ∀ x h : ℝ, 0 ≤ h →
      |a n| * P.real {ω | ∑ i ∈ t, (X i ω : ℝ) ∈ Icc x (x + h)} ≤ C * (1 + h) := by
  have := hindep.isProbabilityMeasure
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  obtain ⟨b, hbpos, hab, hb, K, hK0, hK⟩ := exists_norming_doubling hα.1 hF ha
  have hlim := tendstoInDistribution_arrival_div hindep hid hα hF hb
  have hν : ¬ IsDegenerate (positiveStableMeasure α (Real.Gamma (1 - α))) := by
    rw [isDegenerate_iff]
    rintro ⟨c, hc⟩
    have h := support_positiveStableMeasure hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2))
    rw [hc, Measure.support_dirac, closure_singleton] at h
    have h0 : (0 : ℝ) = c := h.ge (mem_Ici.2 le_rfl)
    have h1 : (1 : ℝ) = c := h.ge (mem_Ici.2 zero_le_one)
    exact zero_ne_one (h0.trans h1.symm)
  obtain ⟨C, hC⟩ := (hindep.comp (fun _ ↦ ((↑) : ℝ≥0 → ℝ))
    fun _ ↦ measurable_coe_nnreal_real).exists_abs_mul_measureReal_Icc_le (a := b) (b := 0)
      (fun i ↦ (hid i).comp measurable_coe_nnreal_real) hν (by simpa [arrival_def] using hlim)
  have hC0 : 0 ≤ C := by simpa using (by positivity : (0 : ℝ) ≤ _).trans (hC 0 0 0 le_rfl)
  refine ⟨K * C, by positivity, fun n t htn hnt x h hh ↦ ?_⟩
  -- The law of a sum depends only on the number of its summands.
  have hlaw : P.real {ω | ∑ i ∈ t, (X i ω : ℝ) ∈ Icc x (x + h)} =
      P.real {ω | ∑ i ∈ Finset.range t.card, (X i ω : ℝ) ∈ Icc x (x + h)} := by
    have hX (i : ℕ) : HasLaw (X i) (P.map (X 0)) P := ⟨(hid i).aemeasurable_fst, (hid i).map_eq⟩
    have hs : MeasurableSet {u : ℝ≥0 | (u : ℝ) ∈ Icc x (x + h)} :=
      measurable_coe_nnreal_real measurableSet_Icc
    have h1 := (hindep.hasLaw_finset_sum_convolutionPower hX t).measureReal_eq hs
    have h2 := (hindep.hasLaw_finset_sum_convolutionPower hX
      (Finset.range t.card)).measureReal_eq hs
    rw [Finset.card_range] at h2
    simpa [preimage_ofPred_eq] using h1.trans h2.symm
  rw [hlaw]
  calc |a n| * P.real {ω | ∑ i ∈ Finset.range t.card, (X i ω : ℝ) ∈ Icc x (x + h)}
      ≤ K * b t.card * P.real {ω | ∑ i ∈ Finset.range t.card, (X i ω : ℝ) ∈ Icc x (x + h)} := by
        gcongr
        exact (hab n).trans (hK _ _ htn hnt)
    _ = K * (|b t.card| *
          P.real {ω | ∑ i ∈ Finset.range t.card, (X i ω : ℝ) ∈ Icc x (x + h)}) := by
        rw [abs_of_pos (hbpos _), mul_assoc]
    _ ≤ K * C * (1 + h) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC t.card x h hh) hK0.le

/-! ### Sums without a large summand -/

/-- The event that a sum of coordinates is at least `u` while each of its terms is at most `v` is
measurable. -/
private theorem measurableSet_le_sum_and_forall_le {ι : Type*} (s : Finset ι) (u v : ℝ) :
    MeasurableSet {w : ι → ℝ≥0 | u ≤ ∑ i ∈ s, (w i : ℝ) ∧ ∀ i ∈ s, (w i : ℝ) ≤ v} := by
  have hm (i : ι) : Measurable fun w : ι → ℝ≥0 ↦ (w i : ℝ) :=
    (measurable_pi_apply i).coe_nnreal_real
  simp only [ofPred_and, ofPred_forall]
  exact (measurableSet_le measurable_const (Finset.measurable_fun_sum s fun i _ ↦ hm i)).inter
    (s.measurableSet_biInter fun i _ ↦ measurableSet_le (hm i) measurable_const)

/-- The Fuk–Nagaev bound at half the level, for a block of consecutive variables. -/
private theorem exists_measureReal_sum_Ico_ge_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α < 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0)))) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K ≥ 0, ∀ (l m n : ℕ), m ≤ l + n → ∀ x : ℝ, 0 < x →
      P.real {ω | x / 2 ≤ ∑ i ∈ Finset.Ico l m, (X i ω : ℝ) ∧
        ∀ i ∈ Finset.Ico l m, (X i ω : ℝ) ≤ γ * x} ≤
        K * (n * tailFn (P.map (X 0)) x) ^ (2 * γ)⁻¹ := by
  have := hindep.isProbabilityMeasure
  obtain ⟨K, hK0, hK⟩ := hindep.exists_measureReal_sum_range_ge_le_tailFn hid hα hF (2 * γ)
  obtain ⟨K', hK'0, hK'⟩ := exists_tailFn_mul_le_mul_tailFn (P.map (X 0)) hF one_half_pos
  refine ⟨Real.exp (2 * γ)⁻¹ * (K * K') ^ (2 * γ)⁻¹, by positivity, fun l m n hn x hx ↦ ?_⟩
  -- The block has the law of an initial block of the same length.
  have hshift : P.real {ω | x / 2 ≤ ∑ i ∈ Finset.Ico l m, (X i ω : ℝ) ∧
        ∀ i ∈ Finset.Ico l m, (X i ω : ℝ) ≤ γ * x} =
      P.real {ω | x / 2 ≤ ∑ i ∈ Finset.range (m - l), (X i ω : ℝ) ∧
        ∀ i < m - l, (X i ω : ℝ) ≤ 2 * γ * (x / 2)} := by
    let A : Set (ℕ → ℝ≥0) := {w | x / 2 ≤ ∑ i ∈ Finset.range (m - l), (w i : ℝ) ∧
      ∀ i ∈ Finset.range (m - l), (w i : ℝ) ≤ 2 * γ * (x / 2)}
    have hA : MeasurableSet A := measurableSet_le_sum_and_forall_le _ _ _
    have hlaw (j : ℕ) : P.real {ω | (fun k ↦ X (j + k) ω) ∈ A} =
        (Measure.infinitePi fun _ : ℕ ↦ P.map (X 0)).real A := by
      rw [← hindep.map_shift_eq_infinitePi hid j, map_measureReal_apply_of_aemeasurable
        (aemeasurable_pi_iff.2 fun k ↦ (hid (j + k)).aemeasurable_fst) hA]
      rfl
    have h := (hlaw l).trans (hlaw 0).symm
    simp only [A, mem_ofPred_eq, zero_add, Finset.mem_range] at h
    rw [← h]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Finset.sum_Ico_eq_sum_range, Finset.mem_Ico]
    refine and_congr_right fun _ ↦ ⟨fun H i hi ↦ ?_, fun H i hi ↦ ?_⟩
    · exact (H (l + i) ⟨by omega, by omega⟩).trans_eq (by ring)
    · have := H (i - l) (by omega)
      rw [Nat.add_sub_cancel' hi.1] at this
      exact this.trans_eq (by ring)
  rw [hshift]
  refine (hK (m - l) (x / 2) (by positivity)).trans ?_
  have hF0 := tailFn_nonneg (P.map (X 0))
  rw [mul_assoc (Real.exp _), ← Real.mul_rpow (by positivity) (mul_nonneg n.cast_nonneg (hF0 x))]
  gcongr Real.exp _ * ?_ ^ _
  · have := hF0 (x / 2)
    positivity
  calc K * (m - l : ℕ) * tailFn (P.map (X 0)) (x / 2)
      ≤ K * n * (K' * tailFn (P.map (X 0)) x) := by
        have := hF0 (x / 2)
        gcongr
        · omega
        · exact (congrArg _ (by ring)).trans_le (hK' x)
    _ = _ := by ring

/-- The contribution of the event that a block `s` of consecutive indices carries half of the
sum. -/
private theorem exists_abs_mul_measureReal_sum_mem_Icc_and_half_le_sum_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0))))
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C, ∀ (l m n : ℕ) (t : Finset ℕ), Disjoint (Finset.Ico l m) t →
      Finset.Ico l m ∪ t = Finset.range n → n ≤ 2 * t.card + 1 → ∀ x h : ℝ, 0 < x → 0 ≤ h →
      |a n| * P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h) ∧
        x / 2 ≤ ∑ i ∈ Finset.Ico l m, (X i ω : ℝ) ∧ ∀ i ∈ Finset.Ico l m, (X i ω : ℝ) ≤ γ * x} ≤
        C * (1 + h) * (n * tailFn (P.map (X 0)) x) ^ (2 * γ)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_mul_measureReal_sum_mem_Icc_le hindep hid hα hF ha
  obtain ⟨K, _, hK⟩ := exists_measureReal_sum_Ico_ge_le hindep hid hα.2 hF hγ
  refine ⟨C * K, fun l m n t hst hn hnt x h hx hh ↦ ?_⟩
  have hcard : (Finset.Ico l m).card + t.card = n := by
    rw [← Finset.card_union_of_disjoint hst, hn, Finset.card_range]
  rw [Nat.card_Ico] at hcard
  let E : Set (Finset.Ico l m → ℝ≥0) :=
    {w | x / 2 ≤ ∑ i, (w i : ℝ) ∧ ∀ i ∈ Finset.univ, (w i : ℝ) ≤ γ * x}
  have hE : MeasurableSet E := measurableSet_le_sum_and_forall_le _ _ _
  have hmem (ω : Ω) : (fun i : Finset.Ico l m ↦ X i ω) ∈ E ↔
      x / 2 ≤ ∑ i ∈ Finset.Ico l m, (X i ω : ℝ) ∧ ∀ i ∈ Finset.Ico l m, (X i ω : ℝ) ≤ γ * x := by
    simp only [E, mem_ofPred_eq, Finset.sum_coe_sort _ fun i ↦ (X i ω : ℝ),
      Finset.mem_univ, true_imp_iff, Subtype.forall]
  have key := mul_measureReal_sum_union_mem_Icc_le hindep (fun i ↦ (hid i).aemeasurable_fst) hst hE
    (abs_nonneg (a n)) (fun y ↦ hC n t (by omega) hnt y h hh) x
  simp only [hn, hmem] at key
  calc _ ≤ _ := key
    _ ≤ C * (1 + h) * (K * (n * tailFn (P.map (X 0)) x) ^ (2 * γ)⁻¹) := by
        gcongr
        exact hK l m n (by omega) x hx
    _ = _ := by ring

/-- **The local bound for sums without a large summand.** Let `X 0, X 1, …` be independent
identically distributed nonnegative random variables whose tail `F((x, ∞))` is regularly varying
with index `-α`, `0 < α < 1`, let `n F((a n, ∞)) → 1`, and let `γ` be real. There is `C` such that,
for all `n`, all `x > 0` and all `h ≥ 0`, the probability that `X 0 + ⋯ + X (n - 1)` lies in
`[x, x + h]` while `X i ≤ γ x` for every `i < n` satisfies

`|a n| P(S n ∈ [x, x + h], max X i ≤ γ x) ≤ C (1 + h) (n F((x, ∞)))^{1 / (2 γ)}`.

The bound has content for `γ > 0`; for `γ ≤ 0` the event is null. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_sum_range_mem_Icc_le_rpow
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0))))
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1)) (γ : ℝ) :
    ∃ C, ∀ (n : ℕ) (x h : ℝ), 0 < x → 0 ≤ h →
      |a n| * P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h) ∧
        ∀ i < n, (X i ω : ℝ) ≤ γ * x} ≤
        C * (1 + h) * (n * tailFn (P.map (X 0)) x) ^ (2 * γ)⁻¹ := by
  have := hindep.isProbabilityMeasure
  rcases le_or_gt γ 0 with hγ | hγ
  · refine ⟨0, fun n x h hx _ ↦ ?_⟩
    have hempty : {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h) ∧
        ∀ i < n, (X i ω : ℝ) ≤ γ * x} = ∅ := eq_empty_of_forall_notMem fun ω ⟨hS, hmax⟩ ↦
      (hS.1.trans (Finset.sum_nonpos fun i hi ↦ (hmax i (Finset.mem_range.1 hi)).trans
        (mul_nonpos_of_nonpos_of_nonneg hγ hx.le))).not_gt hx
    rw [hempty, measureReal_empty, mul_zero, zero_mul, zero_mul]
  obtain ⟨C, hC⟩ := exists_abs_mul_measureReal_sum_mem_Icc_and_half_le_sum_le hindep hid hα hF ha hγ
  refine ⟨2 * C, fun n x h hx hh ↦ ?_⟩
  -- One of the two halves of the indices carries at least half of the sum.
  have hdisj : Disjoint (Finset.Ico 0 (n / 2)) (Finset.Ico (n / 2) n) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hunion : Finset.Ico 0 (n / 2) ∪ Finset.Ico (n / 2) n = Finset.range n := by
    rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.div_le_self n 2), Finset.range_eq_Ico]
  have h1 := hC _ _ n _ hdisj hunion (by rw [Nat.card_Ico]; omega) x h hx hh
  have h2 := hC _ _ n _ hdisj.symm (by rw [Finset.union_comm, hunion])
    (by rw [Nat.card_Ico]; omega) x h hx hh
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_union_le _ _)) (abs_nonneg _)).trans
    (((mul_add _ _ _).le.trans (add_le_add h1 h2)).trans_eq (by ring))
  obtain ⟨hS, hmax⟩ := hω
  have hsum : ∑ i ∈ Finset.range n, (X i ω : ℝ) =
      ∑ i ∈ Finset.Ico 0 (n / 2), (X i ω : ℝ) + ∑ i ∈ Finset.Ico (n / 2) n, (X i ω : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hx' := hsum ▸ hS.1
  by_cases hs : x / 2 ≤ ∑ i ∈ Finset.Ico 0 (n / 2), (X i ω : ℝ)
  · exact .inl ⟨hS, hs, fun i hi ↦ hmax i ((Finset.mem_Ico.1 hi).2.trans_le (Nat.div_le_self n 2))⟩
  · exact .inr ⟨hS, by linarith, fun i hi ↦ hmax i (Finset.mem_Ico.1 hi).2⟩

/-! ### The local large deviation bound -/

/-- The contribution of one large summand. -/
private theorem exists_abs_mul_measureReal_sum_mem_Icc_and_half_lt_le (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0))))
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1)) :
    ∃ C, ∀ (n i : ℕ), i < n → ∀ x h : ℝ, 0 ≤ h →
      |a n| * P.real {ω | ∑ j ∈ Finset.range n, (X j ω : ℝ) ∈ Icc x (x + h) ∧ x / 2 < X i ω} ≤
        C * (1 + h) * tailFn (P.map (X 0)) x := by
  have := hindep.isProbabilityMeasure
  obtain ⟨C, hC0, hC⟩ := exists_abs_mul_measureReal_sum_mem_Icc_le hindep hid hα hF ha
  obtain ⟨K, _, hK⟩ := exists_tailFn_mul_le_mul_tailFn (P.map (X 0)) hF one_half_pos
  refine ⟨C * K, fun n i hi x h hh ↦ ?_⟩
  have hdisj : Disjoint {i} ((Finset.range n).erase i) :=
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase i _)
  have hunion : {i} ∪ (Finset.range n).erase i = Finset.range n := by
    rw [← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi)]
  have hcard : ((Finset.range n).erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]
  have hs : MeasurableSet {u : ℝ≥0 | x / 2 < (u : ℝ)} :=
    measurableSet_lt measurable_const measurable_coe_nnreal_real
  have key := mul_measureReal_sum_union_mem_Icc_le hindep (fun i ↦ (hid i).aemeasurable_fst) hdisj
    (measurableSet_preimage (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩) hs)
    (abs_nonneg (a n)) (fun y ↦ hC n _ (by omega) (by omega) y h hh) x
  simp only [hunion, mem_preimage, mem_ofPred_eq] at key
  have hlaw : P.real {ω | x / 2 < (X i ω : ℝ)} = tailFn (P.map (X 0)) (x / 2) := by
    rw [tailFn_def, ← (hid i).map_eq, map_measureReal_apply_of_aemeasurable
      (hid i).aemeasurable_fst hs]
    rfl
  rw [hlaw] at key
  calc _ ≤ _ := key
    _ ≤ C * (1 + h) * (K * tailFn (P.map (X 0)) x) := by
        gcongr
        exact (congrArg _ (by ring)).trans_le (hK x)
    _ = _ := by ring

/-- Either no summand exceeds `x / 2`, or some summand does. -/
private theorem measureReal_sum_mem_Icc_le_add_sum [IsFiniteMeasure P] (n : ℕ) (x h : ℝ) :
    P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h)} ≤
      P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h) ∧
        ∀ i < n, (X i ω : ℝ) ≤ 1 / 2 * x} +
      ∑ i ∈ Finset.range n,
        P.real {ω | ∑ j ∈ Finset.range n, (X j ω : ℝ) ∈ Icc x (x + h) ∧ x / 2 < X i ω} := by
  have hsub : {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h)} ⊆
      {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h) ∧
        ∀ i < n, (X i ω : ℝ) ≤ 1 / 2 * x} ∪
      ⋃ i ∈ Finset.range n,
        {ω | ∑ j ∈ Finset.range n, (X j ω : ℝ) ∈ Icc x (x + h) ∧ x / 2 < X i ω} := by
    intro ω hω
    by_cases hmax : ∀ i < n, (X i ω : ℝ) ≤ 1 / 2 * x
    · exact .inl ⟨hω, hmax⟩
    · push Not at hmax
      obtain ⟨i, hi, hlt⟩ := hmax
      exact .inr (mem_biUnion (Finset.mem_range.2 hi) ⟨hω, by linarith⟩)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by gcongr; exact measureReal_biUnion_finset_le _ _))

/-- **The local large deviation bound for sums of nonnegative variables.** Let `X 0, X 1, …` be
independent identically distributed nonnegative random variables whose tail `F((x, ∞))` is
regularly varying with index `-α`, `0 < α < 1`, and let `n F((a n, ∞)) → 1`. There is `C` with

`|a n| P(X 0 + ⋯ + X (n - 1) ∈ [x, x + h]) ≤ C (1 + h) n F((x, ∞))`

for all `n`, all real `x` and all `h ≥ 0`, except when `n = 0` and `x ≤ 0`: then the sum is `0` and
the right side vanishes. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_sum_range_mem_Icc_le_tailFn
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0))))
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1)) :
    ∃ C, ∀ (n : ℕ) (x h : ℝ), n ≠ 0 ∨ 0 < x → 0 ≤ h →
      |a n| * P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h)} ≤
        C * (1 + h) * (n * tailFn (P.map (X 0)) x) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_mul_measureReal_sum_mem_Icc_le hindep hid hα hF ha
  obtain ⟨C₂, hC₂⟩ :=
    hindep.exists_abs_mul_measureReal_sum_range_mem_Icc_le_rpow hid hα hF ha (1 / 2)
  obtain ⟨C₃, hC₃⟩ := exists_abs_mul_measureReal_sum_mem_Icc_and_half_lt_le hindep hid hα hF ha
  set T := tailFn (P.map (X 0))
  have hT := hF.pos_of_antitone (antitone_tailFn _)
  refine ⟨max (C₁ / T 0) (C₂ + C₃), fun n x h hnx hh ↦ ?_⟩
  have hR : 0 ≤ (1 + h) * (n * T x) := by have := hT x; positivity
  rw [mul_assoc]
  rcases le_or_gt x 0 with hx | hx
  · -- For `x ≤ 0` the tail is bounded below, and the uniform bound suffices.
    have hn : (1 : ℝ) ≤ n := Nat.one_le_cast_iff_ne_zero.2 (hnx.resolve_right hx.not_gt)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
    calc _ ≤ C₁ * (1 + h) := hC₁ n (Finset.range n) (by simp) (by simp; omega) x h hh
      _ = C₁ / T 0 * ((1 + h) * (1 * T 0)) := by have := (hT 0).ne'; field_simp
      _ ≤ _ := by
          have := hT 0
          have := antitone_tailFn (P.map (X 0)) hx
          gcongr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
    have h2 := hC₂ n x h hx hh
    rw [show (2 * (1 / 2) : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one] at h2
    calc _ ≤ |a n| * (P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + h) ∧
            ∀ i < n, (X i ω : ℝ) ≤ 1 / 2 * x} + ∑ i ∈ Finset.range n,
              P.real {ω | ∑ j ∈ Finset.range n, (X j ω : ℝ) ∈ Icc x (x + h) ∧ x / 2 < X i ω}) := by
          gcongr
          exact measureReal_sum_mem_Icc_le_add_sum n x h
      _ ≤ C₂ * (1 + h) * (n * T x) + ∑ i ∈ Finset.range n, C₃ * (1 + h) * T x := by
          rw [mul_add, Finset.mul_sum]
          exact add_le_add h2
            (Finset.sum_le_sum fun i hi ↦ hC₃ n i (Finset.mem_range.1 hi) x h hh)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti

variable {α : ℝ}

/-- **The local large deviation bound.** Let `F` be a probability measure on `ℝ≥0` whose tail is
regularly varying with index `-α`, `0 < α < 1`, and let `n F((a n, ∞)) → 1`. There is `C` with

`|a n| F^{∗n}([x, x + h]) ≤ C (1 + h) n F((x, ∞))`

for all `n`, `x` and `h`, except when `n = 0` and `x = 0`: then the left side is `|a 0|`, since
`F^{∗0}` is the point mass at `0`, and the right side vanishes. -/
theorem exists_abs_mul_measureReal_convolutionPower_Icc_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    {a : ℕ → ℝ} (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    ∃ C, ∀ (n : ℕ) (x h : ℝ≥0), n ≠ 0 ∨ x ≠ 0 →
      |a n| * (F.convolutionPower n).real (Icc x (x + h)) ≤
        C * (1 + h) * (n * tailFn F x) := by
  -- Realize independent variables with law `F` as the coordinates of the product measure.
  set P := Measure.infinitePi fun _ : ℕ ↦ F
  have hindep : iIndepFun (fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hid (n : ℕ) : IdentDistrib (fun w : ℕ → ℝ≥0 ↦ w n) (fun w ↦ w 0) P P :=
    F.identDistrib_eval_infinitePi n 0
  have hmap : P.map (fun w ↦ w 0) = F := infinitePi_map_eval _ 0
  obtain ⟨C, hC⟩ := hindep.exists_abs_mul_measureReal_sum_range_mem_Icc_le_tailFn hid hα
    (hmap.symm ▸ hF) (a := a) (hmap.symm ▸ ha)
  refine ⟨C, fun n x h hnx ↦ ?_⟩
  have key := hC n x h (hnx.imp_right fun hx ↦ by positivity) h.coe_nonneg
  have hlaw := (TauCeti.Probability.hasLaw_arrival hindep hid n).measureReal_eq
    (p := (· ∈ Icc x (x + h))) measurableSet_Icc
  rw [hmap] at key hlaw
  convert key using 2
  rw [← ofPred_mem_eq (s := Icc x (x + h)), ← hlaw]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_Icc, ← NNReal.coe_le_coe, TauCeti.Probability.arrival_def,
    NNReal.coe_sum, NNReal.coe_add]

/-! ### Small indices -/

/-- For a tail of index `-α`, `α > 1/2`, and a positive quantile norming `a`, the partial sums of
`k / a k` are at most of the order `n ^ 2 / a n` of a sum of `n` terms equal to the last one. -/
private theorem exists_eventually_sum_natCast_div_le {F : Measure ℝ≥0} [IsFiniteMeasure F]
    (hα : 1 / 2 < α) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) / a k ≤ K * (n * (n / a n)) := by
  have hα0 : 0 < α := one_half_pos.trans hα
  have hinv : α⁻¹ < 2 := by rw [inv_lt_comm₀ hα0 two_pos]; linarith
  have hreg : IsRegularlyVarying (1 - α⁻¹) fun x ↦ (⌈x⌉₊ : ℝ) / a ⌈x⌉₊ := by
    have h := (isRegularlyVarying_natCeil_rpow 1).mul
      (hF.isRegularlyVarying_natCeil_of_tendsto_mul (antitone_tailFn _)
        (neg_neg_of_pos hα0) one_ne_zero ha).inv
    simpa only [Real.rpow_one, inv_neg, neg_neg, ← sub_eq_add_neg, ← div_eq_mul_inv] using h
  have hL : 0 < 1 - α⁻¹ + 1 := by linarith
  refine ⟨2 / (1 - α⁻¹ + 1), by positivity, ?_⟩
  filter_upwards [(IsRegularlyVarying.tendsto_natCast_mul_div_sum_Icc_of_natCeil
    (a := fun k ↦ (k : ℝ) / a k) hreg (by linarith)).eventually_const_lt (half_lt_self hL)]
    with n hn
  have hsum : ∑ k ∈ Finset.range (n + 1), (k : ℝ) / a k = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / a k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot n.succ_pos]
    simp [Finset.Ico_add_one_right_eq_Icc]
  have hS : 0 < ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / a k := by
    refine (Finset.sum_nonneg fun k _ ↦ div_nonneg k.cast_nonneg (hpos k).le).lt_of_ne fun h ↦ ?_
    rw [← h, div_zero] at hn
    linarith
  rw [hsum]
  rw [lt_div_iff₀ hS] at hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  linarith

/-- The number `N = ⌊1 / F((δ x, ∞))⌋` of indices up to the scale `δ x` tends to `∞`, and
`N F((δ x, ∞)) → 1`. -/
private theorem tendsto_natFloor_inv_tailFn {F : Measure ℝ≥0} (hpos : ∀ x, 0 < tailFn F x) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊) atTop atTop ∧
      Tendsto (fun x : ℝ ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊ * tailFn F (δ * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x ↦ (tailFn F (δ * x))⁻¹) atTop atTop :=
    ((tendsto_nhdsWithin_iff.2 ⟨tendsto_tailFn_atTop F, .of_forall hpos⟩).comp
      (tendsto_id.const_mul_atTop hδ)).inv_tendsto_nhdsGT_zero
  exact ⟨tendsto_nat_floor_atTop.comp hinv,
    ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hinv).congr fun x ↦ by
      simp only [Function.comp_apply, div_inv_eq_mul]⟩

/-- With `N = ⌊1 / F((δ x, ∞))⌋`, the product
`x F((x, ∞)) ^ 2 N ^ 2 / a N` tends to `δ ^ (2 α - 1)`. -/
private theorem tendsto_mul_tailFn_sq_mul_div {F : Measure ℝ≥0} [IsFiniteMeasure F] (hα : 0 < α)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ x * tailFn F x ^ 2 *
      (⌊(tailFn F (δ * x))⁻¹⌋₊ * (⌊(tailFn F (δ * x))⁻¹⌋₊ / a ⌊(tailFn F (δ * x))⁻¹⌋₊))) atTop
      (𝓝 (δ ^ (2 * α - 1))) := by
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  set N : ℝ → ℕ := fun x ↦ ⌊(tailFn F (δ * x))⁻¹⌋₊
  have hδx : Tendsto (fun x : ℝ ↦ δ * x) atTop atTop := tendsto_id.const_mul_atTop hδ
  obtain ⟨hN, h1⟩ : Tendsto N atTop atTop ∧ Tendsto (fun x ↦ N x * tailFn F (δ * x)) atTop (𝓝 1) :=
    tendsto_natFloor_inv_tailFn hpos hδ
  -- `N F((x, ∞)) → δ ^ α`.
  have h2 : Tendsto (fun x ↦ N x * tailFn F x) atTop (𝓝 (δ ^ α)) := by
    have h := h1.div (hF.tendsto_div δ hδ) (Real.rpow_pos_of_pos hδ _).ne'
    rw [Real.rpow_neg hδ.le, one_div, inv_inv] at h
    refine h.congr fun x ↦ ?_
    have := (hpos (δ * x)).ne'
    have := (hpos x).ne'
    simp only [Pi.div_apply, mul_comm x δ]
    field_simp
  -- `a N ∼ δ x`, since the tails at both points are asymptotic to `1 / N`.
  have h3 : Tendsto (fun x ↦ a (N x) / (δ * x)) atTop (𝓝 1) := by
    have h := hF.tendsto_div_of_tendsto_comp_div (antitone_tailFn F) (neg_neg_of_pos hα) one_pos hδx
      (b := fun x ↦ a (N x)) ?_
    · rwa [Real.one_rpow] at h
    · have h := (ha.comp hN).div h1 one_ne_zero
      rw [div_one] at h
      refine h.congr' ?_
      filter_upwards [hN.eventually_ne_atTop 0] with x hx
      have := (hpos (δ * x)).ne'
      have : (N x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hx
      simp only [Pi.div_apply, Function.comp_apply]
      field_simp
  have h := ((h2.pow 2).mul (h3.inv₀ one_ne_zero)).mul_const δ⁻¹
  have hval : (δ ^ α) ^ 2 * 1⁻¹ * δ⁻¹ = δ ^ (2 * α - 1) := by
    rw [Real.rpow_sub_one hδ.ne', mul_comm 2 α, Real.rpow_mul hδ.le, Real.rpow_two]
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hNx : N x = ⌊(tailFn F (δ * x))⁻¹⌋₊ := rfl
  rw [inv_div, ← hNx]
  field_simp

/-- **Small indices are negligible for `α > 1/2`.** Let `F` be a probability measure on `ℝ≥0` whose
tail is regularly varying with index `-α`, `1/2 < α < 1`. There is `C` such that, for every
`δ > 0`, all large `x` and all `h`,

`x F((x, ∞)) ∑_{n ≤ 1 / F((δ x, ∞))} F^{∗n}([x, x + h]) ≤ C (1 + h) δ ^ (2 α - 1)`.

The exponent `2 α - 1` is positive, so the left side is small for small `δ`, uniformly in
large `x`. -/
theorem exists_eventually_sum_convolutionPower_Icc_le_rpow (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hα : α ∈ Ioo (1 / 2) 1) (hF : IsRegularlyVarying (-α) (tailFn F)) :
    ∃ C, ∀ δ > (0 : ℝ), ∀ᶠ x : ℝ≥0 in atTop, ∀ h : ℝ≥0,
      x * tailFn F x * ∑ n ∈ Finset.range (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1),
        (F.convolutionPower n).real (Icc x (x + h)) ≤ C * (1 + h) * δ ^ (2 * α - 1) := by
  have hα0 : 0 < α := one_half_pos.trans hα.1
  obtain ⟨a', ha'pos, ha'⟩ := hF.exists_tendsto_mul_comp (antitone_tailFn F) (neg_neg_of_pos hα0)
  set a : ℕ → ℝ := fun n ↦ a' n
  have hapos (n : ℕ) : 0 < a n := ha'pos n
  have ha : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1) :=
    ha'.comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ := F.exists_abs_mul_measureReal_convolutionPower_Icc_le ⟨hα0, hα.2⟩ hF ha
  obtain ⟨K, hK0, hK⟩ := exists_eventually_sum_natCast_div_le hα.1 hF hapos ha
  refine ⟨|C| * K * 2, fun δ hδ ↦ ?_⟩
  have hN := (tendsto_natFloor_inv_tailFn (hF.pos_of_antitone (antitone_tailFn F)) hδ).1
  have hlim := tendsto_mul_tailFn_sq_mul_div hα0 hF ha hδ
  have hcoe : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hδα : 0 < δ ^ (2 * α - 1) := by positivity
  filter_upwards [eventually_ne_atTop 0, hcoe.eventually (hN.eventually hK),
    hcoe.eventually (hlim.eventually_le_const (by linarith : _ < 2 * δ ^ (2 * α - 1)))]
    with x hx hsum hle h
  set N := ⌊(tailFn F (δ * x))⁻¹⌋₊
  have hT := tailFn_nonneg F x
  have hterm (n : ℕ) : (F.convolutionPower n).real (Icc x (x + h)) ≤
      |C| * (1 + h) * tailFn F x * (n / a n) := by
    have h1 := hC n x h (.inr hx)
    rw [abs_of_pos (hapos n), ← le_div_iff₀' (hapos n)] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (hapos n)]
    have := (hapos n).ne'
    calc _ ≤ |C| * (1 + h) * (n * tailFn F x) := by gcongr; exact le_abs_self C
      _ = _ := by field_simp
  calc _ ≤ x * tailFn F x * ∑ n ∈ Finset.range (N + 1),
        |C| * (1 + h) * tailFn F x * ((n : ℝ) / a n) := by gcongr with n; exact hterm n
    _ ≤ x * tailFn F x * (|C| * (1 + h) * tailFn F x * (K * (N * (N / a N)))) := by
        rw [← Finset.mul_sum]
        gcongr
    _ = |C| * K * (1 + h) * (x * tailFn F x ^ 2 * (N * (N / a N))) := by ring
    _ ≤ |C| * K * (1 + h) * (2 * δ ^ (2 * α - 1)) := by gcongr
    _ = _ := by ring

/-- **Small indices are negligible for `α > 1/2`**, in the `ε`-`δ` form. Let `F` be a probability
measure on `ℝ≥0` whose tail is regularly varying with index `-α`, `1/2 < α < 1`. For all `h` and
`ε > 0` there is `δ > 0` such that
`x F((x, ∞)) ∑_{n ≤ 1 / F((δ x, ∞))} F^{∗n}([x, x + h]) ≤ ε` for all large `x`. -/
theorem exists_sum_convolutionPower_Icc_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hα : α ∈ Ioo (1 / 2) 1) (hF : IsRegularlyVarying (-α) (tailFn F)) (h : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ x : ℝ≥0 in atTop,
      x * tailFn F x * ∑ n ∈ Finset.range (⌊(tailFn F (δ * x))⁻¹⌋₊ + 1),
        (F.convolutionPower n).real (Icc x (x + h)) ≤ ε := by
  obtain ⟨C, hC⟩ := F.exists_eventually_sum_convolutionPower_Icc_le_rpow hα hF
  have hlim : Tendsto (fun δ : ℝ ↦ C * (1 + h) * δ ^ (2 * α - 1)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.rpow_const_nhds_zero (by linarith [hα.1])).const_mul (C * (1 + h))
  obtain ⟨δ, hδε, hδ⟩ := (((hlim.eventually_le_const hε).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨δ, hδ, (hC δ hδ).mono fun x hx ↦ (hx h).trans hδε⟩

end MeasureTheory.Measure
