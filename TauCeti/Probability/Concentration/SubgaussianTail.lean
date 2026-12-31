/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.SpecialFunctions.Log.ScaledExp
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.SubGaussian.LinearForms

/-!
# Two-sided sub-Gaussian tails

A random variable `X` that is sub-Gaussian with variance proxy `c` satisfies the two-sided Chernoff
bound `P(ε ≤ |X|) ≤ 2 exp (-ε² / (2c))` for `ε ≥ 0`, the sum of Mathlib's upper-tail bound for `X`
and for `-X`. At the level `√(2cb)` the strict exceedance has probability at most `2 exp (-b)` for
every real `b`, including the degenerate proxy `c = 0`. The Chernoff bound needs only that
`exp (t X)` and `exp (-t X)` are integrable and `E exp (t X) + E exp (-t X) ≤ 2 exp (c t² / 2)`,
both at the single rate `t = ε / c`.

**Maximal inequality.** If `Zⱼ`, for `j` in a nonempty finite set `s` of `N` indices, each have
variance proxy `c`, then, with no independence assumed,
`μ {√(2c(log N + t)) < maxⱼ |Zⱼ|} ≤ 2 exp (-t)` for every real `t`. For a confidence level
`0 < δ ≤ 1`, take `t = log (2 / δ)`: outside an event of measure at most `δ`, all the `|Zⱼ|` are
at most `√(2c(log N + log (2 / δ)))` simultaneously. The measure `μ` need not be normalized; the
sub-Gaussian bound forces `μ univ ≤ 1`.

If `g - c` is sub-Gaussian with variance proxy `σ` and the center `c` is within `ε / 2` of a
target `t`, then `g` deviates from `t` by at least `ε` with probability at most
`2 exp (-(ε / 2)² / (2σ))`. This is how a concentration bound centered at the mean transfers to a
nearby target value.

**Linear forms of independent coordinates.** For independent `Xᵢ` with variance proxies `cᵢ`,
the linear combination `∑ᵢ aᵢ Xᵢ` has the two-sided tail `2 exp (-t² / (2 ∑ᵢ aᵢ² cᵢ))`; its
variance proxy is `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_dotProduct` from
`TauCeti.Probability.Moments.SubGaussian.LinearForms`. For the `r` rows of a real matrix whose
rows have squared norm at most `v` and coordinates with a common proxy `c`, the union bound gives
probability at most `r · 2 exp (-t² / (2cv))` that some row sum is at least `t` in absolute value.

**Counts of independent events.** Among independent null-measurable events `Eᵢ`, `i ∈ s`, the number
of those that occur differs from its mean `∑ i ∈ s, P(Eᵢ)` by at least `ε #s`, for `ε ≥ 0`, with
probability at most `2 exp (-2 ε² #s)`, since each centered indicator has variance proxy `1 / 4`.

## Main results

* `ProbabilityTheory.measureReal_abs_ge_le_exp_mul_mgf_add_mgf_neg`
* `ProbabilityTheory.measureReal_abs_ge_le_of_mgf_add_mgf_neg_le`
* `ProbabilityTheory.HasSubgaussianMGF.measureReal_abs_ge_le`
* `ProbabilityTheory.HasSubgaussianMGF.measureReal_abs_gt_sqrt_le`
* `TauCeti.measure_max_abs_gt_le`
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_ge_le_of_iIndepFun`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const`
* `ProbabilityTheory.iIndepFun.measureReal_exists_abs_sum_mul_ge_le_of_sum_sq_le`
* `ProbabilityTheory.iIndepSet.measureReal_le_abs_card_filter_sub_le`
* `TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF`

## References

* C. Freer, `cameronfreer/graphon` at commit
  `6eccca5bbe5c9df46d7129bf59575b8b9b1d6699`, Apache-2.0, `Graphon/SampleExposure.lean`.
  The two-tail calculation is adapted from that file; here it is stated for an arbitrary measure
  and a general sub-Gaussian variable rather than for the graphon sampling law.
* M. J. Wainwright, *High-Dimensional Statistics* (2019), Chapter 2 (maximal inequality).
-/

public section

open MeasureTheory ProbabilityTheory Real Set

open scoped NNReal

namespace ProbabilityTheory

/-- **Two-sided Chernoff bound at a fixed rate.** If `exp (t X)` and `exp (-t X)` are integrable for
some `t ≥ 0`, then `|X| ≥ ε` has measure at most `exp (-t ε) (∫ exp (t X) + ∫ exp (-t X))`. The
measure is not assumed finite, but it is, because `exp (t X) + exp (-t X) ≥ 1`. -/
theorem measureReal_abs_ge_le_exp_mul_mgf_add_mgf_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t) (hX : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hX' : Integrable (fun ω ↦ exp (-t * X ω)) μ) (ε : ℝ) :
    μ.real {ω | ε ≤ |X ω|} ≤ exp (-t * ε) * (mgf X μ t + mgf X μ (-t)) := by
  have : IsFiniteMeasure μ := by
    refine (integrable_const_iff.1 ((hX.add hX').mono' (aestronglyMeasurable_const (b := (1 : ℝ)))
      (.of_forall fun ω ↦ ?_))).resolve_left one_ne_zero
    rw [norm_one, Pi.add_apply]
    linarith [add_one_le_exp (t * X ω), add_one_le_exp (-t * X ω)]
  have hneg : Integrable (fun ω ↦ exp (t * (-X) ω)) μ := by
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using hX'
  calc μ.real {ω | ε ≤ |X ω|} ≤ μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ (-X) ω} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ exp (-t * ε) * mgf X μ t + exp (-t * ε) * mgf X μ (-t) :=
        add_le_add (measure_ge_le_exp_mul_mgf ε ht hX)
          ((measure_ge_le_exp_mul_mgf ε ht hneg).trans_eq (by rw [mgf_neg]))
    _ = _ := (mul_add _ _ _).symm

/-- **Two-sided Chernoff bound from a symmetric moment bound.** Let `ε ≥ 0`, and let `X` have
exponential moments at the rates `t` and `-t` for `t = ε / c`, with `∫ exp (t X) + ∫ exp (-t X) ≤ 2
exp (c t² / 2)`. Then `|X| ≥ ε` has measure at most `2 exp (-ε² / (2c))`. For `c = 0` the rate is
`0`, and the condition says that the total mass is at most `1`. The condition holds for a
sub-Gaussian variable with variance proxy `c`, and, on a space of total mass at most `1`, for every
almost everywhere measurable variable with values in `[-√c, √c]`, centered or not
(`ProbabilityTheory.mgf_add_mgf_neg_le_of_abs_le`). -/
theorem measureReal_abs_ge_le_of_mgf_add_mgf_neg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (hX : Integrable (fun ω ↦ exp (ε / c * X ω)) μ)
    (hX' : Integrable (fun ω ↦ exp (-(ε / c) * X ω)) μ)
    (h : mgf X μ (ε / c) + mgf X μ (-(ε / c)) ≤ 2 * exp (c * (ε / c) ^ 2 / 2)) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * exp (-ε ^ 2 / (2 * c)) := by
  refine (measureReal_abs_ge_le_exp_mul_mgf_add_mgf_neg (by positivity) hX hX' ε).trans
    ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm, ← exp_add]
  congr 2
  rcases eq_or_ne (c : ℝ) 0 with hc | hc
  · simp [hc]
  · field_simp
    ring

end ProbabilityTheory

namespace ProbabilityTheory.HasSubgaussianMGF

/-- **Two-sided Chernoff bound** for a sub-Gaussian random variable: if `X` is sub-Gaussian with
variance proxy `c`, then `|X| ≥ ε` has probability at most `2 exp (-ε² / (2c))` for `ε ≥ 0`. -/
theorem measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * c)) :=
  measureReal_abs_ge_le_of_mgf_add_mgf_neg_le hε (h.integrable_exp_mul _) (h.integrable_exp_mul _)
    (by simpa only [neg_sq, two_mul] using add_le_add (h.mgf_le (ε / c)) (h.mgf_le (-(ε / c))))

/-- **Strict two-sided tail at a square-root level**: if `X` is sub-Gaussian with variance proxy
`c`, then `|X|` strictly exceeds `√(2 * c * b)` with measure at most `2 exp (-b)`, for every real
`b`. Because the exceedance is strict, this also holds for `c = 0`, where `X` vanishes almost
everywhere; for `b < 0` the right side exceeds `1`. -/
theorem measureReal_abs_gt_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (b : ℝ) :
    μ.real {ω | √(2 * c * b) < |X ω|} ≤ 2 * Real.exp (-b) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  rcases lt_or_ge b 0 with hb | hb
  · have hexp : 1 ≤ Real.exp (-b) := Real.one_le_exp (by linarith)
    exact (measureReal_mono (Set.subset_univ _)).trans (by linarith [h.measureReal_univ_le_one])
  rcases eq_or_ne c 0 with rfl | hc0
  · have hnull : μ.real {ω | √(2 * ((0 : ℝ≥0) : ℝ) * b) < |X ω|} = 0 := by
      refine (measureReal_eq_zero_iff (by finiteness)).2 (measure_mono_null (fun ω hω ↦ ?_)
        (ae_iff.1 h.ae_eq_zero_of_hasSubgaussianMGF_zero))
      simpa using hω
    rw [hnull]
    positivity
  calc μ.real {ω | √(2 * c * b) < |X ω|}
      ≤ μ.real {ω | √(2 * c * b) ≤ |X ω|} := measureReal_mono fun ω (hω : _ < _) ↦ hω.le
    _ ≤ 2 * Real.exp (-√(2 * c * b) ^ 2 / (2 * c)) := h.measureReal_abs_ge_le (Real.sqrt_nonneg _)
    _ = 2 * Real.exp (-b) := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp [NNReal.coe_ne_zero.2 hc0]

end ProbabilityTheory.HasSubgaussianMGF

namespace TauCeti.Probability

/-- Two-sided sub-Gaussian tail around a shifted center: if `g - c` is sub-Gaussian with variance
proxy `σ` and the center `c` is within `ε / 2` of the target `t`, then `g` deviates from `t` by at
least `ε` with probability at most `2 exp (-(ε / 2)² / (2σ))`. -/
theorem measureReal_abs_sub_ge_le_of_hasSubgaussianMGF {α : Type*} [MeasurableSpace α]
    {P : Measure α} {g : α → ℝ} {c t ε : ℝ} {σ : ℝ≥0}
    (h : ProbabilityTheory.HasSubgaussianMGF (fun x => g x - c) σ P) (hct : |c - t| ≤ ε / 2) :
    P.real {x | ε ≤ |g x - t|} ≤ 2 * Real.exp (-(ε / 2) ^ 2 / (2 * (σ : ℝ))) := by
  have hε : 0 ≤ ε := by linarith [abs_nonneg (c - t)]
  have : IsFiniteMeasure P := h.isFiniteMeasure
  have hincl : {x | ε ≤ |g x - t|} ⊆ {x | ε / 2 ≤ |g x - c|} := fun x hx => by
    rw [Set.mem_ofPred_eq] at hx ⊢
    have htri : |g x - t| ≤ |g x - c| + |c - t| := abs_sub_le _ _ _
    linarith
  exact (measureReal_mono hincl).trans (h.measureReal_abs_ge_le (by positivity))

end TauCeti.Probability

namespace TauCeti

/-- **Maximal inequality** for finitely many sub-Gaussian variables, without independence: if
`Zⱼ` has variance proxy `c` for each `j` in a nonempty finite set `s` of `N` indices, then the
event that the maximum over `s` of the `|Zⱼ|` strictly exceeds `√(2c(log N + t))` has
`μ`-measure at most `2 exp (-t)`. The measure `μ` need not be normalized, and the bound is
trivial for `t < 0`, so no sign condition on `t` is needed. -/
theorem measure_max_abs_gt_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset ι}
    (hs : s.Nonempty) {Z : ι → Ω → ℝ} {c : ℝ≥0} (hZ : ∀ j ∈ s, HasSubgaussianMGF (Z j) c μ)
    (t : ℝ) :
    μ.real {ω | √(2 * c * (Real.log s.card + t)) < s.sup' hs (fun j ↦ |Z j ω|)} ≤
      2 * exp (-t) := by
  have : IsFiniteMeasure μ := (hZ _ hs.choose_spec).isFiniteMeasure
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  set r := √(2 * c * (Real.log s.card + t))
  have hset : {ω | r < s.sup' hs (fun j ↦ |Z j ω|)} = ⋃ j ∈ s, {ω | r < |Z j ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact Finset.lt_sup'_iff _
  calc μ.real {ω | r < s.sup' hs (fun j ↦ |Z j ω|)}
      ≤ ∑ j ∈ s, μ.real {ω | r < |Z j ω|} := by
        rw [hset]
        exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ s, 2 * exp (-(Real.log s.card + t)) :=
        Finset.sum_le_sum fun j hj ↦ (hZ j hj).measureReal_abs_gt_sqrt_le _
    _ = 2 * exp (-t) := by
        -- Each of the `s.card` terms of the union bound is `2 exp (-t) / s.card`.
        rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg_log_add hN]
        field_simp

end TauCeti

namespace ProbabilityTheory.iIndepFun

open scoped Matrix

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

/-- Two-sided sub-Gaussian tail bound for a linear combination of independent coordinates. -/
theorem measureReal_abs_sum_mul_ge_le_of_iIndepFun
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ι → ℝ≥0}
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) μ) (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, a i * X i ω|} ≤
      2 * Real.exp
        (-t ^ 2 / (2 * ∑ i, (a i) ^ 2 * (c i : ℝ))) := by
  have hS := h_indep.hasSubgaussianMGF_dotProduct hX a
  have hdot : (fun ω ↦ (fun i ↦ X i ω) ⬝ᵥ a) = fun ω ↦ ∑ i, a i * X i ω :=
    funext fun _ ↦ by simp only [dotProduct, mul_comm]
  have hproxy : ((∑ i, ‖a i‖₊ ^ 2 * c i : ℝ≥0) : ℝ) = ∑ i, a i ^ 2 * (c i : ℝ) := by
    simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_nnNorm_sq]
  rw [hdot] at hS
  simpa only [hproxy] using hS.measureReal_abs_ge_le ht

/-- The linear-form tail bound when all coordinates have the same variance proxy. -/
theorem measureReal_abs_sum_mul_ge_le_of_iIndepFun_const
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ℝ≥0}
    (hX : ∀ i, HasSubgaussianMGF (X i) c μ) (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, a i * X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((c : ℝ) * ∑ i, (a i) ^ 2))) := by
  simpa only [Finset.mul_sum, mul_comm] using
    h_indep.measureReal_abs_sum_mul_ge_le_of_iIndepFun hX a ht

/-- **Union bound for the rows of a linear map** applied to independent sub-Gaussian coordinates:
if the `Xⱼ` are independent, each with variance proxy `c`, and every row of the real matrix `A`
has squared Euclidean norm at most `v`, then the probability that some row sum
`∑ⱼ Aᵢⱼ Xⱼ` is at least `t ≥ 0` in absolute value is at most `r · 2 exp (-t² / (2cv))`, where
`r` is the number of rows. -/
theorem measureReal_exists_abs_sum_mul_ge_le_of_sum_sq_le {κ : Type*} [Fintype κ]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ℝ≥0}
    (hX : ∀ j, HasSubgaussianMGF (X j) c μ) {A : Matrix κ ι ℝ} {v : ℝ≥0}
    (hA : ∀ i, ∑ j, A i j ^ 2 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ i, t ≤ |∑ j, A i j * X j ω|} ≤
      Fintype.card κ * (2 * Real.exp (-t ^ 2 / (2 * (c * v)))) := by
  rw [Set.ofPred_exists]
  refine μ.measureReal_iUnion_fintype_le_card_mul fun i ↦ ?_
  have hS := h_indep.hasSubgaussianMGF_dotProduct (K := fun _ ↦ c) hX (A i)
  have hdot : (fun ω ↦ (fun j ↦ X j ω) ⬝ᵥ A i) = fun ω ↦ ∑ j, A i j * X j ω :=
    funext fun _ ↦ by simp only [dotProduct, mul_comm]
  -- The proxy `∑ⱼ Aᵢⱼ² c` of row `i` is at most `c v`.
  have hproxy : ∑ j, ‖A i j‖₊ ^ 2 * c ≤ c * v := by
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_nnNorm_sq, ← Finset.sum_mul,
      mul_comm _ (c : ℝ)]
    gcongr
    exact hA i
  rw [hdot] at hS
  exact_mod_cast (hS.mono hproxy).measureReal_abs_ge_le ht

end ProbabilityTheory.iIndepFun

namespace ProbabilityTheory

open scoped Finset in
open Classical in
/-- **Hoeffding's inequality for a number of events.** Among independent null-measurable events
`E i`, `i ∈ s`, the number of those that occur differs from its mean `∑ i ∈ s, P(E i)` by at least
`ε #s`, for `ε ≥ 0`, with probability at most `2 exp (-2 ε² #s)`. -/
theorem iIndepSet.measureReal_le_abs_card_filter_sub_le {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ι → Set Ω} {s : Finset ι}
    (hE : iIndepSet (fun i : s ↦ E i) P) (hM : ∀ i ∈ s, NullMeasurableSet (E i) P) {ε : ℝ}
    (hε : 0 ≤ ε) :
    P.real {ω | ε * #s ≤ |(#{i ∈ s | ω ∈ E i} : ℝ) - ∑ i ∈ s, P.real (E i)|} ≤
      2 * Real.exp (-(2 * ε ^ 2 * #s)) := by
  have := hE.isProbabilityMeasure
  let Y (i : s) (ω : Ω) : ℝ := (E i).indicator (fun _ ↦ 1) ω - P.real (E i)
  have hY : iIndepFun Y P :=
    (hE.iIndepFun_indicator (β := ℝ)).comp (fun i x ↦ x - P.real (E i)) fun _ ↦
      measurable_id.sub_const _
  have hsub (i : s) : HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := by
    have hmean : ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (E i) := by
      rw [integral_indicator₀ (hM i i.property), setIntegral_const, smul_eq_mul, mul_one]
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := 0) (b := 1)
      (aemeasurable_const.indicator₀ (hM i i.property))
      (.of_forall fun ω ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω,
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω⟩)
    rwa [hmean] at h
  have hsum (ω : Ω) : ∑ i, Y i ω = (#{i ∈ s | ω ∈ E i} : ℝ) - ∑ i ∈ s, P.real (E i) := by
    rw [Finset.sum_coe_sort s fun i ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) ω - P.real (E i)]
    simp [Finset.sum_sub_distrib, Set.indicator_apply]
  have h := (HasSubgaussianMGF.sum_of_iIndepFun hY (s := Finset.univ)
    fun i _ ↦ hsub i).measureReal_abs_ge_le (mul_nonneg hε (Nat.cast_nonneg #s))
  simp only [hsum] at h
  refine h.trans_eq ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
  congr 2
  simp only [Finset.univ_eq_attach, sub_zero, nnNorm_one, one_div, inv_pow, Finset.sum_const,
    Finset.card_attach, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
    NNReal.coe_pow, NNReal.coe_ofNat]
  field_simp

end ProbabilityTheory
