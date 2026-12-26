/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.HeadRuns
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The longest run of heads

Let `R` be the length of the longest run of heads in `n` independent coin tosses with head
probability `p < 1`. The event `R < k` says that no `k` consecutive tosses are heads, so the
Poisson approximation of the number of head runs gives its probability. This file states the
result with one explicit error, valid for every `n`, `k` and `p`:

  `|P(R < k) - exp(-n (1 - p) p^k)| ≤ (3 k + 2) p^k`.

Hence the distribution function of `R` is close to `k ↦ exp(-n (1 - p) p^k)`, uniformly in `k`,
as `n → ∞`. For `0 < p` this function is `exp(-p^(k - ℓ))` with
`ℓ = log (n (1 - p)) / log (1 / p)`, a double exponential distribution function centred at `ℓ`, so
the longest run is close to `ℓ` with high probability.

## Main definitions

* `TauCeti.Probability.longestHeadRun y`: the length of the longest run of heads in `y`.

## Main statements

* `TauCeti.Probability.le_longestHeadRun_iff`: `k ≤ R` exactly when some `k` consecutive tosses
  are heads.
* `TauCeti.Probability.longestHeadRun_lt_iff_headRunCount_eq_zero`: for `k ≥ 1`, `R < k` exactly
  when the number of runs of at least `k` heads is `0`.
* `TauCeti.Probability.abs_measureReal_longestHeadRun_lt_sub_exp_le`: the bound above.
* `TauCeti.Probability.tendstoUniformly_measureReal_longestHeadRun_lt_sub_exp`: its error tends to
  `0` uniformly in `k`.
* `TauCeti.Probability.tendsto_measureReal_longestHeadRun_lt`: if `n (1 - p) p^k → c` along
  `n → ∞`, then `P(R < k) → e^(-c)`.
* `TauCeti.Probability.tendsto_measureReal_le_abs_longestHeadRun_sub_logb`: if `t → ∞`, then
  `P(|R - ℓ| ≥ t) → 0`.
* `TauCeti.Probability.tendsto_measureReal_le_abs_longestHeadRun_div_log_sub`: `R / log n` tends
  to `1 / log (1 / p)` in probability.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorem 4.8.
* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Example 3.
* Paul Erdős and Alfréd Rényi, *On a new law of large numbers*, Journal d'Analyse Mathématique 23
  (1970), 103-111.
* Louis Gordon, Mark F. Schilling and Michael S. Waterman, *An extreme value theory for long head
  runs*, Probability Theory and Related Fields 72 (1986), 279-287.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability

variable {n : ℕ}

/-! ### The length of the longest run -/

/-- The length of the longest run of heads (`true`) in the tosses `y`: the largest `k ≤ n` such
that the tosses `i, …, i + k - 1` are heads for some `i` with `i + k ≤ n`. -/
def longestHeadRun (y : Fin n → Bool) : ℕ :=
  Nat.findGreatest (fun k ↦ ∃ i : Fin (n + 1), (i : ℕ) + k ≤ n ∧
    ∀ j : Fin n, (i : ℕ) ≤ j → (j : ℕ) < i + k → y j = true) n

/-- The longest run of heads has at least `k` tosses exactly when some `k` consecutive tosses are
heads. -/
theorem le_longestHeadRun_iff {k : ℕ} {y : Fin n → Bool} :
    k ≤ longestHeadRun y ↔
      ∃ i : ℕ, i + k ≤ n ∧ ∀ j : Fin n, i ≤ j → (j : ℕ) < i + k → y j = true := by
  constructor
  · intro h
    obtain ⟨i, hi, hy⟩ := Nat.findGreatest_spec (P := fun k ↦ ∃ i : Fin (n + 1),
      (i : ℕ) + k ≤ n ∧ ∀ j : Fin n, (i : ℕ) ≤ j → (j : ℕ) < i + k → y j = true) (Nat.zero_le n)
      ⟨0, by simp, fun j _ hj ↦ by simp at hj⟩
    exact ⟨i, (Nat.add_le_add_left h i).trans hi, fun j h1 h2 ↦
      hy j h1 (h2.trans_le (Nat.add_le_add_left h i))⟩
  · rintro ⟨i, hi, hy⟩
    exact Nat.le_findGreatest (by omega) ⟨⟨i, by omega⟩, hi, hy⟩

/-- The longest run of heads is at most the number of tosses. -/
theorem longestHeadRun_le (y : Fin n → Bool) : longestHeadRun y ≤ n :=
  Nat.findGreatest_le n

/-- For `k ≥ 1`, the longest run of heads is shorter than `k` exactly when there is no run of at
least `k` heads. -/
theorem longestHeadRun_lt_iff_headRunCount_eq_zero {k : ℕ} (hk : 1 ≤ k) {y : Fin n → Bool} :
    longestHeadRun y < k ↔ headRunCount k y = 0 := by
  rw [← not_le, le_longestHeadRun_iff, headRunCount_eq_zero_iff]
  push Not
  simp only [ne_eq, Bool.not_eq_true]
  exact ⟨fun h i hi ↦ h i hi, fun h i hi ↦ h ⟨i, by omega⟩ hi⟩

/-! ### The distribution function -/

/-- The bound `abs_measureReal_longestHeadRun_lt_sub_exp_le` for `1 ≤ k ≤ n`, from the Poisson
approximation of the number of runs of at least `k` heads. -/
private theorem abs_measureReal_longestHeadRun_lt_sub_exp_le_of_le {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (p : unitInterval) :
    |(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real {y | longestHeadRun y < k} -
        Real.exp (-(n * (1 - p) * p ^ k))| ≤ (3 * k + 2) * p ^ k := by
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hp1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  -- the mean number of runs is `λ = p^k ((n - k) (1 - p) + 1) ≤ (n - k + 1) p^k`
  have ha : (0 : ℝ) ≤ n - k := sub_nonneg.2 (by exact_mod_cast hkn)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let lam : ℝ≥0 := ⟨p ^ k * ((n - k) * (1 - p) + 1), by positivity⟩
  have hlam : (lam : ℝ) = p ^ k * ((n - k) * (1 - p) + 1) := rfl
  have h1 := abs_measureReal_headRunCount_eq_zero_sub_exp_le hk hkn p hlam
  simp_rw [← longestHeadRun_lt_iff_headRunCount_eq_zero hk] at h1
  have hle : (lam : ℝ) * (2 * k + 1) / (n - k + 1) ≤ (2 * k + 1) * p ^ k := by
    rw [div_le_iff₀ (by linarith), hlam]
    calc _ ≤ (p : ℝ) ^ k * (n - k + 1) * (2 * k + 1) := by
          gcongr
          exact mul_le_of_le_one_right ha (sub_le_self _ hp0)
      _ = _ := by ring
  have h2 : (1 - Real.exp (-lam)) * (lam * (2 * k + 1) / (n - k + 1) + p ^ k) ≤
      (2 * k + 2) * (p : ℝ) ^ k := by
    refine (mul_le_of_le_one_left (by positivity) ?_).trans (by linarith)
    exact sub_le_self _ (Real.exp_pos _).le
  -- `λ - n (1 - p) p^k = (1 - k (1 - p)) p^k`, and `x ↦ e^(-x)` is `1`-Lipschitz on `[0, ∞)`
  have h3 : |Real.exp (-lam) - Real.exp (-(n * (1 - p) * p ^ k))| ≤ k * (p : ℝ) ^ k := by
    have hneg : -((n : ℝ) * (1 - p) * p ^ k) ≤ 0 := neg_nonpos.2 (by positivity)
    refine (Real.abs_exp_sub_exp_le (neg_nonpos.2 lam.coe_nonneg) hneg).trans ?_
    rw [Real.exp_zero, one_mul, hlam, show -((p : ℝ) ^ k * ((n - k) * (1 - p) + 1)) -
      -(n * (1 - p) * (p : ℝ) ^ k) = (k * (1 - p) - 1) * p ^ k by ring, abs_mul,
      abs_of_nonneg (pow_nonneg hp0 k)]
    gcongr
    have : k * (1 - (p : ℝ)) ≤ k := mul_le_of_le_one_right (by positivity) (sub_le_self _ hp0)
    exact abs_le.2 ⟨by linarith [mul_nonneg (zero_le_one.trans hk1) hp1], by linarith⟩
  calc _ ≤ _ := abs_sub_le _ (Real.exp (-lam)) _
    _ ≤ (2 * k + 2) * (p : ℝ) ^ k + k * (p : ℝ) ^ k := add_le_add (h1.trans h2) h3
    _ = _ := by ring

/-- **The distribution function of the longest head run.** Let `R` be the length of the longest
run of heads in `n` independent tosses with head probability `p`. Then, for every `k`, the
probability of `R < k` is within `(3 k + 2) p^k` of `exp(-n (1 - p) p^k)`. The error does not
depend on `n`. -/
theorem abs_measureReal_longestHeadRun_lt_sub_exp_le (n k : ℕ) (p : unitInterval) :
    |(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real {y | longestHeadRun y < k} -
        Real.exp (-(n * (1 - p) * p ^ k))| ≤ (3 * k + 2) * p ^ k := by
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hp1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  have hexp : Real.exp (-(n * (1 - p) * (p : ℝ) ^ k)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hexp.trans one_le_two
  rcases Nat.lt_or_ge n k with hkn | hkn
  · -- the longest run is at most `n < k`, and `n (1 - p) p^k ≤ k p^k`
    have huniv : {y : Fin n → Bool | longestHeadRun y < k} = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ (longestHeadRun_le y).trans_lt hkn
    have hx : (n : ℝ) * (1 - p) * (p : ℝ) ^ k ≤ k * (p : ℝ) ^ k := by
      gcongr
      exact (mul_le_of_le_one_right n.cast_nonneg (sub_le_self _ hp0)).trans
        (by exact_mod_cast hkn.le)
    rw [huniv, probReal_univ, abs_of_nonneg (sub_nonneg.2 hexp)]
    have := Real.one_sub_le_exp_neg (n * (1 - p) * (p : ℝ) ^ k)
    have : 0 ≤ (2 * k + 2) * (p : ℝ) ^ k := by positivity
    linarith
  · exact abs_measureReal_longestHeadRun_lt_sub_exp_le_of_le hk hkn p

/-- **Uniform approximation of the distribution function of the longest head run.** For `p < 1`,
the difference between the probability that the longest run of heads in `n` tosses is shorter than
`k` and `exp(-n (1 - p) p^k)` tends to `0` as `n → ∞`, uniformly in `k`. -/
theorem tendstoUniformly_measureReal_longestHeadRun_lt_sub_exp {p : unitInterval} (hp : p < 1) :
    TendstoUniformly (fun n k : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real {y | longestHeadRun y < k} -
        Real.exp (-(n * (1 - p) * p ^ k))) 0 atTop := by
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hp1 : (p : ℝ) < 1 := hp
  have hbound := fun n k ↦ abs_measureReal_longestHeadRun_lt_sub_exp_le n k p
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  simp only [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  have hexp (k : ℕ) (hpk : (p : ℝ) ^ k ≠ 0) :
      Tendsto (fun n : ℕ ↦ Real.exp (-(n * (1 - p) * (p : ℝ) ^ k))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hp1)).atTop_mul_const
        ((pow_nonneg hp0 k).lt_of_ne' hpk))
  rcases hp0.eq_or_lt with h0 | h0
  · -- for `p = 0` the error vanishes when `k ≥ 1`
    filter_upwards [(hexp 0 (by simp)).eventually_lt_const hε] with n hn k
    rcases k with _ | k
    · simpa using hn
    · exact (hbound n (k + 1)).trans_lt (by simpa [← h0] using hε)
  -- the error is less than `ε / 2` for `k ≥ K`
  have herr : Tendsto (fun k : ℕ ↦ (3 * k + 2) * (p : ℝ) ^ k) atTop (𝓝 0) := by
    have := ((tendsto_self_mul_const_pow_of_lt_one hp0 hp1).const_mul 3).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).const_mul 2)
    simpa only [mul_zero, add_zero, add_mul, mul_assoc] using this
  obtain ⟨K, hK⟩ := eventually_atTop.1 (herr.eventually_lt_const (half_pos hε))
  filter_upwards [(hexp K (pow_pos h0 K).ne').eventually_lt_const (half_pos hε)] with n hn k
  rcases le_total K k with hKk | hkK
  · exact (hbound n k).trans_lt ((hK k hKk).trans (half_lt_self hε))
  -- for `k ≤ K`, both terms are at most their values at `K`, which are less than `ε`
  have hKn := (abs_lt.1 ((hbound n K).trans_lt (hK K le_rfl))).2
  refine abs_sub_lt_of_nonneg_of_lt measureReal_nonneg ?_ (Real.exp_pos _).le ?_
  · have hsub : {y : Fin n → Bool | longestHeadRun y < k} ⊆ {y | longestHeadRun y < K} :=
      fun y hy ↦ lt_of_lt_of_le hy hkK
    refine (measureReal_mono hsub).trans_lt ?_
    linarith
  · refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans_lt (hn.trans (half_lt_self hε))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1.le hkK)
      (mul_nonneg n.cast_nonneg (sub_nonneg.2 hp1.le))

/-- **The limit of the distribution function of the longest head run.** Let `p < 1`. If
`n → ∞` and `n (1 - p) p^k → c` along a filter, then the probability that the longest run of heads
in `n` tosses is shorter than `k` tends to `e^(-c)`. -/
theorem tendsto_measureReal_longestHeadRun_lt {α : Type*} {l : Filter α} {n k : α → ℕ}
    {p : unitInterval} (hp : p < 1) (hn : Tendsto n l atTop) {c : ℝ}
    (hc : Tendsto (fun a ↦ (n a : ℝ) * (1 - p) * p ^ k a) l (𝓝 c)) :
    Tendsto (fun a ↦ (Measure.pi fun _ : Fin (n a) ↦ bernoulliMeasure true false p).real
      {y | longestHeadRun y < k a}) l (𝓝 (Real.exp (-c))) := by
  have h : Tendsto (fun a ↦
      (Measure.pi fun _ : Fin (n a) ↦ bernoulliMeasure true false p).real
        {y | longestHeadRun y < k a} - Real.exp (-(n a * (1 - p) * p ^ k a))) l (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε ↦
      (hn.eventually (Metric.tendstoUniformly_iff.1
        (tendstoUniformly_measureReal_longestHeadRun_lt_sub_exp hp) ε hε)).mono fun a ha ↦ by
          simpa [dist_comm] using ha (k a)
  simpa using h.add ((Real.continuous_exp.tendsto _).comp hc.neg)

/-! ### Concentration -/

/-- With `ℓ = log (n (1 - p)) / log (1 / p)`, `n (1 - p) p^k = p^(k - ℓ)`. -/
private theorem mul_pow_eq_exp_logb {p : unitInterval} (h0 : 0 < p) (hp : p < 1) (hn : 0 < n)
    (k : ℕ) :
    (n : ℝ) * (1 - p) * p ^ k =
      Real.exp (Real.log (p : ℝ)⁻¹ * (Real.logb (p : ℝ)⁻¹ (n * (1 - p)) - k)) := by
  have h0' : (0 : ℝ) < p := h0
  have hp1 : (0 : ℝ) < 1 - p := sub_pos.2 hp
  have ha : Real.log (p : ℝ)⁻¹ ≠ 0 := (Real.log_pos ((one_lt_inv₀ h0').2 hp)).ne'
  rw [mul_sub (Real.log _), Real.logb, mul_div_cancel₀ _ ha, Real.exp_sub,
    Real.exp_log (by positivity), mul_comm _ (k : ℝ), Real.exp_natCast_mul,
    Real.exp_log (by positivity), inv_pow, div_inv_eq_mul]

/-- The upper tail: if the approximation of the distribution function has error at most `δ` for
every `k`, then the longest run is at least `ℓ + t`, for `ℓ = log (n (1 - p)) / log (1 / p)`, with
probability at most `p^t + δ`. -/
private theorem measureReal_logb_add_le_longestHeadRun_le {p : unitInterval} (h0 : 0 < p)
    (hp : p < 1) (hn : 0 < n) {δ : ℝ} (t : ℝ)
    (hδ : ∀ k : ℕ, |(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
      {y | longestHeadRun y < k} - Real.exp (-(n * (1 - p) * p ^ k))| ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {y | Real.logb (p : ℝ)⁻¹ (n * (1 - p)) + t ≤ longestHeadRun y} ≤
      Real.exp (-(Real.log (p : ℝ)⁻¹ * t)) + δ := by
  set ℓ := Real.logb (p : ℝ)⁻¹ (n * (1 - p))
  have ha : 0 < Real.log (p : ℝ)⁻¹ := Real.log_pos ((one_lt_inv₀ h0).2 hp)
  simp_rw [mul_pow_eq_exp_logb h0 hp hn] at hδ
  have hset : {y : Fin n → Bool | ℓ + t ≤ longestHeadRun y} =
      {y | longestHeadRun y < ⌈ℓ + t⌉₊}ᶜ := by
    ext y
    simp [Nat.ceil_le]
  rw [hset, probReal_compl_eq_one_sub (.of_discrete)]
  have h1 := (abs_le.1 (hδ ⌈ℓ + t⌉₊)).1
  have h2 := Real.one_sub_le_exp_neg (Real.exp (Real.log (p : ℝ)⁻¹ * (ℓ - ⌈ℓ + t⌉₊)))
  have h3 : Real.exp (Real.log (p : ℝ)⁻¹ * (ℓ - ⌈ℓ + t⌉₊)) ≤
      Real.exp (-(Real.log (p : ℝ)⁻¹ * t)) := by
    rw [← mul_neg]
    gcongr
    linarith [Nat.le_ceil (ℓ + t)]
  linarith

/-- The lower tail: if the approximation of the distribution function has error at most `δ` for
every `k`, then the longest run is at most `ℓ - t`, for `ℓ = log (n (1 - p)) / log (1 / p)`, with
probability at most `exp(-p^(1 - t)) + δ`. -/
private theorem measureReal_longestHeadRun_le_logb_sub_le {p : unitInterval} (h0 : 0 < p)
    (hp : p < 1) (hn : 0 < n) {δ : ℝ} (t : ℝ)
    (hδ : ∀ k : ℕ, |(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
      {y | longestHeadRun y < k} - Real.exp (-(n * (1 - p) * p ^ k))| ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {y | (longestHeadRun y : ℝ) ≤ Real.logb (p : ℝ)⁻¹ (n * (1 - p)) - t} ≤
      Real.exp (-Real.exp (Real.log (p : ℝ)⁻¹ * (t - 1))) + δ := by
  set ℓ := Real.logb (p : ℝ)⁻¹ (n * (1 - p))
  have ha : 0 < Real.log (p : ℝ)⁻¹ := Real.log_pos ((one_lt_inv₀ h0).2 hp)
  simp_rw [mul_pow_eq_exp_logb h0 hp hn] at hδ
  rcases lt_or_ge (ℓ - t) 0 with hneg | hpos
  · have hempty : {y : Fin n → Bool | (longestHeadRun y : ℝ) ≤ ℓ - t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦ (hneg.trans_le (Nat.cast_nonneg _)).not_ge hy
    rw [hempty, measureReal_empty]
    exact add_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans (hδ 0))
  have h1 := (abs_le.1 (hδ (⌊ℓ - t⌋₊ + 1))).2
  have h2 : Real.exp (-Real.exp (Real.log (p : ℝ)⁻¹ * (ℓ - (⌊ℓ - t⌋₊ + 1 : ℕ)))) ≤
      Real.exp (-Real.exp (Real.log (p : ℝ)⁻¹ * (t - 1))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ ha.le)))
    push_cast
    linarith [Nat.floor_le hpos]
  have hsub : {y : Fin n → Bool | (longestHeadRun y : ℝ) ≤ ℓ - t} ⊆
      {y | longestHeadRun y < ⌊ℓ - t⌋₊ + 1} := fun y hy ↦ Nat.lt_succ_of_le (Nat.le_floor hy)
  refine (measureReal_mono hsub).trans ?_
  linarith

/-- **The longest head run is near `log (n (1 - p)) / log (1 / p)`.** For `p < 1`, the longest run
of heads in `n` tosses is at distance less than `t` from `log (n (1 - p)) / log (1 / p)` with
probability tending to `1` as `n → ∞`, however slowly `t → ∞`. -/
theorem tendsto_measureReal_le_abs_longestHeadRun_sub_logb {p : unitInterval} (hp : p < 1)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
      {y | t n ≤ |(longestHeadRun y : ℝ) - Real.logb (p : ℝ)⁻¹ (n * (1 - p))|}) atTop (𝓝 0) := by
  rcases (unitInterval.nonneg' (t := p)).eq_or_lt with rfl | h0
  · -- for `p = 0` the longest run is `0` almost surely
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    have h1 : (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false 0).real
        {y | longestHeadRun y < 1} = 1 := by
      simpa [sub_eq_zero] using abs_measureReal_longestHeadRun_lt_sub_exp_le n 1 0
    have hsub : {y : Fin n → Bool | t n ≤ |(longestHeadRun y : ℝ) -
        Real.logb ((0 : unitInterval) : ℝ)⁻¹ (n * (1 - (0 : unitInterval)))|} ⊆
        {y | longestHeadRun y < 1}ᶜ := fun y hy hy0 ↦ by
      have h0 : longestHeadRun y = 0 := Nat.lt_one_iff.1 hy0
      exact htn.not_ge (by simpa [h0] using hy)
    refine (measureReal_mono_null hsub ?_).symm
    rw [probReal_compl_eq_one_sub (.of_discrete), h1, sub_self]
  have ha : 0 < Real.log (p : ℝ)⁻¹ := Real.log_pos ((one_lt_inv₀ h0).2 hp)
  have h1 : Tendsto (fun n ↦ Real.exp (-(Real.log (p : ℝ)⁻¹ * t n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop ha)
  have h2 : Tendsto (fun n ↦ Real.exp (-Real.exp (Real.log (p : ℝ)⁻¹ * (t n - 1)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp
      ((tendsto_atTop_add_const_right _ (-1) ht).const_mul_atTop ha))
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.1
    (tendstoUniformly_measureReal_longestHeadRun_lt_sub_exp hp) (ε / 4) (by linarith),
    h1.eventually_lt_const (show 0 < ε / 4 by linarith),
    h2.eventually_lt_const (show 0 < ε / 4 by linarith), eventually_gt_atTop 0] with n hu hn1 hn2 hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  have hδ := fun k ↦ (hu k).le
  simp only [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hδ
  set ℓ := Real.logb (p : ℝ)⁻¹ (n * (1 - p))
  have hsub : {y : Fin n → Bool | t n ≤ |(longestHeadRun y : ℝ) - ℓ|} ⊆
      {y | ℓ + t n ≤ longestHeadRun y} ∪ {y | (longestHeadRun y : ℝ) ≤ ℓ - t n} := fun y hy ↦
    (le_abs.1 hy).imp le_sub_iff_add_le'.1 fun h ↦ by
      rw [Set.mem_ofPred_eq]
      linarith
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt ?_
  linarith [measureReal_logb_add_le_longestHeadRun_le h0 hp hn (t n) hδ,
    measureReal_longestHeadRun_le_logb_sub_le h0 hp hn (t n) hδ]

/-- **The Erdős–Rényi law for the longest head run, in probability.** For `p < 1`, the length of
the longest run of heads in `n` tosses, divided by `log n`, tends to `1 / log (1 / p)` in
probability as `n → ∞`. -/
theorem tendsto_measureReal_le_abs_longestHeadRun_div_log_sub {p : unitInterval} (hp : p < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
      {y | ε ≤ |longestHeadRun y / Real.log n - (Real.log (p : ℝ)⁻¹)⁻¹|}) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp1 : (1 - p : ℝ) ≠ 0 := (sub_pos.2 (show (p : ℝ) < 1 from hp)).ne'
  -- `log (n (1 - p)) / log (1 / p)` and `log n / log (1 / p)` differ by a constant
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_le_abs_longestHeadRun_sub_logb hp (tendsto_atTop_add_const_right _
      (-|Real.log (1 - p) * (Real.log (p : ℝ)⁻¹)⁻¹|) (hlog.const_mul_atTop hε)))
  filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
  refine measureReal_mono fun y (hy : ε ≤ _) ↦ ?_
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set a := (Real.log (p : ℝ)⁻¹)⁻¹
  have h1 : ε * Real.log n ≤ |longestHeadRun y - Real.log n * a| := by
    calc _ ≤ |longestHeadRun y / Real.log n - a| * Real.log n := by gcongr
      _ = |(longestHeadRun y / Real.log n - a) * Real.log n| := by rw [abs_mul, abs_of_pos hn]
      _ = _ := by
        congr 1
        field_simp
  have h2 : Real.logb (p : ℝ)⁻¹ (n * (1 - p)) = Real.log n * a + Real.log (1 - p) * a := by
    rw [Real.logb, Real.log_mul hn' hp1, div_eq_mul_inv, add_mul]
  rw [Set.mem_ofPred_eq, h2]
  have h3 := abs_sub_le (longestHeadRun y : ℝ) (Real.log n * a + Real.log (1 - p) * a)
    (Real.log n * a)
  rw [add_sub_cancel_left] at h3
  linarith

end TauCeti.Probability
