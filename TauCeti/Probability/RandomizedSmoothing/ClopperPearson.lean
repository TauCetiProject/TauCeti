/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Beta.Quantile
public import TauCeti.Probability.Distributions.Binomial.Complement
public import TauCeti.Probability.Distributions.Binomial.Tail
public import TauCeti.Statistics.Experiments.ConfidenceSets

/-!
# Clopper–Pearson lower confidence bounds

For `X ∼ Bin(N, q)` the upper tail `tail N k q = P(X ≥ k)` is, as a function of the success
probability `q ∈ [0, 1]`, the regularized incomplete beta function `I_q(k, N - k + 1)`. It is
monotone and continuous in `q`, and strictly increasing from `0` to `1` when `1 ≤ k ≤ N`.

The **Clopper–Pearson lower bound** after `k` successes in `N` trials at level `α` is
`cpLower α N k = sup {q ∈ [0, 1] | tail N k q ≤ α}`, with `sup ∅ = 0`. It is monotone in `k`, and
it is a lower confidence bound of level `1 - α`: for every true success probability `p`, the
event `p < cpLower α N K` has probability at most `α` under `K ∼ Bin(N, p)`. Reflecting the
count gives the corresponding upper bound `1 - cpLower α N (N - K)`.

For `1 ≤ k ≤ N` and `0 < α < 1` the bound is the `α`-quantile of the law `Beta(k, N - k + 1)`,
and after `N` successes in `N` trials it is `α ^ (1 / N)`.

These bounds turn a count of hits among Monte Carlo samples into a certified lower bound on the
underlying probability of a hit.

## Main definitions

* `TauCeti.Probability.RandomizedSmoothing.tail`: the binomial upper tail `P(X ≥ k)`.
* `TauCeti.Probability.RandomizedSmoothing.cpLower`: the Clopper–Pearson lower bound.

## Main results

* `TauCeti.Probability.RandomizedSmoothing.strictMono_tail`: for `1 ≤ k ≤ N` the tail is
  strictly increasing in the success probability.
* `TauCeti.Probability.RandomizedSmoothing.monotone_cpLower`: monotonicity in the count.
* `TauCeti.Probability.RandomizedSmoothing.binomial_real_lt_cpLower_le`: coverage.
* `TauCeti.Probability.RandomizedSmoothing.hasConfidenceCoverage_cpLower`: coverage, as a
  confidence set `{p | cpLower α N k ≤ p}` of coverage `1 - α`.
* `TauCeti.Probability.RandomizedSmoothing.cpLower_eq_quantile_betaMeasure`: the Beta quantile
  form.
* `TauCeti.Probability.RandomizedSmoothing.cpLower_self`: the closed form `α ^ (1 / N)` after
  `N` successes.

## References

* C. J. Clopper and E. S. Pearson, *The use of confidence or fiducial limits illustrated in the
  case of the binomial*, Biometrika **26** (1934), 404–413.
* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, Appendix.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace TauCeti.Probability.RandomizedSmoothing

/-! ### The binomial tail -/

/-- The upper tail `P(X ≥ k)` of a binomial variable `X ∼ Bin(N, q)`. -/
def tail (N k : ℕ) (q : I) : ℝ :=
  Bin(N, q).real {m | k ≤ m}

variable {α : ℝ} {N k : ℕ} {q : I}

/-- The defining formula of `tail`. -/
theorem tail_def (N k : ℕ) (q : I) : tail N k q = Bin(N, q).real {m | k ≤ m} := (rfl)

/-- The binomial tail is the regularized incomplete beta value `I_q(k, N - k + 1)`. -/
theorem tail_eq_regularizedIncompleteBeta (N k : ℕ) (q : I) :
    tail N k q = regularizedIncompleteBeta k ((N : ℝ) - k + 1) q :=
  binomial_tail_eq_regularizedIncompleteBeta q

/-- The binomial tail as a finite sum of binomial weights. -/
theorem tail_eq_sum (N k : ℕ) (q : I) :
    tail N k q = ∑ m ∈ Finset.Icc k N, (N.choose m : ℝ) * (q : ℝ) ^ m * (1 - q) ^ (N - m) := by
  rw [tail_eq_regularizedIncompleteBeta, sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta]

/-- The tail is a probability, so it is nonnegative. -/
theorem tail_nonneg (N k : ℕ) (q : I) : 0 ≤ tail N k q :=
  measureReal_nonneg

/-- The tail is a probability, so it is at most one. -/
theorem tail_le_one (N k : ℕ) (q : I) : tail N k q ≤ 1 :=
  measureReal_le_one

/-- At least zero successes is the sure event. -/
@[simp]
theorem tail_zero (N : ℕ) (q : I) : tail N 0 q = 1 := by
  simp [tail]

/-- More than `N` successes in `N` trials is impossible. -/
theorem tail_eq_zero_of_lt (h : N < k) (q : I) : tail N k q = 0 := by
  rw [tail_eq_regularizedIncompleteBeta]
  refine regularizedIncompleteBeta_eq_zero_of_nonpos_right ?_ _ _
  have : (N : ℝ) + 1 ≤ k := by exact_mod_cast h
  linarith

/-- At least one success has probability `1 - (1 - q) ^ N`. -/
theorem tail_one (N : ℕ) (q : I) : tail N 1 q = 1 - (1 - (q : ℝ)) ^ N := by
  have h : {m : ℕ | 1 ≤ m} = {0}ᶜ := by
    ext m
    simp [Nat.one_le_iff_ne_zero]
  rw [tail, h, probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero]

/-- The tail is antitone in the threshold. -/
theorem antitone_tail (N : ℕ) (q : I) : Antitone fun k => tail N k q :=
  fun _ _ h => measureReal_mono fun _ hm => le_trans h hm

/-- The tail is monotone in the success probability. -/
theorem monotone_tail (N k : ℕ) : Monotone (tail N k) := fun q r h => by
  simp only [tail_eq_regularizedIncompleteBeta]
  exact regularizedIncompleteBeta_monotone _ _ h

/-- The tail is continuous in the success probability. -/
theorem continuous_tail (N k : ℕ) : Continuous (tail N k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact continuous_const.congr fun q => (tail_zero N q).symm
  · exact ((continuous_regularizedIncompleteBeta (Nat.cast_ne_zero.2 hk.ne') _).comp
      continuous_subtypeVal).congr fun q => (tail_eq_regularizedIncompleteBeta N k q).symm

/-- For `1 ≤ k ≤ N` the tail is strictly increasing in the success probability. -/
theorem strictMono_tail (hk : 1 ≤ k) (hkN : k ≤ N) : StrictMono (tail N k) := fun q r h => by
  have ha : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : (0 : ℝ) < (N : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hkN
    linarith
  simp only [tail_eq_regularizedIncompleteBeta]
  exact strictMonoOn_regularizedIncompleteBeta ha hb q.property r.property h

/-- With success probability zero, at least one success is impossible. -/
theorem tail_prob_zero (N : ℕ) (hk : 1 ≤ k) : tail N k 0 = 0 := by
  rw [tail_eq_regularizedIncompleteBeta]
  exact regularizedIncompleteBeta_eq_zero_of_nonpos
    (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk)) _ le_rfl

/-- With success probability one, at least `k ≤ N` successes are sure. -/
theorem tail_prob_one (hkN : k ≤ N) : tail N k 1 = 1 := by
  rw [tail_eq_regularizedIncompleteBeta]
  refine regularizedIncompleteBeta_eq_one_of_one_le (Nat.cast_nonneg k) ?_ le_rfl
  have : (k : ℝ) ≤ N := by exact_mod_cast hkN
  linarith

/-! ### The Clopper–Pearson lower bound -/

/-- The **Clopper–Pearson lower bound** at level `α` after `k` successes in `N` trials: the
supremum of the success probabilities `q ∈ [0, 1]` under which at least `k` successes have
probability at most `α`. It is `0` when there is no such `q`. -/
def cpLower (α : ℝ) (N k : ℕ) : ℝ :=
  sSup (Subtype.val '' {q : I | tail N k q ≤ α})

/-- The defining formula of `cpLower`. -/
theorem cpLower_def (α : ℝ) (N k : ℕ) :
    cpLower α N k = sSup (Subtype.val '' {q : I | tail N k q ≤ α}) := (rfl)

/-- The success probabilities admitted by `cpLower` are bounded above by `1`. -/
private lemma bddAbove_image_tail_le (α : ℝ) (N k : ℕ) :
    BddAbove (Subtype.val '' {q : I | tail N k q ≤ α}) :=
  ⟨1, by rintro _ ⟨q, -, rfl⟩; exact unitInterval.le_one q⟩

/-- The Clopper–Pearson bound is nonnegative. -/
theorem cpLower_nonneg (α : ℝ) (N k : ℕ) : 0 ≤ cpLower α N k :=
  Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact unitInterval.nonneg q)

/-- The Clopper–Pearson bound is at most one. -/
theorem cpLower_le_one (α : ℝ) (N k : ℕ) : cpLower α N k ≤ 1 :=
  Real.sSup_le (by rintro _ ⟨q, -, rfl⟩; exact unitInterval.le_one q) zero_le_one

/-- The Clopper–Pearson bound is a success probability. -/
theorem cpLower_mem_unitInterval (α : ℝ) (N k : ℕ) : cpLower α N k ∈ I :=
  ⟨cpLower_nonneg α N k, cpLower_le_one α N k⟩

/-- A single evaluation of the tail certifies a lower bound for the Clopper–Pearson bound. -/
theorem le_cpLower_of_tail_le (h : tail N k q ≤ α) : (q : ℝ) ≤ cpLower α N k :=
  le_csSup (bddAbove_image_tail_le α N k) ⟨q, h, rfl⟩

/-- Below the Clopper–Pearson bound the tail is at most `α`. -/
theorem tail_le_of_lt_cpLower (h : (q : ℝ) < cpLower α N k) : tail N k q ≤ α := by
  rcases (Subtype.val '' {q : I | tail N k q ≤ α}).eq_empty_or_nonempty with he | hne
  · rw [cpLower_def, he, Real.sSup_empty] at h
    exact absurd (unitInterval.nonneg q) (not_le.2 h)
  · obtain ⟨_, ⟨r, hr, rfl⟩, hqr⟩ := exists_lt_of_lt_csSup hne h
    exact (monotone_tail N k (Subtype.coe_le_coe.1 hqr.le)).trans hr

/-- If even success probability zero gives a tail above `α`, the bound is `0`. -/
theorem cpLower_eq_zero_of_lt_tail (h : α < tail N k 0) : cpLower α N k = 0 := by
  refine le_antisymm (Real.sSup_nonpos ?_) (cpLower_nonneg α N k)
  rintro _ ⟨q, hq, rfl⟩
  exact absurd ((monotone_tail N k unitInterval.nonneg').trans hq) (not_le.2 h)

/-- When the tail at success probability zero is at most `α`, the supremum defining the
Clopper–Pearson bound is attained. -/
theorem tail_cpLower_le (h : tail N k 0 ≤ α) :
    tail N k ⟨cpLower α N k, cpLower_mem_unitInterval α N k⟩ ≤ α := by
  have hc : IsCompact (Subtype.val '' {q : I | tail N k q ≤ α}) :=
    ((isClosed_le (continuous_tail N k) continuous_const).isCompact).image
      continuous_subtypeVal
  obtain ⟨r, hr, hre⟩ := hc.sSup_mem ⟨_, 0, h, rfl⟩
  have : (⟨cpLower α N k, cpLower_mem_unitInterval α N k⟩ : I) = r := Subtype.ext hre.symm
  rwa [this]

/-- When the tail at success probability zero is at most `α`, the success probabilities below
the Clopper–Pearson bound are exactly those whose tail is at most `α`. -/
theorem le_cpLower_iff (h : tail N k 0 ≤ α) : (q : ℝ) ≤ cpLower α N k ↔ tail N k q ≤ α :=
  ⟨fun hq => (monotone_tail N k
    (hq : q ≤ ⟨cpLower α N k, cpLower_mem_unitInterval α N k⟩)).trans (tail_cpLower_le h),
    le_cpLower_of_tail_le⟩

/-- The Clopper–Pearson bound is monotone in the number of successes. -/
theorem monotone_cpLower (α : ℝ) (N : ℕ) : Monotone (cpLower α N) := fun _ _ h =>
  Real.sSup_le (by
    rintro _ ⟨q, hq, rfl⟩
    exact le_cpLower_of_tail_le ((antitone_tail N q h).trans hq)) (cpLower_nonneg _ _ _)

/-- At level `α ≥ 1` every success probability is admissible, and the bound is `1`. -/
theorem cpLower_eq_one_of_one_le (hα : 1 ≤ α) (N k : ℕ) : cpLower α N k = 1 :=
  le_antisymm (cpLower_le_one α N k)
    (le_cpLower_of_tail_le (q := 1) ((tail_le_one N k 1).trans hα))

/-- After more than `N` successes in `N` trials the bound is `1`. -/
theorem cpLower_eq_one_of_lt (hα : 0 ≤ α) (h : N < k) : cpLower α N k = 1 :=
  le_antisymm (cpLower_le_one α N k)
    (le_cpLower_of_tail_le (q := 1) ((tail_eq_zero_of_lt h 1).trans_le hα))

/-- With no successes the bound is `0` at every level `α < 1`. -/
theorem cpLower_zero (hα : α < 1) (N : ℕ) : cpLower α N 0 = 0 :=
  cpLower_eq_zero_of_lt_tail (by rwa [tail_zero])

/-- At level `α ≤ 0` the bound is `0` for every count `k ≤ N`. -/
theorem cpLower_eq_zero (hα : α ≤ 0) (hkN : k ≤ N) : cpLower α N k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact cpLower_zero (hα.trans_lt one_pos) N
  refine le_antisymm (Real.sSup_nonpos ?_) (cpLower_nonneg α N k)
  rintro _ ⟨q, hq, rfl⟩
  by_contra hpos
  have := strictMono_tail hk hkN (not_le.1 hpos : (0 : I) < q)
  rw [tail_prob_zero N hk] at this
  exact absurd (hq.trans hα) (not_le.2 this)

/-- For `1 ≤ k ≤ N` and `α ∈ [0, 1]` the tail at the Clopper–Pearson bound is exactly `α`. -/
theorem tail_cpLower (hk : 1 ≤ k) (hkN : k ≤ N) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    tail N k ⟨cpLower α N k, cpLower_mem_unitInterval α N k⟩ = α := by
  have h0 : tail N k 0 ≤ α := (tail_prob_zero N hk).trans_le hα₀
  refine le_antisymm (tail_cpLower_le h0) ?_
  have hα : α ∈ Icc (tail N k 0) (tail N k 1) := by
    rw [tail_prob_zero N hk, tail_prob_one hkN]
    exact ⟨hα₀, hα₁⟩
  obtain ⟨r, hr⟩ := intermediate_value_univ 0 1 (continuous_tail N k) hα
  have hrc : r ≤ ⟨cpLower α N k, cpLower_mem_unitInterval α N k⟩ := le_cpLower_of_tail_le hr.le
  exact hr.symm.trans_le (monotone_tail N k hrc)

/-- With no more than `N` successes and level `α < 1`, the bound is below `1`. -/
theorem cpLower_lt_one (hα : α < 1) (hkN : k ≤ N) : cpLower α N k < 1 := by
  rcases le_or_gt (tail N k 0) α with h | h
  · refine lt_of_le_of_ne (cpLower_le_one α N k) fun he => ?_
    have he' : (⟨cpLower α N k, cpLower_mem_unitInterval α N k⟩ : I) = 1 := Subtype.ext he
    have := tail_cpLower_le h
    rw [he', tail_prob_one hkN] at this
    linarith
  · rw [cpLower_eq_zero_of_lt_tail h]
    exact one_pos

/-! ### Coverage -/

/-- **Coverage of the Clopper–Pearson lower bound.** For every success probability `p`, the
bound computed from `K ∼ Bin(N, p)` exceeds `p` with probability at most `α`. -/
theorem binomial_real_lt_cpLower_le (hα : 0 ≤ α) (N : ℕ) (p : I) :
    Bin(N, p).real {k | (p : ℝ) < cpLower α N k} ≤ α := by
  classical
  rcases {k | (p : ℝ) < cpLower α N k}.eq_empty_or_nonempty with he | hne
  · rwa [he, measureReal_empty]
  -- the event is the upper set above its least element `k₀`
  have hS : {k | (p : ℝ) < cpLower α N k} = {k | Nat.find hne ≤ k} :=
    ext fun _ => ⟨fun hm => Nat.find_min' hne hm,
      fun hm => (Nat.find_spec hne).trans_le (monotone_cpLower α N hm)⟩
  rw [hS]
  exact tail_le_of_lt_cpLower (Nat.find_spec hne)

/-- The Clopper–Pearson confidence set `{p | cpLower α N k ≤ p}` has coverage `1 - α`. -/
theorem hasConfidenceCoverage_cpLower (hα : 0 ≤ α) (N : ℕ) :
    HasConfidenceCoverage (fun p : I => Bin(N, p)) (fun k => {p : I | cpLower α N k ≤ p}) α :=
  .mk (fun _ => .of_discrete) fun p => by
    have hc : {k | p ∈ {p : I | cpLower α N k ≤ p}} = {k | (p : ℝ) < cpLower α N k}ᶜ := by
      ext
      simp
    rw [hc, probReal_compl_eq_one_sub .of_discrete]
    linarith [binomial_real_lt_cpLower_le hα N p]

/-- **Coverage of the upper Clopper–Pearson bound** `1 - cpLower α N (N - k)`: it falls below
the success probability `p` with probability at most `α` under `Bin(N, p)`. -/
theorem binomial_real_one_sub_cpLower_sub_lt_le (hα : 0 ≤ α) (N : ℕ) (p : I) :
    Bin(N, p).real {k | 1 - cpLower α N (N - k) < p} ≤ α := by
  have h := binomial_real_lt_cpLower_le hα N (σ p)
  rw [← map_sub_binomial, map_measureReal_apply .of_discrete .of_discrete] at h
  convert h using 2
  ext k
  simp only [mem_ofPred_eq, mem_preimage, unitInterval.coe_symm_eq]
  constructor <;> intro <;> linarith

/-! ### Closed forms -/

/-- **The Clopper–Pearson bound is a Beta quantile.** For `1 ≤ k ≤ N` and `0 < α < 1` it is the
`α`-quantile of the law `Beta(k, N - k + 1)`. -/
theorem cpLower_eq_quantile_betaMeasure (hα : α ∈ Ioo 0 1) (hk : 1 ≤ k) (hkN : k ≤ N) :
    cpLower α N k = (betaMeasure k ((N : ℝ) - k + 1)).quantile α := by
  have ha : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : (0 : ℝ) < (N : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hkN
    linarith
  rw [quantile_betaMeasure ha hb hα]
  set x := inverseRegularizedIncompleteBeta k ((N : ℝ) - k + 1) α
  have hx := inverseRegularizedIncompleteBeta_mem_Ioo ha hb hα.1 hα.2
  have hxα : tail N k ⟨x, hx.1.le, hx.2.le⟩ = α := by
    rw [tail_eq_regularizedIncompleteBeta]
    exact regularizedIncompleteBeta_inverse ha hb hα.1 hα.2
  refine le_antisymm ?_ (le_cpLower_of_tail_le hxα.le)
  refine Subtype.coe_le_coe.2 (((strictMono_tail hk hkN).le_iff_le
    (a := ⟨cpLower α N k, cpLower_mem_unitInterval α N k⟩) (b := ⟨x, hx.1.le, hx.2.le⟩)).1 ?_)
  rw [hxα, tail_cpLower hk hkN hα.1.le hα.2.le]

/-- **All successes.** After `N ≥ 1` successes in `N` trials the bound is `α ^ (1 / N)`. -/
theorem cpLower_self (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hN : 1 ≤ N) :
    cpLower α N N = α ^ ((1 : ℝ) / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rcases hα₀.eq_or_lt with rfl | hα₀
  · rw [cpLower_eq_zero le_rfl le_rfl, Real.zero_rpow (one_div_pos.2 hN0).ne']
  rcases hα₁.eq_or_lt with rfl | hα₁
  · rw [cpLower_eq_one_of_one_le le_rfl, Real.one_rpow]
  rw [cpLower_eq_quantile_betaMeasure ⟨hα₀, hα₁⟩ hN le_rfl, sub_self, zero_add,
    quantile_betaMeasure_one_right hN0 ⟨hα₀, hα₁⟩, one_div]

/-- For `k ≤ N` the bound is at most `α ^ (1 / N)`, its value after `N` successes. -/
theorem cpLower_le_rpow (hα : 0 ≤ α) (hkN : k ≤ N) : cpLower α N k ≤ α ^ ((1 : ℝ) / N) := by
  rcases le_or_gt 1 α with h1 | h1
  · rw [cpLower_eq_one_of_one_le h1]
    exact Real.one_le_rpow h1 (by positivity)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.le_zero.1 hkN, cpLower_zero h1]
    exact Real.rpow_nonneg hα _
  · exact (monotone_cpLower α N hkN).trans_eq (cpLower_self hα h1.le hN)

end TauCeti.Probability.RandomizedSmoothing
