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

For `X ∼ Bin(N, q)` the upper tail is `tail N k q = P(X ≥ k)`. As a function of the success
probability `q ∈ [0, 1]` it is monotone and continuous, and strictly increasing from `0` to `1`
when `1 ≤ k ≤ N`; these facts about the binomial law are in
`TauCeti/Probability/Distributions/Binomial/Tail.lean`.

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
* `TauCeti.Probability.RandomizedSmoothing.cpLowerUnitInterval`: the same bound as a point of
  the unit interval, where the tail can be evaluated.

## Main results

* `TauCeti.Probability.RandomizedSmoothing.tail_cpLowerUnitInterval`: for `1 ≤ k ≤ N` the tail at
  the bound is `α`.
* `TauCeti.Probability.RandomizedSmoothing.monotone_cpLower`: monotonicity in the count.
* `TauCeti.Probability.RandomizedSmoothing.binomial_real_lt_cpLower_le`: coverage.
* `TauCeti.Probability.RandomizedSmoothing.hasConfidenceCoverage_cpLower`: coverage, as a
  confidence set `{p | cpLower α N k ≤ p}` of coverage `1 - α`.
* `TauCeti.Probability.RandomizedSmoothing.cpLower_eq_quantile_betaMeasure`: the Beta quantile
  form.
* `TauCeti.Probability.RandomizedSmoothing.cpLower_self`: the closed form `α ^ (1 / N)` after
  `N` successes.
* `TauCeti.Probability.RandomizedSmoothing.quantile_cpLower_le_quantile_rpow`: a quantile of a
  positive bound is at most the quantile of `α ^ (1 / N)`.

## References

* C. J. Clopper and E. S. Pearson, *The use of confidence or fiducial limits illustrated in the
  case of the binomial*, Biometrika **26** (1934), 404–413.
* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, Appendix.
* A prior formalization of binomial tails, the Clopper–Pearson bound and its coverage is in
  lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Certificates/Smoothing/CP.lean`, BSD-3 licensed). The definitions of `tail`
  and `cpLower` and the upper-set coverage argument follow this formalization.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace TauCeti.Probability.RandomizedSmoothing

/-! ### The binomial tail -/

/-- The upper tail `P(X ≥ k)` of a binomial variable `X ∼ Bin(N, q)`. Its properties as a function
of `q` and `k` are in `TauCeti/Probability/Distributions/Binomial/Tail.lean`. -/
def tail (N k : ℕ) (q : I) : ℝ :=
  Bin(N, q).real {m | k ≤ m}

variable {α : ℝ} {N k : ℕ} {q : I}

/-- The defining formula of `tail`. -/
theorem tail_def (N k : ℕ) (q : I) : tail N k q = Bin(N, q).real {m | k ≤ m} := (rfl)

/-- The tail is monotone in the success probability: `monotone_binomial_tail` for `tail`. -/
theorem monotone_tail (N k : ℕ) : Monotone (tail N k) :=
  monotone_binomial_tail N k

/-- The tail is antitone in the threshold: `antitone_binomial_tail` for `tail`. -/
theorem antitone_tail (N : ℕ) (q : I) : Antitone fun k => tail N k q :=
  antitone_binomial_tail N q

/-- The tail is continuous in the success probability: `continuous_binomial_tail` for `tail`. -/
theorem continuous_tail (N k : ℕ) : Continuous (tail N k) :=
  continuous_binomial_tail N k

/-- For `1 ≤ k ≤ N` the tail is strictly increasing in the success probability:
`strictMono_binomial_tail` for `tail`. -/
theorem strictMono_tail (hk : 1 ≤ k) (hkN : k ≤ N) : StrictMono (tail N k) :=
  strictMono_binomial_tail hk hkN

/-- At threshold `0` the tail is the whole law. -/
@[simp]
theorem tail_zero (N : ℕ) (q : I) : tail N 0 q = 1 := by
  simp [tail_def]

/-- At threshold `1` the tail is `1 - (1 - q) ^ N`: `binomial_tail_one` for `tail`. -/
theorem tail_one (N : ℕ) (q : I) : tail N 1 q = 1 - (1 - (q : ℝ)) ^ N :=
  binomial_tail_one N q

/-- Above `N` the tail vanishes: `binomial_tail_eq_zero_of_lt` for `tail`. -/
theorem tail_eq_zero_of_lt (h : N < k) (q : I) : tail N k q = 0 :=
  binomial_tail_eq_zero_of_lt h q

/-- The tail as a finite sum of binomial weights: `binomial_tail_eq_sum` for `tail`. -/
theorem tail_eq_sum (N k : ℕ) (q : I) :
    tail N k q = ∑ m ∈ Finset.Icc k N, (N.choose m : ℝ) * (q : ℝ) ^ m * (1 - q) ^ (N - m) :=
  binomial_tail_eq_sum q

/-- For `1 ≤ k` the tail at success probability `0` is `0`: `binomial_tail_prob_zero` for
`tail`. -/
theorem tail_prob_zero (N : ℕ) (hk : 1 ≤ k) : tail N k 0 = 0 :=
  binomial_tail_prob_zero N hk

/-- For `k ≤ N` the tail at success probability `1` is `1`: `binomial_tail_prob_one` for
`tail`. -/
theorem tail_prob_one (hkN : k ≤ N) : tail N k 1 = 1 :=
  binomial_tail_prob_one hkN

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

/-- The Clopper–Pearson bound as a point of the unit interval, where the tail can be evaluated. -/
def cpLowerUnitInterval (α : ℝ) (N k : ℕ) : I :=
  ⟨cpLower α N k, cpLower_mem_unitInterval α N k⟩

/-- The point `cpLowerUnitInterval α N k` of the unit interval is the real number
`cpLower α N k`. -/
@[simp]
theorem coe_cpLowerUnitInterval (α : ℝ) (N k : ℕ) :
    (cpLowerUnitInterval α N k : ℝ) = cpLower α N k := (rfl)

/-- A point of the unit interval lies below `cpLowerUnitInterval α N k` exactly when, as a real
number, it lies below `cpLower α N k`. -/
theorem le_cpLowerUnitInterval_iff : q ≤ cpLowerUnitInterval α N k ↔ (q : ℝ) ≤ cpLower α N k :=
  Subtype.coe_le_coe.symm

/-- A point of the unit interval lies above `cpLowerUnitInterval α N k` exactly when, as a real
number, it lies above `cpLower α N k`. -/
theorem cpLowerUnitInterval_le_iff : cpLowerUnitInterval α N k ≤ q ↔ cpLower α N k ≤ (q : ℝ) :=
  Subtype.coe_le_coe.symm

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
theorem tail_cpLowerUnitInterval_le (h : tail N k 0 ≤ α) :
    tail N k (cpLowerUnitInterval α N k) ≤ α := by
  have hc : IsCompact (Subtype.val '' {q : I | tail N k q ≤ α}) :=
    ((isClosed_le (continuous_tail N k) continuous_const).isCompact).image
      continuous_subtypeVal
  obtain ⟨r, hr, hre⟩ := hc.sSup_mem ⟨_, 0, h, rfl⟩
  have : cpLowerUnitInterval α N k = r :=
    Subtype.ext ((coe_cpLowerUnitInterval α N k).trans ((cpLower_def α N k).trans hre.symm))
  rwa [this]

/-- When the tail at success probability zero is at most `α`, the success probabilities below
the Clopper–Pearson bound are exactly those whose tail is at most `α`. -/
theorem le_cpLower_iff (h : tail N k 0 ≤ α) : (q : ℝ) ≤ cpLower α N k ↔ tail N k q ≤ α :=
  ⟨fun hq => (monotone_tail N k (le_cpLowerUnitInterval_iff.2 hq)).trans
    (tail_cpLowerUnitInterval_le h), le_cpLower_of_tail_le⟩

/-- The Clopper–Pearson bound is monotone in the number of successes. -/
theorem monotone_cpLower (α : ℝ) (N : ℕ) : Monotone (cpLower α N) := fun _ _ h =>
  Real.sSup_le (by
    rintro _ ⟨q, hq, rfl⟩
    exact le_cpLower_of_tail_le ((antitone_tail N q h).trans hq)) (cpLower_nonneg _ _ _)

/-- At level `α ≥ 1` every success probability is admissible, and the bound is `1`. -/
@[simp]
theorem cpLower_eq_one_of_one_le (hα : 1 ≤ α) (N k : ℕ) : cpLower α N k = 1 :=
  le_antisymm (cpLower_le_one α N k)
    (le_cpLower_of_tail_le (q := 1) (((tail_def N k 1).trans_le measureReal_le_one).trans hα))

/-- After more than `N` successes in `N` trials the bound is `1`. -/
@[simp]
theorem cpLower_eq_one_of_lt (hα : 0 ≤ α) (h : N < k) : cpLower α N k = 1 :=
  le_antisymm (cpLower_le_one α N k)
    (le_cpLower_of_tail_le (q := 1) ((tail_eq_zero_of_lt h 1).trans_le hα))

/-- With no successes the bound is `0` at every level `α < 1`. -/
@[simp]
theorem cpLower_zero (hα : α < 1) (N : ℕ) : cpLower α N 0 = 0 :=
  cpLower_eq_zero_of_lt_tail (by rwa [tail_zero])

/-- At level `α ≤ 0` the bound is `0` for every count `k ≤ N`. -/
@[simp]
theorem cpLower_eq_zero_of_nonpos (hα : α ≤ 0) (hkN : k ≤ N) : cpLower α N k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact cpLower_zero (hα.trans_lt one_pos) N
  refine le_antisymm (Real.sSup_nonpos ?_) (cpLower_nonneg α N k)
  rintro _ ⟨q, hq, rfl⟩
  by_contra hpos
  have hlt := (tail_prob_zero N hk).symm.trans_lt
    (strictMono_tail hk hkN (unitInterval.coe_pos.1 (not_le.1 hpos)))
  exact absurd (hq.trans hα) (not_le.2 hlt)

/-- For `1 ≤ k ≤ N` and `α ∈ [0, 1]` the tail at the Clopper–Pearson bound is exactly `α`. -/
theorem tail_cpLowerUnitInterval (hk : 1 ≤ k) (hkN : k ≤ N) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    tail N k (cpLowerUnitInterval α N k) = α := by
  have h0 : tail N k 0 ≤ α := (tail_prob_zero N hk).trans_le hα₀
  refine le_antisymm (tail_cpLowerUnitInterval_le h0) ?_
  have hα : α ∈ Icc (tail N k 0) (tail N k 1) := by
    rw [tail_prob_zero N hk, tail_prob_one hkN]
    exact ⟨hα₀, hα₁⟩
  obtain ⟨r, hr⟩ := intermediate_value_univ 0 1 (continuous_tail N k) hα
  have hrc : r ≤ cpLowerUnitInterval α N k :=
    le_cpLowerUnitInterval_iff.2 (le_cpLower_of_tail_le hr.le)
  exact hr.symm.trans_le (monotone_tail N k hrc)

/-- With no more than `N` successes and level `α < 1`, the bound is below `1`. -/
theorem cpLower_lt_one (hα : α < 1) (hkN : k ≤ N) : cpLower α N k < 1 := by
  rcases le_or_gt (tail N k 0) α with h | h
  · refine lt_of_le_of_ne (cpLower_le_one α N k) fun he => ?_
    have he' : cpLowerUnitInterval α N k = 1 :=
      Set.Icc.coe_eq_one.1 ((coe_cpLowerUnitInterval α N k).trans he)
    have := tail_cpLowerUnitInterval_le h
    rw [he', tail_prob_one hkN] at this
    linarith
  · rw [cpLower_eq_zero_of_lt_tail h]
    exact one_pos

/-! ### Coverage -/

/-- **Coverage of the Clopper–Pearson lower bound.** For every success probability `p`, the
bound computed from `K ∼ Bin(N, p)` exceeds `p` with probability at most `α`. -/
theorem binomial_real_lt_cpLower_le (hα : 0 ≤ α) (N : ℕ) (p : I) :
    Bin(N, p).real {k | (p : ℝ) < cpLower α N k} ≤ α := by
  -- the event is an upper set, so it is empty or the upper set above some `k₀`
  rcases (isUpperSet_setOfPred.2 fun _ _ h hp => hp.trans_le (monotone_cpLower α N h) :
    IsUpperSet {k | (p : ℝ) < cpLower α N k}).eq_empty_or_Ici with he | ⟨k₀, hk₀⟩
  · rwa [he, measureReal_empty]
  rw [hk₀, ← Ici_def, ← tail_def]
  exact tail_le_of_lt_cpLower (hk₀ ▸ mem_Ici.2 le_rfl : k₀ ∈ {k | (p : ℝ) < cpLower α N k})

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
    rw [tail_def, binomial_tail_eq_regularizedIncompleteBeta]
    exact regularizedIncompleteBeta_inverse ha hb hα.1 hα.2
  refine le_antisymm ?_ (le_cpLower_of_tail_le hxα.le)
  refine (cpLowerUnitInterval_le_iff (q := ⟨x, hx.1.le, hx.2.le⟩)).1
    ((strictMono_tail hk hkN).le_iff_le.1 ?_)
  exact ((tail_cpLowerUnitInterval hk hkN hα.1.le hα.2.le).trans hxα.symm).le

/-- **All successes.** For `α ∈ [0, 1]`, after `N ≥ 1` successes in `N` trials the bound is
`α ^ (1 / N)`. -/
theorem cpLower_self (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hN : 1 ≤ N) :
    cpLower α N N = α ^ ((1 : ℝ) / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rcases hα₀.eq_or_lt with rfl | hα₀
  · rw [cpLower_eq_zero_of_nonpos le_rfl le_rfl, Real.zero_rpow (one_div_pos.2 hN0).ne']
  rcases hα₁.eq_or_lt with rfl | hα₁
  · rw [cpLower_eq_one_of_one_le le_rfl, Real.one_rpow]
  rw [cpLower_eq_quantile_betaMeasure ⟨hα₀, hα₁⟩ hN le_rfl, sub_self, zero_add,
    quantile_betaMeasure_one_right hN0 ⟨hα₀, hα₁⟩, one_div]

/-- For `k ≤ N` the bound is at most `α ^ (1 / N)`, its value after `N` successes (for `N ≥ 1`
and `α ≤ 1`). -/
theorem cpLower_le_rpow (hα : 0 ≤ α) (hkN : k ≤ N) : cpLower α N k ≤ α ^ ((1 : ℝ) / N) := by
  rcases le_or_gt 1 α with h1 | h1
  · rw [cpLower_eq_one_of_one_le h1]
    exact Real.one_le_rpow h1 (by positivity)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.le_zero.1 hkN, cpLower_zero h1]
    exact Real.rpow_nonneg hα _
  · exact (monotone_cpLower α N hkN).trans_eq (cpLower_self hα h1.le hN)

/-- **The quantile of the bound.** For `α ∈ [0, 1)` and a count `k ≤ N` whose Clopper–Pearson
bound is positive, the `μ`-quantile of that bound is at most the `μ`-quantile of `α ^ (1 / N)`,
the bound after `N` successes in `N` trials. For `μ` the standard Gaussian law, multiplying by
`σ ≥ 0` bounds the radius `σ Φ⁻¹ q` of a randomized-smoothing certificate computed from `N`
samples by `σ Φ⁻¹ (α ^ (1 / N))`. -/
theorem quantile_cpLower_le_quantile_rpow (μ : Measure ℝ) (hα : α ∈ Ico 0 1) (hkN : k ≤ N)
    (h : 0 < cpLower α N k) : μ.quantile (cpLower α N k) ≤ μ.quantile (α ^ ((1 : ℝ) / N)) := by
  have hle := cpLower_le_rpow hα.1 hkN
  -- With no trials the bound is `0`, so `N ≥ 1` and `α ^ (1 / N) < 1`.
  have hN : 0 < N := Nat.pos_of_ne_zero fun hN => by
    subst hN
    rw [Nat.le_zero.1 hkN, cpLower_zero hα.2] at h
    exact h.false
  have hlt : α ^ ((1 : ℝ) / N) < 1 := Real.rpow_lt_one hα.1 hα.2 (by positivity)
  exact Measure.monotoneOn_quantile μ ⟨h, cpLower_lt_one hα.2 hkN⟩ ⟨h.trans_le hle, hlt⟩ hle

end TauCeti.Probability.RandomizedSmoothing
