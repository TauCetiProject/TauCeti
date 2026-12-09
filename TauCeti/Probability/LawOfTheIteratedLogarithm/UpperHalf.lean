/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LawOfTheIteratedLogarithm.TruncationRemainder
public import TauCeti.Probability.Moments.Bernstein.Maximal
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Analysis.SpecificLimits.FloorPow
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The upper half of the Hartman–Wintner law of the iterated logarithm

Let `X 0, X 1, …` be independent real random variables with mean `0`, let
`S n = ∑ k < n, X k` and `a n = √(2 * n * log (log n))`. This file proves the upper half of the
law of the iterated logarithm in two steps.

*Bounded summands.* Suppose that `E[X k ^ 2] ≤ v` for every `k` and that, for large `n`, every
summand `X k` with `k < n` is at most `η * √(n / log (log n))`. If `c > 0` satisfies
`v + √2 / 3 * η * c < c ^ 2`, then almost surely `S n ≤ c * a n` for all large `n`. The proof
follows Kolmogorov's: along the geometric blocks `n j = ⌊θ ^ j⌋₊` with `θ > 1` close to `1`, the
maximal Bernstein inequality bounds the probability that some `S k` with `k ≤ n (j + 1)` reaches
`c * a (n j)` by `(j * α) ^ (-ρ)` for some `α > 0` and `ρ > 1`, and the first Borel–Cantelli
lemma shows that almost surely this happens for only finitely many `j`. Since `a` is monotone,
every `n` with `n j < n ≤ n (j + 1)` then has `S n ≤ c * a n`. As `η → 0` the admissible `c`
approach `√v`; summands bounded by `o(√(n / log (log n)))` satisfy the hypothesis for every
`η > 0`, so for them every `c > √v` is admissible.

*Identically distributed summands.* If the `X k` are moreover identically distributed with
`E[X 0 ^ 2] = σ ^ 2 < ∞`, no bound on the summands is needed: truncating `X k` at
`η * √(k / log (log k))` and recentring (`TauCeti.Probability.centeredTruncation`) gives
bounded parts to which the first step applies with `v = σ ^ 2`, while the partial sums of the
remainders are almost surely `o(a n)`
(`TauCeti.Probability.ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log`).
Letting `η → 0` shows that almost surely the upper limit of `S n / a n` is at most `σ`, and,
applied to `-X`, that the lower limit is at least `-σ`. Upper and lower limits are taken in
`EReal`, where an unbounded sequence has upper limit `⊤`.

## Main results

* `ProbabilityTheory.iIndepFun.ae_eventually_sum_le_mul_sqrt_two_mul_log_log`: the bound for
  bounded summands;
* `TauCeti.Probability.ae_limsup_sum_div_sqrt_two_mul_log_log_le_of_identDistrib`: almost surely
  `limsup S n / a n ≤ σ` for independent identically distributed summands;
* `TauCeti.Probability.ae_neg_le_liminf_sum_div_sqrt_two_mul_log_log_of_identDistrib`: almost
  surely `-σ ≤ liminf S n / a n`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135, §2, pp. 132–133.
* P. Hartman and A. Wintner, *On the law of the iterated logarithm*, American Journal of
  Mathematics 63 (1941).
* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Theorem 8.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology NNReal ENNReal
open TauCeti.Probability (partialSum partialSum_apply)

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **One block of Kolmogorov's upper bound.** Let `X` be independent with mean `0`,
`E[X k ^ 2] ≤ v` and `X k ≤ η * √(N / log (log N))` for `k < N`, where `η, c > 0`. For
`n ≤ N` with `log (log n) > 0`, the probability that some `S k`, `k ≤ N`, reaches
`c * √(2 * n * log (log n))` is at most
`exp (-(c ^ 2 / (v + √2 / 3 * η * c) * (n / N) * log (log n)))`. -/
private theorem measureReal_exists_partialSum_ge_le (h_indep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) {v η c : ℝ}
    (hv : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v) (hη : 0 < η) (hc : 0 < c) {n N : ℕ} (hnN : n ≤ N)
    (hLn : 0 < log (log n)) (hb : ∀ k < N, ∀ᵐ ω ∂P, X k ω ≤ η * √(N / log (log N))) :
    P.real {ω | ∃ k ≤ N, c * √(2 * n * log (log n)) ≤ partialSum X k ω} ≤
      exp (-(c ^ 2 / (v + √2 / 3 * η * c) * (n / N) * log (log n))) := by
  have hv0 : 0 ≤ v := (integral_nonneg fun ω ↦ sq_nonneg (X 0 ω)).trans (hv 0)
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  -- `log (log n) > 0` forces `log n > 1`, hence `n > 1`.
  have hln : 1 < log (n : ℝ) := by
    by_contra h
    exact (not_lt.2 (log_nonpos (log_natCast_nonneg n) (not_lt.1 h))) hLn
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by
    rw [h, Nat.cast_zero, log_zero] at hln
    linarith)
  have hN : 0 < (N : ℝ) := hn.trans_le hnN'
  have hLN : log (log n) ≤ log (log N) :=
    log_le_log (zero_lt_one.trans hln) (log_le_log hn hnN')
  have hLN0 : 0 < log (log N) := hLn.trans_le hLN
  set D := v + √2 / 3 * η * c with hD_def
  have hD : 0 < D := by positivity
  set b := η * √(N / log (log N))
  set ε := c * √(2 * n * log (log n)) with hε_def
  set V := ∑ i ∈ range N, ∫ ω, X i ω ^ 2 ∂P
  have hε0 : 0 < ε := by positivity
  have hV0 : 0 ≤ V := sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hVN : V ≤ N * v := by
    simpa using sum_le_sum fun i (_ : i ∈ range N) ↦ hv i
  -- `b * ε ≤ √2 * η * c * N`, since `n * log (log n) ≤ N * log (log N)`.
  have hbε : b * ε ≤ √2 * η * c * N := by
    have hsq : √(N / log (log N)) * √(2 * n * log (log n)) ≤ √2 * N := by
      rw [← sqrt_mul (by positivity)]
      calc √(N / log (log N) * (2 * n * log (log n)))
          ≤ √(N / log (log N) * (2 * N * log (log N))) := by
            gcongr
        _ = √2 * N := by
            rw [show (N : ℝ) / log (log N) * (2 * N * log (log N)) = 2 * N ^ 2 by
              field_simp, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
              sqrt_sq hN.le]
    calc b * ε = η * c * (√(N / log (log N)) * √(2 * n * log (log n))) := by ring
      _ ≤ η * c * (√2 * N) := by gcongr
      _ = √2 * η * c * N := by ring
  have hden : 2 * (V + b * ε / 3) ≤ 2 * (N * D) := by
    rw [hD_def]
    nlinarith
  have hε2 : ε ^ 2 = c ^ 2 * (2 * n * log (log n)) := by
    rw [hε_def, mul_pow, sq_sqrt (by positivity)]
  refine (h_indep.measureReal_exists_partialSum_ge_le_of_ae_le (fun i _ ↦ hX i)
    (fun i _ ↦ hmean i) hb hε0.le).trans (exp_le_exp.2 ?_)
  rw [neg_div, neg_le_neg_iff]
  calc c ^ 2 / D * (n / N) * log (log n) = ε ^ 2 / (2 * (N * D)) := by
        rw [hε2]
        field_simp
    _ ≤ ε ^ 2 / (2 * (V + b * ε / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hden

/-- **Kolmogorov's blocks are summable.** Under the hypotheses of
`ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le` for all large `N`, if `θ > 1`
and `θ * (v + √2 / 3 * η * c) < c ^ 2`, then the probabilities that some `S k` with
`k ≤ ⌊θ ^ (j + 1)⌋₊` reaches `c * √(2 * n * log (log n))`, `n = ⌊θ ^ j⌋₊`, are summable in `j`:
they are eventually at most `(j * α) ^ (-ρ)` for some `α > 0` and `ρ > 1`. -/
private theorem summable_measureReal_exists_partialSum_ge (h_indep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) {v η c θ : ℝ}
    (hv : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v) (hη : 0 < η) (hc : 0 < c)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ᵐ ω ∂P, X k ω ≤ η * √(n / log (log n)))
    (hθ : 1 < θ) (hθD : θ * (v + √2 / 3 * η * c) < c ^ 2) :
    Summable fun j : ℕ ↦ P.real {ω | ∃ k ≤ ⌊θ ^ (j + 1)⌋₊,
      c * √(2 * ⌊θ ^ j⌋₊ * log (log ⌊θ ^ j⌋₊)) ≤ partialSum X k ω} := by
  have hv0 : 0 ≤ v := (integral_nonneg fun ω ↦ sq_nonneg (X 0 ω)).trans (hv 0)
  set D := v + √2 / 3 * η * c
  have hD : 0 < D := by positivity
  -- The exponent `ρ > 1` and the rate `α > 0` of the bound `(j * α) ^ (-ρ)`.
  set r := c ^ 2 / D with hr_def
  have hθr : 1 < r * θ⁻¹ := by
    rw [← div_eq_mul_inv, one_lt_div (by linarith), hr_def, lt_div_iff₀ hD]
    linarith
  set ρ := (1 + r * θ⁻¹) / 2 with hρ_def
  have hρ : 1 < ρ := by linarith
  have hρr : ρ < r * θ⁻¹ := by linarith
  set α := log θ / 2
  have hα : 0 < α := by have := log_pos hθ; positivity
  have hn_tendsto : Tendsto (fun j : ℕ ↦ ⌊θ ^ (j + 1)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hθ).comp (tendsto_add_atTop_nat 1))
  refine .of_norm_bounded_eventually_nat (g := fun j : ℕ ↦ ((j : ℝ) * α) ^ (-ρ)) ?_ ?_
  · simp_rw [mul_rpow (Nat.cast_nonneg _) hα.le]
    exact (summable_nat_rpow.2 (by linarith)).mul_right _
  filter_upwards [hn_tendsto.eventually hb,
    ((TauCeti.tendsto_nat_floor_pow_div_nat_floor_pow_succ hθ).const_mul r).eventually
      (lt_mem_nhds hρr),
    TauCeti.eventually_mul_le_log_nat_floor_pow hθ (half_lt_self (log_pos hθ)),
    (tendsto_natCast_atTop_atTop.atTop_mul_const hα).eventually_ge_atTop 2] with j hbj hrj
    hlj hj2
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hjα : 0 < (j : ℝ) * α := by linarith
  have hLj : log ((j : ℝ) * α) ≤ log (log ⌊θ ^ j⌋₊) := log_le_log hjα hlj
  have hLj0 : 0 < log ((j : ℝ) * α) := log_pos (by linarith)
  refine (measureReal_exists_partialSum_ge_le h_indep hX hmean hv hη hc
    (Nat.floor_le_floor (pow_le_pow_right₀ hθ.le (Nat.le_succ j))) (hLj0.trans_le hLj)
    hbj).trans ?_
  rw [rpow_def_of_pos hjα]
  gcongr
  calc log ((j : ℝ) * α) * -ρ = -(ρ * log ((j : ℝ) * α)) := by ring
    _ ≥ -(c ^ 2 / D * (⌊θ ^ j⌋₊ / ⌊θ ^ (j + 1)⌋₊) * log (log ⌊θ ^ j⌋₊)) := by
      gcongr

/-- Let `n` be monotone and unbounded and `a` monotone. If, for all large `j`, no `S k` with
`k ≤ n (j + 1)` reaches `c * a (n j)`, then `S m ≤ c * a m` for all large `m`: such an `m` lies in
a block `n j < m ≤ n (j + 1)` with `j` large, and `c * a (n j) ≤ c * a m`. -/
private theorem eventually_le_of_eventually_not_exists_ge {n : ℕ → ℕ} (hn_mono : Monotone n)
    (hn_tendsto : Tendsto n atTop atTop) {a S : ℕ → ℝ} (ha : Monotone a) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ j in atTop, ¬∃ k ≤ n (j + 1), c * a (n j) ≤ S k) :
    ∀ᶠ m in atTop, S m ≤ c * a m := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (n J)] with m hm
  by_contra hlt
  -- `j + 1` is the first index with `m ≤ n (j + 1)`.
  have hex : ∃ i, m ≤ n i := (hn_tendsto.eventually_ge_atTop m).exists
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    have h := Nat.find_spec hex
    rw [h0] at h
    exact absurd ((h.trans (hn_mono (Nat.zero_le J))).trans_lt hm) (lt_irrefl _)
  have hmj : m ≤ n (j + 1) := hj ▸ Nat.find_spec hex
  have hjm : n j < m := not_le.1 (Nat.find_min hex (by omega))
  have hJj : J ≤ j := by
    by_contra h
    exact absurd ((hmj.trans (hn_mono (Nat.succ_le_of_lt (not_le.1 h)))).trans_lt hm)
      (lt_irrefl _)
  exact hJ j hJj ⟨m, hmj, (mul_le_mul_of_nonneg_left (ha hjm.le) hc).trans (not_le.1 hlt).le⟩

/-- **Kolmogorov's upper bound for bounded summands.** Let `X` be an independent family of
square-integrable real random variables with mean `0` and `E[X k ^ 2] ≤ v`, and suppose that for
large `n` every `X k` with `k < n` is almost surely at most `η * √(n / log (log n))`, where
`η ≥ 0`. If `c > 0` and `v + √2 / 3 * η * c < c ^ 2`, then almost surely
`∑ k < n, X k ≤ c * √(2 * n * log (log n))` for all large `n`. -/
theorem ae_eventually_sum_le_mul_sqrt_two_mul_log_log (h_indep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) {v η c : ℝ}
    (hv : ∀ k, ∫ ω, X k ω ^ 2 ∂P ≤ v) (hη : 0 ≤ η)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ᵐ ω ∂P, X k ω ≤ η * √(n / log (log n)))
    (hc : 0 < c) (hcv : v + √2 / 3 * η * c < c ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∑ k ∈ range n, X k ω ≤ c * √(2 * n * log (log n)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hv0 : 0 ≤ v := (integral_nonneg fun ω ↦ sq_nonneg (X 0 ω)).trans (hv 0)
  have hsqrt2 : √2 / 3 < 1 := by
    rw [div_lt_one three_pos, sqrt_lt' three_pos]
    norm_num
  -- Enlarge `η` to `η + t > 0`, keeping `D = v + √2 / 3 * (η + t) * c < c ^ 2`.
  set t := (c ^ 2 - (v + √2 / 3 * η * c)) / c
  have ht : 0 < t := div_pos (by linarith) hc
  have hDc : v + √2 / 3 * (η + t) * c < c ^ 2 := by
    have h : t * c = c ^ 2 - (v + √2 / 3 * η * c) := div_mul_cancel₀ _ hc.ne'
    nlinarith
  have hb' : ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ᵐ ω ∂P, X k ω ≤ (η + t) * √(n / log (log n)) := by
    filter_upwards [hb] with n hn k hk
    filter_upwards [hn k hk] with ω hω
    exact hω.trans (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
  -- Blocks of ratio `θ = (1 + c ^ 2 / D) / 2`, so that `θ * D < c ^ 2`.
  set D := v + √2 / 3 * (η + t) * c
  have hD : 0 < D := by positivity
  set θ := (1 + c ^ 2 / D) / 2 with hθ_def
  have hcD : 1 < c ^ 2 / D := (one_lt_div hD).2 hDc
  have hθ : 1 < θ := by linarith
  have hθD : θ * D < c ^ 2 := by
    have : θ * D = (D + c ^ 2) / 2 := by
      rw [hθ_def]
      field_simp
    linarith
  have hsum := summable_measureReal_exists_partialSum_ge h_indep hX hmean hv
    (by positivity : 0 < η + t) hc hb' hθ hθD
  -- First Borel–Cantelli lemma: almost surely only finitely many block events occur.
  have hBC := TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le hsum
    (.of_forall fun _ ↦ le_rfl)
  have ha : Monotone fun k : ℕ ↦ √(2 * k * log (log k)) := fun m n hmn ↦ by
    simpa only [mul_assoc, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] using
      mul_le_mul_of_nonneg_left (TauCeti.monotone_sqrt_mul_log_log hmn) (sqrt_nonneg 2)
  filter_upwards [hBC] with ω hω
  simpa only [partialSum_apply] using eventually_le_of_eventually_not_exists_ge
    (fun i j hij ↦ Nat.floor_le_floor (pow_le_pow_right₀ hθ.le hij))
    (tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hθ)) ha hc.le hω

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **The bounded parts in the Hartman–Wintner law.** Let `X` be independent and identically
distributed with `E[X 0 ^ 2] = v < ∞`, truncate `X k` at `η * √(k / log (log k))` and recentre.
If `η, c > 0` and `v + √2 / 3 * (2 * η) * c < c ^ 2`, then almost surely the partial sums of the
truncations are at most `c * √(2 * n * log (log n))` for all large `n`. -/
private theorem ae_eventually_sum_centeredTruncation_le (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hcv : ∫ ω, X 0 ω ^ 2 ∂P + √2 / 3 * (2 * η) * c < c ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∑ k ∈ range n,
      centeredTruncation (X k) P (η * √(k / log (log k))).toNNReal ω ≤
        c * √(2 * n * log (log n)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set r : ℕ → ℝ≥0 := fun k ↦ (η * √(k / log (log k))).toNNReal with hr_def
  have hXk (k : ℕ) : MemLp (X k) 2 P := (hident k).memLp_iff.2 hX
  have hYv (k : ℕ) : ∫ ω, centeredTruncation (X k) P (r k) ω ^ 2 ∂P ≤ ∫ ω, X 0 ω ^ 2 ∂P := by
    have h := (hXk k).integral_norm_centeredTruncation_sq_le (r k)
    simp only [Real.norm_eq_abs, sq_abs] at h
    refine h.trans_eq ?_
    simpa only [Function.comp_def, id] using
      ((hident k).comp (measurable_id.pow_const 2)).integral_eq
  -- For large `n`, the truncations with `k < n` are bounded by `2 * η * √(n / log (log n))`.
  have hYb : ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ᵐ ω ∂P,
      centeredTruncation (X k) P (r k) ω ≤ 2 * η * √(n / log (log n)) := by
    filter_upwards [TauCeti.eventually_forall_lt_div_log_log_le] with n hn k hk
    refine .of_forall fun ω ↦ ?_
    calc centeredTruncation (X k) P (r k) ω ≤ ‖centeredTruncation (X k) P (r k) ω‖ :=
          Real.le_norm_self _
      _ ≤ 2 * r k := norm_centeredTruncation_le _ _
      _ = 2 * (η * √(k / log (log k))) := by
          rw [hr_def, Real.coe_toNNReal _ (by positivity)]
      _ ≤ 2 * η * √(n / log (log n)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hn k hk)) hη.le) zero_le_two
  exact (hindep.centeredTruncation r).ae_eventually_sum_le_mul_sqrt_two_mul_log_log
    (fun k ↦ (hXk k).aestronglyMeasurable.memLp_centeredTruncation (r k))
    (fun k ↦ (hXk k).aestronglyMeasurable.integral_centeredTruncation (r k)) hYv
    (by positivity) hYb hc hcv

/-- For independent identically distributed summands with mean `0` and second moment `v` and for
`δ > 0`, almost surely `S n / √(2 * n * log (log n)) ≤ √v + 2 * δ` for all large `n`. -/
private theorem ae_eventually_sum_div_le_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) ≤
      √(∫ ω, X 0 ω ^ 2 ∂P) + 2 * δ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set v := ∫ ω, X 0 ω ^ 2 ∂P
  have hv0 : 0 ≤ v := integral_nonneg fun ω ↦ sq_nonneg _
  -- Truncate at level `η * √(k / log (log k))` with `2 * η * c = δ ^ 2`, `c = √v + δ`.
  set c := √v + δ with hc_def
  have hc : 0 < c := by positivity
  set η := δ ^ 2 / (2 * c) with hη_def
  have hη : 0 < η := by positivity
  have hcv : v + √2 / 3 * (2 * η) * c < c ^ 2 := by
    have hsqrt2 : √2 / 3 < 1 := by
      rw [div_lt_one three_pos, sqrt_lt' three_pos]
      norm_num
    have h2 : 2 * η * c = δ ^ 2 := by
      rw [hη_def]
      field_simp
    have hsq : √v ^ 2 = v := sq_sqrt hv0
    rw [mul_assoc, h2, hc_def]
    nlinarith [sqrt_nonneg v, sq_pos_of_pos hδ]
  -- The bounded parts are at most `c * √(2 * n * log (log n))`, and the remainders have partial
  -- sums `o(√(n * log (log n)))`.
  have hA := ae_eventually_sum_centeredTruncation_le hident hX hindep hη hc hcv
  have hR := ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log hident hX hη
  have hint (k : ℕ) : ∫ ω, X k ω ∂P = 0 := (hident k).integral_eq.trans hmean
  filter_upwards [hA, hR] with ω hAω hRω
  simp only [hint, sub_zero] at hRω
  filter_upwards [hAω, hRω.eventually (gt_mem_nhds hδ),
    TauCeti.tendsto_sqrt_mul_log_log.eventually_gt_atTop 0] with n hAn hRn hpos
  have hnL : 0 < (n : ℝ) * log (log n) := sqrt_pos.1 hpos
  have ha : √(n * log (log n)) ≤ √(2 * n * log (log n)) :=
    sqrt_le_sqrt (by nlinarith)
  have hapos : 0 < √(2 * n * log (log n)) := hpos.trans_le ha
  rw [div_lt_iff₀ hpos, sum_sub_distrib] at hRn
  rw [div_le_iff₀ hapos, ← sub_add_cancel (∑ k ∈ range n, X k ω)
    (∑ k ∈ range n, centeredTruncation (X k) P (η * √(k / log (log k))).toNNReal ω)]
  nlinarith [mul_le_mul_of_nonneg_left ha hδ.le]

/-- **The upper half of the Hartman–Wintner law of the iterated logarithm.** Let `X 0, X 1, …`
be independent and identically distributed with `E[X 0] = 0` and `E[X 0 ^ 2] = σ ^ 2 < ∞`. Then
almost surely the upper limit of `(∑ k < n, X k) / √(2 * n * log (log n))`, taken in `EReal`, is
at most `σ`. -/
theorem ae_limsup_sum_div_sqrt_two_mul_log_log_le_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
      (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal)) atTop ≤
        (√(∫ ω, X 0 ω ^ 2 ∂P) : EReal) := by
  set σ := √(∫ ω, X 0 ω ^ 2 ∂P)
  have h := ae_all_iff.2 fun m : ℕ ↦ ae_eventually_sum_div_le_of_identDistrib hident hX hmean
    hindep (δ := 1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  filter_upwards [h] with ω hω
  have hlim : Tendsto (fun m : ℕ ↦ ((σ + 2 * (1 / ((m : ℝ) + 1)) : ℝ) : EReal)) atTop
      (𝓝 (σ : EReal)) := by
    have h0 := tendsto_const_nhds (x := σ) |>.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
    rw [mul_zero, add_zero] at h0
    exact (continuous_coe_real_ereal.tendsto σ).comp h0
  exact ge_of_tendsto' hlim fun m ↦ limsup_le_of_le (by isBoundedDefault)
    ((hω m).mono fun n hn ↦ EReal.coe_le_coe_iff.2 hn)

/-- **The lower half of the bound in the Hartman–Wintner law.** Let `X 0, X 1, …` be independent
and identically distributed with `E[X 0] = 0` and `E[X 0 ^ 2] = σ ^ 2 < ∞`. Then almost surely the
lower limit of `(∑ k < n, X k) / √(2 * n * log (log n))`, taken in `EReal`, is at least `-σ`. -/
theorem ae_neg_le_liminf_sum_div_sqrt_two_mul_log_log_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, -(√(∫ ω, X 0 ω ^ 2 ∂P) : EReal) ≤ liminf (fun n : ℕ ↦
      (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal)) atTop := by
  have h := ae_limsup_sum_div_sqrt_two_mul_log_log_le_of_identDistrib (X := -X)
    (fun k ↦ (hident k).comp measurable_neg) hX.neg (by simpa [integral_neg] using hmean)
    (hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
  filter_upwards [h] with ω hω
  simp only [Pi.neg_apply, sum_neg_distrib, neg_div, EReal.coe_neg, neg_sq] at hω
  rw [EReal.neg_le, ← EReal.limsup_neg]
  exact hω

end TauCeti.Probability
