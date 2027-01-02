/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.NumberTheory.ArithmeticDirichletSeries.SummatoryIntegral
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic

/-!
# Weighted prime sums and their Mellin smoothing

For weights `a : ℕ → E` in a real Banach space `E`, the weighted prime sum is

`weightedPrimeSum a x = Σ_{p ≤ x} (log p / p) • a p`,

the finite sum over Mathlib's `Nat.primesLE ⌊x⌋₊`. Real, signed and complex weights are all
instances of this one definition.

For weights bounded by `1` on primes and `η > 0`, the Mellin smoothing of this step function
recovers the prime series with the exponent shifted by `η`:

`Σ_p (log p / p^(1+η)) • a p = η ∫_{t > 1} t^(-1-η) • weightedPrimeSum a t dt`.

This is `TauCeti.hasSum_rpow_neg_smul`, the integral formula for a Dirichlet series in terms of its
summatory function, for the weight `(log n / n) • a n` supported on the primes: its summatory
function is `weightedPrimeSum a`. Mertens' first theorem bounds `‖weightedPrimeSum a t‖` by
`log t + (log 4 + 4)` for `t ≥ 1`, and integrating this bound against the Mellin weight (and
applying the Mellin identity) bounds the smoothed integral and shifted prime series by
`η⁻¹ + (log 4 + 4)` for `η > 0`.

## Main results

* `TauCeti.weightedPrimeSum`: the weighted prime sum `Σ_{p ≤ x} (log p / p) • a p`;
* `TauCeti.weightedPrimeSum_eq_zero_of_lt_two`: it vanishes for `x < 2`;
* `TauCeti.weightedPrimeSum_congr`: it depends on `a` only through its values at primes;
* `TauCeti.weightedPrimeSum_add`, `TauCeti.weightedPrimeSum_smul`, `TauCeti.weightedPrimeSum_neg`,
  `TauCeti.weightedPrimeSum_sub`: linearity in the weights;
* `TauCeti.norm_weightedPrimeSum_le_sum_primesLE`, `TauCeti.norm_weightedPrimeSum_le`,
  `TauCeti.norm_weightedPrimeSum_le_log_add`: comparison with `Σ_{p ≤ t} log p / p`, the
  elementary `(1 + log t)²` bound, and the linear Mertens bound `log t + (log 4 + 4)`;
* `TauCeti.weightedPrimeSum_le_rpow_mul_sum`: Rankin's comparison
  `weightedPrimeSum a x ≤ x^(σ-1) Σ_{p ≤ x} log p · a p / p^σ` for nonnegative real weights and
  `1 ≤ σ`;
* `TauCeti.integrableOn_rpow_smul_weightedPrimeSum`: Bochner integrability of `t^(-1-η) • A(t)`
  on `(1, ∞)`;
* `TauCeti.summable_weightedPrimeSeries`, `TauCeti.summable_primes_log_div_rpow`,
  `TauCeti.hasSum_weightedPrimeSeries`, `TauCeti.tsum_weightedPrimeSeries`: summability of
  `Σ_p (log p / p^(1+η)) • a p` and `Σ_p log p / p^(1+η)` over `Nat.Primes` and the Mellin
  identity;
* `TauCeti.norm_mellinWeightIntegral_weightedPrimeSum_le`,
  `TauCeti.tsum_primes_log_div_rpow_le`, `TauCeti.norm_tsum_weightedPrimeSeries_le`: the linear
  Mertens bound `η⁻¹ + (log 4 + 4)` on the Mellin-smoothed prime sum and shifted prime series.
-/

public section

open Filter MeasureTheory Real Set
open scoped Interval Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted prime sum `Σ_{p ≤ x} (log p / p) • a p`, as a finite sum over the primes in
`Nat.primesLE ⌊x⌋₊`. -/
noncomputable def weightedPrimeSum (a : ℕ → E) (x : ℝ) : E :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (log p / p) • a p

theorem weightedPrimeSum_def (a : ℕ → E) (x : ℝ) :
    weightedPrimeSum a x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (log p / p) • a p := (rfl)

theorem weightedPrimeSum_natCast (a : ℕ → E) (n : ℕ) :
    weightedPrimeSum a n = ∑ p ∈ Nat.primesLE n, (log p / p) • a p := by
  rw [weightedPrimeSum_def, Nat.floor_natCast]

/-- The weighted prime sum only sees the integer part of the cutoff. -/
theorem weightedPrimeSum_natFloor (a : ℕ → E) (x : ℝ) :
    weightedPrimeSum a ⌊x⌋₊ = weightedPrimeSum a x := by
  rw [weightedPrimeSum_natCast, weightedPrimeSum_def]

/-- The weighted prime sum is constant on `[n, n + 1)`. -/
theorem weightedPrimeSum_of_mem_Ico (a : ℕ → E) {n : ℕ} {x : ℝ} (hx : x ∈ Ico (n : ℝ) (n + 1)) :
    weightedPrimeSum a x = weightedPrimeSum a n := by
  rw [← weightedPrimeSum_natFloor, Nat.floor_eq_on_Ico n x hx]

/-- The weighted prime sum vanishes below the first prime. -/
theorem weightedPrimeSum_eq_zero_of_lt_two (a : ℕ → E) {x : ℝ} (hx : x < 2) :
    weightedPrimeSum a x = 0 := by
  have h : ⌊x⌋₊ < 2 := (Nat.floor_lt' two_ne_zero).2 (by exact_mod_cast hx)
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have := Nat.two_le_of_mem_primesLE hp
  have := Nat.le_of_mem_primesLE hp
  omega

/-- The recursion for the weighted prime sum at successive integers. -/
theorem weightedPrimeSum_natCast_succ (a : ℕ → E) (n : ℕ) :
    weightedPrimeSum a (n + 1 : ℕ) = weightedPrimeSum a n +
      if (n + 1).Prime then (log (n + 1 : ℕ) / (n + 1 : ℕ)) • a (n + 1) else 0 := by
  rw [weightedPrimeSum_natCast, weightedPrimeSum_natCast, Nat.primesLE_succ]
  split_ifs
  · rw [Finset.sum_insert (Nat.notMem_primesLE n), add_comm]
  · rw [add_zero]

/-- The weighted prime sum depends on the weights only through their values at primes. -/
theorem weightedPrimeSum_congr {a b : ℕ → E} (h : ∀ p, p.Prime → a p = b p) :
    weightedPrimeSum a = weightedPrimeSum b := by
  ext x
  exact Finset.sum_congr rfl fun p hp ↦ by rw [h p (Nat.prime_of_mem_primesLE hp)]

@[simp] theorem weightedPrimeSum_zero : weightedPrimeSum (0 : ℕ → E) = 0 := by
  ext x
  simp [weightedPrimeSum_def]

theorem weightedPrimeSum_add (a b : ℕ → E) :
    weightedPrimeSum (a + b) = weightedPrimeSum a + weightedPrimeSum b := by
  ext x
  simp [weightedPrimeSum_def, Finset.sum_add_distrib]

theorem weightedPrimeSum_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (a : ℕ → E) :
    weightedPrimeSum (c • a) = c • weightedPrimeSum a := by
  ext x
  simp [weightedPrimeSum_def, Finset.smul_sum, smul_comm _ c]

@[simp] theorem weightedPrimeSum_neg (a : ℕ → E) :
    weightedPrimeSum (-a) = -weightedPrimeSum a := by
  simpa using weightedPrimeSum_smul (-1 : ℝ) a

theorem weightedPrimeSum_sub (a b : ℕ → E) :
    weightedPrimeSum (a - b) = weightedPrimeSum a - weightedPrimeSum b := by
  rw [sub_eq_add_neg, weightedPrimeSum_add, weightedPrimeSum_neg, sub_eq_add_neg]

/-- Triangle-inequality bound comparing `weightedPrimeSum a t` to the unweighted logarithmic prime
sum `Σ_{p ≤ t} log p / p` when `‖a p‖ ≤ 1` on primes. -/
theorem norm_weightedPrimeSum_le_sum_primesLE {a : ℕ → E} (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1)
    (t : ℝ) :
    ‖weightedPrimeSum a t‖ ≤ ∑ p ∈ Nat.primesLE ⌊t⌋₊, log p / p := by
  rw [weightedPrimeSum_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le
  have hlp : 0 ≤ log p / p := div_nonneg (log_nonneg hp1) (by linarith)
  rw [norm_smul, norm_of_nonneg hlp]
  exact mul_le_of_le_one_right hlp (ha p (Nat.prime_of_mem_primesLE hp))

/-- The elementary bound `‖Σ_{p ≤ t} (log p / p) • a p‖ ≤ (1 + log t)²` for weights bounded by `1`
on primes, from `log p ≤ log t` and the harmonic bound `Σ_{k ≤ t} 1/k ≤ 1 + log t`. -/
theorem norm_weightedPrimeSum_le {a : ℕ → E} (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1) (t : ℝ) :
    ‖weightedPrimeSum a t‖ ≤ (1 + log t) ^ 2 := by
  rcases lt_or_ge t 2 with ht | ht
  · rw [weightedPrimeSum_eq_zero_of_lt_two a ht, norm_zero]
    positivity
  set n := ⌊t⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hnt : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlogn : 0 ≤ log n := log_nonneg (by exact_mod_cast hn1)
  have hlog : log n ≤ log t := log_le_log hn0 hnt
  calc ‖weightedPrimeSum a t‖
      ≤ ∑ p ∈ Nat.primesLE n, log p / p := norm_weightedPrimeSum_le_sum_primesLE ha t
    _ ≤ ∑ k ∈ Finset.Icc 1 n, log n * (k : ℝ)⁻¹ := by
        calc ∑ p ∈ Nat.primesLE n, log p / p ≤ ∑ p ∈ Nat.primesLE n, log n * (p : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp0 : (0 : ℝ) < p := by
                exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).trans' one_pos
              rw [div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_right (log_le_log hp0 ?_) (inv_nonneg.2 hp0.le)
              exact_mod_cast Nat.le_of_mem_primesLE hp
          _ ≤ ∑ k ∈ Finset.Icc 1 n, log n * (k : ℝ)⁻¹ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ by positivity
              rw [Nat.primesLE_eq_filter_Icc_one]
              exact Finset.filter_subset _ _
    _ = log n * harmonic n := by
        rw [← Finset.mul_sum]
        simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ log n * (1 + log n) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hlogn
    _ ≤ (1 + log t) ^ 2 := by nlinarith

/-- Linear Mertens bound for weighted prime sums: for weights bounded by `1` on primes and `t ≥ 1`,
`‖Σ_{p ≤ t} (log p / p) • a p‖ ≤ log t + (log 4 + 4)`. -/
theorem norm_weightedPrimeSum_le_log_add {a : ℕ → E} (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) :
    ‖weightedPrimeSum a t‖ ≤ log t + (log 4 + 4) :=
  (norm_weightedPrimeSum_le_sum_primesLE ha t).trans (Chebyshev.sum_primesLE_log_div_le ht)

/-- **Rankin's comparison.** For real weights nonnegative on primes and `1 ≤ σ`, the
weighted prime sum `Σ_{p ≤ x} (log p / p) a p` is at most `x^(σ-1) Σ_{p ≤ x} log p · a p / p^σ`,
since `p^(σ-1) ≤ x^(σ-1)` for every `p ≤ x`. -/
theorem weightedPrimeSum_le_rpow_mul_sum {a : ℕ → ℝ} (ha : ∀ p, p.Prime → 0 ≤ a p) {σ : ℝ}
    (hσ : 1 ≤ σ) (x : ℝ) :
    weightedPrimeSum a x ≤ x ^ (σ - 1) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, log p * a p / (p : ℝ) ^ σ := by
  rw [weightedPrimeSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  obtain ⟨hpx, hp⟩ := Nat.mem_primesLE.mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpos : 0 < (p : ℝ) ^ (σ - 1) := rpow_pos_of_pos hp0 _
  have hpow : (p : ℝ) ^ σ = p * (p : ℝ) ^ (σ - 1) := by
    rw [← rpow_one_add' hp0.le (by linarith), add_sub_cancel]
  have hle : 1 ≤ x ^ (σ - 1) / (p : ℝ) ^ (σ - 1) :=
    (one_le_div hpos).mpr
      (rpow_le_rpow hp0.le ((Nat.le_floor_iff' hp.ne_zero).mp hpx) (by linarith))
  have h : x ^ (σ - 1) * (log p * a p / (p : ℝ) ^ σ) =
      log p / p * a p * (x ^ (σ - 1) / (p : ℝ) ^ (σ - 1)) := by
    rw [hpow]
    field_simp
  rw [smul_eq_mul, h]
  exact le_mul_of_one_le_right (mul_nonneg (div_nonneg (log_natCast_nonneg p) hp0.le) (ha p hp)) hle

/-! ### The Mellin identity -/

/-- The weighted prime sum as a summatory function over `ℕ`. -/
private theorem summatory_indicator_prime_eq_weightedPrimeSum (a : ℕ → E) :
    summatory (fun n : ℕ ↦ n) ({p : ℕ | p.Prime}.indicator fun n ↦ (log n / n) • a n) =
      weightedPrimeSum a := by
  ext x
  rw [summatory_id_eq_sum_Icc (by simp), weightedPrimeSum_def, Nat.primesLE_eq_filter_Icc_one,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [indicator_apply]

/-- Twisting the weight `(log n / n) • a n` on the primes by `n ^ (-η)`. -/
private theorem rpow_neg_smul_indicator_prime (a : ℕ → E) (η : ℝ) (n : ℕ) :
    (n : ℝ) ^ (-η) • {p : ℕ | p.Prime}.indicator (fun n ↦ (log n / n) • a n) n =
      {p : ℕ | p.Prime}.indicator (fun n ↦ (log n / (n : ℝ) ^ (1 + η)) • a n) n := by
  by_cases hn : n.Prime
  · rw [indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn),
      indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn), smul_smul,
      rpow_neg_mul_log_div (by exact_mod_cast hn.pos)]
  · rw [indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn),
      indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn), smul_zero]

/-- For weights bounded by `1` on primes and `η > 0`, the weighted prime series, extended by zero to
all of `ℕ`, is absolutely summable. -/
private theorem summable_norm_indicator_weightedPrimeSeries {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a : ℕ → E}
    (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    Summable fun n ↦
      ‖{p : ℕ | p.Prime}.indicator (fun n ↦ (log n / (n : ℝ) ^ (1 + η)) • a n) n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_nat_rpow.2 (by linarith : -1 - η / 2 < -1)).mul_left (2 / η))
  by_cases hn : n.Prime
  · rw [indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hn)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.pos
    have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn.one_lt.le)
    rw [norm_smul, norm_of_nonneg (div_nonneg hlog (rpow_nonneg hn0.le _))]
    calc log n / (n : ℝ) ^ (1 + η) * ‖a n‖ ≤ log n / (n : ℝ) ^ (1 + η) :=
          mul_le_of_le_one_right (by positivity) (ha n hn)
      _ ≤ (n : ℝ) ^ (η / 2) / (η / 2) / (n : ℝ) ^ (1 + η) :=
          div_le_div_of_nonneg_right (log_le_rpow_div hn0.le (by positivity))
            (rpow_nonneg hn0.le _)
      _ = 2 / η * (n : ℝ) ^ (-1 - η / 2) := by
          rw [show -1 - η / 2 = η / 2 - (1 + η) by ring, rpow_sub hn0]
          field_simp
  · rw [indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hn), norm_zero]
    positivity

/-- For weights bounded by `1` on primes and `η > 0`, `t ↦ t^(-1-η) • A(t)` is Bochner integrable
on `(1, ∞)`. -/
theorem integrableOn_rpow_smul_weightedPrimeSum {a : ℕ → E} (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun t ↦ t ^ (-1 - η) • weightedPrimeSum a t) (Ioi 1) := by
  rw [← summatory_indicator_prime_eq_weightedPrimeSum]
  refine integrableOn_rpow_smul_summatory _ hη ?_
  simpa only [rpow_neg_smul_indicator_prime] using
    summable_norm_indicator_weightedPrimeSeries ha hη

/-- **The weighted-prime Mellin identity**: for weights bounded by `1` on primes and `η > 0`,
`Σ_p (log p / p^(1+η)) • a p = η ∫_{t > 1} t^(-1-η) • A(t) dt`. -/
theorem hasSum_weightedPrimeSeries [CompleteSpace E] {a : ℕ → E}
    (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    HasSum (fun p : Nat.Primes ↦ (log p / (p : ℝ) ^ (1 + η)) • a p)
      (mellinWeightIntegral η (weightedPrimeSum a)) := by
  have key := hasSum_rpow_neg_smul (fun n : ℕ ↦ n)
    (w := {p : ℕ | p.Prime}.indicator fun n ↦ (log n / n) • a n) (by simp) hη (by
      simpa only [rpow_neg_smul_indicator_prime] using
        summable_norm_indicator_weightedPrimeSeries ha hη)
  simp only [rpow_neg_smul_indicator_prime, summatory_indicator_prime_eq_weightedPrimeSum] at key
  exact hasSum_subtype_iff_indicator.2 key

/-- For weights bounded by `1` on primes and `η > 0`, `Σ_p (log p / p^(1+η)) • a p` is
summable. -/
theorem summable_weightedPrimeSeries {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a : ℕ → E}
    (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    Summable (fun p : Nat.Primes ↦ (log p / (p : ℝ) ^ (1 + η)) • a p) :=
  summable_subtype_iff_indicator.2 (summable_norm_indicator_weightedPrimeSeries ha hη).of_norm

/-- For `η > 0`, the shifted logarithmic prime series `Σ_p log p / p ^ (1 + η)` over `Nat.Primes`
is summable. -/
theorem summable_primes_log_div_rpow {η : ℝ} (hη : 0 < η) :
    Summable fun p : Nat.Primes ↦ log p / (p : ℝ) ^ (1 + η) := by
  simpa using summable_weightedPrimeSeries (a := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ by norm_num) hη

/-- The Mellin identity in `tsum` form. -/
theorem tsum_weightedPrimeSeries [CompleteSpace E] {a : ℕ → E}
    (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∑' p : Nat.Primes, (log p / (p : ℝ) ^ (1 + η)) • a p =
      mellinWeightIntegral η (weightedPrimeSum a) :=
  (hasSum_weightedPrimeSeries ha hη).tsum_eq

/-! ### Smoothed linear Mertens bounds -/

/-- Smoothed Mertens bound: for weights bounded by `1` on primes and `η > 0`,
`‖η ∫_{t > 1} t^(-1-η) • weightedPrimeSum a t dt‖ ≤ η⁻¹ + (log 4 + 4)`. -/
theorem norm_mellinWeightIntegral_weightedPrimeSum_le {a : ℕ → E}
    (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ‖mellinWeightIntegral η (weightedPrimeSum a)‖ ≤ η⁻¹ + (log 4 + 4) := by
  have hlog : IntegrableOn (fun t ↦ t ^ (-1 - η) • log t) (Ioi 1) :=
    integrableOn_rpow_mul_log hη
  have hconst : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - η) • (log 4 + 4)) (Ioi 1) :=
    (integrableOn_rpow_neg_one_sub hη).mul_const (log 4 + 4)
  calc ‖mellinWeightIntegral η (weightedPrimeSum a)‖
      ≤ mellinWeightIntegral η (log + fun _ ↦ log 4 + 4) := by
        refine norm_mellinWeightIntegral_le hη.le ?_ fun t ht ↦
          norm_weightedPrimeSum_le_log_add ha (le_of_lt ht)
        exact (hlog.add hconst).congr_fun (fun t _ ↦ by simp [smul_eq_mul, mul_add])
          measurableSet_Ioi
    _ = η⁻¹ + (log 4 + 4) := by
        rw [mellinWeightIntegral_add hlog hconst, mellinWeightIntegral_log hη,
          mellinWeightIntegral_const hη]

/-- Explicit upper bound on the shifted logarithmic prime series for `η > 0`:
`∑' p : Nat.Primes, log p / p ^ (1 + η) ≤ η⁻¹ + (log 4 + 4)`. -/
theorem tsum_primes_log_div_rpow_le {η : ℝ} (hη : 0 < η) :
    (∑' p : Nat.Primes, log p / (p : ℝ) ^ (1 + η)) ≤ η⁻¹ + (log 4 + 4) := by
  have h1 : ∀ p : ℕ, p.Prime → ‖(1 : ℝ)‖ ≤ 1 := fun _ _ ↦ by norm_num
  have heq : (∑' p : Nat.Primes, log p / (p : ℝ) ^ (1 + η)) =
      mellinWeightIntegral η (weightedPrimeSum fun _ ↦ (1 : ℝ)) := by
    simpa using tsum_weightedPrimeSeries (a := fun _ ↦ (1 : ℝ)) h1 hη
  rw [heq]
  exact (le_abs_self _).trans
    (by simpa using norm_mellinWeightIntegral_weightedPrimeSum_le (a := fun _ ↦ (1 : ℝ)) h1 hη)

/-- Norm bound on the shifted weighted prime series: for weights bounded by `1` on primes and
`η > 0`, `‖∑' p : Nat.Primes, (log p / p ^ (1 + η)) • a p‖ ≤ η⁻¹ + (log 4 + 4)`. -/
theorem norm_tsum_weightedPrimeSeries_le {a : ℕ → E} (ha : ∀ p, p.Prime → ‖a p‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ‖∑' p : Nat.Primes, (log p / (p : ℝ) ^ (1 + η)) • a p‖ ≤ η⁻¹ + (log 4 + 4) := by
  have hle (p : Nat.Primes) :
      ‖(log p / (p : ℝ) ^ (1 + η)) • a p‖ ≤ log p / (p : ℝ) ^ (1 + η) := by
    have hp0 : (0 : ℝ) < p := mod_cast p.prop.pos
    have hlp : 0 ≤ log p / (p : ℝ) ^ (1 + η) :=
      div_nonneg (log_nonneg (mod_cast p.prop.one_lt.le)) (rpow_nonneg hp0.le _)
    rw [norm_smul, norm_of_nonneg hlp]
    exact mul_le_of_le_one_right hlp (ha p p.prop)
  exact (tsum_of_norm_bounded (summable_primes_log_div_rpow hη).hasSum hle).trans
    (tsum_primes_log_div_rpow_le hη)

end TauCeti
