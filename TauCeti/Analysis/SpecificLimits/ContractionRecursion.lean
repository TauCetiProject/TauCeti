/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.SpecificLimits.Averaging
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Linear contraction, quadratic, and scale recursions

This file develops real-sequence and continuous scale recursions in three stages:

1. **Linear contraction recursions** `c (n + 1) ≤ q * c n + e (n + 1)` with `q < 1`, yielding
   quantitative geometric decay (`TauCeti.le_geom_add_of_contract`, via
   `TauCeti.le_arithGeom_of_le_mul_add`), convergence to zero (`TauCeti.tendsto_zero_of_contract`,
   via `TauCeti.tendsto_zero_of_succ_eq_one_sub_smul_add_smul`), quantitative partial-sum bounds
   (`TauCeti.sum_range_le_of_contract`), and summability (`TauCeti.summable_of_contract`).
2. **Discrete quadratic recursions** `a (n + 1) ≤ a n ^ 2 + b (n + 1)` on `ℕ → ℝ` with `a ≥ 0`,
   `a 0 ≤ 1 / 2`, and `b (n + 1) ≤ 1 / 4`: the invariant bound `a n ≤ 1 / 2`
   (`TauCeti.seq_le_half`), the linear halving bound `a (n + 1) ≤ a n / 2 + b (n + 1)`
   (`TauCeti.seq_succ_le_half_add`), convergence to zero (`TauCeti.tendsto_zero_of_sq_recursion`),
   and arbitrarily weighted summability `∑ ρ ^ n * a n` (`TauCeti.summable_of_sq_recursion`).
3. **Continuous scale recursions** `f α ≤ f (α / s) ^ 2 + g α` for an arbitrary scale factor
   `s > 1`, derived along geometric orbits `k ↦ s ^ k * β` from the discrete results: the invariant
   bound (`TauCeti.scale_le_half`), linear halving bound (`TauCeti.scale_le_half_add`),
   quantitative decay (`TauCeti.scale_le_half_pow_add`), convergence to zero
   (`TauCeti.tendsto_zero_of_scale_recursion`), and weighted summability along geometric orbits
   (`TauCeti.summable_of_scale_recursion`).

## Main results

* `TauCeti.le_geom_add_of_contract`, `TauCeti.tendsto_zero_of_contract`,
  `TauCeti.sum_range_le_of_contract`, `TauCeti.summable_of_contract`: quantitative decay,
  convergence to zero, partial-sum bounds, and summability for linear contraction recursions.
* `TauCeti.seq_le_half`, `TauCeti.seq_succ_le_half_add`, `TauCeti.tendsto_zero_of_sq_recursion`,
  `TauCeti.summable_of_sq_recursion`: the discrete quadratic recursion.
* `TauCeti.scale_le_half`, `TauCeti.scale_le_half_add`, `TauCeti.scale_le_half_pow_add`,
  `TauCeti.tendsto_zero_of_scale_recursion`, `TauCeti.summable_of_scale_recursion`: the continuous
  scale recursion for any scale factor `s > 1`.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220, Lemma 3.7.
* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017), Lemma 13.
-/

public section

open Filter Set Topology

namespace TauCeti

/-! ### Linear contraction recursions -/

/-- Quantitative geometric decay for a linear contraction `a (j + 1) ≤ q * a j + δ` with
`0 ≤ q < 1` and `0 ≤ δ`: `a k ≤ q ^ k * a 0 + δ / (1 - q)`. -/
theorem le_geom_add_of_contract {a : ℕ → ℝ} {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hδ : 0 ≤ δ)
    (k : ℕ) (h : ∀ j < k, a (j + 1) ≤ q * a j + δ) :
    a k ≤ q ^ k * a 0 + δ / (1 - q) := by
  have h1 := le_arithGeom_of_le_mul_add hq0 k h
  rw [arithGeom_eq hq1.ne k] at h1
  have hnonneg : 0 ≤ q ^ k * (δ / (1 - q)) :=
    mul_nonneg (pow_nonneg hq0 k) (div_nonneg hδ (sub_pos.2 hq1).le)
  linarith

/-- A sequence that is eventually nonnegative and satisfies an eventual linear contraction
`a (n + 1) ≤ q * a n + b (n + 1)` with `q < 1` and `b → 0` tends to `0`. -/
theorem tendsto_zero_of_contract {a b : ℕ → ℝ} {q : ℝ} {N : ℕ}
    (hq : q < 1) (ha0 : ∀ n, N ≤ n → 0 ≤ a n)
    (hab : ∀ n, N ≤ n → a (n + 1) ≤ q * a n + b (n + 1))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  set q' : ℝ := max q 0
  have hq'0 : 0 ≤ q' := le_max_right q 0
  have hq'1 : q' < 1 := max_lt hq one_pos
  have h1q : 0 < 1 - q' := sub_pos.2 hq'1
  let z : ℕ → ℝ := Nat.rec (a N) fun k zk ↦ q' * zk + b (N + k + 1)
  have hle (k : ℕ) : a (N + k) ≤ z k := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have hstep : a (N + k + 1) ≤ q' * a (N + k) + b (N + k + 1) :=
        (hab (N + k) (Nat.le_add_right N k)).trans (by
          gcongr
          · exact ha0 _ (Nat.le_add_right N k)
          · exact le_max_left q 0)
      calc a (N + (k + 1)) = a (N + k + 1) := by rw [Nat.add_assoc]
        _ ≤ q' * a (N + k) + b (N + k + 1) := hstep
        _ ≤ q' * z k + b (N + k + 1) := by gcongr
        _ = z (k + 1) := rfl
  have hz : Tendsto z atTop (𝓝 0) := by
    refine tendsto_zero_of_succ_eq_one_sub_smul_add_smul
      (α := fun _ ↦ 1 - q') (r := fun k ↦ b (N + k + 1) / (1 - q'))
      (.of_forall fun _ ↦ h1q.le) (.of_forall fun _ ↦ by linarith) ?_ ?_ fun k ↦ ?_
    · intro hs
      have h0 := tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds
      linarith
    · have hshift : Tendsto (fun k ↦ b (N + k + 1)) atTop (𝓝 0) :=
        hb.comp (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ N + k + 1 by omega) tendsto_id)
      simpa using hshift.div_const (1 - q')
    · simp only [smul_eq_mul, sub_sub_cancel, mul_div_cancel₀ _ h1q.ne']
      rfl
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  exact squeeze_zero (fun k ↦ ha0 (k + N) (Nat.le_add_left N k))
    (fun k ↦ by simpa only [Nat.add_comm] using hle k) hz

/-- Quantitative partial-sum bound for a linear contraction `c (n + 1) ≤ q * c n + e (n + 1)`
with `0 ≤ q < 1`, `0 ≤ c N`, and summable `e`. -/
theorem sum_range_le_of_contract {c e : ℕ → ℝ} {q : ℝ} {N : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hcN : 0 ≤ c N) (he : Summable e)
    (h : ∀ n, N ≤ n → c (n + 1) ≤ q * c n + e (n + 1)) (K : ℕ) :
    ∑ k ∈ Finset.range K, c (k + N) ≤ (c N + ∑' k, |e (k + N + 1)|) / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hs : Summable fun k ↦ |e (k + N + 1)| := by
    simpa only [add_assoc] using (summable_nat_add_iff (N + 1)).2 he.abs
  set B : ℝ := c N + ∑' k, |e (k + N + 1)|
  have hB : 0 ≤ B := add_nonneg hcN (tsum_nonneg fun _ ↦ abs_nonneg _)
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg hB h1q.le
  | succ K ih =>
    have hstep : ∑ k ∈ Finset.range K, c (k + 1 + N) ≤
        q * ∑ k ∈ Finset.range K, c (k + N) + ∑ k ∈ Finset.range K, |e (k + N + 1)| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := h (k + N) (Nat.le_add_left N k)
      have h2 : e (k + N + 1) ≤ |e (k + N + 1)| := le_abs_self _
      rw [show k + 1 + N = k + N + 1 by omega]
      linarith
    have hE : ∑ k ∈ Finset.range K, |e (k + N + 1)| ≤ ∑' k, |e (k + N + 1)| :=
      hs.sum_le_tsum (Finset.range K) fun _ _ ↦ abs_nonneg _
    have hqih : q * ∑ k ∈ Finset.range K, c (k + N) ≤ q * (B / (1 - q)) :=
      mul_le_mul_of_nonneg_left ih hq0
    have halg : B + q * (B / (1 - q)) = B / (1 - q) := by
      field_simp [h1q.ne']
      ring
    rw [Finset.sum_range_succ', zero_add]
    linarith

/-- An eventually nonnegative sequence satisfying `c (n + 1) ≤ q * c n + e (n + 1)` from index `N`
onwards, with `q < 1` and summable `e`, is summable. -/
theorem summable_of_contract {c e : ℕ → ℝ} {q : ℝ} {N : ℕ}
    (hq : q < 1) (hc : ∀ n, N ≤ n → 0 ≤ c n) (he : Summable e)
    (h : ∀ n, N ≤ n → c (n + 1) ≤ q * c n + e (n + 1)) :
    Summable c := by
  rw [← summable_nat_add_iff N]
  have hstep : ∀ n, N ≤ n → c (n + 1) ≤ max q 0 * c n + e (n + 1) := fun n hn ↦
    (h n hn).trans (by
      gcongr
      · exact hc n hn
      · exact le_max_left q 0)
  exact summable_of_sum_range_le (fun k ↦ hc (k + N) (Nat.le_add_left N k))
    (sum_range_le_of_contract (le_max_right q 0) (max_lt hq one_pos) (hc N le_rfl) he hstep)

/-! ### Discrete quadratic recursions -/

/-- Under the discrete quadratic recursion `a (n + 1) ≤ a n ^ 2 + b (n + 1)` with `a ≥ 0`,
`a 0 ≤ 1 / 2`, and `b (n + 1) ≤ 1 / 4`, we have `a n ≤ 1 / 2` for all `n`. -/
theorem seq_le_half {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : a 0 ≤ 1 / 2)
    (hb : ∀ n, b (n + 1) ≤ 1 / 4) (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1)) (n : ℕ) :
    a n ≤ 1 / 2 := by
  induction n with
  | zero => exact ha1
  | succ n ih =>
    have h0 := ha0 n
    have hr := hrec n
    have hb' := hb n
    nlinarith

/-- Under the discrete quadratic recursion, every step satisfies the linear halving bound
`a (n + 1) ≤ a n / 2 + b (n + 1)`. -/
theorem seq_succ_le_half_add {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : a 0 ≤ 1 / 2)
    (hb : ∀ n, b (n + 1) ≤ 1 / 4) (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1)) (n : ℕ) :
    a (n + 1) ≤ a n / 2 + b (n + 1) := by
  have h0 := ha0 n
  have h1 := seq_le_half ha0 ha1 hb hrec n
  have hr := hrec n
  nlinarith

/-- Under the discrete quadratic recursion, `b → 0` implies `a → 0`. -/
theorem tendsto_zero_of_sq_recursion {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : a 0 ≤ 1 / 2)
    (hb : ∀ n, b (n + 1) ≤ 1 / 4) (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1))
    (hb0 : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_zero_of_contract (q := 1 / 2) (N := 0) (by norm_num) (fun n _ ↦ ha0 n)
    (fun n _ ↦ by linarith [seq_succ_le_half_add ha0 ha1 hb hrec n]) hb0

/-- Auxiliary cutoff for weighted summability: if `∑ |ρ| ^ n * |b n|` converges, then eventually
`|ρ| * a n ≤ 1 / 2`. -/
private theorem exists_abs_mul_le_half_of_sq_recursion {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : a 0 ≤ 1 / 2) (hb : ∀ n, b (n + 1) ≤ 1 / 4)
    (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1)) (ρ : ℝ)
    (hsum : Summable fun n : ℕ ↦ |ρ| ^ n * |b n|) :
    ∃ N : ℕ, ∀ n, N ≤ n → |ρ| * a n ≤ 1 / 2 := by
  by_cases hρ1 : |ρ| ≤ 1
  · exact ⟨0, fun n _ ↦ by nlinarith [ha0 n, seq_le_half ha0 ha1 hb hrec n]⟩
  · push Not at hρ1
    have hbt : Tendsto (fun n ↦ |b n|) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ abs_nonneg (b n)) (fun n ↦ ?_) hsum.tendsto_atTop_zero
      exact le_mul_of_one_le_left (abs_nonneg (b n)) (one_le_pow₀ hρ1.le)
    have hat : Tendsto a atTop (𝓝 0) :=
      tendsto_zero_of_sq_recursion ha0 ha1 hb hrec ((tendsto_zero_iff_abs_tendsto_zero b).2 hbt)
    have hρ0 : 0 < |ρ| := by linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hat) (1 / (2 * |ρ|)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)] at h
    calc |ρ| * a n ≤ |ρ| * (1 / (2 * |ρ|)) := by nlinarith
      _ = 1 / 2 := by field_simp [hρ0.ne']

/-- Under the discrete quadratic recursion, for every real weight `ρ`, summability of
`ρ ^ n * b n` implies summability of `ρ ^ n * a n`. -/
theorem summable_of_sq_recursion {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : a 0 ≤ 1 / 2)
    (hb : ∀ n, b (n + 1) ≤ 1 / 4) (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1)) (ρ : ℝ)
    (hsum : Summable fun n : ℕ ↦ ρ ^ n * b n) :
    Summable fun n : ℕ ↦ ρ ^ n * a n := by
  have hsum_abs : Summable fun n : ℕ ↦ |ρ| ^ n * |b n| := by
    simpa only [abs_mul, abs_pow] using hsum.abs
  obtain ⟨N, hN⟩ := exists_abs_mul_le_half_of_sq_recursion ha0 ha1 hb hrec ρ hsum_abs
  have hhalv : Summable fun n : ℕ ↦ |ρ| ^ n * a n := by
    refine summable_of_contract (q := 1 / 2) (N := N) (by norm_num)
      (fun n _ ↦ mul_nonneg (pow_nonneg (abs_nonneg ρ) n) (ha0 n)) hsum_abs fun n hn ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left ((hrec n).trans (add_le_add le_rfl (le_abs_self _)))
      (pow_nonneg (abs_nonneg ρ) (n + 1))
    have h2 : |ρ| ^ (n + 1) * a n ^ 2 = (|ρ| ^ n * a n) * (|ρ| * a n) := by ring
    have h3 : (|ρ| ^ n * a n) * (|ρ| * a n) ≤ (|ρ| ^ n * a n) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (hN n hn) (mul_nonneg (pow_nonneg (abs_nonneg ρ) n) (ha0 n))
    rw [mul_add, h2] at h1
    linarith
  refine Summable.of_abs ?_
  simpa only [abs_mul, abs_pow, abs_of_nonneg (ha0 _)] using hhalv

/-! ### Continuous scale recursions -/

/-- Along an orbit `k ↦ s ^ k * β` with `1 ≤ s` and `1 ≤ β`, the scale recursion hypotheses
restrict to the discrete quadratic recursion hypotheses. -/
private theorem scale_orbit_rec {s β : ℝ} (hs : 1 ≤ s) (hβ : 1 ≤ β) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hg : ∀ α, s ≤ α → g α ≤ 1 / 4)
    (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α) :
    (∀ k : ℕ, 0 ≤ f (s ^ k * β)) ∧ (∀ k : ℕ, g (s ^ (k + 1) * β) ≤ 1 / 4) ∧
      ∀ k : ℕ, f (s ^ (k + 1) * β) ≤ f (s ^ k * β) ^ 2 + g (s ^ (k + 1) * β) := by
  have hs0 : 0 < s := by linarith
  have h1 (k : ℕ) : 1 ≤ s ^ k * β :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) hβ
  have hs' (k : ℕ) : s ≤ s ^ (k + 1) * β := by
    rw [pow_succ', mul_assoc]
    exact le_mul_of_one_le_right hs0.le (h1 k)
  refine ⟨fun k ↦ hf0 _ (h1 k), fun k ↦ hg _ (hs' k), fun k ↦ ?_⟩
  have hdiv : s ^ (k + 1) * β / s = s ^ k * β := by
    rw [pow_succ, mul_right_comm, mul_div_cancel_right₀ _ hs0.ne']
  simpa only [hdiv] using hrec _ (hs' k)

/-- Under the scale recursion with factor `s > 1`, `f` stays bounded by `1 / 2` on `[1, ∞)`. -/
theorem scale_le_half {s : ℝ} (hs : 1 < s) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α) :
    ∀ α, 1 ≤ α → f α ≤ 1 / 2 := by
  intro α h1
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near h1 hs
  have hsn : 0 < s ^ n := pow_pos (by linarith) n
  set β : ℝ := α / s ^ n
  have hβ1 : 1 ≤ β := (one_le_div hsn).2 hlo
  have hβs : β < s := (div_lt_iff₀ hsn).2 (by simpa only [pow_succ'] using hhi)
  obtain ⟨horb0, horbg, horbrec⟩ := scale_orbit_rec hs.le hβ1 hf0 hg hrec
  have hle := seq_le_half (b := fun k ↦ g (s ^ k * β)) horb0
    (by simpa only [pow_zero, one_mul] using hf1 β ⟨hβ1, hβs⟩) horbg horbrec n
  simpa only [β, mul_div_cancel₀ _ hsn.ne'] using hle

/-- Under the scale recursion with factor `s > 1`, every `α ≥ s` satisfies the linear halving
inequality `f α ≤ f (α / s) / 2 + g α`. -/
theorem scale_le_half_add {s : ℝ} (hs : 1 < s) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α) :
    ∀ α, s ≤ α → f α ≤ f (α / s) / 2 + g α := by
  intro α hα
  have hA : 1 ≤ α / s := (one_le_div (by linarith)).2 hα
  have h0 := hf0 (α / s) hA
  have h1 := scale_le_half hs hf0 hf1 hg hrec (α / s) hA
  have hr := hrec α hα
  nlinarith

/-- Quantitative bound for the scale recursion: if `g ≤ δ` on `[T, ∞)` with `1 ≤ T`, then
`f α ≤ (1 / 2) ^ (n + 1) + 2 * δ` whenever `T * s ^ n ≤ α`. -/
theorem scale_le_half_pow_add {s T δ : ℝ} (hs : 1 < s) (hT : 1 ≤ T) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α)
    (hgδ : ∀ α, T ≤ α → g α ≤ δ) (n : ℕ) {α : ℝ} (hα : T * s ^ n ≤ α) :
    f α ≤ (1 / 2) ^ (n + 1) + 2 * δ := by
  have hs0 : 0 < s := by linarith
  have horb {β : ℝ} (hβT : T ≤ β) :
      ∀ k : ℕ, f (s ^ (k + 1) * β) ≤ (1 / 2) * f (s ^ k * β) + δ := fun k ↦ by
    have hβ1 : 1 ≤ β := hT.trans hβT
    obtain ⟨horb0, horbg, horbrec⟩ := scale_orbit_rec hs.le hβ1 hf0 hg hrec
    have hstep := seq_succ_le_half_add (b := fun k ↦ g (s ^ k * β)) horb0
      (by simpa only [pow_zero, one_mul] using scale_le_half hs hf0 hf1 hg hrec β hβ1)
      horbg horbrec k
    have hg' : g (s ^ (k + 1) * β) ≤ δ :=
      hgδ _ (hβT.trans (le_mul_of_one_le_left (by linarith : 0 ≤ β) (one_le_pow₀ hs.le)))
    linarith
  have h2δ : δ / (1 - (1 / 2 : ℝ)) = 2 * δ := by ring
  have hδ : 0 ≤ δ := by
    have hle (k : ℕ) : 0 ≤ arithGeom (1 / 2 : ℝ) δ (f T) k := by
      have h0 : 0 ≤ f (s ^ k * T) :=
        hf0 _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs.le) hT)
      have h1 := le_arithGeom_of_le_mul_add (a := fun k ↦ f (s ^ k * T)) (by norm_num) k
        fun j _ ↦ horb le_rfl j
      simpa only [pow_zero, one_mul] using h0.trans h1
    have hlim := tendsto_arithGeom_nhds_of_lt_one (a := (1 / 2 : ℝ)) (b := δ) (u₀ := f T)
      (by norm_num) (by norm_num)
    have hge := ge_of_tendsto' hlim hle
    linarith
  have hsn : 0 < s ^ n := pow_pos hs0 n
  set β : ℝ := α / s ^ n
  have hβT : T ≤ β := (le_div_iff₀ hsn).2 hα
  have hdec := le_geom_add_of_contract (a := fun k ↦ f (s ^ k * β)) (q := 1 / 2) (δ := δ)
    (by norm_num) (by norm_num) hδ n fun j _ ↦ horb hβT j
  have h0 : f β ≤ 1 / 2 := scale_le_half hs hf0 hf1 hg hrec β (hT.trans hβT)
  have hfα : s ^ n * β = α := mul_div_cancel₀ _ hsn.ne'
  rw [hfα, pow_zero, one_mul, h2δ] at hdec
  have hpow : (1 / 2 : ℝ) ^ n * f β ≤ (1 / 2) ^ (n + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h0 (by positivity)
  linarith

/-- Under the scale recursion with factor `s > 1`, `g α → 0` as `α → ∞` implies `f α → 0`. -/
theorem tendsto_zero_of_scale_recursion {s : ℝ} (hs : 1 < s) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α)
    (hg0 : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.1 hg0) (ε / 4) (by positivity)
  set T : ℝ := max T₀ 1
  have hT1 : 1 ≤ T := le_max_right T₀ 1
  have hTT₀ : T₀ ≤ T := le_max_left T₀ 1
  have hgδ : ∀ α, T ≤ α → g α ≤ ε / 4 := fun α hα ↦ by
    have h := hT₀ α (hTT₀.trans hα)
    rw [Real.dist_eq, sub_zero] at h
    exact (abs_lt.1 h).right.le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨T * s ^ n, fun α hα ↦ ?_⟩
  have h1 : 1 ≤ α :=
    hT1.trans ((le_mul_of_one_le_right (by linarith) (one_le_pow₀ hs.le)).trans hα)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 α h1)]
  have hdec := scale_le_half_pow_add hs hT1 hf0 hf1 hg hrec hgδ n hα
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  linarith

/-- Under the scale recursion with factor `s > 1`, for every base scale `β > 0` and real weight
`ρ`, summability of `ρ ^ n * g (s ^ n * β)` implies summability of `ρ ^ n * f (s ^ n * β)`. -/
theorem summable_of_scale_recursion {s : ℝ} (hs : 1 < s) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α)
    {β : ℝ} (hβ : 0 < β) (ρ : ℝ) (hsum : Summable fun n : ℕ ↦ ρ ^ n * g (s ^ n * β)) :
    Summable fun n : ℕ ↦ ρ ^ n * f (s ^ n * β) := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
    simp [zero_pow hn0]
  · obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt β⁻¹ hs
    set β' : ℝ := s ^ N₀ * β with hβ'_def
    have hβ'1 : 1 ≤ β' := by
      have := (inv_lt_iff_one_lt_mul₀ hβ).1 hN₀
      linarith
    have hshift_g : Summable fun n : ℕ ↦ ρ ^ n * g (s ^ n * β') := by
      have h1 : Summable fun n : ℕ ↦ ρ ^ N₀ * (ρ ^ n * g (s ^ n * β')) := by
        simpa only [pow_add, mul_assoc, hβ'_def, mul_left_comm] using
          (summable_nat_add_iff N₀).2 hsum
      have h2 := h1.mul_left (ρ ^ N₀)⁻¹
      simpa only [inv_mul_cancel_left₀ (pow_ne_zero N₀ hρ0)] using h2
    obtain ⟨horb0, horbg, horbrec⟩ := scale_orbit_rec hs.le hβ'1 hf0 hg hrec
    have hshift_f : Summable fun n : ℕ ↦ ρ ^ n * f (s ^ n * β') :=
      summable_of_sq_recursion horb0
        (by simpa only [pow_zero, one_mul] using scale_le_half hs hf0 hf1 hg hrec β' hβ'1)
        horbg horbrec ρ hshift_g
    rw [← summable_nat_add_iff N₀]
    simpa only [pow_add, mul_assoc, hβ'_def, mul_left_comm] using hshift_f.mul_left (ρ ^ N₀)

/-! ### Sharpness -/

/-- Sharpness of `q < 1` in `tendsto_zero_of_contract` and `summable_of_contract`: at `q = 1`,
the constant sequence `c n = 1` with `e n = 0` fails both convergence to zero and summability. -/
example : ∃ c e : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ Summable e ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ n, c (n + 1) ≤ 1 * c n + e (n + 1)) ∧ ¬ Tendsto c atTop (𝓝 0) ∧ ¬ Summable c := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ zero_le_one, summable_zero, tendsto_const_nhds,
    fun _ ↦ by norm_num, ?_, ?_⟩
  · intro ht
    have h := tendsto_nhds_unique ht tendsto_const_nhds
    norm_num at h
  · intro hs
    have h := tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds
    norm_num at h

end TauCeti
