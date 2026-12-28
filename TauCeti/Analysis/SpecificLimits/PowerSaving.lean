/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Log
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Power savings for multiplicatively submultiplicative sequences

A nondecreasing sequence bounded by the square root and submultiplicative with respect to
multiplication of indices inherits a power saving at all positive indices from a saving at
one index. The resulting weighted dyadic sums are finite, with an explicit bound. These
estimates turn finite-length improvements of random-sum constants into uniform estimates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 102–103.
-/

public section

open scoped ENNReal

namespace TauCeti

private theorem rounded_power_bound {m r i N δ : ℝ} (hm : 0 ≤ m) (hr : 0 < r)
    (hi : 0 < i) (hN : 0 < N) (hδ : 0 ≤ δ)
    (hmi : m * r ≤ 2 * i) (hiN : i ≤ N * r) :
    Real.sqrt m * r ^ (1 / 2 - δ) ≤
      Real.sqrt 2 * N ^ δ * i ^ (1 / 2 - δ) := by
  have hratio : i / N ≤ r := (div_le_iff₀ hN).2 (by nlinarith)
  calc
    Real.sqrt m * r ^ (1 / 2 - δ) = Real.sqrt (m * r) * r ^ (-δ) := by
      simp only [Real.sqrt_mul hm, Real.sqrt_eq_rpow, Real.rpow_sub hr,
        Real.rpow_neg hr.le]
      ring
    _ ≤ Real.sqrt (2 * i) * (i / N) ^ (-δ) := by
      apply mul_le_mul (Real.sqrt_le_sqrt hmi) _ (by positivity) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hratio (neg_nonpos.mpr hδ)
    _ = Real.sqrt 2 * N ^ δ * i ^ (1 / 2 - δ) := by
      simp only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow, Real.rpow_sub hi,
        Real.div_rpow hi.le hN.le, Real.rpow_neg hi.le, Real.rpow_neg hN.le]
      field_simp

/-- A nondecreasing, multiplicatively submultiplicative sequence bounded by `√i` has a
uniform power saving whenever it has that saving at a single length `N ≥ 2`.
The estimate is asserted only at positive indices. -/
theorem _root_.Monotone.le_sqrt_two_mul_rpow_of_map_mul_le_mul {f : ℕ → ℝ≥0∞}
    (hf : Monotone f) (hs : ∀ i j, f (i * j) ≤ f i * f j)
    (hb : ∀ i : ℕ, 0 < i → f i ≤ ENNReal.ofReal (Real.sqrt i))
    {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgain : f N ≤ (N : ℝ≥0∞) ^ (1 / 2 - δ)) {i : ℕ} (hi : 0 < i) :
    f i ≤ ENNReal.ofReal (Real.sqrt 2 * (N : ℝ) ^ δ * (i : ℝ) ^ (1 / 2 - δ)) := by
  have hN₀ : 0 < N := by omega
  have hp (k : ℕ) : f (N ^ k) ≤ ((N : ℝ≥0∞) ^ (1 / 2 - δ)) ^ k := by
    have h := Finset.le_prod_of_submultiplicative f (by simpa using hb 1 (by omega))
      hs (Finset.range k) (fun _ ↦ N)
    exact (show f (N ^ k) ≤ f N ^ k by simpa using h).trans (pow_le_pow_left hgain k)
  let k := Nat.log N i
  let r := N ^ k
  have hr₀ : 0 < r := pow_pos hN₀ k
  have hri : r ≤ i := Nat.pow_log_le_self N hi.ne'
  have hiNr : i < N * r := by
    simpa only [r, k, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < N) i
  let m := ⌈(i : ℝ) / r⌉₊
  have hm₀ : 0 < m := Nat.one_le_ceil_iff.mpr (by positivity)
  have himr : i ≤ m * r := by
    exact_mod_cast (le_ceil_div_mul (t := (i : ℝ))
      (by exact_mod_cast hr₀ : (0 : ℝ) < r))
  have hmri : (m : ℝ) * r ≤ 2 * i := by
    have h := ceil_div_mul_lt_add (t := (i : ℝ)) (by positivity)
      (by positivity : (0 : ℝ) < r)
    have hri' : (r : ℝ) ≤ i := by exact_mod_cast hri
    linarith
  calc
    f i ≤ f (m * r) := hf himr
    _ ≤ f m * f r := hs m r
    _ ≤ ENNReal.ofReal (Real.sqrt m) * ((N : ℝ≥0∞) ^ (1 / 2 - δ)) ^ k :=
      mul_le_mul' (hb m hm₀) (hp k)
    _ = ENNReal.ofReal (Real.sqrt m * (r : ℝ) ^ (1 / 2 - δ)) := by
      rw [← ENNReal.pow_rpow_comm, ← Nat.cast_pow, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (rounded_power_bound (by positivity) (by positivity)
      (by positivity) (by positivity) hδ hmri (by exact_mod_cast hiNr.le))

private theorem saving_dyadic_majorant {f : ℕ → ℝ≥0∞}
    (hf : Monotone f) (hs : ∀ i j, f (i * j) ≤ f i * f j)
    (hb : ∀ i : ℕ, 0 < i → f i ≤ ENNReal.ofReal (Real.sqrt i))
    {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgain : f N ≤ (N : ℝ≥0∞) ^ (1 / 2 - δ)) {b : ℝ} (hb₀ : 0 < b) :
    (∑' k : ℕ, (((2 : ℝ≥0∞) ^ k) ^ (1 / b - 1 / 2) * f (2 ^ k)) ^ b) ≤
      (ENNReal.ofReal (Real.sqrt 2 * (N : ℝ) ^ δ)) ^ b *
        (1 - (2 : ℝ≥0∞) ^ (1 - δ * b))⁻¹ := by
  have hexp : (1 / b - 1 / 2 + (1 / 2 - δ)) * b = 1 - δ * b := by
    field_simp
    ring
  rw [← hexp]
  refine tsum_dyadic_rpow_le_of_le_mul_rpow hb₀.le fun k ↦ ?_
  have h := hf.le_sqrt_two_mul_rpow_of_map_mul_le_mul hs hb hN hδ hgain
    (pow_pos (by omega : 0 < 2) k)
  have hpower : ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 / 2 - δ)) =
      ((2 : ℝ≥0∞) ^ k) ^ (1 / 2 - δ) := by
    rw [← ENNReal.ofReal_rpow_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simpa only [Nat.cast_pow, ENNReal.ofReal_mul (by positivity :
    0 ≤ Real.sqrt 2 * (N : ℝ) ^ δ), Nat.cast_ofNat, hpower] using h

/-- A saving `δ > 0` at one length gives a finite weighted dyadic `ℓᵇ` norm for every
`b > 1 / δ`. This is the summability needed to pass from finite-length random-sum bounds
to uniform type and cotype bounds. -/
theorem _root_.Monotone.tsum_dyadic_rpow_rpow_lt_top_of_map_mul_le_mul {f : ℕ → ℝ≥0∞}
    (hf : Monotone f) (hs : ∀ i j, f (i * j) ≤ f i * f j)
    (hb : ∀ i : ℕ, 0 < i → f i ≤ ENNReal.ofReal (Real.sqrt i))
    {N : ℕ} (hN : 2 ≤ N) {δ b : ℝ} (hδ : 0 < δ)
    (hgain : f N ≤ (N : ℝ≥0∞) ^ (1 / 2 - δ)) (hbδ : 1 / δ < b) :
    (∑' k : ℕ, (((2 : ℝ≥0∞) ^ k) ^ (1 / b - 1 / 2) * f (2 ^ k)) ^ b) ^ (1 / b) < ∞ := by
  have hb₀ : 0 < b := (by positivity : (0 : ℝ) < 1 / δ).trans hbδ
  have hδb : 1 < δ * b := by
    have := (div_lt_iff₀ hδ).1 hbδ
    nlinarith
  have hratio : (2 : ℝ≥0∞) ^ (1 - δ * b) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  apply ne_of_lt
  refine (saving_dyadic_majorant hf hs hb hN hδ.le hgain hb₀).trans_lt ?_
  exact ENNReal.mul_lt_top (by finiteness) (by simpa using hratio)

/-- If `0 < δ ≤ 1` is a power saving at length `N ≥ 2`, the weighted dyadic `ℓᵇ` norm
is at most `2 * N ^ δ` for every `b ≥ 2 / δ`. -/
theorem _root_.Monotone.tsum_dyadic_rpow_rpow_le_two_mul_rpow_of_map_mul_le_mul {f : ℕ → ℝ≥0∞}
    (hf : Monotone f) (hs : ∀ i j, f (i * j) ≤ f i * f j)
    (hb : ∀ i : ℕ, 0 < i → f i ≤ ENNReal.ofReal (Real.sqrt i))
    {N : ℕ} (hN : 2 ≤ N) {δ b : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hgain : f N ≤ (N : ℝ≥0∞) ^ (1 / 2 - δ)) (hbδ : 2 / δ ≤ b) :
    (∑' k : ℕ, (((2 : ℝ≥0∞) ^ k) ^ (1 / b - 1 / 2) * f (2 ^ k)) ^ b) ^ (1 / b) ≤
      ENNReal.ofReal (2 * (N : ℝ) ^ δ) := by
  have hb₀ : 0 < b := (by positivity : (0 : ℝ) < 2 / δ).trans_le hbδ
  have hδb : 2 ≤ δ * b := by
    have := (div_le_iff₀ hδ).1 hbδ
    nlinarith
  have hb2 : 2 ≤ b := by nlinarith
  have hratio : (2 : ℝ≥0∞) ^ (1 - δ * b) ≤ 2⁻¹ := by
    simpa only [ENNReal.rpow_neg_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (show 1 - δ * b ≤ -1 by linarith)
  have hgeom : (1 - (2 : ℝ≥0∞) ^ (1 - δ * b))⁻¹ ≤ 2 := by
    calc
      _ = ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (1 - δ * b)) ^ k := (ENNReal.tsum_geometric _).symm
      _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum fun k ↦ by gcongr
      _ = 2 := ENNReal.tsum_geometric_two
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt 2 * (N : ℝ) ^ δ) * (2 : ℝ≥0∞) ^ (1 / b) := by
      have h := (saving_dyadic_majorant hf hs hb hN hδ.le hgain hb₀).trans
        (mul_le_mul' le_rfl hgeom)
      rw [mul_comm] at h
      simpa only [mul_comm] using
        ENNReal.rpow_one_div_le_rpow_one_div_mul_of_le_mul_rpow hb₀ h
    _ ≤ ENNReal.ofReal (Real.sqrt 2 * (N : ℝ) ^ δ) * (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        (one_div_le_one_div_of_le (by norm_num) hb2))
    _ = _ := by
      have htwo : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt 2) := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ENNReal.ofReal_rpow_of_pos (by norm_num)]
        congr 1
        exact (Real.sqrt_eq_rpow _).symm
      rw [htwo, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc
        _ = (Real.sqrt 2) ^ 2 * (N : ℝ) ^ δ := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- A sequence that is submultiplicative with respect to multiplication of indices and lies
strictly below `√N` at one length `N` lies, after multiplication by any finite constant `C`,
strictly below `√(N ^ k)` at some power `N ^ k` with `k ≥ 1`: the ratio to the square root
decays geometrically along the powers of `N`. -/
theorem exists_mul_lt_sqrt_pow_of_map_mul_le_mul {f : ℕ → ℝ≥0∞}
    (hs : ∀ i j, f (i * j) ≤ f i * f j) {N : ℕ} (hN : f N < ENNReal.ofReal (Real.sqrt N))
    {C : ℝ≥0∞} (hC : C ≠ ∞) :
    ∃ k : ℕ, 0 < k ∧ C * f (N ^ k) < ENNReal.ofReal (Real.sqrt (N ^ k : ℕ)) := by
  set a := ENNReal.ofReal (Real.sqrt N)
  have ha₀ : a ≠ 0 := (pos_of_gt hN).ne'
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hlim : Filter.Tendsto (fun k : ℕ ↦ C * (f N / a) ^ k) Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      ((ENNReal.div_lt_iff (Or.inl ha₀) (Or.inl ha)).2 (by rwa [one_mul]))) (Or.inr hC)
  obtain ⟨k, hk, hk₀⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
    (Filter.eventually_gt_atTop 0)).exists
  have hpow (j : ℕ) : f (N ^ (j + 1)) ≤ f N ^ (j + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ N (j + 1), pow_succ (f N) (j + 1)]
      exact (hs _ _).trans (by gcongr)
  have hsqrt : ENNReal.ofReal (Real.sqrt (N ^ k : ℕ)) = a ^ k := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Nat.cast_pow,
      ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) k), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk₀.ne'
  refine ⟨j + 1, hk₀, ?_⟩
  calc
    C * f (N ^ (j + 1)) ≤ C * (f N / a * a) ^ (j + 1) := by
      rw [ENNReal.div_mul_cancel ha₀ ha]
      gcongr; exact hpow j
    _ = C * (f N / a) ^ (j + 1) * a ^ (j + 1) := by rw [mul_pow, mul_assoc]
    _ < 1 * a ^ (j + 1) :=
      ENNReal.mul_lt_mul_left (pow_ne_zero _ ha₀) (ENNReal.pow_ne_top ha) hk
    _ = _ := by rw [one_mul, hsqrt]

end TauCeti
