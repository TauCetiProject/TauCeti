/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Doob's constant is sharp on the dyadic filtration of the unit interval

Doob's maximal inequality (`MeasureTheory.Martingale.eLpNorm_biSup_eNorm_le`) bounds the `Lᵖ`
norm of the running maximum of a martingale by `p / (p - 1)` times the `Lᵖ` norm of its terminal
value, for `1 < p < ∞`. This file shows that no smaller constant works, even on the single
filtration of the full binary generations `TauCeti.unitInterval.dyadicFiltration (2 ^ j)` of
`[0, 1]` (the cells of length `2 ^ (-j)`).

`TauCeti.unitInterval.exists_binary_doob_counterexample`: for `1 < p` and `C < p / (p - 1)` there
are a horizon `N` and a real martingale `g` for the dyadic filtration, with terminal value
`g (2 ^ N)` in `Lᵖ`, such that `C ‖g (2 ^ N)‖ₚ` is strictly smaller than the `Lᵖ` norm of
`⨆ j ≤ N, ‖g (2 ^ j)‖`.

## Construction

Group the binary digits of a point into blocks of `m`, the base `M = 2 ^ m` digits of the point. On
`K` such digits let `T` be the number of leading digits before the first digit `M - 1`, so that `T`
is a truncated geometric variable: `T ≥ t` with probability `r ^ t`, `r = 1 - 1 / M`. Put
`ρ = r ^ (-1 / p)` and take the terminal value `ρ ^ T`, except `λ ρ ^ K` on `{T = K}`, where
`λ = (1 - r) / (1 - r ρ)`. Since the digits are independent, the conditional expectation at the
`m T`-th binary generation is `λ ρ ^ T`, while `r ^ t ρ ^ (t p) = 1` makes the `p`-th moments of the
terminal value and of `λ ρ ^ T` equal to `K (1 - r) + λ ^ p` and `λ ^ p (K (1 - r) + 1)`. As
`K → ∞` their ratio tends to `λ ^ p`, and Bernoulli's inequality gives
`λ ≥ (1 - 1 / M) p / (p - 1)`, which exceeds `C` once `M` is large. This is a discrete version of
the extremal functions `t ^ (-1 / p)` of Hardy's inequality, which also govern the sharpness of
Doob's inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer (2016), Section 3.2 (Doob's maximal inequality and the
  optimality of its constant).
-/

public section

noncomputable section

open MeasureTheory Filter Finset

open scoped ENNReal NNReal unitInterval

namespace TauCeti.unitInterval

/-! ### Leading digits below the top digit -/

/-- For a base `M` and an index `n < M ^ d` written with `d` base-`M` digits, the number of leading
digits before the first digit equal to `M - 1`, or `d` when there is none. -/
private def leadLength (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, n => if n / M ^ d = M - 1 then 0 else leadLength M d (n % M ^ d) + 1

private theorem leadLength_le (M : ℕ) : ∀ d n, leadLength M d n ≤ d
  | 0, _ => le_rfl
  | d + 1, n => by
    rw [leadLength]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (leadLength_le M d _)

/-- Reading off the top digit `q` of a `d + 1`-digit index. -/
private theorem leadLength_succ_mul_add {M : ℕ} (hM : 0 < M) (d q : ℕ) {s : ℕ}
    (hs : s < M ^ d) :
    leadLength M (d + 1) (q * M ^ d + s) =
      if q = M - 1 then 0 else leadLength M d s + 1 := by
  have hpos : 0 < M ^ d := pow_pos hM d
  rw [leadLength, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hs, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

/-- The leading digits of an index with prefix `i` and suffix `j`: they continue into the suffix
exactly when no digit of the prefix is `M - 1`. -/
private theorem leadLength_mul_add {M : ℕ} (hM : 0 < M) (b : ℕ) {j : ℕ} (hj : j < M ^ b) :
    ∀ a i, i < M ^ a → leadLength M (a + b) (i * M ^ b + j) =
      if leadLength M a i = a then a + leadLength M b j else leadLength M a i
  | 0, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    simp [leadLength]
  | a + 1, i, hi => by
    have hpos : 0 < M ^ a := pow_pos hM a
    obtain ⟨q, i', hi', rfl⟩ : ∃ q i', i' < M ^ a ∧ i = q * M ^ a + i' :=
      ⟨i / M ^ a, i % M ^ a, Nat.mod_lt _ hpos, (Nat.div_add_mod' i _).symm⟩
    have hlt : i' * M ^ b + j < M ^ (a + b) := by
      rw [pow_add]
      calc i' * M ^ b + j < i' * M ^ b + M ^ b := by omega
        _ = (i' + 1) * M ^ b := by ring
        _ ≤ M ^ a * M ^ b := Nat.mul_le_mul_right _ hi'
    have hsplit : (q * M ^ a + i') * M ^ b + j = q * M ^ (a + b) + (i' * M ^ b + j) := by
      rw [pow_add]
      ring
    rw [show a + 1 + b = (a + b) + 1 by omega, hsplit, leadLength_succ_mul_add hM _ _ hlt,
      leadLength_mul_add hM b hj a i' hi', leadLength_succ_mul_add hM _ _ hi']
    clear hsplit hlt hi
    split_ifs <;> first | contradiction | omega

/-- **Averages over the digits.** The average over all `d`-digit indices of a function of the number
of leading digits below `M - 1` is its expectation for a geometric variable with success
probability `1 / M`, truncated at `d`. -/
private theorem sum_leadLength {M : ℕ} (hM : 0 < M) (d : ℕ) (φ : ℕ → ℝ) :
    ((M : ℝ) ^ d)⁻¹ * ∑ n ∈ range (M ^ d), φ (leadLength M d n) =
      ∑ t ∈ range d, (M : ℝ)⁻¹ * (1 - (M : ℝ)⁻¹) ^ t * φ t + (1 - (M : ℝ)⁻¹) ^ d * φ d := by
  induction d generalizing φ with
  | zero => simp [leadLength]
  | succ d ih =>
    have hMR : (M : ℝ) ≠ 0 := by positivity
    -- Split the indices by their top digit `q`: the digit `M - 1` stops the count at `0`.
    have hinner (q : ℕ) : ∑ s ∈ range (M ^ d), φ (leadLength M (d + 1) (M ^ d * q + s)) =
        if q = M - 1 then (M : ℝ) ^ d * φ 0 else ∑ s ∈ range (M ^ d), φ (leadLength M d s + 1) := by
      rw [sum_congr rfl fun s hs => by
        rw [Nat.mul_comm, leadLength_succ_mul_add hM d q (mem_range.1 hs)]]
      split_ifs <;> simp
    have hsum : ∑ n ∈ range (M ^ (d + 1)), φ (leadLength M (d + 1) n) =
        (M : ℝ) ^ d * φ 0 + ((M : ℝ) - 1) * ∑ s ∈ range (M ^ d), φ (leadLength M d s + 1) := by
      rw [pow_succ, sum_range_mul_eq_sum_sum, sum_congr rfl fun q _ => hinner q]
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [sum_range_succ, sum_ite_of_false fun q hq => by simpa using (mem_range.1 hq).ne,
        sum_const, card_range, nsmul_eq_mul]
      simp
      ring
    rw [hsum, sum_range_succ']
    have key := ih fun t => φ (t + 1)
    have hterm (t : ℕ) (_ : t ∈ range d) : (1 - (M : ℝ)⁻¹) * ((M : ℝ)⁻¹ * (1 - (M : ℝ)⁻¹) ^ t *
        φ (t + 1)) = (M : ℝ)⁻¹ * (1 - (M : ℝ)⁻¹) ^ (t + 1) * φ (t + 1) := by ring
    calc ((M : ℝ) ^ (d + 1))⁻¹ * ((M : ℝ) ^ d * φ 0 +
          ((M : ℝ) - 1) * ∑ s ∈ range (M ^ d), φ (leadLength M d s + 1))
        = (M : ℝ)⁻¹ * φ 0 + (1 - (M : ℝ)⁻¹) *
            (((M : ℝ) ^ d)⁻¹ * ∑ s ∈ range (M ^ d), φ (leadLength M d s + 1)) := by
          field_simp
          ring
      _ = _ := by
          rw [key, mul_add, mul_sum, sum_congr rfl hterm]
          ring

/-! ### The parameters -/

/-- The base `M = 2 ^ m` can be chosen with `C (1 - 1 / p) < 1 - 1 / M` for `C < p / (p - 1)`. -/
private theorem exists_two_pow_inv {p C : ℝ} (hp : 1 < p) (hC : C < p / (p - 1)) :
    ∃ m : ℕ, C * (1 - p⁻¹) < 1 - ((2 : ℝ) ^ m)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hlt : C * (1 - p⁻¹) < 1 := by
    rw [lt_div_iff₀ (by linarith)] at hC
    have : C * (1 - p⁻¹) = C * (p - 1) / p := by field_simp
    rw [this, div_lt_one hp0]
    linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hlt) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, ?_⟩
  rw [one_div, inv_pow] at hm
  linarith

/-- **Bernoulli's inequality bounds the ratio `λ` from below.** For `0 < r < 1`, `ρ = r ^ (-1 / p)`
satisfies `r ρ < 1`, and `λ = (1 - r) / (1 - r ρ)` exceeds every `C ≥ 0` with
`C (1 - 1 / p) < r`. -/
private theorem lt_one_sub_div_one_sub_mul {p r C : ℝ} (hp : 1 < p) (hr0 : 0 < r) (hr1 : r < 1)
    (hC0 : 0 ≤ C) (hC : C * (1 - p⁻¹) < r) :
    r * (r ^ p⁻¹)⁻¹ < 1 ∧ C < (1 - r) / (1 - r * (r ^ p⁻¹)⁻¹) := by
  have hpinv0 : 0 < p⁻¹ := inv_pos.2 (by linarith)
  have hpinv1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  set u := r ^ p⁻¹
  have hu0 : 0 < u := Real.rpow_pos_of_pos hr0 _
  have hru : r < u := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hpinv1
  have hbern : u ≤ 1 + p⁻¹ * (r - 1) := by
    simpa using rpow_one_add_le_one_add_mul_self (s := r - 1) (by linarith) hpinv0.le
      hpinv1.le
  have hx : r * u⁻¹ = r / u := by ring
  have hx1 : r / u < 1 := (div_lt_one hu0).2 hru
  refine ⟨by rwa [hx], ?_⟩
  rw [hx, lt_div_iff₀ (by linarith), one_sub_div hu0.ne', mul_div_assoc', div_lt_iff₀ hu0]
  have h1 : u - r ≤ (1 - r) * (1 - p⁻¹) := by nlinarith
  calc C * (u - r) ≤ C * ((1 - r) * (1 - p⁻¹)) := mul_le_mul_of_nonneg_left h1 hC0
    _ = C * (1 - p⁻¹) * (1 - r) := by ring
    _ < r * (1 - r) := mul_lt_mul_of_pos_right hC (by linarith)
    _ < u * (1 - r) := mul_lt_mul_of_pos_right hru (by linarith)
    _ = (1 - r) * u := by ring

/-- The conditional expectation of the extremal terminal value on a cell of the `k`-th base-`M`
generation all of whose digits are below `M - 1`: the geometric tail sums to `λ ρ ^ k`. -/
private theorem sum_geom_tail {δ r ρ lam : ℝ} (hlam : lam * (1 - r * ρ) = δ) {K k d : ℕ}
    (hK : k + d = K) (c : ℕ → ℝ) (hc : ∀ t < K, c t = ρ ^ t) (hcK : c K = lam * ρ ^ K) :
    ∑ t ∈ range d, δ * r ^ t * c (k + t) + r ^ d * c (k + d) = lam * ρ ^ k := by
  have hterm (t : ℕ) (ht : t ∈ range d) : δ * r ^ t * c (k + t) = δ * ρ ^ k * (r * ρ) ^ t := by
    rw [hc _ (by rw [mem_range] at ht; omega)]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, hK, hcK, ← hK, ← hlam]
  linear_combination (lam * ρ ^ k) * geom_sum_mul_neg (r * ρ) d

/-- The `p`-th power of `ρ ^ t`, `ρ = r ^ (-1 / p)`, cancels the weight `r ^ t`. -/
private theorem pow_mul_rpow_pow_eq_one {p r : ℝ} (hp : p ≠ 0) (hr : 0 < r) (t : ℕ) :
    r ^ t * ((r ^ p⁻¹)⁻¹ ^ t) ^ p = 1 := by
  rw [← Real.rpow_pow_comm (by positivity), Real.inv_rpow (by positivity),
    Real.rpow_inv_rpow hr.le hp, inv_pow, mul_inv_cancel₀ (by positivity)]

/-- The `p`-th moment of a function of the leading digits of a uniform point, as a sum. -/
private theorem lintegral_ofReal_leadLength {M : ℕ} (hM : 0 < M) (K : ℕ) (φ : ℕ → ℝ)
    (hφ : ∀ t, 0 ≤ φ t) :
    ∫⁻ x, ENNReal.ofReal (φ (leadLength M K (cellIdx (M ^ K) x))) =
      ENNReal.ofReal (∑ t ∈ range K, (M : ℝ)⁻¹ * (1 - (M : ℝ)⁻¹) ^ t * φ t +
        (1 - (M : ℝ)⁻¹) ^ K * φ K) := by
  have hpos : 0 < M ^ K := pow_pos hM K
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_comp_cellIdx _ fun n => φ (leadLength M K n)) (ae_of_all _ fun _ => hφ _),
    integral_comp_cellIdx hpos (fun n => φ (leadLength M K n)), smul_eq_mul, Nat.cast_pow,
    sum_leadLength hM]

/-- Taking `p`-th roots turns a strict comparison of `p`-th moments into one of norms. -/
private theorem mul_ofReal_rpow_lt {p A B : ℝ} (hp : 0 < p) (C : ℝ≥0) (hA : 0 ≤ A)
    (h : (C : ℝ) ^ p * A < B) :
    (C : ℝ≥0∞) * ENNReal.ofReal A ^ (1 / p) < ENNReal.ofReal B ^ (1 / p) := by
  have hCA : 0 ≤ (C : ℝ) ^ p * A := by positivity
  have hp' : 0 ≤ 1 / p := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hA hp', ENNReal.ofReal_rpow_of_nonneg (hCA.trans h.le) hp',
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (hCA.trans_lt h) _)]
  calc (C : ℝ) * A ^ (1 / p) = ((C : ℝ) ^ p * A) ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) hA, one_div, Real.rpow_rpow_inv C.coe_nonneg hp.ne']
    _ < B ^ (1 / p) := Real.rpow_lt_rpow hCA h (by positivity)

/-! ### The extremal martingale -/

/-- The parameters of the extremal martingale: a base `2 ^ m`, a number `K` of digits, `ρ` and `λ`
with `λ (1 - r ρ) = 1 - r` and `r ^ t ρ ^ (t p) = 1` for `r = 1 - 2 ^ (-m)`, and a strict
comparison of the two `p`-th moments. -/
private theorem exists_parameters {p : ℝ} (hp : 1 < p) (C : ℝ≥0) (hC : (C : ℝ) < p / (p - 1)) :
    ∃ (m K : ℕ) (ρ lam : ℝ), 0 < ρ ∧ 0 < lam ∧
      lam * (1 - (1 - ((2 ^ m : ℕ) : ℝ)⁻¹) * ρ) = ((2 ^ m : ℕ) : ℝ)⁻¹ ∧
      (∀ t : ℕ, (1 - ((2 ^ m : ℕ) : ℝ)⁻¹) ^ t * (ρ ^ t) ^ p = 1) ∧
      (C : ℝ) ^ p * (K * ((2 ^ m : ℕ) : ℝ)⁻¹ + lam ^ p) <
        lam ^ p * (K * ((2 ^ m : ℕ) : ℝ)⁻¹ + 1) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨m, hm⟩ := exists_two_pow_inv hp hC
  set δ : ℝ := ((2 ^ m : ℕ) : ℝ)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hr0 : 0 < 1 - δ := by
    have : 0 ≤ (C : ℝ) * (1 - p⁻¹) :=
      mul_nonneg C.coe_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hp.le))
    simp only [hδ, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  obtain ⟨hx1, hlam⟩ := lt_one_sub_div_one_sub_mul hp hr0 (by linarith) C.coe_nonneg
    (by simpa [hδ] using hm)
  set lam : ℝ := (1 - (1 - δ)) / (1 - (1 - δ) * ((1 - δ) ^ p⁻¹)⁻¹)
  have hlam0 : 0 < lam := C.coe_nonneg.trans_lt hlam
  have hCl : (C : ℝ) ^ p < lam ^ p := Real.rpow_lt_rpow C.coe_nonneg hlam hp0
  obtain ⟨K, hK⟩ := exists_nat_gt ((C : ℝ) ^ p * lam ^ p / (δ * (lam ^ p - (C : ℝ) ^ p)))
  rw [div_lt_iff₀ (mul_pos hδ0 (sub_pos.2 hCl))] at hK
  refine ⟨m, K, ((1 - δ) ^ p⁻¹)⁻¹, lam, inv_pos.2 (Real.rpow_pos_of_pos hr0 _), hlam0, ?_,
    pow_mul_rpow_pow_eq_one hp0.ne' hr0, ?_⟩
  · rw [div_mul_cancel₀ _ (by linarith)]
    ring
  · have : 0 ≤ lam ^ p := by positivity
    nlinarith

/-- The terminal value of the extremal martingale as a function of the number of leading base-`M`
digits below `M - 1`: `ρ ^ t` below the full length `K`, and `λ ρ ^ K` at it. -/
private def extremalValue (K : ℕ) (ρ lam : ℝ) (t : ℕ) : ℝ :=
  if t < K then ρ ^ t else lam * ρ ^ K

private theorem extremalValue_of_lt {K t : ℕ} (ρ lam : ℝ) (ht : t < K) :
    extremalValue K ρ lam t = ρ ^ t := by
  simp [extremalValue, ht]

private theorem extremalValue_self (K : ℕ) (ρ lam : ℝ) : extremalValue K ρ lam K = lam * ρ ^ K := by
  simp [extremalValue]

private theorem extremalValue_nonneg (K : ℕ) {ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) (t : ℕ) :
    0 ≤ extremalValue K ρ lam t := by
  unfold extremalValue
  split_ifs <;> positivity

/-- The conditional expectations of a function of the leading digits at the binary generations
`m k`, `k ≤ K`, are averages over the `M ^ (K - k)` finer cells of the cell of generation `m k`. -/
private theorem condExp_leadLength_ae_eq {M m : ℕ} (hM : M = 2 ^ m) (K : ℕ) (c : ℕ → ℝ) :
    ∀ᵐ x, ∀ k ≤ K,
      volume[fun y => c (leadLength M K (cellIdx (M ^ K) y)) | dyadicFiltration (2 ^ (m * k))] x =
        ((M ^ (K - k) : ℕ) : ℝ)⁻¹ • ∑ j ∈ range (M ^ (K - k)),
          c (leadLength M K (cellIdx (2 ^ (m * k)) x * M ^ (K - k) + j)) := by
  have hM0 : 0 < M := by rw [hM]; positivity
  rw [ae_all_iff]
  intro k
  by_cases hk : k ≤ K
  · have hsplit : M ^ K = 2 ^ (m * k) * M ^ (K - k) := by
      rw [pow_mul, ← hM, ← pow_add, Nat.add_sub_cancel' hk]
    have hcond := condExp_comap_cellIdx_comp_cellIdx_mul_ae_eq (m := 2 ^ (m * k))
      (n := M ^ (K - k)) (by positivity) (pow_pos hM0 _) fun n => c (leadLength M K n)
    rw [← dyadicFiltration_two_pow_eq_comap, ← hsplit] at hcond
    filter_upwards [hcond] with x hx _
    exact hx
  · exact ae_of_all _ fun x hk' => absurd hk' hk

/-- If `x` has `k` leading base-`M` digits below `M - 1`, the cell of generation `m k` containing
`x` has no digit `M - 1`, so the leading digits of its finer cells continue into the suffix. -/
private theorem leadLength_cellIdx_mul_add {M m : ℕ} (hM : M = 2 ^ m) {K k : ℕ} {x : I}
    (hk : leadLength M K (cellIdx (M ^ K) x) = k) {j : ℕ} (hj : j < M ^ (K - k)) :
    leadLength M K (cellIdx (2 ^ (m * k)) x * M ^ (K - k) + j) = k + leadLength M (K - k) j := by
  have hM0 : 0 < M := by rw [hM]; positivity
  have hkK : k ≤ K := hk ▸ leadLength_le M K _
  obtain ⟨d, rfl⟩ : ∃ d, K = k + d := ⟨K - k, by omega⟩
  rw [Nat.add_sub_cancel_left] at hj ⊢
  have hpowk : 2 ^ (m * k) = M ^ k := by rw [hM, pow_mul]
  have hMd : 0 < M ^ d := pow_pos hM0 d
  have hi_lt : cellIdx (2 ^ (m * k)) x < M ^ k := hpowk ▸ cellIdx_lt (by positivity) x
  have hn0 : cellIdx (2 ^ (m * k)) x * M ^ d + cellIdx (M ^ (k + d)) x % M ^ d =
      cellIdx (M ^ (k + d)) x := by
    rw [← cellIdx_mul_div hMd x, hpowk, ← pow_add]
    exact Nat.div_add_mod' _ _
  have hlead : leadLength M k (cellIdx (2 ^ (m * k)) x) = k := by
    have hpre := leadLength_mul_add hM0 d (Nat.mod_lt (cellIdx (M ^ (k + d)) x) hMd) k _ hi_lt
    rw [hn0, hk] at hpre
    split_ifs at hpre with hcase
    · exact hcase
    · exact hpre.symm
  simp [leadLength_mul_add hM0 d hj k _ hi_lt, hlead]

/-- On the cell of `x`, with `k` leading digits below `M - 1`, the conditional expectation of the
extremal terminal value at the binary generation `m k` is `λ ρ ^ k`. -/
private theorem average_extremalValue {M m : ℕ} (hM : M = 2 ^ m) {K k : ℕ} {x : I}
    (hk : leadLength M K (cellIdx (M ^ K) x) = k) {ρ lam : ℝ}
    (hlam : lam * (1 - (1 - (M : ℝ)⁻¹) * ρ) = (M : ℝ)⁻¹) :
    ((M ^ (K - k) : ℕ) : ℝ)⁻¹ • ∑ j ∈ range (M ^ (K - k)),
      extremalValue K ρ lam (leadLength M K (cellIdx (2 ^ (m * k)) x * M ^ (K - k) + j)) =
        lam * ρ ^ k := by
  have hM0 : 0 < M := by rw [hM]; positivity
  have hkK : k ≤ K := hk ▸ leadLength_le M K _
  have hsum : ∑ j ∈ range (M ^ (K - k)),
      extremalValue K ρ lam (leadLength M K (cellIdx (2 ^ (m * k)) x * M ^ (K - k) + j)) =
        ∑ j ∈ range (M ^ (K - k)), extremalValue K ρ lam (k + leadLength M (K - k) j) :=
    sum_congr rfl fun j hj => by rw [leadLength_cellIdx_mul_add hM hk (mem_range.1 hj)]
  rw [hsum, smul_eq_mul, Nat.cast_pow,
    sum_leadLength hM0 (K - k) fun t => extremalValue K ρ lam (k + t)]
  exact sum_geom_tail hlam (Nat.add_sub_cancel' hkK) _ (fun t ht => extremalValue_of_lt ρ lam ht)
    (extremalValue_self K ρ lam)

/-- The `p`-th moment of the extremal terminal value is `K (1 - r) + λ ^ p`. -/
private theorem lintegral_extremalValue {M : ℕ} (hM : 0 < M) (K : ℕ) {p ρ lam : ℝ} (hp : 0 < p)
    (hρ : 0 ≤ ρ) (hlam : 0 < lam) (hnorm : ∀ t : ℕ, (1 - (M : ℝ)⁻¹) ^ t * (ρ ^ t) ^ p = 1) :
    ∫⁻ x, ‖extremalValue K ρ lam (leadLength M K (cellIdx (M ^ K) x))‖ₑ ^ p =
      ENNReal.ofReal (K * (M : ℝ)⁻¹ + lam ^ p) := by
  have hnn := extremalValue_nonneg K hρ hlam.le
  have hpow : (fun x => ‖extremalValue K ρ lam (leadLength M K (cellIdx (M ^ K) x))‖ₑ ^ p) =
      fun x => ENNReal.ofReal
        ((fun t => extremalValue K ρ lam t ^ p) (leadLength M K (cellIdx (M ^ K) x))) := by
    ext x
    rw [Real.eNorm_eq_ofReal (hnn _), ENNReal.ofReal_rpow_of_nonneg (hnn _) hp.le]
  rw [hpow, lintegral_ofReal_leadLength hM K _ fun t => Real.rpow_nonneg (hnn t) _,
    sum_congr rfl fun t ht => by rw [extremalValue_of_lt ρ lam (mem_range.1 ht), mul_assoc,
      hnorm, mul_one], sum_const, card_range, nsmul_eq_mul, extremalValue_self,
    Real.mul_rpow hlam.le (by positivity), mul_left_comm, hnorm, mul_one]

/-- The `p`-th moment of the maximal function of the extremal martingale over the binary
generations is at least `λ ^ p (K (1 - r) + 1)`. -/
private theorem lintegral_iSup_condExp_extremalValue {M m : ℕ} (hM : M = 2 ^ m) (K : ℕ)
    {p ρ lam : ℝ} (hp : 0 < p) (hρ : 0 ≤ ρ) (hlam : 0 < lam)
    (hlam_eq : lam * (1 - (1 - (M : ℝ)⁻¹) * ρ) = (M : ℝ)⁻¹)
    (hnorm : ∀ t : ℕ, (1 - (M : ℝ)⁻¹) ^ t * (ρ ^ t) ^ p = 1) :
    ENNReal.ofReal (lam ^ p * (K * (M : ℝ)⁻¹ + 1)) ≤
      ∫⁻ x, (⨆ j : Fin (m * K + 1), ‖volume[fun y =>
        extremalValue K ρ lam (leadLength M K (cellIdx (M ^ K) y)) |
          dyadicFiltration (2 ^ (j : ℕ))] x‖ₑ) ^ p := by
  have hM0 : 0 < M := by rw [hM]; positivity
  -- Pointwise, the generation `m k`, `k` the number of leading digits, already sees `λ ρ ^ k`.
  have hpt : ∀ᵐ x, ENNReal.ofReal ((fun t => (lam * ρ ^ t) ^ p)
      (leadLength M K (cellIdx (M ^ K) x))) ≤ (⨆ j : Fin (m * K + 1), ‖volume[fun y =>
        extremalValue K ρ lam (leadLength M K (cellIdx (M ^ K) y)) |
          dyadicFiltration (2 ^ (j : ℕ))] x‖ₑ) ^ p := by
    filter_upwards [condExp_leadLength_ae_eq hM K (extremalValue K ρ lam)] with x hx
    have hkK := leadLength_le M K (cellIdx (M ^ K) x)
    have hj : m * leadLength M K (cellIdx (M ^ K) x) < m * K + 1 :=
      Nat.lt_succ_of_le (Nat.mul_le_mul_left m hkK)
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
    refine ENNReal.rpow_le_rpow (le_trans ?_ (le_iSup _ ⟨_, hj⟩)) hp.le
    rw [Fin.val_mk, hx _ hkK, average_extremalValue hM rfl hlam_eq,
      Real.eNorm_eq_ofReal (by positivity)]
  refine le_trans (le_of_eq ?_) (lintegral_mono_ae hpt)
  rw [lintegral_ofReal_leadLength hM0 K (fun t => (lam * ρ ^ t) ^ p) fun t => by positivity,
    sum_congr rfl fun t _ => by rw [Real.mul_rpow hlam.le (by positivity), mul_left_comm,
      mul_assoc, hnorm, mul_one], Real.mul_rpow hlam.le (by positivity), mul_left_comm, hnorm,
    mul_one, sum_const, card_range, nsmul_eq_mul]
  congr 1
  ring

/-! ### The counterexample -/

/-- **Doob's constant `p / (p - 1)` is sharp on the binary generations of the unit interval.**
For `1 < p` and `C < p / (p - 1)` there are a horizon `N` and a real martingale `g` for the dyadic
filtration of `[0, 1]`, with terminal value `g (2 ^ N)` in `Lᵖ`, whose maximal function over the
full binary generations `2 ^ j`, `j ≤ N`, has `Lᵖ` norm larger than `C ‖g (2 ^ N)‖ₚ`. -/
theorem exists_binary_doob_counterexample (p : ℝ) (hp : 1 < p) (C : ℝ≥0)
    (hC : (C : ℝ) < p / (p - 1)) :
    ∃ (N : ℕ) (g : ℕ → I → ℝ),
      Martingale g dyadicFiltration volume ∧ MemLp (g (2 ^ N)) (.ofReal p) volume ∧
      (C : ℝ≥0∞) * eLpNorm (g (2 ^ N)) (.ofReal p) volume <
        eLpNorm (fun ω => ⨆ j : Fin (N + 1), ‖g (2 ^ (j : ℕ)) ω‖ₑ) (.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨m, K, ρ, lam, hρ, hlam0, hlam_eq, hnorm, hmoment⟩ := exists_parameters hp C hC
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ m := ⟨_, rfl⟩
  rw [← hM] at hlam_eq hnorm hmoment
  have hM0 : 0 < M := by rw [hM]; positivity
  set h : I → ℝ := fun x => extremalValue K ρ lam (leadLength M K (cellIdx (M ^ K) x))
  have hint : Integrable h :=
    integrable_comp_cellIdx _ fun n => extremalValue K ρ lam (leadLength M K n)
  have hgN : volume[h | dyadicFiltration (2 ^ (m * K))] = h := by
    have hmeas : StronglyMeasurable[dyadicFiltration (2 ^ (m * K))] h := by
      rw [dyadicFiltration_two_pow_eq_comap, pow_mul, ← hM]
      exact (StronglyMeasurable.of_discrete
        (f := fun n => extremalValue K ρ lam (leadLength M K n))).comp_measurable
          (comap_measurable _)
    exact condExp_of_stronglyMeasurable (dyadicFiltration.le _) hmeas hint
  have hnn := extremalValue_nonneg K hρ.le hlam0.le
  have hmemLp : MemLp h (.ofReal p) volume := by
    refine MemLp.of_bound hint.aestronglyMeasurable
      (∑ t ∈ range (K + 1), extremalValue K ρ lam t) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hnn _)]
    exact single_le_sum (fun t _ => hnn t) (mem_range.2 (Nat.lt_succ_of_le (leadLength_le M K _)))
  refine ⟨m * K, fun n => volume[h | dyadicFiltration n], martingale_condExp h _ _,
    by simpa only [hgN] using hmemLp, ?_⟩
  have hmeas : AEStronglyMeasurable (fun x =>
      ⨆ j : Fin (m * K + 1), ‖volume[h | dyadicFiltration (2 ^ (j : ℕ))] x‖ₑ) :=
    (Measurable.iSup fun j => (stronglyMeasurable_condExp.mono
      (dyadicFiltration.le _)).measurable.eNorm).aestronglyMeasurable
  have hp_ne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  beta_reduce
  rw [hgN, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      hint.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hp0.le, lintegral_extremalValue hM0 K hp0 hρ.le hlam0 hnorm]
  simp only [eNorm_eq_self]
  calc (C : ℝ≥0∞) * ENNReal.ofReal (K * (M : ℝ)⁻¹ + lam ^ p) ^ (1 / p)
      < ENNReal.ofReal (lam ^ p * (K * (M : ℝ)⁻¹ + 1)) ^ (1 / p) :=
        mul_ofReal_rpow_lt hp0 C (by positivity) hmoment
    _ ≤ _ := ENNReal.rpow_le_rpow
        (lintegral_iSup_condExp_extremalValue hM K hp0 hρ.le hlam0 hlam_eq hnorm) (by positivity)

end TauCeti.unitInterval
