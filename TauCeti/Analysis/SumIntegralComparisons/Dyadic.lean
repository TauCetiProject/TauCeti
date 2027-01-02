/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Dyadic sums and integrals

For a monotone `ω : ℝ → ℝ≥0∞`, `ρ ≥ 0` and `t > 0`, the weighted dyadic sum
`∑_{m < N} 2 ^ (-m k ρ) ω(2^m t) ^ ρ` is controlled by
`2 · 2 ^ (k ρ) t ^ (k ρ) ∫_t^{2^N t} (u ^ (-k) ω(u)) ^ ρ du / u`: on each dyadic interval
`(2^m t, 2^(m+1) t]` the integrand is at least its value with `ω` at the left end and the power of
`u` at the right end, and the dyadic intervals are disjoint. This turns discrete bounds over
dyadic radii, such as the discrete form of Marchaud's inequality for moduli of smoothness, into
integral ones. The discrete bounds themselves come from iterating a one-step bound over the dyadic
radii and from an induction on the order, both stated here for abstract families of quantities.

## Main declarations

* `ENNReal.inv_two_rpow_pow_mul`: the dyadic weights `2 ^ (-m k ρ)` as powers of `2 ^ (-m)`.
* `TauCeti.exists_two_pow_mul_le_one_and_pow_le`: for `0 < t ≤ 1`, a number `N` of dyadic steps
  with `2 ^ N t ≤ 1` whose weight `2 ^ (-N k ρ)` is at most `(2 t) ^ (k ρ)`.
* `TauCeti.le_pow_mul_add_mul_sum_of_le_mul_add`: a one-step bound
  `x n ≤ c x (n + 1) + d y n` iterated `N` times.
* `TauCeti.le_mul_add_sum_of_le_mul_add_sum_succ`: the induction on `r - k` behind the discrete
  form of Marchaud's inequality, for any family of quantities indexed by an order and a radius,
  which bounds each order by the next one; it serves the modulus of smoothness on a group and on
  an interval.
* `Monotone.sum_rpow_le_lintegral_Ioc`: the comparison of the dyadic sum with the integral.
* `Monotone.pow_mul_add_sum_rpow_le_lintegral_Ioc`: the same comparison for the dyadic sum
  together with a remainder term, which turns the discrete form of Marchaud's inequality with `N`
  steps into the integral form with a norm term.
-/

public section

open Finset
open scoped ENNReal

open MeasureTheory

/-- The dyadic weights `2 ^ (-m k ρ)` as powers of `2 ^ (-m)`:
`(2 ^ (-ρ)) ^ (m k) = ((2 ^ m)⁻¹ ^ k) ^ ρ`. -/
theorem ENNReal.inv_two_rpow_pow_mul (ρ : ℝ) (m k : ℕ) :
    ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) = ((2 ^ m)⁻¹ ^ k) ^ ρ := by
  rw [ENNReal.inv_pow (a := 2) (n := m), ← pow_mul, ← ENNReal.rpow_mul_natCast,
    ← ENNReal.rpow_natCast_mul, mul_comm]

namespace TauCeti

/-- For `0 < t ≤ 1` there is a number `N` of dyadic steps with `2 ^ N t ≤ 1` whose weight
`2 ^ (-N k ρ)` is at most `(2 t) ^ (k ρ)`. -/
theorem exists_two_pow_mul_le_one_and_pow_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ N : ℕ, 2 ^ N * t ≤ 1 ∧
      ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (N * k) ≤ (2 ^ k) ^ ρ * (ENNReal.ofReal t ^ k) ^ ρ := by
  -- choose `N` with `2 ^ N t ≤ 1 < 2 ^ (N + 1) t`
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near (one_le_inv₀ ht |>.2 ht1) one_lt_two
  refine ⟨N, by simpa [inv_mul_cancel₀ ht.ne'] using mul_le_mul_of_nonneg_right hN ht.le, ?_⟩
  have hNt' : 1 < 2 ^ (N + 1) * t := by
    simpa [inv_mul_cancel₀ ht.ne'] using mul_lt_mul_of_pos_right hN' ht
  -- write the weight `2 ^ (-N k ρ)` as `((2 ^ N)⁻¹ ^ k) ^ ρ`
  rw [ENNReal.inv_two_rpow_pow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hρ, ← mul_pow]
  gcongr
  rw [ENNReal.inv_le_iff_le_mul (fun _ ↦ by positivity) (fun h ↦ by simp at h)]
  calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ (N + 1) * t) := ENNReal.one_le_ofReal.2 hNt'.le
    _ = 2 ^ N * (2 * ENNReal.ofReal t) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, pow_succ]
      ring

/-- **Iterating a one-step bound**: if `x n ≤ c x (n + 1) + d y n` for every `n < N`, with
`c ≥ 0`, then `x 0 ≤ c ^ N x N + d ∑_{j < N} c ^ j y j`. For quantities at the dyadic radii
`2 ^ n t`, this iterates a doubling bound `N` times. -/
theorem le_pow_mul_add_mul_sum_of_le_mul_add {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {x y : ℕ → R} {c d : R} (hc : 0 ≤ c) {N : ℕ}
    (hx : ∀ n < N, x n ≤ c * x (n + 1) + d * y n) :
    x 0 ≤ c ^ N * x N + d * ∑ j ∈ range N, c ^ j * y j := by
  induction N with
  | zero => simp
  | succ N ih =>
    refine (ih fun n hn ↦ hx n (by omega)).trans ?_
    calc c ^ N * x N + d * ∑ j ∈ range N, c ^ j * y j
        ≤ c ^ N * (c * x (N + 1) + d * y N) + d * ∑ j ∈ range N, c ^ j * y j :=
          add_le_add (mul_le_mul_of_nonneg_left (hx N N.lt_succ_self) (pow_nonneg hc N)) le_rfl
      _ = c ^ (N + 1) * x (N + 1) + d * ∑ j ∈ range (N + 1), c ^ j * y j := by
          rw [sum_range_succ]
          ring

/-- The weights of the norm terms in the induction behind Marchaud's inequality:
`∑_{j < N} a ^ (j k) a ^ ((N - j) (k + 1)) ≤ (1 - a)⁻¹ a ^ (N k)`. -/
private theorem sum_pow_mul_pow_sub_le (a : ℝ≥0∞) (k N : ℕ) :
    ∑ j ∈ range N, a ^ (j * k) * a ^ ((N - j) * (k + 1)) ≤ (1 - a)⁻¹ * a ^ (N * k) := by
  calc ∑ j ∈ range N, a ^ (j * k) * a ^ ((N - j) * (k + 1))
      = (∑ j ∈ range N, a ^ (N - j)) * a ^ (N * k) := by
        rw [sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hj).le
        rw [Nat.add_sub_cancel_left, ← pow_add, ← pow_add]
        ring
    _ ≤ (1 - a)⁻¹ * a ^ (N * k) := by
        gcongr
        exact (sum_le_sum_of_subset (range_subset_range.2 N.le_succ)).trans
          (ENNReal.sum_range_pow_sub_le_inv_one_sub a N)

/-- The weights of the modulus terms in the induction behind Marchaud's inequality: regrouping a
double sum by `m = i + j`,
`∑_{j < N} a ^ (j k) ∑_{i < N - j} a ^ (i (k + 1)) w(i + j) ≤ (1 - a)⁻¹ ∑_{m < N} a ^ (m k) w(m)`.
-/
private theorem sum_pow_mul_sum_pow_mul_le (a : ℝ≥0∞) (k N : ℕ) (w : ℕ → ℝ≥0∞) :
    ∑ j ∈ range N, a ^ (j * k) * ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j) ≤
      (1 - a)⁻¹ * ∑ m ∈ range N, a ^ (m * k) * w m := by
  simp_rw [mul_sum]
  rw [← sum_range_diag_flip N fun j i ↦ a ^ (j * k) * (a ^ (i * (k + 1)) * w (i + j))]
  refine sum_le_sum fun m _ ↦ ?_
  calc ∑ j ∈ range (m + 1), a ^ (j * k) * (a ^ ((m - j) * (k + 1)) * w (m - j + j))
      = (∑ j ∈ range (m + 1), a ^ (m - j)) * (a ^ (m * k) * w m) := by
        rw [sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
        rw [Nat.add_sub_cancel_left, add_comm l j]
        ring
    _ ≤ (1 - a)⁻¹ * (a ^ (m * k) * w m) := by
        gcongr
        exact ENNReal.sum_range_pow_sub_le_inv_one_sub a m

/-- The two weight bounds combined: with `g = (1 - a)⁻¹`,
`∑_{j < N} a ^ (j k) C (a ^ ((N - j) (k + 1)) F + ∑_{i < N - j} a ^ (i (k + 1)) w(i + j)) ≤
C (g a ^ (N k) F + g ∑_{m < N} a ^ (m k) w(m))`. -/
private theorem sum_pow_mul_mul_add_sum_le (a C F : ℝ≥0∞) (k N : ℕ) (w : ℕ → ℝ≥0∞) :
    ∑ j ∈ range N, a ^ (j * k) * (C * (a ^ ((N - j) * (k + 1)) * F +
        ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j))) ≤
      C * ((1 - a)⁻¹ * a ^ (N * k) * F + (1 - a)⁻¹ * ∑ m ∈ range N, a ^ (m * k) * w m) := by
  calc ∑ j ∈ range N, a ^ (j * k) * (C * (a ^ ((N - j) * (k + 1)) * F +
        ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j)))
      = C * ((∑ j ∈ range N, a ^ (j * k) * a ^ ((N - j) * (k + 1))) * F +
          ∑ j ∈ range N, a ^ (j * k) * ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * w (i + j)) := by
        simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by
        gcongr
        exacts [sum_pow_mul_pow_sub_le a k N, sum_pow_mul_sum_pow_mul_le a k N w]

/-- The constant in the induction behind Marchaud's inequality:
`B 2 ^ k (1 + C g) ≤ B 2 ^ r g C` for `k < r` and `C, g ≥ 1`. -/
private theorem mul_two_pow_mul_one_add_mul_le {k r : ℕ} (hkr : k < r) (B : ℝ≥0∞) {C g : ℝ≥0∞}
    (hC : 1 ≤ C) (hg : 1 ≤ g) : B * 2 ^ k * (1 + C * g) ≤ B * 2 ^ r * g * C := by
  calc B * 2 ^ k * (1 + C * g) ≤ B * 2 ^ k * (C * g + C * g) := by
        gcongr; exact one_le_mul hC hg
    _ = B * 2 ^ (k + 1) * g * C := by ring
    _ ≤ B * 2 ^ r * g * C := by gcongr; exacts [one_le_two, hkr]

/-- **The induction behind Marchaud's inequality**, for an abstract family `ω k t` of nonnegative
quantities indexed by an order `k` and a radius `t`, such as the `ρ`-th powers of the moduli of
smoothness of a fixed function. Let `B ≥ 1` and suppose that for every order `k < r` each `ω k t`
is bounded by
the quantities of order `k + 1` at the dyadic radii `2 ^ j t`, `j < N`, and a remainder `F`:
`ω k t ≤ B 2 ^ k (a ^ (N k) F + ∑_{j < N} a ^ (j k) ω (k + 1) (2 ^ j t))`, whenever
`2 ^ N t ≤ T`. Then for every `k < r`, with `g = (1 - a)⁻¹`,

`ω k t ≤ (B 2 ^ r g) ^ (r - k) (a ^ (N k) F + ∑_{m < N} a ^ (m k) ω r (2 ^ m t))`

whenever `2 ^ N t ≤ T`. The bound `T` on the largest radius lets the hypothesis hold only on a
bounded range of radii, as for the modulus of smoothness on an interval. -/
theorem le_mul_add_sum_of_le_mul_add_sum_succ {ω : ℕ → ℝ → ℝ≥0∞} {a B F : ℝ≥0∞} {r : ℕ}
    {T : ℝ} (hB : 1 ≤ B)
    (hsucc : ∀ k < r, ∀ (N : ℕ) (t : ℝ), 2 ^ N * t ≤ T →
      ω k t ≤ B * 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) * ω (k + 1) (2 ^ j * t)))
    {k : ℕ} (hkr : k < r) (N : ℕ) {t : ℝ} (hNt : 2 ^ N * t ≤ T) :
    ω k t ≤ (B * 2 ^ r * (1 - a)⁻¹) ^ (r - k) *
      (a ^ (N * k) * F + ∑ m ∈ range N, a ^ (m * k) * ω r (2 ^ m * t)) := by
  set g : ℝ≥0∞ := (1 - a)⁻¹
  have hg : 1 ≤ g := ENNReal.one_le_inv.2 tsub_le_self
  have hrg : 1 ≤ B * 2 ^ r * g := one_le_mul (one_le_mul hB (one_le_pow₀ one_le_two)) hg
  -- induction on the gap `d + 1 = r - k` between the orders
  suffices h : ∀ d k : ℕ, k + d + 1 = r → ∀ (N : ℕ) (t : ℝ), 2 ^ N * t ≤ T →
      ω k t ≤ (B * 2 ^ r * g) ^ (d + 1) *
        (a ^ (N * k) * F + ∑ m ∈ range N, a ^ (m * k) * ω r (2 ^ m * t)) by
    have h' := h (r - k - 1) k (by omega) N t hNt
    rwa [show r - k - 1 + 1 = r - k by omega] at h'
  intro d
  induction d with
  | zero =>
    rintro k rfl N t hNt
    refine (hsucc k (by omega) N t hNt).trans ?_
    gcongr ?_ * _
    calc B * 2 ^ k ≤ B * 2 ^ (k + 0 + 1) := by gcongr; exacts [one_le_two, by omega]
      _ ≤ (B * 2 ^ (k + 0 + 1) * g) ^ (0 + 1) := by
        rw [pow_one]
        exact le_mul_of_one_le_right bot_le hg
  | succ d ih =>
    rintro k hk N t hNt
    set C' := (B * 2 ^ r * g) ^ (d + 1)
    set W : ℕ → ℝ≥0∞ := fun m ↦ ω r (2 ^ m * t)
    set S := ∑ m ∈ range N, a ^ (m * k) * W m
    -- bound `ω k` by `ω (k + 1)`, then each `ω (k + 1)` by `ω r` through the induction hypothesis
    calc ω k t
        ≤ B * 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) * ω (k + 1) (2 ^ j * t)) :=
          hsucc k (by omega) N t hNt
      _ ≤ B * 2 ^ k * (a ^ (N * k) * F + ∑ j ∈ range N, a ^ (j * k) *
            (C' * (a ^ ((N - j) * (k + 1)) * F +
              ∑ i ∈ range (N - j), a ^ (i * (k + 1)) * W (i + j)))) := by
          gcongr with j hj
          have hj' : 2 ^ (N - j) * (2 ^ j * t) ≤ T := by
            rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_range.1 hj).le]
          simpa only [W, pow_add, mul_assoc] using ih (k + 1) (by omega) (N - j) (2 ^ j * t) hj'
      _ ≤ B * 2 ^ k * (a ^ (N * k) * F + C' * (g * a ^ (N * k) * F + g * S)) := by
          gcongr
          exact sum_pow_mul_mul_add_sum_le a C' F k N W
      _ ≤ B * 2 ^ k * (1 + C' * g) * (a ^ (N * k) * F + S) := by
          rw [show B * 2 ^ k * (1 + C' * g) * (a ^ (N * k) * F + S) =
            B * 2 ^ k * (a ^ (N * k) * F + C' * (g * a ^ (N * k) * F + g * S)) +
              B * 2 ^ k * S by ring]
          exact le_self_add
      _ ≤ (B * 2 ^ r * g) ^ (d + 1 + 1) * (a ^ (N * k) * F + S) := by
          rw [pow_succ' _ (d + 1)]
          gcongr ?_ * _
          exact mul_two_pow_mul_one_add_mul_le (by omega) B (one_le_pow₀ hrg) hg

end TauCeti

/-- On a dyadic interval `(b, 2 b]`, `b > 0`, a monotone `ω ≥ 0` and `ρ ≥ 0` give
`(b ^ (-k) ω(b)) ^ ρ ≤ 2 · 2 ^ (k ρ) ∫_b^{2b} (u ^ (-k) ω(u)) ^ ρ du / u`. -/
private theorem rpow_le_lintegral_Ioc_two_mul {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (k : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {b : ℝ} (hb : 0 < b) :
    ((ENNReal.ofReal b)⁻¹ ^ k * ω b) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * ∫⁻ u in Set.Ioc b (2 * b),
        ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
  set B := ENNReal.ofReal b
  have hB0 : B ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  have hBt : B ≠ ∞ := ENNReal.ofReal_ne_top
  have h2B : ENNReal.ofReal (2 * b) = 2 * B := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  -- the integrand is at least its value at the right end of the interval, with `ω` at the left
  have hlow : ((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) * B ≤ ∫⁻ u in Set.Ioc b (2 * b),
      ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
    calc ((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) * B
        = ∫⁻ _ in Set.Ioc b (2 * b), ((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) := by
          rw [setLIntegral_const, Real.volume_Ioc, show 2 * b - b = b by ring]
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
          have hu' : ENNReal.ofReal u ≤ 2 * B := h2B ▸ ENNReal.ofReal_le_ofReal hu.2
          gcongr
          · exact hω hu.1.le
  have hhalf : 2 * (2 * B)⁻¹ * B = 1 := by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      ENNReal.inv_mul_cancel hB0 hBt]
  have htwo : 2 ^ k * (2 * B)⁻¹ ^ k = B⁻¹ ^ k := by
    rw [← mul_pow, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  calc (B⁻¹ ^ k * ω b) ^ ρ
      = 2 * (2 * B)⁻¹ * B * ((2 ^ k) ^ ρ * ((2 * B)⁻¹ ^ k * ω b) ^ ρ) := by
        rw [hhalf, one_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hρ, ← mul_assoc, htwo]
    _ = 2 * (2 ^ k) ^ ρ * (((2 * B)⁻¹ ^ k * ω b) ^ ρ / (2 * B) * B) := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ _ := by gcongr

/-- **Dyadic sums and integrals**: for a monotone `ω : ℝ → ℝ≥0∞`, `ρ ≥ 0` and `t > 0`,
`∑_{m < N} 2 ^ (-m k ρ) ω(2^m t) ^ ρ ≤ C t ^ (k ρ) ∫_t^{2^N t} (u ^ (-k) ω(u)) ^ ρ du / u` with
`C = 2 · 2 ^ (k ρ)`. -/
theorem Monotone.sum_rpow_le_lintegral_Ioc {ω : ℝ → ℝ≥0∞} (hω : Monotone ω) (k : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * (ENNReal.ofReal t ^ k) ^ ρ *
        ∫⁻ u in Set.Ioc t (2 ^ N * t), ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
  set T := ENNReal.ofReal t
  set I : ℕ → Set ℝ := fun m ↦ Set.Ioc (2 ^ m * t) (2 ^ (m + 1) * t)
  have hmono : Monotone fun m : ℕ ↦ (2 : ℝ) ^ m * t := fun _ _ h ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) ht.le
  have hdisj : Set.PairwiseDisjoint (↑(range N)) I := fun i _ j _ hij ↦ by
    simpa [I, Function.onFun, Order.succ_eq_add_one] using hmono.pairwise_disjoint_on_Ioc_succ hij
  have hsub : (⋃ m ∈ range N, I m) ⊆ Set.Ioc t (2 ^ N * t) := by
    refine Set.iUnion₂_subset fun m hm ↦ Set.Ioc_subset_Ioc ?_ ?_
    · simpa using hmono (Nat.zero_le m)
    · exact hmono (mem_range.1 hm)
  -- each term is bounded by the integral over its own dyadic interval
  have hterm (m : ℕ) : ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * (T ^ k) ^ ρ * ∫⁻ u in I m,
        ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
    have hb : (0 : ℝ) < 2 ^ m * t := by positivity
    have hofReal : ENNReal.ofReal (2 ^ m * t) = 2 ^ m * T := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    have hweight : ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) =
        (T ^ k) ^ ρ * ((ENNReal.ofReal (2 ^ m * t))⁻¹ ^ k) ^ ρ := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hρ, ← mul_pow, hofReal,
        ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr hT0), mul_left_comm,
        ENNReal.mul_inv_cancel hT0 ENNReal.ofReal_ne_top, mul_one, ENNReal.inv_two_rpow_pow_mul]
    have hI : I m = Set.Ioc (2 ^ m * t) (2 * (2 ^ m * t)) := by
      simp only [I, pow_succ]
      ring_nf
    calc ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ
        = (T ^ k) ^ ρ * ((ENNReal.ofReal (2 ^ m * t))⁻¹ ^ k * ω (2 ^ m * t)) ^ ρ := by
          rw [hweight, ENNReal.mul_rpow_of_nonneg _ _ hρ, mul_assoc]
      _ ≤ (T ^ k) ^ ρ * (2 * (2 ^ k) ^ ρ * ∫⁻ u in I m,
            ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u) := by
          rw [hI]
          gcongr
          exact rpow_le_lintegral_Ioc_two_mul hω k hρ hb
      _ = _ := by ring
  calc ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ
      ≤ ∑ m ∈ range N, 2 * (2 ^ k) ^ ρ * (T ^ k) ^ ρ * ∫⁻ u in I m,
          ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := sum_le_sum fun m _ ↦ hterm m
    _ = 2 * (2 ^ k) ^ ρ * (T ^ k) ^ ρ * ∫⁻ u in ⋃ m ∈ range N, I m,
          ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u := by
        rw [← mul_sum, lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc]
    _ ≤ _ := by gcongr

/-- **Dyadic sums with a remainder and integrals**: for a monotone `ω : ℝ → ℝ≥0∞`, `ρ ≥ 0`, `t > 0`
and `2 ^ N t ≤ R`, if the weight `2 ^ (-N k ρ)` is at most `2 ^ (k ρ) t ^ (k ρ) Y`, then

`2 ^ (-N k ρ) F + ∑_{m < N} 2 ^ (-m k ρ) ω(2^m t) ^ ρ ≤
  2 · 2 ^ (k ρ) t ^ (k ρ) (Y F + ∫_t^R (u ^ (-k) ω(u)) ^ ρ du / u)`.

This closes the discrete form of Marchaud's inequality with `N` steps and remainder `F`. -/
theorem Monotone.pow_mul_add_sum_rpow_le_lintegral_Ioc {ω : ℝ → ℝ≥0∞} (hω : Monotone ω)
    (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) {t R : ℝ} (ht : 0 < t) {N : ℕ} (hNt : 2 ^ N * t ≤ R)
    {Y : ℝ≥0∞} (hweight : ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (N * k) ≤
      (2 ^ k) ^ ρ * ((ENNReal.ofReal t ^ k) ^ ρ * Y)) (F : ℝ≥0∞) :
    ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (N * k) * F +
        ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ ≤
      2 * (2 ^ k) ^ ρ * (ENNReal.ofReal t ^ k) ^ ρ *
        (Y * F + ∫⁻ u in Set.Ioc t R, ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u) := by
  set X := (ENNReal.ofReal t ^ k) ^ ρ
  set J := ∫⁻ u in Set.Ioc t R, ((ENNReal.ofReal u)⁻¹ ^ k * ω u) ^ ρ / ENNReal.ofReal u
  calc ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (N * k) * F +
        ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) * ω (2 ^ m * t) ^ ρ
      ≤ (2 ^ k) ^ ρ * (X * Y) * F + 2 * (2 ^ k) ^ ρ * X * J := by
        gcongr
        refine (hω.sum_rpow_le_lintegral_Ioc k hρ ht N).trans ?_
        gcongr
        exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hNt)
    _ ≤ 2 * (2 ^ k) ^ ρ * (X * Y) * F + 2 * (2 ^ k) ^ ρ * X * J := by
        gcongr
        exact le_mul_of_one_le_left bot_le one_le_two
    _ = _ := by ring
