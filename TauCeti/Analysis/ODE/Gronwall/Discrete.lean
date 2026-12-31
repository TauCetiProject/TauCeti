/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# The discrete Grönwall inequality in `gronwallBound` and product form

Mathlib's `gronwallBound δ K ε x` solves `G' = K G + ε`, `G 0 = δ`. This file shows that it also
dominates the explicit Euler steps of that equation: one step of size `h ≥ 0` from a value below
`gronwallBound δ K ε x` stays below `gronwallBound δ K ε (x + h)`, and an additive perturbation
`ρ ≥ 0` of the step is absorbed into the initial value `δ`.

By induction on `n`, a sequence with `u (n + 1) ≤ (1 + h n K) u n + h n ε + ρ n` and
`u 0, K, ε, h n, ρ n ≥ 0` is then bounded by
`gronwallBound (u 0 + ∑ k < n, ρ k) K ε (∑ k < n, h k)`.
Unlike Mathlib's exponential form `discrete_gronwall`, which gives
`(u 0 + ∑ k < n, (h k ε + ρ k)) exp (K ∑ k < n, h k)`, this bound has the exact continuous
Grönwall constant `(ε / K) (exp (K x) - 1)`. Such recursions are satisfied by the errors of
one-step methods for ordinary differential equations, and the discrete stability theorem
`TauCeti.norm_sub_le_gronwallBound_of_oneStep` carries out this induction.

The file also gives the product form of the inequality for a recursion
`u (k + 1) ≤ c k u k + b k` that holds only for the first `N` steps, as for the errors of a method
run for `N` steps on a bounded interval, and the sum form
`η k ≤ C + K ∑ j < k, h j η j ⟹ η n ≤ C exp (K ∑ k < n, h k)`, which bounds errors written as a
propagated initial error plus a sum of propagated local errors.

For nonnegative finite sequences with `K ≥ 0` and `K h k ≤ 1/2` through index `i`, including
the current term in each sum gives the bound `2 C exp (2 K ∑ j < i, h j)` at `i`.

## Main results

* `TauCeti.gronwallBound_add_δ`: `gronwallBound` is affine in `δ`, with slope `exp (K x)`.
* `TauCeti.gronwallBound_eq_mul_exp_add_mul`: `gronwallBound δ K ε x` is
  `δ exp (K x) + ε gronwallBound 0 K 1 x`.
* `TauCeti.gronwallBound_gronwallBound`: the flow property of `gronwallBound` in the time `x`.
* `TauCeti.gronwallBound_pos`: `gronwallBound` is positive for `δ ≥ 0`, `ε > 0` and `x > 0`.
* `TauCeti.gronwallBound_mono_δ`: `gronwallBound` is monotone in `δ`.
* `TauCeti.one_add_mul_mul_gronwallBound_add_le`: one explicit Euler step of `G' = K G + ε` stays
  below `gronwallBound`.
* `TauCeti.le_gronwallBound_add_of_le_one_add_mul_add`: one step of the discrete Grönwall
  inequality.
* `TauCeti.exists_pos_gronwallBound_le`: with zero initial value, `gronwallBound` is small for
  small positive forcing rates.
* `TauCeti.discrete_gronwall_prod_of_le`: the discrete Grönwall inequality in product form for a
  recursion holding for the first `N` steps.
* `TauCeti.discrete_gronwall_prod_mul_add_sum_range`: the product form with errors normalized by
  the product of the constants so far.
* `TauCeti.discrete_gronwall_mul_add_pow_mul`: the bound `q ^ n u 0 + n q ^ (n - 1) τ` for a
  recursion `u (k + 1) ≤ q u k + q ^ k τ` whose forcing carries the homogeneous factor `q ^ k`.
* `TauCeti.norm_sub_le_exp_sub_one_mul_of_norm_succ_sub_le`: a sequence whose steps are at most
  `L k ‖d k‖` stays within `(exp (∑ k < n, L k) - 1) ‖d 0‖` of its initial value.
* `TauCeti.le_mul_exp_of_le_add_mul_sum`: the discrete Grönwall inequality in sum form.
* `TauCeti.le_mul_exp_of_le_add_mul_prefixSum`: the implicit sum form for finite sequences.
-/

public section

open Finset Real

namespace TauCeti

/-- `gronwallBound` is affine in the initial value `δ`, with slope `exp (K x)`. -/
theorem gronwallBound_add_δ (δ ρ K ε x : ℝ) :
    gronwallBound (δ + ρ) K ε x = gronwallBound δ K ε x + ρ * exp (K * x) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [gronwallBound_K0, zero_mul, exp_zero, mul_one]
    ring
  · simp only [gronwallBound_of_K_ne_0 hK]
    ring

/-- `gronwallBound` is linear in the pair `(δ, ε)`: it is the homogeneous solution
`δ exp (K x)` plus `ε` times the solution `gronwallBound 0 K 1` with zero initial value and unit
forcing. -/
theorem gronwallBound_eq_mul_exp_add_mul (δ K ε x : ℝ) :
    gronwallBound δ K ε x = δ * exp (K * x) + ε * gronwallBound 0 K 1 x := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [gronwallBound_K0, zero_mul, exp_zero]
    ring
  · simp only [gronwallBound_of_K_ne_0 hK]
    ring

/-- **Flow property of `gronwallBound`.** Solving `G' = K G + ε` for time `x` from `δ` and then
for time `y` from the value reached is the same as solving it for time `x + y` from `δ`. -/
theorem gronwallBound_gronwallBound (δ K ε x y : ℝ) :
    gronwallBound (gronwallBound δ K ε x) K ε y = gronwallBound δ K ε (x + y) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [gronwallBound_K0]
    ring
  · simp only [gronwallBound_of_K_ne_0 hK, mul_add K, exp_add]
    ring

/-- With a nonnegative initial value and a positive forcing rate, `gronwallBound` is positive at
every positive time, whatever the sign of the rate `K`. -/
theorem gronwallBound_pos {δ K ε x : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hx : 0 < x) :
    0 < gronwallBound δ K ε x := by
  rw [gronwallBound_eq_mul_exp_add_mul]
  refine add_pos_of_nonneg_of_pos (by positivity) (mul_pos hε ?_)
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · simp only [gronwallBound_of_K_ne_0 hK.ne, zero_mul, zero_add, one_div]
    exact mul_pos_of_neg_of_neg (inv_lt_zero.2 hK)
      (sub_neg.2 (exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hK hx)))
  · simpa [gronwallBound_K0] using hx
  · simp only [gronwallBound_of_K_ne_0 hK.ne', zero_mul, zero_add]
    exact mul_pos (by positivity) (sub_pos.2 (one_lt_exp_iff.2 (mul_pos hK hx)))

/-- `gronwallBound` is monotone in the initial value `δ`. -/
theorem gronwallBound_mono_δ (K ε x : ℝ) : Monotone fun δ ↦ gronwallBound δ K ε x := by
  intro δ δ' hδ
  dsimp only
  rw [← add_sub_cancel δ δ', gronwallBound_add_δ]
  exact le_add_of_nonneg_right <| mul_nonneg (sub_nonneg.2 hδ) (exp_pos _).le

/-- For `δ, K, ε ≥ 0`, one explicit Euler step of `G' = K G + ε` of any size `h` stays below the
solution `gronwallBound δ K ε`: `(1 + h K) G(x) + h ε ≤ G(x + h)`, with equality when `K = 0`. -/
theorem one_add_mul_mul_gronwallBound_add_le {δ K ε : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (x h : ℝ) :
    (1 + h * K) * gronwallBound δ K ε x + h * ε ≤ gronwallBound δ K ε (x + h) := by
  rcases hK.eq_or_lt with rfl | hK
  · simp only [gronwallBound_K0, mul_zero, add_zero, one_mul]
    linarith
  · simp only [gronwallBound_of_K_ne_0 hK.ne']
    -- With `c = δ + ε / K ≥ 0`, the right side minus the left side is
    -- `c exp (K x) (exp (K h) - (1 + h K))`.
    have hc : 0 ≤ (δ + ε / K) * exp (K * x) := by positivity
    have hexp : 0 ≤ exp (K * h) - (1 + h * K) := by
      linarith [add_one_le_exp (K * h)]
    have key : δ * exp (K * (x + h)) + ε / K * (exp (K * (x + h)) - 1) -
        ((1 + h * K) * (δ * exp (K * x) + ε / K * (exp (K * x) - 1)) + h * ε) =
        (δ + ε / K) * exp (K * x) * (exp (K * h) - (1 + h * K)) := by
      rw [show K * (x + h) = K * x + K * h by ring, exp_add]
      field_simp
      ring
    nlinarith [mul_nonneg hc hexp]

/-- **One step of the discrete Grönwall inequality.** Let `δ, K, ε, x, h, ρ ≥ 0`. If
`u ≤ gronwallBound δ K ε x` and `v ≤ (1 + h K) u + h ε + ρ`, then
`v ≤ gronwallBound (δ + ρ) K ε (x + h)`. -/
theorem le_gronwallBound_add_of_le_one_add_mul_add {u v δ K ε h ρ x : ℝ} (hδ : 0 ≤ δ)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hx : 0 ≤ x)
    (hu : u ≤ gronwallBound δ K ε x) (hv : v ≤ (1 + h * K) * u + h * ε + ρ) :
    v ≤ gronwallBound (δ + ρ) K ε (x + h) := by
  have hstep := one_add_mul_mul_gronwallBound_add_le hδ hK hε x h
  have hρexp : ρ ≤ ρ * exp (K * (x + h)) :=
    le_mul_of_one_le_right hρ (one_le_exp (by positivity))
  have hmul : (1 + h * K) * u ≤ (1 + h * K) * gronwallBound δ K ε x :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  rw [gronwallBound_add_δ]
  linarith

/-- For fixed `K` and `x`, the Grönwall bound with zero initial value can be made at most any
`ε > 0` by a positive choice of the forcing rate. -/
theorem exists_pos_gronwallBound_le (K x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, gronwallBound 0 K τ x ≤ ε := by
  have hbound := (gronwallBound_continuous_ε 0 K x).tendsto 0
  rw [gronwallBound_ε0_δ0] at hbound
  obtain ⟨τ, hτε, hτ⟩ := ((hbound.eventually (Iic_mem_nhds hε)).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨τ, hτ, hτε⟩

/-- **Discrete Grönwall inequality for the first `N` steps.** If `u (k + 1) ≤ c k * u k + b k`
and `0 ≤ c k` for `k < N`, then for `n ≤ N`
`u n ≤ u 0 * ∏ k < n, c k + ∑ k < n, b k * ∏ k < j < n, c j`. This is
`discrete_gronwall_prod_general` applied to the recursion frozen after step `N`. -/
theorem discrete_gronwall_prod_of_le {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {u b c : ℕ → R} {N n : ℕ} (hu : ∀ k < N, u (k + 1) ≤ c k * u k + b k)
    (hc : ∀ k < N, 0 ≤ c k) (hn : n ≤ N) :
    u n ≤ u 0 * ∏ k ∈ range n, c k + ∑ k ∈ range n, b k * ∏ j ∈ Ico (k + 1) n, c j := by
  -- After step `N`, the frozen sequence is constant: `c' k = 1` and `b' k = 0`.
  let c' : ℕ → R := fun k ↦ if k < N then c k else 1
  let b' : ℕ → R := fun k ↦ if k < N then b k else 0
  let u' : ℕ → R := fun k ↦ u (min k N)
  have hrec : ∀ k ≥ 0, u' (k + 1) ≤ c' k * u' k + b' k := by
    intro k _
    by_cases hk : k < N
    · simpa only [u', c', b', hk, ↓reduceIte, min_eq_left hk.le,
        min_eq_left (Nat.succ_le_of_lt hk)] using hu k hk
    · have hNk : N ≤ k := not_lt.1 hk
      simp only [u', c', b', hk, ↓reduceIte, min_eq_right hNk, min_eq_right (hNk.trans k.le_succ),
        one_mul, add_zero, le_refl]
  have hc' : ∀ k ≥ 0, 0 ≤ c' k := by
    intro k _
    simp only [c']
    split_ifs with hk
    exacts [hc k hk, zero_le_one]
  have hgron := discrete_gronwall_prod_general hrec hc' (Nat.zero_le n)
  simp only [u', min_eq_left hn, Nat.zero_min, ← Finset.range_eq_Ico] at hgron
  refine hgron.trans_eq ?_
  -- Below step `n ≤ N` the frozen coefficients are the true ones.
  have hcc : ∀ j < n, c' j = c j := fun j hj ↦ ite_eq_left (hj.trans_le hn)
  congr 1
  · rw [prod_congr rfl fun j hj ↦ hcc j (Finset.mem_range.1 hj)]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkn := Finset.mem_range.1 hk
    rw [show b' k = b k from ite_eq_left (hkn.trans_le hn),
      prod_congr rfl fun j hj ↦ hcc j (Finset.mem_Ico.1 hj).2]

/-- **Discrete Grönwall inequality with normalized errors.** If
`u (i + 1) ≤ c i * (u i + (∏ j < i, c j) * ε i)` with `0 ≤ c i` for every `i < n`, then
`u n ≤ (∏ j < n, c j) * (u 0 + ∑ j < n, ε j)`: each error, measured in units of the product of
the constants so far, is added once to the initial value. -/
theorem discrete_gronwall_prod_mul_add_sum_range {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {u c ε : ℕ → R} {n : ℕ} (hc : ∀ i < n, 0 ≤ c i)
    (hu : ∀ i < n, u (i + 1) ≤ c i * (u i + (∏ j ∈ range i, c j) * ε i)) :
    u n ≤ (∏ j ∈ range n, c j) * (u 0 + ∑ j ∈ range n, ε j) := by
  refine (discrete_gronwall_prod_of_le (b := fun k ↦ c k * ((∏ j ∈ range k, c j) * ε k))
    (by simpa [mul_add] using hu) hc le_rfl).trans_eq ?_
  have hsum : ∀ k ∈ range n, c k * ((∏ j ∈ range k, c j) * ε k) * ∏ j ∈ Ico (k + 1) n, c j =
      (∏ j ∈ range n, c j) * ε k := fun k hk ↦ by
    rw [← prod_range_mul_prod_Ico c (mem_range.1 hk), prod_range_succ]
    ring
  rw [sum_congr rfl hsum, ← mul_sum]
  ring

/-- **Discrete Grönwall inequality with geometric forcing.** If
`u (k + 1) ≤ q * u k + q ^ k * τ` with `0 ≤ q` for every `k < n`, then
`u n ≤ q ^ n * u 0 + n * q ^ (n - 1) * τ`. The forcing carries the same geometric factor `q ^ k`
as the homogeneous part, so each of the `n` steps contributes `q ^ (n - 1) * τ`; for `n = 0` the
second term is zero. For a contraction rate `q < 1` both terms decay, but `q ≥ 1` is allowed.
This is Lemma A.1 (ii) of Grazzi, Franceschi, Pontil and Salzo,
[On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218),
written without division by `q`. -/
theorem discrete_gronwall_mul_add_pow_mul {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {u : ℕ → R} {q τ : R} {n : ℕ} (hq : 0 ≤ q)
    (hu : ∀ k < n, u (k + 1) ≤ q * u k + q ^ k * τ) :
    u n ≤ q ^ n * u 0 + n * q ^ (n - 1) * τ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih fun k hk ↦ hu k (hk.trans n.lt_succ_self)
    have hqn : q * (n * q ^ (n - 1)) = n * q ^ n := by
      rcases n with _ | n
      · simp
      · rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, Nat.add_sub_cancel, ← pow_succ']
    calc u (n + 1) ≤ q * u n + q ^ n * τ := hu n n.lt_succ_self
      _ ≤ q * (q ^ n * u 0 + n * q ^ (n - 1) * τ) + q ^ n * τ := by gcongr
      _ = q ^ (n + 1) * u 0 + ↑(n + 1) * q ^ (n + 1 - 1) * τ := by
        rw [mul_add, ← mul_assoc, ← pow_succ', ← mul_assoc, hqn, Nat.add_sub_cancel,
          Nat.cast_succ, add_mul, add_mul, one_mul, add_assoc]

/-- **Discrete Grönwall inequality for increments.** If the first `n` steps of a sequence `d` in a
seminormed group satisfy `‖d (k + 1) - d k‖ ≤ L k ‖d k‖` with `0 ≤ L k`, then `d n` differs from
`d 0` by at most `(exp (∑ k < n, L k) - 1) ‖d 0‖`. -/
theorem norm_sub_le_exp_sub_one_mul_of_norm_succ_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {d : ℕ → E} {L : ℕ → ℝ} {n : ℕ} (hL : ∀ k < n, 0 ≤ L k)
    (hd : ∀ k < n, ‖d (k + 1) - d k‖ ≤ L k * ‖d k‖) :
    ‖d n - d 0‖ ≤ (exp (∑ k ∈ range n, L k) - 1) * ‖d 0‖ := by
  -- The recursion holds for `u k = ‖d 0‖ + ‖d k - d 0‖`, which bounds `‖d k‖`.
  have hu : ∀ k < n, ‖d 0‖ + ‖d (k + 1) - d 0‖ ≤
      (1 + L k) * (‖d 0‖ + ‖d k - d 0‖) + 0 := fun k hk ↦ by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (d (k + 1)) (d k) (d 0)
    have h2 := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (d k) (d 0)) (hL k hk)
    linarith [hd k hk]
  have hprod := discrete_gronwall_prod_of_le (u := fun k ↦ ‖d 0‖ + ‖d k - d 0‖) (b := fun _ ↦ 0)
    (c := fun k ↦ 1 + L k) hu (fun k hk ↦ by linarith [hL k hk]) le_rfl
  simp only [sub_self, norm_zero, add_zero, zero_mul, sum_const_zero] at hprod
  have hexp : ∏ k ∈ range n, (1 + L k) ≤ exp (∑ k ∈ range n, L k) := by
    rw [exp_sum]
    refine prod_le_prod₀ (fun k hk ↦ ?_) fun k _ ↦ ?_
    · linarith [hL k (mem_range.1 hk)]
    · linarith [add_one_le_exp (L k)]
  linarith [mul_le_mul_of_nonneg_left hexp (norm_nonneg (d 0))]

/-- **Discrete Grönwall inequality in sum form.** Let `C, K ≥ 0` and let the first `n` steps
`h k` be nonnegative. If `η k ≤ C + K ∑ j < k, h j η j` for every `k ≤ n`, then
`η n ≤ C exp (K ∑ k < n, h k)`. -/
theorem le_mul_exp_of_le_add_mul_sum {η h : ℕ → ℝ} {C K : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hh : ∀ k < n, 0 ≤ h k)
    (hη : ∀ k ≤ n, η k ≤ C + K * ∑ j ∈ range k, h j * η j) :
    η n ≤ C * exp (K * ∑ k ∈ range n, h k) := by
  -- The right sides `w k` of the hypothesis satisfy `w (k + 1) ≤ (1 + K h k) w k`.
  let w : ℕ → ℝ := fun k ↦ C + K * ∑ j ∈ range k, h j * η j
  have hw : ∀ k < n, w (k + 1) ≤ (1 + K * h k) * w k + 0 := by
    intro k hk
    have hKh : 0 ≤ K * h k := mul_nonneg hK (hh k hk)
    have := mul_le_mul_of_nonneg_left (hη k hk.le) hKh
    simp only [w, sum_range_succ]
    linarith
  have hprod := discrete_gronwall_prod_of_le hw
    (fun k hk ↦ by nlinarith [mul_nonneg hK (hh k hk)]) le_rfl
  simp only [zero_mul, sum_const_zero, add_zero, w, range_zero, sum_empty, mul_zero] at hprod
  calc η n ≤ w n := hη n le_rfl
    _ ≤ C * ∏ k ∈ range n, (1 + K * h k) := hprod
    _ ≤ C * exp (K * ∑ k ∈ range n, h k) := by
      rw [mul_sum, exp_sum]
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k hk ↦ ?_) fun k _ ↦ ?_) hC
      · nlinarith [mul_nonneg hK (hh k (mem_range.1 hk))]
      · linarith [add_one_le_exp (K * h k)]

/-- **Implicit discrete Grönwall inequality.** Suppose `K ≥ 0` and for every `k ≤ i` we have
`0 ≤ x k ≤ C + K ∑ j ≤ k, h j x j` and `K h k ≤ 1/2`. If the steps before `i` are nonnegative
and their sum is at most `T`, then `x i ≤ 2 C exp (2 K T)`. -/
theorem le_mul_exp_of_le_add_mul_prefixSum {N : ℕ} {x h : Fin N → ℝ} {C K T : ℝ} {i : Fin N}
    (hK : 0 ≤ K) (hh : ∀ k < i, 0 ≤ h k) (hT : prefixSum i.val h ≤ T)
    (hsmall : ∀ k ≤ i, K * h k ≤ 1 / 2) (hx : ∀ k ≤ i, 0 ≤ x k)
    (hrec : ∀ k ≤ i, x k ≤ C + K * prefixSum (k.val + 1) (fun j ↦ h j * x j)) :
    x i ≤ 2 * C * exp (2 * K * T) := by
  -- Absorb the current summand before applying the explicit sum estimate.
  have hstep (k : Fin N) (hk : k ≤ i) :
      x k ≤ 2 * C + 2 * K * prefixSum k.val (fun j ↦ h j * x j) := by
    have hle := hrec k hk
    rw [prefixSum_succ k.isLt] at hle
    linarith only [hle, mul_le_mul_of_nonneg_right (hsmall k hk) (hx k hk)]
  have hC : 0 ≤ 2 * C := by
    have hzero : (⟨0, i.pos⟩ : Fin N) ≤ i := Fin.le_def.mpr (Nat.zero_le _)
    simpa only [Fin.val_mk, prefixSum_zero, mul_zero, add_zero] using
      (hx _ hzero).trans (hstep _ hzero)
  -- Pad both sequences by zero. Only indices up to i occur in the explicit estimate.
  have hbound := le_mul_exp_of_le_add_mul_sum (n := i.val)
    (h := fun j ↦ if hj : j < N then h ⟨j, hj⟩ else 0)
    (η := fun j ↦ if hj : j < N then x ⟨j, hj⟩ else 0)
    hC (mul_nonneg two_pos.le hK) (by
      intro j hj
      rw [dite_eq_left (hj.trans i.isLt)]
      exact hh _ (Fin.lt_def.mpr hj)) (by
      intro k hk
      have hkN := hk.trans_lt i.isLt
      rw [dite_eq_left hkN]
      refine (hstep _ (Fin.le_def.mpr hk)).trans_eq ?_
      rw [Fin.val_mk, prefixSum_eq_sum_range_dite]
      refine congrArg (fun s ↦ 2 * C + 2 * K * s) (sum_congr rfl fun j hj ↦ ?_)
      simp only [dite_eq_left ((mem_range.mp hj).trans hkN)])
  rw [dite_eq_left i.isLt, ← prefixSum_eq_sum_range_dite] at hbound
  exact hbound.trans (by gcongr)

end TauCeti
