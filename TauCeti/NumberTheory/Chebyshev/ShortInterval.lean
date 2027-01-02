/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.Basic
public import TauCeti.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics

/-!
# Chebyshev's functions on a short interval

For real `x` and `y ≥ 0`, the mass `θ(x + y) - θ(x)` of the primes in `(x, x + y]` is at most
`log (x + y)` times their number `π(x + y) - π(x)`, and the von Mangoldt mass `ψ(x + y) - ψ(x)`
is at most this bound for the primes plus the contribution
`ψ(x + y) - θ(x + y) = O(√(x + y))` of the proper prime powers up to `x + y`. These reduce an
upper bound for `ψ` or `θ` on an interval to a count of its primes.

## Main results

* `Chebyshev.theta_add_sub_theta_le_log_mul`:
  `θ(x + y) - θ(x) ≤ log (x + y) (π(x + y) - π(x))` for `y ≥ 0`.
* `Chebyshev.exists_psi_add_sub_psi_le`:
  `ψ(x + y) - ψ(x) ≤ log (x + y) (π(x + y) - π(x)) + C √(x + y)` for `y ≥ 0`, with an absolute
  constant `C`.
* `Chebyshev.exists_lt_primeCounting_sub_of_mul_le_psi_sub_psi_add`: a lower bound for
  the mass of a short interval for large `x` yields a prime count starting at `x = 2`.

## References

* A. W. Dudek, *On the Riemann Hypothesis and the Difference Between Primes*,
  arXiv:1402.6417v2, §2.4, for the passage from a weighted sum to a prime count.
-/

public section

open Finset Real
open scoped Chebyshev

namespace Chebyshev

/-- For `y ≥ 0`, the sum of `log p` over the primes in `(x, x + y]` is at most `log (x + y)` times
their number: `θ(x + y) - θ(x) ≤ log (x + y) (π(x + y) - π(x))`. -/
theorem theta_add_sub_theta_le_log_mul (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    θ (x + y) - θ x ≤
      log (x + y) * ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) := by
  have hxy : x ≤ x + y := le_add_of_nonneg_right hy
  have hθ := Nat.sum_primesLE_floor_eq_add_filter_gt (fun p : ℕ ↦ log p) hxy
  have hπ := Nat.sum_primesLE_floor_eq_add_filter_gt (fun _ : ℕ ↦ (1 : ℝ)) hxy
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting] at hπ
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, hθ, add_sub_cancel_left, hπ,
    add_sub_cancel_left]
  calc ∑ p ∈ (Nat.primesLE ⌊x + y⌋₊).filter (fun p : ℕ ↦ x < (p : ℝ)), log p
      ≤ ∑ _p ∈ (Nat.primesLE ⌊x + y⌋₊).filter (fun p : ℕ ↦ x < (p : ℝ)), log (x + y) :=
        sum_le_sum fun p hp ↦ by
          obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.1 (mem_filter.1 hp).1
          exact log_le_log (Nat.cast_pos.2 hpp.pos) ((Nat.le_floor_iff' hpp.ne_zero).1 hpN)
    _ = log (x + y) * #((Nat.primesLE ⌊x + y⌋₊).filter fun p : ℕ ↦ x < (p : ℝ)) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **The von Mangoldt mass of an interval.** There is an absolute constant `C ≥ 0` such that for
every real `x` and every `y ≥ 0`,
`ψ(x + y) - ψ(x) ≤ log (x + y) (π(x + y) - π(x)) + C √(x + y)`. -/
theorem exists_psi_add_sub_psi_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 0 ≤ y →
      ψ (x + y) - ψ x ≤
        log (x + y) * ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) +
          C * √(x + y) := by
  -- The primes of `(x, x + y]` contribute at most `log (x + y)` each, and the proper prime
  -- powers up to `x + y` contribute `ψ(x + y) - θ(x + y) = O(√(x + y))`.
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun x y hy ↦ ?_⟩
  have h1 := theta_add_sub_theta_le_log_mul x hy
  have h2 := (hC (x + y)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (sqrt_nonneg (x + y)))
  linarith [theta_le_psi x]

open Filter

/-- Convert a lower bound for the von Mangoldt mass to a count, as in
Dudek's §2.4. Apply `exists_psi_add_sub_psi_le` on the larger interval, so
the proper powers and the cost per prime are paid for at the same endpoint. -/
private theorem primeCounting_lower_of_psi_sub {D x y z σ : ℝ}
    (hx : 4 ≤ x) (hyz : y ≤ z) (hz : z ≤ 4 * x)
    (hs : √x ≤ x ^ σ) (hD : 0 ≤ D)
    (hm : ψ z - ψ x ≤
      log z * ((Nat.primeCounting ⌊z⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) + D * √z)
    (hmain : (2 * D + 3) * x ^ σ * log x ≤ ψ y - ψ x) :
    x ^ σ < (Nat.primeCounting ⌊z⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  have hx₀ : 0 < x := by linarith
  have hl : 1 ≤ log x := (le_log_iff_exp_le hx₀).mpr
    (exp_one_lt_d9.le.trans (by linarith))
  have hl₀ := zero_lt_one.trans_le hl
  have hxz : x ≤ z := by
    have hxy : ψ x < ψ y := sub_pos.mp (lt_of_lt_of_le (by positivity) hmain)
    exact (lt_of_not_ge fun h ↦ hxy.not_ge (psi_mono h)).le.trans hyz
  have hroot : √z ≤ 2 * x ^ σ := by
    refine (sqrt_le_sqrt hz).trans ?_
    rw [sqrt_mul (by norm_num), show √(4 : ℝ) = 2 from
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
    gcongr
  have herr : D * √z ≤ 2 * D * x ^ σ * log x := by
    refine (mul_le_mul_of_nonneg_left hroot hD).trans ?_
    rw [show D * (2 * x ^ σ) = 2 * D * x ^ σ by ring]
    exact le_mul_of_one_le_right (by positivity) hl
  have hlog : log z ≤ 2 * log x := by
    have h := log_le_log (by linarith : 0 < z) (hz.trans (by nlinarith : 4 * x ≤ x ^ 2))
    simpa only [log_pow, Nat.cast_ofNat] using h
  apply lt_of_mul_lt_mul_left _ (log_nonneg (by linarith : 1 ≤ z))
  linarith only [hmain, hm, psi_mono hyz, herr, mul_pos (rpow_pos_of_pos hx₀ σ) hl₀,
    mul_le_mul_of_nonneg_right hlog (rpow_nonneg hx₀.le σ)]

private theorem short_step_bounds {x δ b K : ℝ} (hx : 0 < x)
    (hd : δ ≤ 1 / 2) (hs : √x ≤ b) (hl : 1 ≤ log x) (hk : 1 ≤ K)
    (he : x * δ = K * b * log x) :
    1 ≤ δ * b ∧ x * (1 + δ) * (1 + δ) ≤ x + 3 * K * b * log x ∧
      x + 3 * K * b * log x ≤ 4 * x := by
  have hb := (sqrt_pos_of_pos hx).trans_le hs
  have ht : δ ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_le_mul_iff_right₀ hx, mul_one, ← mul_assoc, he]
    calc
      x = √x * √x := (mul_self_sqrt hx.le).symm
      _ ≤ K * b * log x * b := by
        exact mul_le_mul (hs.trans ((le_mul_of_one_le_left hb.le hk).trans
          (le_mul_of_one_le_right (by positivity) hl))) hs (by positivity) (by positivity)
  · have hd₀ : 0 < x * δ := by
      rw [he]
      exact mul_pos (mul_pos (by linarith) hb) (by linarith)
    nlinarith [mul_nonneg hd₀.le (sub_nonneg.mpr ht)]
  · linarith [mul_le_of_le_one_right hx.le ht]

/-- For `1/2 ≤ σ < 1`, a bound `xδ ≤ ψ(x(1+δ)²) - ψ(x) + A x^σ log x`
valid for all sufficiently large `x` yields more than `x^σ` primes in
`(x, x + C x^σ log x]` for every real `x ≥ 2`, with one positive constant `C`. -/
theorem exists_lt_primeCounting_sub_of_mul_le_psi_sub_psi_add {σ A : ℝ} (hσ : 1 / 2 ≤ σ)
    (hσ' : σ < 1)
    (hψ : ∀ᶠ x : ℝ in atTop, ∀ {δ : ℝ}, δ ≤ 1 / 2 → 1 ≤ δ * x ^ σ →
      x * δ ≤ ψ (x * (1 + δ) * (1 + δ)) - ψ x + A * x ^ σ * log x) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → x ^ σ <
      (Nat.primeCounting ⌊x + C * x ^ σ * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  obtain ⟨D, hD, hm⟩ := exists_psi_add_sub_psi_le
  let K := max A 0 + 2 * D + 3
  have hK : 1 ≤ K := by unfold K; linarith [le_max_right A 0]
  have ht := ((TauCeti.Real.isLittleO_rpow_mul_log_pow_rpow_atTop hσ' 1).const_mul_left K)
    |>.tendsto_div_nhds_zero
  have ht' : ∀ᶠ x : ℝ in atTop, K * x ^ σ * log x / x < 1 / 2 := by
    simpa only [Pi.div_apply, pow_one, Real.rpow_one, mul_assoc] using
      ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hu : MonotoneOn (fun x : ℝ ↦ x ^ σ) (Set.Ici 2) := by
    intro a ha b _ hab
    exact rpow_le_rpow (le_trans (by norm_num) (Set.mem_Ici.mp ha)) hab (by linarith)
  have hg (x : ℝ) (hx : 2 ≤ x) : log 2 ≤ x ^ σ * log x :=
    (log_le_log (by norm_num) hx).trans (le_mul_of_one_le_left
      (log_nonneg (by linarith)) (one_le_rpow (by linarith) (by linarith)))
  simp only [mul_assoc]
  refine hu.extend_primeCounting_lower (g := fun x ↦ x ^ σ * log x)
    (K := 3 * K) (by positivity : 0 < log 2) hg (by positivity) ?_
  filter_upwards [eventually_ge_atTop 4, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ht', hψ] with x hx hl hshort hψx
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  have hs : √x ≤ x ^ σ := by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le hx₁ hσ
  let δ := K * x ^ σ * log x / x
  have hδ : δ ≤ 1 / 2 := hshort.le
  have he : x * δ = K * x ^ σ * log x := mul_div_cancel₀ _ hx₀.ne'
  obtain ⟨hδ₁, hyz, hz⟩ := short_step_bounds hx₀ hδ hs hl hK he
  let y := x * (1 + δ) * (1 + δ)
  let z := x + 3 * K * x ^ σ * log x
  have hmain : x * δ ≤ ψ y - ψ x + max A 0 * x ^ σ * log x := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left A 0) (by positivity : 0 ≤ x ^ σ)) hl₀.le) _)
    simpa only [y] using hψx hδ hδ₁
  rw [he] at hmain
  have hmass : (2 * D + 3) * x ^ σ * log x ≤ ψ y - ψ x := by
    unfold K at hmain
    linarith only [hmain]
  have hxz : x ≤ z := le_add_of_nonneg_right (by positivity)
  have hw := hm x (z - x) (sub_nonneg.mpr hxz)
  rw [show x + (z - x) = z by ring] at hw
  simpa only [z, mul_assoc] using primeCounting_lower_of_psi_sub hx hyz hz hs hD hw hmass

end Chebyshev
