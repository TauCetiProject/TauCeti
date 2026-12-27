/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.Basic
public import TauCeti.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From a short geometric window for ψ to a short interval for primes

An estimate for the increase of `ψ` with an error of size `x^σ log x` gives more than
`x^σ` primes in an interval of length `C x^σ log x`. We charge prime powers with
exponent at least two at the upper endpoint only. One fixed interval then covers all
the small starting points, so the conclusion holds from `x = 2`.
-/

public section

open Filter Finset Real
open scoped Chebyshev

namespace Nat

/-- A gap bound for consecutive primes starting between `b` and `x` gives primes on
both sides of `x`, with the same bound. It suffices to know a single prime in `[b,x]`
to start the argument. If `x` is prime, it is the left neighbor. -/
theorem exists_primes_of_nth_prime_gap_le {b x M : ℝ}
    (hstart : ∃ r : ℕ, r.Prime ∧ b ≤ r ∧ (r : ℝ) ≤ x)
    (hgap : ∀ n : ℕ, b ≤ (nth Prime n : ℝ) → (nth Prime n : ℝ) ≤ x →
      (nth Prime (n + 1) : ℝ) - nth Prime n ≤ M) :
    (∃ p : ℕ, p.Prime ∧ x - M < p ∧ (p : ℝ) ≤ x) ∧
    (∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + M) := by
  obtain ⟨r, hr, hbr, hrx⟩ := hstart
  have hi := nth_count hr
  have hrπ := monotone_primeCounting (le_floor hrx)
  rw [← hi, primeCounting_nth_prime] at hrπ
  obtain ⟨n, hn⟩ := exists_eq_succ_of_ne_zero (show primeCounting ⌊x⌋₊ ≠ 0 by omega)
  rw [hn] at hrπ
  have hp : b ≤ (nth Prime n : ℝ) := by
    refine hbr.trans (cast_le.mpr ?_)
    exact hi.ge.trans (nth_monotone infinite_setOfPred_prime (by omega))
  have hpx : (nth Prime n : ℝ) ≤ x := by
    refine (le_floor_iff' (prime_nth_prime n).ne_zero).mp ?_
    exact le_of_lt_succ (nth_lt_of_lt_count (p := Prime)
      (show n < primeCounting ⌊x⌋₊ by omega))
  have hxq : x < (nth Prime (n + 1) : ℝ) := by
    have hq := le_nth_count infinite_setOfPred_prime (⌊x⌋₊ + 1)
    change ⌊x⌋₊ + 1 ≤ nth Prime (primeCounting ⌊x⌋₊) at hq
    rw [hn] at hq
    exact (lt_floor_add_one x).trans_le (by exact_mod_cast hq)
  have h := hgap n hp hpx
  exact ⟨⟨_, prime_nth_prime n, by linarith, hpx⟩, ⟨_, prime_nth_prime (n + 1), hxq, by linarith⟩⟩

end Nat

namespace Chebyshev

/-- The prime count in a real interval, with the left endpoint excluded. -/
theorem primeCounting_sub_eq_card_filter_Ioc {x y : ℝ} (hxy : x ≤ y) :
    (Nat.primeCounting ⌊y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ =
      #((Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) := by
  rw [Nat.cast_primeCounting_eq_sum_Ioc_ite, Nat.cast_primeCounting_eq_sum_Ioc_ite,
    ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hxy), add_sub_cancel_left,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Extend a lower bound valid for large starting points to all `x ≥ 2` by enlarging
the constant. The interval starting at the threshold works for smaller `x`. -/
private theorem extend_primeCounting_lower {σ K : ℝ} (hσ : 0 ≤ σ) (hK : 0 < K)
    (h : ∀ᶠ x : ℝ in atTop, x ^ σ <
      (Nat.primeCounting ⌊x + K * x ^ σ * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → x ^ σ <
      (Nat.primeCounting ⌊x + C * x ^ σ * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  let B := X + K * X ^ σ * log X
  let C := max K (B / log 2)
  have hC : 0 < C := hK.trans_le (le_max_left _ _)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hx₁ : 1 < x := by linarith
  have hl := log_pos hx₁
  have hp : 0 < x := by linarith
  rcases le_total X x with h₁ | h₁
  · refine (hX x h₁).trans_le (sub_le_sub_right ?_ _)
    refine Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono ?_))
    have : K ≤ C := le_max_left _ _
    gcongr
  · have hB : B ≤ x + C * x ^ σ * log x := by
      calc
        B ≤ C * log 2 := (div_le_iff₀ (by positivity : 0 < log 2)).mp (le_max_right _ _)
        _ ≤ C * x ^ σ * log x := by
          gcongr
          exact le_mul_of_one_le_right hC.le (one_le_rpow hx₁.le hσ)
        _ ≤ _ := le_add_of_nonneg_left hp.le
    refine (rpow_le_rpow hp.le h₁ hσ).trans_lt ((hX X le_rfl).trans_le ?_)
    exact sub_le_sub (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hB)))
      (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h₁)))

private theorem eventually_short_step {σ K : ℝ} (hσ : σ < 1) :
    ∀ᶠ x : ℝ in atTop, K * x ^ σ * log x / x ≤ 1 / 2 := by
  have ht := (isLittleO_log_rpow_atTop (sub_pos.mpr hσ)).tendsto_div_nhds_zero
  have ht' := (ht.const_mul K).eventually (gt_mem_nhds
    (by simp : K * 0 < (1 / 2 : ℝ)))
  filter_upwards [ht', eventually_gt_atTop 0] with x hx hpos
  change K * (log x / x ^ (1 - σ)) < 1 / 2 at hx
  rw [Real.rpow_sub hpos, Real.rpow_one, div_div_eq_mul_div] at hx
  exact le_of_eq_of_le (by ring) hx.le

/-- Prime powers at the upper endpoint cost at most a constant times `√x`. -/
private theorem primeCounting_lower_of_psi_sub {A D x y z σ : ℝ}
    (hx : 4 ≤ x) (hxz : x ≤ z) (hyz : y ≤ z) (hz : z ≤ 4 * x) (hl : 1 ≤ log x)
    (hs : √x ≤ x ^ σ) (hD : ψ y - θ y ≤ D * √y)
    (hmain : (A + 2 * max D 0 + 3) * x ^ σ * log x ≤ ψ y - ψ x + A * x ^ σ * log x) :
    x ^ σ < (Nat.primeCounting ⌊z⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  have herr : ψ y - θ y ≤ 2 * max D 0 * x ^ σ * log x := by
    have hy : √y ≤ 2 * x ^ σ := by
      refine (sqrt_le_sqrt (hyz.trans hz)).trans ?_
      rw [sqrt_mul (by norm_num), show √(4 : ℝ) = 2 from
        (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
      gcongr
    refine hD.trans ?_
    calc
      D * √y ≤ max D 0 * (2 * x ^ σ) := by gcongr; exact le_max_left _ _
      _ = 2 * max D 0 * x ^ σ := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  have hθ : x ^ σ * log (x ^ 2) < θ z - θ x := by
    rw [log_pow, Nat.cast_ofNat]
    linarith [theta_mono hyz, theta_le_psi x, mul_pos (rpow_pos_of_pos hx₀ σ) hl₀]
  have hB : 1 < x ^ 2 := one_lt_pow₀ (by linarith) (by decide)
  have hz' : z ≤ x ^ 2 := hz.trans (by nlinarith)
  rw [primeCounting_sub_eq_card_filter_Ioc hxz]
  exact ((lt_div_iff₀ (log_pos hB)).mpr hθ).trans_le (theta_sub_theta_div_log_le_card hz' hB)

/-- Cramér's counting conclusion from a lower estimate for `ψ` in geometric windows.
The factor `1 + δ` is applied twice, so the interval length is at most `3δx`. -/
theorem exists_lt_primeCounting_sub_of_psi_geometric {σ A : ℝ} (hσ : 1 / 2 ≤ σ)
    (hσ' : σ < 1) (hA : 0 ≤ A)
    (hψ : ∀ {x δ : ℝ}, 1 ≤ x → 1 ≤ log x → 0 < δ → δ ≤ 1 / 2 → 1 ≤ δ * x ^ σ →
      x * δ ≤ ψ (x * (1 + δ) * (1 + δ)) - ψ x + A * x ^ σ * log x) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → x ^ σ <
      (Nat.primeCounting ⌊x + C * x ^ σ * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  obtain ⟨D, hD⟩ := psi_sub_theta_le_mul_sqrt
  let K := A + 2 * max D 0 + 3
  have hK : 1 ≤ K := by unfold K; linarith [le_max_right D 0]
  have hK₀ : 0 < K := by linarith
  refine extend_primeCounting_lower (by linarith) (K := 3 * K) (by positivity) ?_
  filter_upwards [eventually_ge_atTop 4, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_short_step (K := K) hσ'] with x hx hl hδ
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  have hs : √x ≤ x ^ σ := by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le hx₁ hσ
  let δ := K * x ^ σ * log x / x
  change δ ≤ 1 / 2 at hδ
  have hδ₀ : 0 < δ := div_pos (mul_pos (mul_pos hK₀ (rpow_pos_of_pos hx₀ _)) hl₀) hx₀
  have he : x * δ = K * x ^ σ * log x := mul_div_cancel₀ _ hx₀.ne'
  have hδ₁ : 1 ≤ δ * x ^ σ := by
    rw [← mul_le_mul_iff_right₀ hx₀, mul_one, ← mul_assoc, he]
    calc
      x = √x * √x := (mul_self_sqrt hx₀.le).symm
      _ ≤ K * x ^ σ * log x * x ^ σ := by
        exact mul_le_mul (hs.trans ((le_mul_of_one_le_left (by positivity) hK).trans
          (le_mul_of_one_le_right (by positivity) hl))) hs (by positivity) (by positivity)
  let y := x * (1 + δ) * (1 + δ)
  let z := x + 3 * K * x ^ σ * log x
  have hyz : y ≤ z := by
    have ht : δ ≤ 1 := by linarith
    unfold y z
    nlinarith [mul_nonneg (mul_pos hx₀ hδ₀).le (sub_nonneg.mpr ht)]
  have hz : z ≤ 4 * x := by
    have ht : δ ≤ 1 := by linarith
    unfold z
    linarith [mul_le_of_le_one_right hx₀.le ht]
  have hmain := hψ hx₁ hl hδ₀ hδ hδ₁
  change x * δ ≤ ψ y - ψ x + A * x ^ σ * log x at hmain
  rw [he] at hmain
  exact primeCounting_lower_of_psi_sub hx (le_add_of_nonneg_right (by positivity)) hyz hz
    hl hs (hD y) hmain

end Chebyshev
