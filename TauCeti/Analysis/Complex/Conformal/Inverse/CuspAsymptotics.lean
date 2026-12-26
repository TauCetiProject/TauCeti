/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.GammaRadius
public import TauCeti.Analysis.Complex.Conformal.Inverse.RootsCover
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.NearZero
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Connection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.LowerBound

/-!
# The inverse ratio near a root of unity

Let `a± = (N ± 1) / (2N)`, let `ρ_N(x) = ₂F₁(a₊, a₊; 2a₊; x) / ₂F₁(a₋, a₋; 2a₋; x)` be
`TauCeti.hypergeometricRatio N`, and let `J_N(u) = u ρ_N(u ^ N)` be `TauCeti.inverseRatio N`, the
germ at `0` which, up to a scalar factor, inverts the universal covering map of the complement of
the `N`th roots of unity by the unit disc. This file describes `J_N` near the roots of unity, the
punctures of that complement, in terms of `s_N(x) = x ^ (1 / N) ρ_N(x)` near `x = 1`.

* *The limit.* Both hypergeometric series are asymptotic to `-Γ(2a) / Γ(a)² · log (1 - x)` as
  `x → 1` in the unit disc, so `ρ_N(x)` and `s_N(x)` tend to the quotient of these coefficients at
  `a₊` and `a₋`, which is the Gamma radius `γ_N` of `TauCeti.gammaRadius`. By rotation, `J_N(u)`
  tends to `ζ γ_N` as `u → ζ` in the unit disc, for every `N`th root of unity `ζ`.
* *The uniform rate.* By the connection formula, `ρ_N(1 - x)` is the quotient of the zero-balanced
  series `TauCeti.zeroBalancedSeries` at `a₊` and `a₋`, which continues it to the unit disc slit
  along the negative real axis. Uniformly for `N ≥ 2` and `0 < ‖x‖ < e ^ (-M N)`, `M ≥ M₀ > 0`,
  `s_N(1 - x) / γ_N` differs from
  `(1 - x) ^ (1 / N) (-log x - 2γ - 2ψ(a₊)) / (-log x - 2γ - 2ψ(a₋))` by at most `C(M₀) ‖x‖ / N`.

For the rate, write the sum of the terms of each zero-balanced series as `A± + T±`, with
`A± = -log x - 2γ - 2ψ(a±)` the term `k = 0`. Then
`(A₊ + T₊) / (A₋ + T₋) - A₊ / A₋ = (T₊ - T₋) / (A₋ + T₋) - T₋ (A₊ - A₋) / (A₋ (A₋ + T₋))`.
Since `a₊ - a₋ = 1 / N`, the Lipschitz bounds in the parameter give the factor `1 / N` in both
differences. The remaining point is a lower bound `κ(M₀) (‖log x‖ + 4)` for `‖A₋ + T₋‖`. For small
`‖x‖` the term `A₋` dominates. Otherwise `N` is bounded in terms of `M₀`, and the lower bound
`cos (a₋ π) ≥ 1 / N` for the real part of `A₋ + T₋`, from Euler's integral, suffices.

## Main results

* `TauCeti.hypergeometricRatio_one_sub`: `ρ_N(1 - x)` as a quotient of zero-balanced series.
* `TauCeti.tendsto_hypergeometricRatio`, `TauCeti.tendsto_cpow_mul_hypergeometricRatio`:
  `ρ_N(x) → γ_N` and `s_N(x) → γ_N` as `x → 1` in the unit disc.
* `TauCeti.tendsto_inverseRatio`: `J_N(u) → ζ γ_N` as `u → ζ` in the unit disc, if `ζ ^ N = 1`.
* `TauCeti.exists_norm_cpow_mul_zeroBalancedSeries_div_sub_le`: the uniform cusp asymptotics.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702: the proof of Theorem 5.1.4, p. 672, for the limit, and
  Lemma 5.2.9, p. 676, for the uniform asymptotics.
-/

public section

open Complex Filter Metric Set Topology

namespace TauCeti

/-! ### The parameters `a± = (N ± 1) / (2N)` -/

/-- The parameter `a₊ = (N + 1) / (2N)` as the coercion of a real number. -/
private theorem ofReal_plus (N : ℕ) :
    (((N : ℝ) + 1) / (2 * N) : ℝ) = ((N : ℂ) + 1) / (2 * N) := by push_cast; rfl

/-- The parameter `a₋ = (N - 1) / (2N)` as the coercion of a real number. -/
private theorem ofReal_minus (N : ℕ) :
    (((N : ℝ) - 1) / (2 * N) : ℝ) = ((N : ℂ) - 1) / (2 * N) := by push_cast; rfl

/-- The Gamma prefactors of the two zero-balanced series have quotient `γ_N`. -/
private theorem Gamma_prefactor_plus_eq {N : ℕ} (hN : 2 ≤ N) :
    Gamma (2 * (((N : ℂ) + 1) / (2 * N))) / Gamma (((N : ℂ) + 1) / (2 * N)) ^ 2 =
      gammaRadius N *
        (Gamma (2 * (((N : ℂ) - 1) / (2 * N))) / Gamma (((N : ℂ) - 1) / (2 * N)) ^ 2) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (2 : ℝ) * (((N : ℝ) + 1) / (2 * N)) = 1 + 1 / N := by field_simp
  have hm : (2 : ℝ) * (((N : ℝ) - 1) / (2 * N)) = 1 - 1 / N := by field_simp
  have h1 : 1 / (N : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hΓ₁ : Real.Gamma (1 - 1 / N) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ₂ : Real.Gamma (((N : ℝ) - 1) / (2 * N)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (by linarith) (by linarith))).ne'
  have hΓ₃ : Real.Gamma (((N : ℝ) + 1) / (2 * N)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (by linarith) (by linarith))).ne'
  rw [← ofReal_plus, ← ofReal_minus, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, hp, hm,
    Gamma_ofReal, Gamma_ofReal, Gamma_ofReal, Gamma_ofReal, gammaRadius_eq_div (by omega),
    ← ofReal_pow, ← ofReal_pow, ← ofReal_div, ← ofReal_div, ← ofReal_mul, ofReal_inj]
  generalize Real.Gamma (1 - 1 / N) = g₁, Real.Gamma (((N : ℝ) - 1) / (2 * N)) = g₂,
    Real.Gamma (((N : ℝ) + 1) / (2 * N)) = g₃ at *
  field_simp

/-- The Gamma prefactor of the zero-balanced series at `a₋` does not vanish. -/
private theorem Gamma_prefactor_minus_ne_zero {N : ℕ} (hN : 2 ≤ N) :
    Gamma (2 * (((N : ℂ) - 1) / (2 * N))) / Gamma (((N : ℂ) - 1) / (2 * N)) ^ 2 ≠ 0 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine div_ne_zero (Gamma_ne_zero fun n h ↦
    natCast_ne_neg_two_mul_minus hN n (by rw [h, neg_neg])) (pow_ne_zero 2 ?_)
  rw [← ofReal_minus]
  exact Gamma_ne_zero_of_re_pos (by rw [ofReal_re]; exact div_pos (by linarith) (by linarith))

/-! ### The boundary limit -/

/-- On the lens `‖x‖ < 1`, `‖1 - x‖ < 1`, the ratio `ρ_N(1 - x)` is the quotient of the two
zero-balanced series. The right-hand side continues it to the slit unit disc. -/
theorem hypergeometricRatio_one_sub {N : ℕ} (hN : 2 ≤ N) {x : ℂ} (hx : ‖x‖ < 1)
    (hx' : ‖1 - x‖ < 1) :
    hypergeometricRatio N (1 - x) =
      zeroBalancedSeries (((N : ℂ) + 1) / (2 * N)) x /
        zeroBalancedSeries (((N : ℂ) - 1) / (2 * N)) x := by
  rw [hypergeometricRatio_def,
    ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries (fun n h ↦
      natCast_ne_neg_two_mul_plus (N := N) (by omega) n (by rw [h, neg_neg])) hx hx',
    ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries (fun n h ↦
      natCast_ne_neg_two_mul_minus hN n (by rw [h, neg_neg])) hx hx']

/-- **Boundary limit of the hypergeometric ratio.** As `x → 1` inside the unit disc, by any
approach, `ρ_N(x) → γ_N`. Both series have a logarithmic singularity at `1`, and the limit is the
quotient of their coefficients `-Γ(2a) / Γ(a)²` at `a₊` and `a₋`. For `N = 1` the denominator is the
constant `1` and the ratio is unbounded. -/
theorem tendsto_hypergeometricRatio {N : ℕ} (hN : N ≠ 1) :
    Tendsto (hypergeometricRatio N) (𝓝[ball 0 1] 1) (𝓝 (gammaRadius N : ℂ)) := by
  rcases eq_or_ne N 0 with rfl | hN₀
  · simpa [funext hypergeometricRatio_zero_left] using tendsto_const_nhds
  replace hN : 2 ≤ N := by omega
  have hsub : Tendsto (fun z : ℂ ↦ 1 - z) (𝓝[ball 0 1] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous fun z : ℂ ↦ 1 - z := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      rw [mem_singleton_iff, sub_eq_zero] at h
      simp [← h] at hz
  have hK := Gamma_prefactor_minus_ne_zero hN
  have h := ((tendsto_zeroBalancedSeries_div_log (((N : ℂ) + 1) / (2 * N))).div
    (tendsto_zeroBalancedSeries_div_log (((N : ℂ) - 1) / (2 * N))) (neg_ne_zero.mpr hK)).comp hsub
  rw [Gamma_prefactor_plus_eq hN, neg_div_neg_eq, mul_div_cancel_right₀ _ hK] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 1 one_pos),
    hsub.eventually (tendsto_log_nhdsNE_zero.eventually (Bornology.eventually_ne_cobounded 0))]
    with z hz hz1 hlog
  have hz' : ‖1 - z‖ < 1 := by rwa [mem_ball, dist_comm, dist_eq_norm] at hz1
  have h := hypergeometricRatio_one_sub hN hz' (by simpa using hz)
  rw [sub_sub_cancel] at h
  rw [h, Function.comp_apply, Pi.div_apply, div_div_div_cancel_right₀ hlog]

/-- **Boundary limit of the inverse ratio.** At every `N`th root of unity `ζ`, the inverse ratio
`J_N(u)` tends to `ζ γ_N` as `u → ζ` inside the unit disc. -/
theorem tendsto_inverseRatio {N : ℕ} (hN : N ≠ 1) {ζ : ℂ} (hζ : ζ ^ N = 1) :
    Tendsto (inverseRatio N) (𝓝[ball 0 1] ζ) (𝓝 (ζ * gammaRadius N)) := by
  rw [funext (inverseRatio_eq_mul_hypergeometricRatio N)]
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).mul ?_
  rcases eq_or_ne N 0 with rfl | hN₀
  · simpa using tendsto_const_nhds
  have hpow : Tendsto (fun u : ℂ ↦ u ^ N) (𝓝[ball 0 1] ζ) (𝓝[ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact hζ ▸ ((continuous_pow N).tendsto ζ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [mem_ball_zero_iff] at hu ⊢
      exact (norm_pow_lt_one_iff hN₀).mpr hu
  exact (tendsto_hypergeometricRatio hN).comp hpow

/-- **Boundary limit of `s_N`.** In the variable `x = u ^ N`, on the principal branch of
`x ^ (1 / N)`, the ratio `s_N(x) = x ^ (1 / N) ρ_N(x)` tends to `γ_N` as `x → 1` inside the unit
disc, in particular along the real segment from below. -/
theorem tendsto_cpow_mul_hypergeometricRatio {N : ℕ} (hN : N ≠ 1) :
    Tendsto (fun x : ℂ ↦ x ^ (1 / (N : ℂ)) * hypergeometricRatio N x) (𝓝[ball 0 1] 1)
      (𝓝 (gammaRadius N : ℂ)) := by
  have hroot : Tendsto (fun x : ℂ ↦ x ^ (1 / (N : ℂ))) (𝓝 1) (𝓝 1) := by
    have h : ContinuousAt (fun x : ℂ ↦ x ^ (1 / (N : ℂ))) 1 :=
      continuousAt_id.cpow continuousAt_const one_mem_slitPlane
    simpa using h.tendsto
  simpa using (hroot.mono_left nhdsWithin_le_nhds).mul (tendsto_hypergeometricRatio hN)

/-! ### Uniform estimates for the two sums -/

/-- `cos (a₋ π) = sin (π / (2N)) ≥ 1 / N`. -/
private theorem one_div_le_cos_minus_mul_pi (N : ℕ) :
    1 / (N : ℝ) ≤ Real.cos (((N : ℝ) - 1) / (2 * N) * Real.pi) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have h : ((N : ℝ) - 1) / (2 * N) * Real.pi = Real.pi / 2 - Real.pi / (2 * N) := by
    field_simp
  rw [h, Real.cos_pi_div_two_sub]
  have hs := Real.mul_le_sin (x := Real.pi / (2 * N)) (by positivity)
    (div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith))
  refine le_trans (le_of_eq ?_) hs
  field_simp

/-- For real `0 < a ≤ 1/2` and `‖x‖ < 1`, the terms of the zero-balanced series sum to a number of
norm at least `-log ‖x‖` minus the bound `‖x‖ / (1 - ‖x‖) · (‖log x‖ + 2)` for the terms of index
`k ≥ 1`. -/
private theorem neg_log_norm_sub_le_norm_tsum {a : ℝ} (ha₀ : 0 < a) (ha : a ≤ 1 / 2) {x : ℂ}
    (hx : ‖x‖ < 1) :
    -Real.log ‖x‖ - ‖x‖ / (1 - ‖x‖) * (‖Complex.log x‖ + 2) ≤
      ‖∑' k : ℕ, zeroBalancedTerm a x k‖ := by
  have h₀ := (neg_log_norm_add_le_re_zeroBalancedTerm_zero ha₀ ha x).trans (re_le_norm _)
  have h₁ := norm_tsum_zeroBalancedTerm_succ_le ha₀.le (ha.trans (by norm_num)) hx
  have h₂ := norm_sub_le_norm_add (zeroBalancedTerm a x 0) (∑' k : ℕ, zeroBalancedTerm a x (k + 1))
  rw [(summable_zeroBalancedTerm a hx).tsum_eq_zero_add]
  linarith [Real.log_pos one_lt_two]

/-- For `N ≥ 2`, the disc `‖x‖ < e ^ (-M₀ N)` keeps the distance `1 - e ^ (-2 M₀)` from the unit
circle. -/
private theorem one_sub_exp_le_one_sub_norm {M₀ : ℝ} (hM₀ : 0 < M₀) {N : ℕ} (hN : 2 ≤ N) {x : ℂ}
    (hx : ‖x‖ < Real.exp (-(M₀ * N))) : 1 - Real.exp (-(M₀ * 2)) ≤ 1 - ‖x‖ := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h : Real.exp (-(M₀ * N)) ≤ Real.exp (-(M₀ * 2)) := Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- Beyond some `ℓ₀`, the bound for the terms of index `k ≥ 1` at `‖x‖ = e ^ (-ℓ)` is small. -/
private theorem exists_forall_exp_neg_mul_le {q : ℝ} (hq : 0 < q) :
    ∃ ℓ₀ : ℝ, 2 ≤ ℓ₀ ∧ ∀ ℓ, ℓ₀ ≤ ℓ → Real.exp (-ℓ) * (ℓ + Real.pi + 2) ≤ q := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (Real.pi + 2))
  rw [mul_zero, add_zero] at h
  obtain ⟨b, hb⟩ := eventually_atTop.mp (h.eventually_le_const hq)
  refine ⟨max 2 b, le_max_left _ _, fun ℓ hℓ ↦ (le_of_eq ?_).trans
    (hb ℓ ((le_max_right _ _).trans hℓ))⟩
  ring

/-- **Uniform lower bound for the denominator.** For `‖x‖ < e ^ (-M₀ N)`, the terms of the
zero-balanced series at `a₋` sum to a number of norm at least `κ (‖log x‖ + 4)`, with `κ > 0`
depending only on `M₀`. When `‖x‖` is small the term `k = 0` dominates; otherwise `N` is bounded in
terms of `M₀` and the lower bound `cos (a₋ π) ≥ 1 / N` for the real part suffices. -/
private theorem exists_mul_norm_log_add_four_le {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, ‖x‖ < Real.exp (-(M₀ * N)) →
      κ * (‖Complex.log x‖ + 4) ≤
        ‖∑' k : ℕ, zeroBalancedTerm (((N : ℝ) - 1) / (2 * N) : ℝ) x k‖ := by
  set q : ℝ := 1 - Real.exp (-(M₀ * 2)) with hq
  have hq₀ : 0 < q := by rw [hq, sub_pos, Real.exp_lt_one_iff]; linarith
  obtain ⟨ℓ₀, hℓ₀, htail⟩ := exists_forall_exp_neg_mul_le hq₀
  refine ⟨min (1 / 10) (M₀ / (ℓ₀ * (ℓ₀ + 8))), by positivity, fun N hN x hx ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha₀ : 0 < ((N : ℝ) - 1) / (2 * N) := div_pos (by linarith) (by linarith)
  have ha : ((N : ℝ) - 1) / (2 * N) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  rcases eq_or_ne x 0 with rfl | hx₀
  · have h := (neg_log_norm_add_le_re_zeroBalancedTerm_zero ha₀ ha 0).trans (re_le_norm _)
    rw [norm_zero, Real.log_zero] at h
    rw [tsum_zeroBalancedTerm_zero_right, Complex.log_zero, norm_zero]
    linarith [min_le_left (1 / 10) (M₀ / (ℓ₀ * (ℓ₀ + 8))), Real.log_two_gt_d9]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
  set ℓ : ℝ := -Real.log ‖x‖ with hℓ
  have hxℓ : ‖x‖ = Real.exp (-ℓ) := by rw [hℓ, neg_neg, Real.exp_log hxpos]
  have hNℓ : M₀ * N < ℓ := by
    rw [hxℓ, Real.exp_lt_exp] at hx
    linarith
  have hx1 : ‖x‖ < 1 := by rw [hxℓ, Real.exp_lt_one_iff]; nlinarith
  have hlog : ‖Complex.log x‖ ≤ ℓ + Real.pi := by
    have h := norm_log_le_abs_log_norm_add_pi x
    rwa [← abs_neg, ← hℓ, abs_of_pos (by nlinarith)] at h
  have hπ := Real.pi_le_four
  rcases le_or_gt ℓ₀ ℓ with hlarge | hsmall
  · -- The term `k = 0` dominates.
    have hq' : q ≤ 1 - ‖x‖ := one_sub_exp_le_one_sub_norm hM₀ hN hx
    have hT : ‖x‖ / (1 - ‖x‖) * (‖Complex.log x‖ + 2) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by linarith)]
      refine le_trans ?_ hq'
      refine le_trans ?_ (htail ℓ hlarge)
      rw [hxℓ]
      gcongr
    calc _ ≤ 1 / 10 * (‖Complex.log x‖ + 4) := by gcongr; exact min_le_left _ _
      _ ≤ ℓ - 1 := by linarith
      _ ≤ _ := by linarith [neg_log_norm_sub_le_norm_tsum ha₀ ha hx1]
  · -- Here `M₀ N < ℓ₀`.
    have hcos := (one_div_le_cos_minus_mul_pi N).trans
      ((cos_mul_pi_le_re_tsum_zeroBalancedTerm ha₀ ha hx1).trans (re_le_norm _))
    calc _ ≤ M₀ / (ℓ₀ * (ℓ₀ + 8)) * (ℓ₀ + 8) :=
          mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = M₀ / ℓ₀ := by field_simp
      _ ≤ 1 / N := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      _ ≤ _ := hcos

/-- The constant terms of the zero-balanced series at two real parameters in `[1/4, ∞)` differ by
at most `2 ψ′(1/4) |a - b|`. -/
private theorem norm_zeroBalancedTerm_zero_sub_le {a b : ℝ} (ha : 1 / 4 ≤ a) (hb : 1 / 4 ≤ b)
    (x : ℂ) : ‖zeroBalancedTerm a x 0 - zeroBalancedTerm b x 0‖ ≤
      2 * (deriv Real.digamma (1 / 4) * |a - b|) := by
  rw [zeroBalancedTerm_zero, zeroBalancedTerm_zero, sub_sub_sub_cancel_left, digamma_ofReal,
    digamma_ofReal, ← mul_sub, ← ofReal_sub, norm_mul, norm_real, Complex.norm_two,
    Real.norm_eq_abs, abs_sub_comm]
  gcongr
  exact Real.abs_digamma_sub_digamma_le (by norm_num) ha hb

/-- The change of a quotient `A₁ / A₂` when `T₁` and `T₂` are added to numerator and denominator is
controlled by the differences `T₁ - T₂` and `A₁ - A₂`. -/
private theorem norm_add_div_add_sub_div_le {A₁ A₂ T₁ T₂ : ℂ} (hA : A₂ ≠ 0) (hS : A₂ + T₂ ≠ 0) :
    ‖(A₁ + T₁) / (A₂ + T₂) - A₁ / A₂‖ ≤
      ‖T₁ - T₂‖ / ‖A₂ + T₂‖ + ‖T₂‖ * ‖A₁ - A₂‖ / (‖A₂‖ * ‖A₂ + T₂‖) := by
  have h : (A₁ + T₁) / (A₂ + T₂) - A₁ / A₂ =
      (T₁ - T₂) / (A₂ + T₂) - T₂ * (A₁ - A₂) / (A₂ * (A₂ + T₂)) := by
    field_simp
    ring
  rw [h, ← norm_mul, ← norm_mul, ← norm_div, ← norm_div]
  exact norm_sub_le _ _

/-- The uniform estimate for the quotient of the two sums, before the factor `(1 - x) ^ (1 / N)`. -/
private theorem exists_norm_tsum_div_tsum_sub_le {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, ‖x‖ < Real.exp (-(M₀ * N)) →
      ‖(∑' k : ℕ, zeroBalancedTerm (((N : ℝ) + 1) / (2 * N) : ℝ) x k) /
            (∑' k : ℕ, zeroBalancedTerm (((N : ℝ) - 1) / (2 * N) : ℝ) x k) -
          zeroBalancedTerm (((N : ℝ) + 1) / (2 * N) : ℝ) x 0 /
            zeroBalancedTerm (((N : ℝ) - 1) / (2 * N) : ℝ) x 0‖ ≤ C * ‖x‖ / N := by
  obtain ⟨κ, hκ, hden⟩ := exists_mul_norm_log_add_four_le hM₀
  set K : ℝ := deriv Real.digamma (1 / 4)
  have hK : 0 < K := Real.deriv_digamma_pos (Real.ne_neg_natCast_of_pos (by norm_num))
  set q : ℝ := 1 - Real.exp (-(M₀ * 2)) with hq
  have hq₀ : 0 < q := by rw [hq, sub_pos, Real.exp_lt_one_iff]; linarith
  refine ⟨2 / (κ * q ^ 2) + K / (M₀ * κ * q), by positivity, fun N hN x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp only [tsum_zeroBalancedTerm_zero_right, sub_self, norm_zero, mul_zero, zero_div, le_refl]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set a : ℝ := ((N : ℝ) + 1) / (2 * N)
  set b : ℝ := ((N : ℝ) - 1) / (2 * N)
  have hb : 1 / 4 ≤ b := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have ha1 : a ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hb2 : b ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have hab : a - b = 1 / N := by simp only [a, b]; field_simp; ring
  have hab' : |a - b| = 1 / N := by rw [hab, abs_of_pos (by positivity)]
  have hba : b ≤ a := by linarith [one_div_pos.mpr hN0]
  have hxq : q ≤ 1 - ‖x‖ := one_sub_exp_le_one_sub_norm hM₀ hN hx
  have hx1 : ‖x‖ < 1 := by linarith
  have hS := hden N hN x hx
  -- The constant term at `b` has norm at least `2 M₀`.
  have hA : 2 * M₀ ≤ ‖zeroBalancedTerm b x 0‖ := by
    refine le_trans ?_ ((neg_log_norm_add_le_re_zeroBalancedTerm_zero (by linarith)
      hb2 x).trans (re_le_norm _))
    have h := Real.log_lt_log (norm_pos_iff.mpr hx₀) hx
    rw [Real.log_exp] at h
    nlinarith [Real.log_pos one_lt_two]
  have hAA := norm_zeroBalancedTerm_zero_sub_le (hb.trans hba) hb x
  have hTT := norm_tsum_zeroBalancedTerm_succ_sub_le (by linarith : 0 ≤ a) ha1
    (by linarith : 0 ≤ b) (hba.trans ha1) hx1
  have hT := norm_tsum_zeroBalancedTerm_succ_le (by linarith : 0 ≤ b) (hba.trans ha1) hx1
  rw [hab'] at hTT hAA
  set L : ℝ := ‖Complex.log x‖
  have hL : 0 ≤ L := norm_nonneg _
  rw [(summable_zeroBalancedTerm a hx1).tsum_eq_zero_add]
  rw [(summable_zeroBalancedTerm b hx1).tsum_eq_zero_add] at hS ⊢
  refine (norm_add_div_add_sub_div_le (norm_pos_iff.mp (by linarith))
    (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hS))).trans ?_
  calc _ ≤ 2 * (L + 4) * (1 / N) * (‖x‖ / q ^ 2) / (κ * (L + 4)) +
        ‖x‖ / q * (L + 4) * (2 * (K * (1 / N))) / (2 * M₀ * (κ * (L + 4))) := by
        gcongr
        · refine hTT.trans ?_
          gcongr
        · refine hT.trans ?_
          gcongr
          norm_num
    _ = _ := by field_simp

/-- **Uniform cusp asymptotics of the inverse ratio.** For every `M₀ > 0` there is a constant `C`
such that, for all `N ≥ 2`, `M ≥ M₀` and `‖x‖ < e ^ (-M N)`, the continued inverse ratio
`s_N(1 - x) / γ_N`, written as `(1 - x) ^ (1 / N)` times a quotient of zero-balanced series, differs
from `(1 - x) ^ (1 / N) (-log x - 2γ - 2ψ(a₊)) / (-log x - 2γ - 2ψ(a₋))` by at most `C ‖x‖ / N`.
Where also `‖1 - x‖ < 1`, the quotient of the two series is the native ratio `ρ_N(1 - x)`, by
`TauCeti.hypergeometricRatio_one_sub`. The logarithm is principal, so on the negative real axis both
sides are the limits from the upper half-plane. At `x = 0`, where `log 0 = 0` is a junk value, the
left-hand side vanishes. -/
theorem exists_norm_cpow_mul_zeroBalancedSeries_div_sub_le {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ M : ℝ, M₀ ≤ M →
      ∀ x : ℂ, ‖x‖ < Real.exp (-(M * N)) →
        ‖(1 - x) ^ ((N : ℂ)⁻¹) *
            (zeroBalancedSeries (((N : ℂ) + 1) / (2 * N)) x /
                (gammaRadius N * zeroBalancedSeries (((N : ℂ) - 1) / (2 * N)) x) -
              (-Complex.log x - 2 * Real.eulerMascheroniConstant -
                  2 * digamma (((N : ℂ) + 1) / (2 * N))) /
                (-Complex.log x - 2 * Real.eulerMascheroniConstant -
                  2 * digamma (((N : ℂ) - 1) / (2 * N))))‖ ≤ C * ‖x‖ / N := by
  obtain ⟨C, hC, h⟩ := exists_norm_tsum_div_tsum_sub_le hM₀
  refine ⟨2 * C, by positivity, fun N hN M hM x hx ↦ ?_⟩
  have hx' : ‖x‖ < Real.exp (-(M₀ * N)) :=
    hx.trans_le (Real.exp_le_exp.mpr (neg_le_neg (by gcongr)))
  have hx1 : ‖x‖ < 1 := hx'.trans (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hγ : (gammaRadius N : ℂ) ≠ 0 := ofReal_ne_zero.mpr (gammaRadius_pos (by omega)).ne'
  have hquot : zeroBalancedSeries (((N : ℂ) + 1) / (2 * N)) x /
      (gammaRadius N * zeroBalancedSeries (((N : ℂ) - 1) / (2 * N)) x) =
      (∑' k : ℕ, zeroBalancedTerm (((N : ℂ) + 1) / (2 * N)) x k) /
        ∑' k : ℕ, zeroBalancedTerm (((N : ℂ) - 1) / (2 * N)) x k := by
    rw [zeroBalancedSeries_def, zeroBalancedSeries_def, Gamma_prefactor_plus_eq hN, ← mul_assoc,
      mul_div_mul_left _ _ (mul_ne_zero hγ (Gamma_prefactor_minus_ne_zero hN))]
  have hroot : ‖(1 - x) ^ ((N : ℂ)⁻¹)‖ ≤ 2 := by
    rw [norm_cpow_inv_nat]
    have h2 : ‖1 - x‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖1 - x‖ ^ ((N : ℝ)⁻¹) ≤ 2 ^ ((N : ℝ)⁻¹) := by gcongr
      _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
          (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N)))
      _ = 2 := Real.rpow_one 2
  have hmain := h N hN x hx'
  rw [ofReal_plus, ofReal_minus, zeroBalancedTerm_zero, zeroBalancedTerm_zero] at hmain
  rw [hquot, norm_mul]
  calc _ ≤ 2 * (C * ‖x‖ / N) := by gcongr
    _ = _ := by ring

end TauCeti
