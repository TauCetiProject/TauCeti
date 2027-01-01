/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Complex.AbelLimit
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Gauss's summation theorem

For `Re(c − a − b) > 0` the Gauss hypergeometric series converges absolutely at `z = 1`, and its
sum is given by Gauss's summation theorem (DLMF 15.4.20):

`₂F₁(a, b; c; 1) = Γ(c) Γ(c − a − b) / (Γ(c − a) Γ(c − b))`  for `c ∉ {0, −1, −2, …}`,

or, in regularized form, `𝐅(a, b; c; 1) = Γ(c − a − b) / (Γ(c − a) Γ(c − b))` for every `c`.

The value of `𝐅(a, b; c; z)` as `z → 1` inside the unit disk is
`Complex.tendsto_regularizedGaussHGFun_nhdsWithin_ball_one`, proved from Euler's integral. The
regularized series converges absolutely at `z = 1`
(`Complex.summable_norm_coeff_regularizedGaussHGFunSeries_mul_pow_of_re_pos`), so by Abel's limit
theorem its sum at `1` is the limit of its values as `z → 1⁻`, which is this limit.

## Main results

* `Complex.hasSum_coeff_regularizedGaussHGFunSeries_one`: the coefficients
  `(a)ₙ (b)ₙ / (n! Γ(c + n))` of `𝐅(a, b; c; ·)` sum to `Γ(c − a − b) / (Γ(c − a) Γ(c − b))`, for
  every `c`.
* `Complex.regularizedGaussHGFun_one`: DLMF 15.4.20 for `𝐅(a, b; c; 1)`, for every `c`.
* `Complex.ordinaryHypergeometric_one`: DLMF 15.4.20 for `₂F₁(a, b; c; 1)`.
* `Complex.tendsto_ordinaryHypergeometric_nhdsWithin_ball_one`: `₂F₁(a, b; c; z)` tends to that
  value as `z → 1` within the open unit disk.
* `Complex.hasSum_ascPochhammer_div_ascPochhammer_succ`: the case `b = 1`, the inverse factorial
  expansion `1/(z − x) = ∑ₖ (x)ₖ/(z)ₖ₊₁` for `Re x < Re z` and `z ∉ {0, −1, −2, …}`.

## References

* NIST Digital Library of Mathematical Functions, 15.4.20, <https://dlmf.nist.gov/15.4.E20>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Theorem 2.2.2.

The proofs are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Hypergeometric/Boundary.lean` and `DLMF/Hypergeometric/EulerIntegral.lean`.
-/

public section

open Filter
open scoped Topology

namespace Complex

/-- **Gauss's summation theorem for the regularized coefficients** (DLMF 15.4.20). When
`Re(c − a − b) > 0`, the coefficients `(a)ₙ (b)ₙ / (n! Γ(c + n))` of `𝐅(a, b; c; ·)` sum to
`Γ(c − a − b) / (Γ(c − a) Γ(c − b))`, for every `c`, including the poles of `Γ`. -/
theorem hasSum_coeff_regularizedGaussHGFunSeries_one {a b c : ℂ} (h : 0 < (c - a - b).re) :
    HasSum (fun n => (regularizedGaussHGFunSeries a b c).coeff n)
      (Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) := by
  have hs : Summable fun n => (regularizedGaussHGFunSeries a b c).coeff n := by
    simpa using (summable_norm_coeff_regularizedGaussHGFunSeries_mul_pow_of_re_pos
      (z := 1) (by simp) h).of_norm
  -- Abel's limit theorem along the real segment `(-1, 1)`.
  have hA := tendsto_tsum_powerSeries_nhdsWithin_lt hs.hasSum.tendsto_sum_nat
  simp_rw [← regularizedGaussHGFun_eq_tsum_coeff_mul_pow] at hA
  have hball : Tendsto ofReal (𝓝[<] 1) (𝓝[Metric.ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with x hx
      simpa [abs_lt] using hx
  have hlim := (tendsto_regularizedGaussHGFun_nhdsWithin_ball_one (a := a) (b := b) (c := c)
    (by simp only [sub_re, add_re] at h ⊢; linarith)).mono_left hball
  rw [← tendsto_nhds_unique hA hlim]
  exact hs.hasSum

/-- **Gauss's summation theorem, regularized form** (DLMF 15.4.20). When `Re(c − a − b) > 0`,
`𝐅(a, b; c; 1) = Γ(c − a − b) / (Γ(c − a) Γ(c − b))`, for every `c`. -/
theorem regularizedGaussHGFun_one {a b c : ℂ} (h : 0 < (c - a - b).re) :
    regularizedGaussHGFun a b c 1 = Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  simpa [regularizedGaussHGFun_eq_tsum_coeff_mul_pow] using
    (hasSum_coeff_regularizedGaussHGFunSeries_one h).tsum_eq

/-- **Gauss's summation theorem** (DLMF 15.4.20). When `c ∉ {0, −1, −2, …}` and
`Re(c − a − b) > 0`, `₂F₁(a, b; c; 1) = Γ(c) Γ(c − a − b) / (Γ(c − a) Γ(c − b))`. -/
theorem ordinaryHypergeometric_one {a b c : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (h : 0 < (c - a - b).re) :
    ordinaryHypergeometric a b c (1 : ℂ) =
      Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  rw [mul_div_assoc, ← regularizedGaussHGFun_one h, ← ordinaryHypergeometric_div_Gamma_eq hc,
    mul_div_cancel₀ _ (Gamma_ne_zero hc)]

/-- **Gauss's summation theorem as a limit** (DLMF 15.4.20). When `c ∉ {0, −1, −2, …}` and
`Re(c − a − b) > 0`, `₂F₁(a, b; c; z)` tends to `Γ(c) Γ(c − a − b) / (Γ(c − a) Γ(c − b))` as
`z → 1` within the open unit disk. -/
theorem tendsto_ordinaryHypergeometric_nhdsWithin_ball_one {a b c : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (h : 0 < (c - a - b).re) :
    Tendsto (ordinaryHypergeometric a b c) (𝓝[Metric.ball 0 1] 1)
      (𝓝 (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))) := by
  have hlim := (tendsto_regularizedGaussHGFun_nhdsWithin_ball_one (a := a) (b := b) (c := c)
    (by simp only [sub_re, add_re] at h ⊢; linarith)).const_mul (Gamma c)
  rw [← mul_div_assoc] at hlim
  exact hlim.congr fun z => Gamma_mul_regularizedGaussHGFun hc

/-- **The inverse factorial expansion of `1/(z − x)`**: `1/(z − x) = ∑ₖ (x)ₖ/(z)ₖ₊₁` when
`Re x < Re z` and `z` is not a nonpositive integer. This is Gauss's summation theorem with
`b = 1` and `c = z + 1`. -/
theorem hasSum_ascPochhammer_div_ascPochhammer_succ {x z : ℂ} (hz : ∀ k : ℕ, z ≠ -k)
    (h : x.re < z.re) :
    HasSum (fun k : ℕ => (ascPochhammer ℂ k).eval x / (ascPochhammer ℂ (k + 1)).eval z)
      (1 / (z - x)) := by
  have hzx : z - x ≠ 0 := sub_ne_zero.2 fun he => h.ne (by rw [he])
  have hG := (hasSum_coeff_regularizedGaussHGFunSeries_one (a := x) (b := 1) (c := z + 1)
    (by simp only [sub_re, add_re, one_re]; linarith)).mul_left (Gamma z)
  have hval : Gamma z * (Gamma (z + 1 - x - 1) / (Gamma (z + 1 - x) * Gamma (z + 1 - 1))) =
      1 / (z - x) := by
    rw [show z + 1 - x - 1 = z - x by ring, show z + 1 - x = z - x + 1 by ring,
      add_sub_cancel_right, Gamma_add_one _ hzx]
    have h1 := Gamma_ne_zero hz
    have h2 : Gamma (z - x) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using h)
    field_simp
  rw [hval] at hG
  refine hG.congr_fun fun k => ?_
  have hk := Gamma_add_natCast_eq_ascPochhammer_eval_mul hz (k + 1)
  rw [show z + ((k + 1 : ℕ) : ℂ) = z + 1 + k by push_cast; ring] at hk
  have hk1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h1 := Gamma_ne_zero hz
  rw [coeff_regularizedGaussHGFunSeries, ascPochhammer_eval_one, hk]
  field_simp

end Complex
