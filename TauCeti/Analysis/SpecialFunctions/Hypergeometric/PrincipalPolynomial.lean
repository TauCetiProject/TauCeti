/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Gauss's hypergeometric function at nonpositive integer parameters

Let `𝐅(a, b; c; z)` be the principal branch of Olver's regularized hypergeometric function and
`F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`, on the cut plane `1 - z ∈ slitPlane`. This file treats the
parameters at which the series changes its form.

* At a lower parameter `c = -n` the function `F` is not defined, but `𝐅` is, and is a multiple of
  `zⁿ⁺¹ F(a + n + 1, b + n + 1; n + 2; z)` (DLMF 15.2.3_5).
* At an upper parameter `a = -m` the function is a polynomial in `z` (DLMF 15.2.4).
* At `a = -m` and `c = -m - ℓ` the polynomial is the limit for `c → -m - ℓ` at fixed `a = -m`
  (DLMF 15.2.5). If `a → -m` with `c = a - ℓ`, then `F(a, b; a - ℓ; z)` has a limit too
  (DLMF 15.2.6), in general another one.

## Main results

* `Complex.regularizedGaussHGFun_neg_natCast_lower`: the identity of DLMF 15.2.3_5 for the
  regularized series.
* `Complex.regularizedGaussHypergeometric_neg_nat`: DLMF 15.2.3_5 for the principal
  branch.
* `Complex.tendsto_gaussHypergeometric_div_Gamma`: `F(a, b; c; z) / Γ(c) → 𝐅(a, b; -n; z)` as
  `c → -n`.
* `Complex.regularizedGaussHypergeometric_neg_natCast`,
  `Complex.gaussHypergeometric_neg_natCast`: at `a = -m` the principal branches are the
  polynomials given by Mathlib's series.
* `Complex.gaussHypergeometric_neg_natCast_eq_sum`: DLMF 15.2.4 on the cut plane;
  `TauCeti.ordinaryHypergeometric_neg_natCast_eq_sum` is the same sum for Mathlib's `₂F₁`.
* `Complex.tendsto_gaussHypergeometric_neg_natCast_left`,
  `Complex.tendsto_gaussHypergeometric_neg_natCast_neg_natCast`: the inner and the outer limit of
  DLMF 15.2.5.
* `Complex.tendsto_gaussHypergeometric_sub_natCast`: DLMF 15.2.6.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5, §9.1, p. 159.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, §5.1, pp. 108–109.
* NIST *Digital Library of Mathematical Functions*, 15.2.3_5–15.2.6, <https://dlmf.nist.gov/15.2>.
* B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), has these formulas on the unit
  disk: DLMF 15.2.3_5 with its limit in `DLMF/Hypergeometric/Basic/ParameterAnalyticity.lean`
  (`regularized_at_neg_nat`, `tendsto_regularized_at_neg_nat`), and DLMF 15.2.5 and 15.2.6 in
  `DLMF/Hypergeometric/AnalyticProperties.lean` (`terminating_iterated_parameter_limit`,
  `diagonal_parameter_limit`).
-/

public section

open Filter Finset Polynomial Topology
open scoped Nat

namespace TauCeti

/-- **DLMF 15.2.4**: `₂F₁(-m, b; c; z) = ∑_{k ≤ m} (-1)ᵏ C(m, k) (b)ₖ / (c)ₖ zᵏ`, for all `b`, `c`
and `z`. Terms with `(c)ₖ = 0` are zero by the convention `0⁻¹ = 0`. -/
theorem ordinaryHypergeometric_neg_natCast_eq_sum {𝕂 𝔸 : Type*} [RCLike 𝕂]
    [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸] (m : ℕ) (b c : 𝕂) (z : 𝔸) :
    ₂F₁ (-m : 𝕂) b c z = ∑ k ∈ range (m + 1),
      ((-1) ^ k * m.choose k * (ascPochhammer 𝕂 k).eval b / (ascPochhammer 𝕂 k).eval c) •
        z ^ k := by
  rw [ordinaryHypergeometric_neg_nat_eq_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [ascPochhammer_eval_neg_natCast]
  congr 1
  field [k.factorial_ne_zero]

end TauCeti

namespace Complex

variable (a b c : ℂ)

/-! ### The lower parameter `-n` -/

/-- The coefficient identity behind DLMF 15.2.3_5. -/
private theorem coeff_regularizedGaussHGFunSeries_neg_natCast_add (n k : ℕ) :
    (regularizedGaussHGFunSeries a b (-n)).coeff (k + (n + 1)) =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b *
        (regularizedGaussHGFunSeries (a + n + 1) (b + n + 1) (n + 2)).coeff k := by
  have hpoch (x : ℂ) : (ascPochhammer ℂ (k + (n + 1))).eval x =
      (ascPochhammer ℂ (n + 1)).eval x * (ascPochhammer ℂ k).eval (x + n + 1) := by
    rw [add_comm k, ← ascPochhammer_mul]
    simp [add_assoc]
  have hl : -(n : ℂ) + ((k + (n + 1) : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
  have hr : (n : ℂ) + 2 + (k : ℂ) = ((k + (n + 1) : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [coeff_regularizedGaussHGFunSeries, coeff_regularizedGaussHGFunSeries, hl, hr, hpoch, hpoch,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  ring

/-- **DLMF 15.2.3_5** for the regularized series, regularized on both sides:
`𝐅(a, b; -n; z) = (a)ₙ₊₁ (b)ₙ₊₁ zⁿ⁺¹ 𝐅(a + n + 1, b + n + 1; n + 2; z)`. For every `z`, also where
the series diverge and their sums are `0` by convention. -/
theorem regularizedGaussHGFun_neg_natCast_lower (n : ℕ) (z : ℂ) :
    regularizedGaussHGFun a b (-n) z =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b * z ^ (n + 1) *
        regularizedGaussHGFun (a + n + 1) (b + n + 1) (n + 2) z := by
  rw [regularizedGaussHGFun_eq_tsum_coeff_mul_pow, regularizedGaussHGFun_eq_tsum_coeff_mul_pow,
    ← tsum_mul_left, ← (add_left_injective (n + 1)).tsum_eq]
  · refine tsum_congr fun k => ?_
    rw [coeff_regularizedGaussHGFunSeries_neg_natCast_add, pow_add]
    ring
  · -- The first `n + 1` terms vanish, since `Γ` has a pole at `-n + k` for `k ≤ n`.
    refine fun k hk => ⟨k - (n + 1), Nat.sub_add_cancel (not_lt.mp fun hkn => hk ?_)⟩
    have hk' : -(n : ℂ) + k = -((n - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp hkn)]
      ring
    simp only [coeff_regularizedGaussHGFunSeries, hk', Gamma_neg_nat_eq_zero, mul_zero, div_zero,
      zero_mul]

/-- **DLMF 15.2.3_5** for the principal branch:
`𝐅(a, b; -n; z) = (a)ₙ₊₁ (b)ₙ₊₁ / (n + 1)! zⁿ⁺¹ F(a + n + 1, b + n + 1; n + 2; z)`. Off the cut
plane both sides are `0` by convention. -/
theorem regularizedGaussHypergeometric_neg_nat (n : ℕ) (z : ℂ) :
    regularizedGaussHypergeometric a b (-n) z =
      (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b / (n + 1)! *
        z ^ (n + 1) * gaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) z := by
  by_cases hz : 1 - z ∈ slitPlane
  swap
  · rw [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz,
      gaussHypergeometric_of_one_sub_notMem_slitPlane hz, mul_zero]
  have hΓ : Gamma ((n : ℂ) + 2) = (n + 1)! := by
    rw [← Gamma_nat_eq_factorial]
    congr 1
    push_cast
    ring
  have h := eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (analyticOnNhd_regularizedGaussHypergeometric a b (-n))
    (g := fun w => (ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b *
      w ^ (n + 1) * regularizedGaussHypergeometric (a + n + 1) (b + n + 1) (n + 2) w)
    ((analyticOnNhd_const.mul (analyticOnNhd_id.pow _)).mul
      (analyticOnNhd_regularizedGaussHypergeometric _ _ _))
    (fun w hw => by
      simp only [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _
        (mem_ball_zero_iff.mp hw), regularizedGaussHGFun_neg_natCast_lower a b n]) hz
  rw [h, gaussHypergeometric_def, hΓ]
  field [(n + 1).factorial_ne_zero]

/-- The function `1 / Γ` has no zeros near `-n`, other than `-n`. -/
private theorem eventually_Gamma_ne_zero (n : ℕ) : ∀ᶠ c in 𝓝[≠] (-(n : ℂ)), Gamma c ≠ 0 := by
  filter_upwards [(hasDerivAt_inv_Gamma_neg_nat n).eventually_ne (c := 0)
    (mul_ne_zero (by simp) (by exact_mod_cast n.factorial_ne_zero))] with c hc
  exact fun h => hc (by rw [h, inv_zero])

/-- `𝐅(f s, b; g s; z)` is differentiable in `s` if the parameters `f` and `g` are. -/
private theorem differentiable_regularizedGaussHypergeometric (z : ℂ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ fun s => regularizedGaussHypergeometric (f s) b (g s) z := by
  by_cases hz : 1 - z ∈ slitPlane
  · exact fun s => (analyticAt_regularizedGaussHypergeometric (x := (f s, b, g s, z))
      hz).differentiableAt.comp (f := fun s => (f s, b, g s, z)) s (by fun_prop)
  · simp only [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz]
    fun_prop

/-- **The limit in DLMF 15.2.3_5**: `F(a, b; c; z) / Γ(c) → 𝐅(a, b; -n; z)` as `c → -n`. -/
theorem tendsto_gaussHypergeometric_div_Gamma (n : ℕ) (z : ℂ) :
    Tendsto (fun c => gaussHypergeometric a b c z / Gamma c) (𝓝[≠] (-n))
      (𝓝 (regularizedGaussHypergeometric a b (-n) z)) := by
  refine (((differentiable_regularizedGaussHypergeometric b z (differentiable_const a)
    differentiable_fun_id).continuous.tendsto (-(n : ℂ))).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_Gamma_ne_zero n] with c hc
  rw [gaussHypergeometric_def, mul_div_cancel_left₀ _ hc]

/-! ### The upper parameter `-m` -/

/-- At `a = -m` the principal branch of `𝐅` is the polynomial given by the regularized series, on
the whole cut plane. -/
theorem regularizedGaussHypergeometric_neg_natCast (m : ℕ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric (-m) b c z = regularizedGaussHGFun (-m) b c z := by
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (analyticOnNhd_regularizedGaussHypergeometric (-m) b c) ?_
    (fun w hw => regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _
      (mem_ball_zero_iff.mp hw)) hz
  simp only [funext fun w => regularizedGaussHGFun_neg_natCast b c w m]
  exact fun w _ => by fun_prop

variable {c}

/-- At `a = -m` the principal branch `F(-m, b; c; z)` is the polynomial `₂F₁(-m, b; c; z)`, on the
whole cut plane, for `c` not a nonpositive integer. -/
theorem gaussHypergeometric_neg_natCast (hc : ∀ k : ℕ, c ≠ -k) (m : ℕ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric (-m) b c z = ₂F₁ (-m : ℂ) b c z := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_neg_natCast b c m hz,
    Gamma_mul_regularizedGaussHGFun hc]

/-- **DLMF 15.2.4** on the cut plane:
`F(-m, b; c; z) = ∑_{k ≤ m} (-1)ᵏ C(m, k) (b)ₖ / (c)ₖ zᵏ`, for `c` not a nonpositive integer. -/
theorem gaussHypergeometric_neg_natCast_eq_sum (hc : ∀ k : ℕ, c ≠ -k) (m : ℕ)
    (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric (-m) b c z = ∑ k ∈ range (m + 1),
      (-1) ^ k * m.choose k * (ascPochhammer ℂ k).eval b / (ascPochhammer ℂ k).eval c * z ^ k := by
  simp only [gaussHypergeometric_neg_natCast b hc m hz,
    TauCeti.ordinaryHypergeometric_neg_natCast_eq_sum, smul_eq_mul]

/-- **The inner limit of DLMF 15.2.5**: `F(a, b; c; z) → ₂F₁(-m, b; c; z)` as `a → -m`, for `c` not
a nonpositive integer and `z` in the cut plane. -/
theorem tendsto_gaussHypergeometric_neg_natCast_left (hc : ∀ k : ℕ, c ≠ -k) (m : ℕ)
    (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun a => gaussHypergeometric a b c z) (𝓝 (-m)) (𝓝 (₂F₁ (-m : ℂ) b c z)) := by
  rw [← gaussHypergeometric_neg_natCast b hc m hz]
  simp only [gaussHypergeometric_def]
  exact ((differentiable_regularizedGaussHypergeometric b z differentiable_fun_id
    (differentiable_const c)).continuous.const_mul _).tendsto _

/-- For fixed `z`, the polynomial `₂F₁(-m, b; c; z)` is continuous in `c` where no `(c)ₖ` with
`k ≤ m` vanishes. -/
theorem continuousAt_ordinaryHypergeometric_neg_natCast (m : ℕ) (hc : ∀ k < m, c ≠ -k) (z : ℂ) :
    ContinuousAt (fun c => ₂F₁ (-m : ℂ) b c z) c := by
  simp only [TauCeti.ordinaryHypergeometric_neg_natCast_eq_sum, smul_eq_mul]
  refine tendsto_finsetSum _ fun k hk => ((ContinuousAt.div continuousAt_const
    (Polynomial.continuous _).continuousAt fun h => ?_).mul continuousAt_const)
  obtain ⟨j, hj, hj'⟩ := (ascPochhammer_eval_eq_zero_iff k c).mp h
  exact hc j (hj.trans_le (mem_range_succ_iff.mp hk)) (by rw [hj', neg_neg])

/-- **The outer limit of DLMF 15.2.5**: `F(-m, b; c; z) → ₂F₁(-m, b; -m - ℓ; z)` as `c → -m - ℓ`,
for `z` in the cut plane. -/
theorem tendsto_gaussHypergeometric_neg_natCast_neg_natCast (m l : ℕ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    Tendsto (fun c => gaussHypergeometric (-m) b c z) (𝓝[≠] (-m - l))
      (𝓝 (₂F₁ (-m : ℂ) b (-m - l) z)) := by
  have hl : -(m : ℂ) - l = -((m + l : ℕ) : ℂ) := by push_cast; ring
  rw [hl]
  refine ((continuousAt_ordinaryHypergeometric_neg_natCast b m (fun k hk h => ?_) z).tendsto
    |>.mono_left nhdsWithin_le_nhds).congr' ?_
  · rw [neg_inj, Nat.cast_inj] at h
    omega
  · filter_upwards [eventually_Gamma_ne_zero (m + l)] with c hc
    exact (gaussHypergeometric_neg_natCast b
      (fun k hk => hc (by rw [hk, Gamma_neg_nat_eq_zero])) m hz).symm

/-- **DLMF 15.2.6**: `F(a, b; a - ℓ; z)` has a limit as `a → -m`. With `n = m + ℓ` it is
`(-1)ⁿ / n!` times the derivative at `a = -m` of `𝐅(a, b; a - ℓ; z)`, a function of `a` which
vanishes there. -/
theorem tendsto_gaussHypergeometric_sub_natCast (m l : ℕ) (z : ℂ) :
    Tendsto (fun a => gaussHypergeometric a b (a - l) z) (𝓝[≠] (-m))
      (𝓝 ((-1) ^ (m + l) / (m + l)! *
        deriv (fun a => regularizedGaussHypergeometric a b (a - l) z) (-m))) := by
  have hl : -(m : ℂ) - l = -((m + l : ℕ) : ℂ) := by push_cast; ring
  have hf := differentiable_regularizedGaussHypergeometric b z differentiable_fun_id
    (differentiable_fun_id.sub_const (l : ℂ)) (-m)
  have hg : HasDerivAt (fun a : ℂ => (Gamma (a - l))⁻¹) ((-1) ^ (m + l) * (m + l)!) (-(m : ℂ)) := by
    have h := hasDerivAt_inv_Gamma_neg_nat (m + l)
    rw [← hl] at h
    exact h.comp_sub_const _ _
  -- Both functions vanish at `-m`, so their quotient tends to the quotient of the derivatives.
  have hf₀ : regularizedGaussHypergeometric (-m) b (-m - l) z = 0 := by
    rw [hl, regularizedGaussHypergeometric_neg_nat, TauCeti.ascPochhammer_eval_neg_natCast,
      Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hg₀ : (Gamma (-(m : ℂ) - l))⁻¹ = 0 := by rw [hl, Gamma_neg_nat_eq_zero, inv_zero]
  have hN : ((m + l)! : ℂ) ≠ 0 := by exact_mod_cast (m + l).factorial_ne_zero
  have h := (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).div
    (hasDerivAt_iff_tendsto_slope.mp hg) (mul_ne_zero (by simp) hN)
  convert h.congr' ?_ using 2
  · rw [div_mul_eq_mul_div, div_eq_div_iff hN (mul_ne_zero (by simp) hN), mul_mul_mul_comm,
      mul_comm, ← mul_pow]
    simp
  · filter_upwards [self_mem_nhdsWithin] with a ha
    rw [Pi.div_apply, slope_def_field, slope_def_field, hf₀, hg₀, sub_zero, sub_zero,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr ha), div_inv_eq_mul, mul_comm,
      gaussHypergeometric_def]

end Complex
