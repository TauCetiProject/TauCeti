/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# The polygamma functions

The polygamma function `ψ⁽ⁿ⁾(z)` (`Complex.polygamma n z`) is the `n`-th derivative of the
digamma function `ψ = Γ′/Γ`, so `ψ⁽⁰⁾ = ψ` and `ψ⁽¹⁾ = ψ′` is the trigamma function. Like `ψ`, it
is holomorphic off the poles `0, -1, -2, …`, and for `n ≥ 1` it is the absolutely convergent
series

  `ψ⁽ⁿ⁾(z) = (-1)ⁿ⁺¹ n! ∑_{k ≥ 0} (k + z)^{-n-1}` (DLMF 5.15.1).

The series is obtained from Gauss' series `ψ′(z) = ∑_k (z + k)^{-2}`
(`Complex.hasSum_deriv_digamma`) by termwise differentiation, which is justified by its uniform
convergence on bounded sets.

## Main definitions

* `Complex.polygamma n z`: the polygamma function `ψ⁽ⁿ⁾(z) = iteratedDeriv n digamma z`.

## Main results

* `Complex.polygamma_zero`, `Complex.polygamma_one`: `ψ⁽⁰⁾ = ψ` and `ψ⁽¹⁾ = ψ′`.
* `Complex.deriv_polygamma`: `(ψ⁽ⁿ⁾)′ = ψ⁽ⁿ⁺¹⁾`.
* `Complex.analyticAt_polygamma`, `Complex.differentiableAt_polygamma`,
  `Complex.hasDerivAt_polygamma`: `ψ⁽ⁿ⁾` is holomorphic off the poles.
* `Complex.polygamma_ofReal`: at real points off the poles, in particular for `x > 0`, `ψ⁽ⁿ⁾(x)`
  is real, the `n`-th derivative of the real digamma function.
* `Complex.hasSum_polygamma`, `Complex.summable_norm_polygamma_series`: the series of `ψ⁽ⁿ⁾` for
  `n ≥ 1`, and its absolute convergence.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 2, §2.1, p. 39.
* R. Remmert, *Classical Topics in Complex Function Theory*, Springer, 1998, Ch. 2, §2.3, Cor. 2,
  p. 42.
* *NIST Digital Library of Mathematical Functions*, §5.15, equation 5.15.1.

The statements follow lean-DLMF (https://github.com/bjbraams/lean-DLMF),
`DLMF/Gamma/Polygamma.lean` (`DLMF.Gamma.polygamma`, `polygamma_eq_tsum`); the proof of the
series is adapted to Tau Ceti's Gauss series for `ψ′`.
-/

public section

open Filter Topology
open scoped Nat

namespace Complex

/-- The polygamma function `ψ⁽ⁿ⁾(z)`, the `n`-th derivative of the digamma function
(DLMF 5.15). At the poles `z = 0, -1, -2, …` it takes the junk value of `iteratedDeriv`. -/
noncomputable def polygamma (n : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv n digamma z

/-- The defining formula of `Complex.polygamma`. -/
theorem polygamma_def (n : ℕ) (z : ℂ) : polygamma n z = iteratedDeriv n digamma z := (rfl)

/-- `Complex.polygamma n` is the `n`-th iterated derivative of `digamma`. -/
theorem polygamma_eq_iteratedDeriv (n : ℕ) : polygamma n = iteratedDeriv n digamma := (rfl)

/-- The zeroth polygamma function is the digamma function. -/
@[simp]
theorem polygamma_zero : polygamma 0 = digamma := by
  rw [polygamma_eq_iteratedDeriv, iteratedDeriv_zero]

/-- The first polygamma function is the derivative of the digamma function (the trigamma
function). -/
@[simp]
theorem polygamma_one : polygamma 1 = deriv digamma := by
  rw [polygamma_eq_iteratedDeriv, iteratedDeriv_one]

/-- The derivative of `ψ⁽ⁿ⁾` is `ψ⁽ⁿ⁺¹⁾`. This holds at every point, the poles included, where
both sides are junk values. -/
@[simp]
theorem deriv_polygamma (n : ℕ) : deriv (polygamma n) = polygamma (n + 1) := by
  rw [polygamma_eq_iteratedDeriv, polygamma_eq_iteratedDeriv, iteratedDeriv_succ]

/-- The polygamma functions are analytic off the poles `0, -1, -2, …`. -/
theorem analyticAt_polygamma (n : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    AnalyticAt ℂ (polygamma n) z := by
  rw [polygamma_eq_iteratedDeriv, iteratedDeriv_eq_iterate]
  exact (analyticAt_digamma hz).iterated_deriv n

/-- The polygamma functions are differentiable off the poles `0, -1, -2, …`. -/
theorem differentiableAt_polygamma (n : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    DifferentiableAt ℂ (polygamma n) z :=
  (analyticAt_polygamma n hz).differentiableAt

/-- Off the poles, `ψ⁽ⁿ⁾` has derivative `ψ⁽ⁿ⁺¹⁾`. -/
theorem hasDerivAt_polygamma (n : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasDerivAt (polygamma n) (polygamma (n + 1) z) z := by
  simpa using (differentiableAt_polygamma n hz).hasDerivAt

/-- At a real point `x ∉ {0, -1, -2, …}`, in particular for `x > 0`, `ψ⁽ⁿ⁾(x)` is real: it is the
`n`-th derivative of the real digamma function. -/
theorem polygamma_ofReal (n : ℕ) {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) :
    polygamma n x = ((iteratedDeriv n Real.digamma x : ℝ) : ℂ) := by
  have hdiff : DifferentiableOn ℂ digamma {w : ℂ | ∀ m : ℕ, w ≠ -m} :=
    fun w hw ↦ (analyticAt_digamma hw).differentiableAt.differentiableWithinAt
  refine DifferentiableOn.iteratedDeriv_ofReal hdiff
    (isOpen_iff_mem_nhds.2 fun w hw ↦ eventually_ne_neg_natCast hw)
    (isOpen_iff_mem_nhds.2 fun y hy ↦ Real.eventually_ne_neg_natCast hy) (fun y hy m hm ↦ hy m ?_)
    (fun _ _ ↦ digamma_ofReal) n hx
  exact_mod_cast hm

/-! ### The series of `ψ⁽ⁿ⁾` -/

/-- The derivative of a term of the polygamma series of order `n` is the term of order
`n + 1`. -/
private theorem hasDerivAt_polygamma_term (n k : ℕ) {w : ℂ} (hw : (k : ℂ) + w ≠ 0) :
    HasDerivAt (fun w ↦ (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1))
      ((-1) ^ (n + 1 + 1) * ((n + 1)! : ℂ) / ((k : ℂ) + w) ^ (n + 1 + 1)) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ ((k : ℂ) + w) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * ((k : ℂ) + w) ^ n) w := by
    simpa [Function.comp_def] using
      (hasDerivAt_pow (n + 1) ((k : ℂ) + w)).comp w ((hasDerivAt_id w).const_add (k : ℂ))
  convert (h1.inv (pow_ne_zero _ hw)).const_mul ((-1) ^ (n + 1) * (n ! : ℂ)) using 1
  · ext w
    simp [div_eq_mul_inv]
  · rw [Nat.factorial_succ]
    field_simp
    push_cast
    ring

/-- The terms of the polygamma series of order `n` are bounded by `n! 2ⁿ⁺¹ / kⁿ⁺¹` at points
of norm at most `R`, for `k ≥ 2R`. -/
private theorem norm_polygamma_term_le (n : ℕ) {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) {k : ℕ}
    (hk : 2 * R ≤ k) :
    ‖(-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1)‖ ≤
      n ! * 2 ^ (n + 1) * (1 / (k : ℝ) ^ (n + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · -- For `k = 0` the bound forces `w = 0`, and both sides are `0`.
    have hw0 : w = 0 := norm_le_zero_iff.1 (by simp at hk; linarith)
    simp [hw0]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hnorm : (k : ℝ) / 2 ≤ ‖(k : ℂ) + w‖ := by
    have := norm_sub_norm_le (k : ℂ) (-w)
    rw [norm_neg, sub_neg_eq_add, norm_natCast] at this
    linarith
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast, norm_pow,
    div_eq_mul_inv, mul_assoc]
  gcongr
  rw [one_div, ← inv_pow, ← inv_pow, ← mul_pow]
  gcongr
  rw [inv_le_comm₀ ((half_pos hk0).trans_le hnorm) (by positivity), mul_inv, inv_inv]
  linarith

/-- The polygamma series of order `n ≥ 1` converges uniformly on every bounded set. -/
private theorem hasSumUniformlyOn_polygamma_term {n : ℕ} (hn : 1 ≤ n) {K : Set ℂ} {R : ℝ}
    (hK : ∀ w ∈ K, ‖w‖ ≤ R) :
    HasSumUniformlyOn (fun (k : ℕ) w ↦ (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1))
      (fun w ↦ ∑' k : ℕ, (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1)) K := by
  apply HasSumUniformlyOn.of_norm_le_summable_eventually
    (((Real.summable_one_div_nat_pow (p := n + 1)).2 (by omega)).mul_left
      ((n ! : ℝ) * 2 ^ (n + 1)))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop ⌈2 * R⌉₊] with k hk w hw
  exact norm_polygamma_term_le n (hK w hw) (Nat.ceil_le.1 hk)

/-- The polygamma series of order `n ≥ 1` converges absolutely at every point. At a pole
`z = -m`, the term `k = m` is `0` by the convention `x / 0 = 0`. -/
theorem summable_norm_polygamma_series {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖(-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + z) ^ (n + 1)‖ := by
  refine Summable.of_norm_bounded_eventually
    (((Real.summable_one_div_nat_pow (p := n + 1)).2 (by omega)).mul_left
      ((n ! : ℝ) * 2 ^ (n + 1))) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with k hk
  rw [norm_norm]
  exact norm_polygamma_term_le n le_rfl (Nat.ceil_le.1 hk)

/-- **The series of the polygamma functions**: for `n ≥ 1` and `z ∉ {0, -1, -2, …}`,
`ψ⁽ⁿ⁾(z) = (-1)ⁿ⁺¹ n! ∑_{k ≥ 0} (k + z)^{-n-1}` (DLMF 5.15.1). -/
theorem hasSum_polygamma {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasSum (fun k : ℕ ↦ (-1) ^ (n + 1) * n.factorial / ((k : ℂ) + z) ^ (n + 1))
      (polygamma n z) := by
  induction n, hn using Nat.le_induction generalizing z with
  | base => simpa [add_comm] using hasSum_deriv_digamma hz
  | succ n hn ih =>
    -- Differentiate the series of order `n` termwise on a ball around `z` free of poles, where
    -- it converges uniformly (Weierstrass).
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_ne_neg_natCast hz)
    have hkw {w : ℂ} (hw : w ∈ Metric.ball z ε) (k : ℕ) : (k : ℂ) + w ≠ 0 := by
      rw [ne_eq, add_comm, add_eq_zero_iff_eq_neg]
      exact hball hw k
    have hdiff (I : Finset ℕ) : DifferentiableOn ℂ
        (fun w ↦ ∑ k ∈ I, (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1))
        (Metric.ball z ε) :=
      DifferentiableOn.fun_sum fun k _ w hw ↦
        (hasDerivAt_polygamma_term n k (hkw hw k)).differentiableAt.differentiableWithinAt
    have hU := hasSumUniformlyOn_polygamma_term hn (K := Metric.ball z ε) (R := ‖z‖ + ε)
      fun w hw ↦ by linarith [norm_le_norm_add_norm_sub' w z, (mem_ball_iff_norm.mp hw).le]
    have hlim :=
      ((hasSumUniformlyOn_iff_tendstoUniformlyOn.mp hU).tendstoLocallyUniformlyOn.deriv
        (Eventually.of_forall hdiff) Metric.isOpen_ball).tendsto_at (Metric.mem_ball_self hε)
    -- Near `z`, the series of order `n` is `ψ⁽ⁿ⁾`, so their derivatives agree at `z`.
    have hsum : deriv (fun w ↦ ∑' k : ℕ, (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1))
        z = polygamma (n + 1) z := by
      have heq : (fun w ↦ ∑' k : ℕ, (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1))
          =ᶠ[𝓝 z] polygamma n := by
        filter_upwards [eventually_ne_neg_natCast hz] with w hw
        exact (ih hw).tsum_eq
      rw [heq.deriv_eq, deriv_polygamma]
    rw [hsum] at hlim
    have hterm (k : ℕ) := hasDerivAt_polygamma_term n k (hkw (Metric.mem_ball_self hε) k)
    refine hlim.congr fun I ↦ ?_
    rw [Function.comp_apply, deriv_fun_sum fun k _ ↦ (hterm k).differentiableAt]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm k).deriv

end Complex
