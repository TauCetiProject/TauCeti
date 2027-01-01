/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.Order.Monotone.JointContinuity

/-!
# Power-law asymptotics

## Rescaling power-weighted limits

If `x ^ α * f x` tends to `C` at positive infinity, then `x ^ α * f (c * x)` tends to
`C / c ^ α` for `c > 0`, and a fixed translation of `f` preserves the constant `C`.
For a positive exponent, a finite power-law limit also implies that `f` tends to zero, and that
`t * f (x * t ^ (1 / α))` tends to `C * x ^ (-α)` as `t → ∞`, for every `x > 0`.
These facts transfer power-law tail constants between proportional or translated thresholds.

## Comparison with `exp ‖s‖ ^ b` at infinity

On a seminormed group, as `‖s‖ → ∞`:

* `exp (c * ‖s‖ ^ a)` is `O(exp ‖s‖ ^ b)` whenever `a < b`, for every real `c`;
* every power `‖s‖ ^ n` is `O(exp ‖s‖ ^ b)` whenever `0 < b`, and `o(exp (c ‖s‖))` whenever
  `0 < c`, so a polynomial weight turns `O(exp (-c ‖s‖))` decay into `O(exp (-a ‖s‖))` decay for
  every `a < c`;
* `‖s‖ ^ a` is `o(‖s‖ ^ b)` whenever `a < b`, as is `x ^ a` against `x ^ b` for real `x → ∞`
  (so eventually `K * x ^ a ≤ x ^ b` for every constant `K`), and `O(‖s‖ ^ b)` (resp. `O(x ^ b)`)
  whenever `a ≤ b`; in particular `√‖s‖ = o(s)`, `‖s‖ ^ a` tends to `0` whenever `a < 0`, a map
  that is `O(‖s‖ ^ σ)` with `σ < 1` is `o(‖s‖)` (`TauCeti.isLittleO_norm_of_isBigO_norm_rpow`),
  and `√x / (x ^ a) ^ k → 0` for real `x → ∞` whenever `1 / 2 < a k`. On a half-line `[t₀, ∞)`,
  `x ^ a = O(x ^ b)` holds uniformly for `a ≤ b` and `0 < t₀`
  (`TauCeti.isBigO_rpow_rpow_Ici`), and `(x ^ 2 - 1)⁻¹ = O(x ^ (-2))` for `1 < t₀`
  (`TauCeti.isBigO_inv_sq_sub_one_Ici`);
* if `‖s‖ = O(‖ψ s‖)`, then `ψ s` tends to infinity (`TauCeti.tendsto_cobounded_of_isBigO_id`),
  as it does when `ψ s - s = o(‖s‖)` (`TauCeti.tendsto_cobounded_of_isLittleO_sub`), and
  `‖ψ s‖ ^ a` is `O(‖s‖ ^ a)` whenever `a ≤ 0`
  (`TauCeti.isBigO_norm_comp_rpow_norm_rpow_cobounded`); on `ℝ`, an affine change of variable
  `x ↦ a + x c` with `c ≠ 0` preserves growth or decay of order `|x| ^ s` at infinity for every
  real `s` (`Asymptotics.IsBigO.comp_add_mul_rpow_cocompact`).

The first three are the comparisons behind the order of growth of an entire function; the last
controls the decay of a weight under a change of coordinates near infinity.

## Absorbing a small power loss

For `τ > 0` and every real `A`, `(1 + x ^ τ) ^ A` is `Θ(x ^ (τ A))` as `x → ∞`
(`TauCeti.isTheta_one_add_rpow_rpow_atTop`). Consequently, suppose that for every natural `N` and
every small `τ > 0`, `g x = O(x ^ a (1 + x ^ τ) ^ A + x ^ (B - N τ))`, with implied constants that
may depend on `N` and `τ`. Then `g x = O(x ^ b)` for every `b > a`
(`TauCeti.isBigO_rpow_atTop_of_forall_isBigO_rpow_mul_one_add_rpow_add_rpow`): one first fixes
`τ` so small that the loss `x ^ (τ A)` stays below `x ^ (b - a)`, and only then the order `N` so
large that `x ^ (B - N τ)` is at most `x ^ b`. This is how a saving `m` in an estimate whose error
terms carry a truncation height `x ^ τ` and a decay order `N` becomes a saving `m / 2` with the
same quantifier order, as in the comparison of a probe with its Mellin integral in the cubic-theta
method for zero-free half-planes.

## Positive powers near zero

As `h → 0⁺`, a positive power `h ^ θ` tends to zero (`TauCeti.tendsto_rpow_nhdsGT_zero`), so
every function `f = O(h ^ θ)`, in particular every multiple `A * h ^ θ`, falls below any positive
constant, and every quotient
`h ^ θ / a` tends to zero as `h → 0` (`TauCeti.tendsto_rpow_div_const_nhds_zero`). This is how
polynomial rates in a small scale `h` become inequalities for all small `h`. Power laws multiply: if
`f = O(h ^ a)` and `g = O(h ^ b)` as `h → 0⁺`, then `f * g = O(h ^ (a + b))`, and a bound
`f = O(h ^ a)` weakens to `f = O(h ^ c)` for every `c ≤ a`; at `+∞` it weakens to
`f = O(x ^ c)` for every `c ≥ a`. Likewise, near a point `w` of a normed group, a bound
`f = O(‖x - w‖ ^ a)` within a set avoiding `w` weakens to `f = O(‖x - w‖ ^ c)` for
every `c ≤ a`. On a seminormed group, a function that tends to `0` as `x → 0` is `o(‖x‖ ^ α)` for
every `α ≤ 0` (`Filter.Tendsto.isLittleO_norm_rpow_of_nonpos`).

## Power laws along the natural numbers

If `u n = O(n ^ e)` as `n → ∞`, for a real exponent `e`, then `‖u n‖ ≤ C * (1 + n) ^ e` for every
`n`, including `n = 0`, with one constant `C`
(`Asymptotics.IsBigO.exists_norm_le_mul_one_add_rpow`). This is how a growth bound on the
coefficients of a series becomes a bound on all of them.

## Complex powers of a positive real variable

Along any filter eventually in `(0, ∞)`, the complex power `t ^ w` of the real variable `t` is
`O(t ^ Re w)`, so a bound by `t ^ w` is a bound by the real power `t ^ Re w`
(`Asymptotics.IsBigO.trans_ofReal_cpow_rpow`). Likewise, along any filter on `ℂ`, a bound by
`z ^ w` is a bound by `‖z‖ ^ (Re w)` (`Asymptotics.IsBigO.trans_cpow_rpow`).
For `t > 0` and a vector `x` of a complex normed space,
`‖x‖ = t ^ Re ν * ‖t ^ (-ν) • x‖` (`Complex.norm_eq_rpow_mul_norm_ofReal_cpow_neg_smul`), so if
`t ^ (-ν) • g t` converges along a filter eventually in `(0, ∞)`, then `g = O(t ^ Re ν)` along it
(`Filter.Tendsto.isBigO_rpow_re`).
Along any filter on `ℝ`, multiplying by the variable raises the exponent of a bound
`f = O(t ^ a)` by one (`Asymptotics.IsBigO.ofReal_mul_rpow`).
For natural `n ≠ 0`,
`‖ρ ^ n * n ^ α‖ = ‖ρ‖ ^ n * n ^ Re α` and
`‖ρ ^ n * n ^ α * n⁻ᴹ‖ = ‖ρ‖ ^ n * n ^ (Re α - M)`. As `n → ∞`, `ρ ^ n * n ^ α = o(r ^ n)` whenever
`‖ρ‖ < r`, `r ^ n = o(ρ ^ n * n ^ α)` whenever `‖r‖ < ‖ρ‖`, `ρ ^ n * n ^ α` is eventually nonzero
whenever `ρ ≠ 0`, and `‖ρ‖ ^ n * n ^ β = o(ρ ^ n * n ^ α)`
whenever `β < Re α`. If `u n ∼ ρ ^ n * n ^ α` with `ρ ≠ 0`, then
`‖u n‖ / (‖ρ‖ ^ n * n ^ Re α) → 1` and, for each fixed shift `j`,
`‖ρ‖ ^ k * k ^ Re α / ‖u (k + j)‖ → ‖ρ‖⁻ʲ`. A sequence `v` with `v n / u n = O(θ ^ n)` for some
`0 ≤ θ < 1` is `O(‖ρ‖ ^ n * n ^ (Re α - N))` for every `N`.

## Families bounded by integer powers

A family whose norms are bounded by `r ^ g a`, with `1 < r` and integer exponents `g a → -∞`,
tends to zero. This is how valuation bounds on coefficients give convergence of series.

## Powers against growing exponentials

For `b > 0` and every real `s`, also negative, `x ^ s * exp (b * x ^ 2)` tends to `+∞` as `x → +∞`
(`Real.tendsto_rpow_mul_exp_mul_sq_atTop`). For all real `s` and `r`, `x ^ s = o(exp x * x ^ r)`
(`Real.isLittleO_rpow_exp_mul_rpow`).

## Powers against an exponential

The functions `x ^ s * exp (b * x)` with real `s` and `b` separate powers from exponentials: such a
function has a nonzero limit as `x → +∞` only if `s = 0` and `b = 0`
(`Real.eq_zero_and_eq_zero_of_tendsto_rpow_mul_exp`).

## Rounded logarithmic orders

For every real `B` and every `s > 0`, the rounded-up orders `⌈B * log x⌉₊` are `o(x ^ s)`, and so
are the shifted orders `⌈B * log (x + c)⌉₊` for every real `c`. This is how orders of logarithmic
size are chosen in the moment method for the largest eigenvalue of a random matrix. Along the
natural numbers, if `log (n + 1) ^ 2 * K n` tends to zero, so does
`⌈B * log (n + 1)⌉₊ * √(max (K n) 0)`
(`Real.tendsto_natCeil_mul_log_add_one_mul_sqrt_atTop_nhds_zero`). For every `s < 1`, the
rounded-up powers `⌈x ^ s⌉₊` are `o(x / log x)`
(`Real.tendsto_natCeil_rpow_div_mul_log_atTop_nhds_zero`); this is how a polynomial number of
exceptional singular values is shown to carry a vanishing logarithmic mass. For `β > 0`, rounding
up `x ^ β⁻¹` does not change its power `β` to first order: `⌈x ^ β⁻¹⌉₊ ^ β ∼ x`
(`Real.tendsto_natCeil_rpow_inv_rpow_div_atTop_nhds_one`).

## Powers of a fixed base tending to one

For `q > 1` and a nonzero real base `b`, the powers `b ^ (a / q ^ n)` tend to one.
For `B ≠ 0`, the power `B ^ q⁻¹` tends to `1` as the real number `q` tends to `∞`. Along the natural
numbers, `B ^ (1 / n)` tends to `1`, and `(c ^ n * B) ^ (1 / n)` tends to `c` for `c ≥ 0`.

## Comparing exponents

If `(n + 1) ^ a ≤ C (n + 1) ^ b` for every natural number `n`, then `a ≤ b`: a power with a
larger exponent outgrows every constant multiple of a smaller one. Symmetrically, if
`t ^ a ≤ C t ^ b` for every `t ∈ (0, T]`, `T > 0`, then `b ≤ a`: near zero a power with a smaller
exponent dominates every constant multiple of a larger one.

## Logarithmic comparisons

At positive infinity, `(1 + r) log (2 + r)` is `o(r ^ p)` for every `p > 1`, and any negative real
power `x ^ r` (`r < 0`) is `o((log x)⁻¹)`.

Any fixed multiple of a real power of `log x` is eventually less than any positive power of `x`
(`TauCeti.eventually_mul_log_rpow_lt_rpow`, and `TauCeti.eventually_mul_log_pow_le_rpow` for natural
powers), the inequality form of Mathlib's `isLittleO_log_rpow_rpow_atTop`. Consequently, for `0 < δ`
and `β < δ`, an exponential `exp (x ^ δ)` eventually dominates
`x ^ κ * (A * log x + B * exp (D * x ^ β))` for all real coefficients
(`TauCeti.eventually_rpow_mul_log_add_exp_le_exp_rpow`); in particular every real power `x ^ a` is
eventually at most `exp (x ^ δ)` (`TauCeti.eventually_rpow_le_exp_rpow`).
Similarly a factor `1 + (log x) ^ 2` costs an arbitrarily small power
(`TauCeti.eventually_rpow_mul_one_add_log_sq_le_rpow`), and a natural number whose logarithm is
at least `x ^ a`, `a > 0`, eventually exceeds every `K * x ^ r + C`, uniformly in the number
(`TauCeti.eventually_forall_natCast_gt_of_rpow_le_log`).

## Power windows

A nonempty window `[y, y ^ J]` with `1 < y` has `0 < J`, and its points satisfy
`x ^ (1 / J) ≤ y`. Hence a statement holding eventually in `x` for all `y ≥ x ^ (1 / J)` holds
eventually in `y` throughout the window `[y, y ^ J]`
(`TauCeti.eventually_forall_mem_Icc_rpow_of_forall_ge_rpow_one_div`).

## Powers outgrowing geometric sequences

For every real `C` and every natural number `r ≥ 4 C ^ 2`, `C ^ r r ^ ((1 - r) / 2) < 1`: the
power `r ^ (r / 2)` outgrows every geometric sequence. This is the final contradiction of Gelfond's
proof of the Gelfond–Schneider theorem.

## Exponential limits of rescaled powers

For all reals `a` and `b`, `(1 + a / x) ^ (b * x)` converges to `Real.exp (a * b)` as the real
number `x` tends to infinity (`Real.tendsto_one_add_div_rpow_mul_exp`). If `N * t ^ 2 → 0` for
natural numbers `N`, then `((1 - t) * exp t) ^ N → 1` (`Filter.Tendsto.one_sub_mul_exp_pow`):
the powers `(1 - t) ^ N` and `exp (-(N * t))` have ratio tending to one.

## Polynomial factors against exponentials

If `b < c`, then `K (1 + t²)ᴺ e^{-c t}` is eventually less than `a e^{-b t}`, for every `a > 0`
(`Real.eventually_mul_one_add_sq_pow_mul_exp_lt`). This absorbs the polynomial losses of
semiclassical estimates into the exponential rate.

## A power saving against two logarithms

The logarithm of an affine function is `O(log x)`: `log (a + b * x) = O(log x)` as `x → ∞` for
all real `a` and `b` (`Real.isBigO_log_add_mul_log_atTop`).

For `δ > 0` and every real `c`, `L ^ (1 - δ) * log (1 + L / c) = o(L / log L)` as `L → ∞`
(`Real.isLittleO_rpow_one_sub_mul_log_one_add_div_div_log_atTop`): the saving `L ^ (-δ)` beats
the two logarithms, each of which is `O(log L)`. This makes the contribution of the small primes
negligible in the maximal order of the divisor function.

## Limits of a power law in the ratio of two radii

A decay estimate `E(r) ≤ C (r / b)^α`, with `0 < α`, for a quantity on a ball of radius `r`
compared with a ball of radius `b ≥ r`, is used in two limits. Letting the outer radius `b` tend
to infinity: if `x ≤ C (r / b)^α` for every `b ≥ r`, then `x ≤ 0`
(`Real.nonpos_of_forall_le_mul_div_rpow`); this is how a Liouville theorem shows that a
finite-energy solution has no energy on a ball. Letting the inner radius `r` tend to zero: for
every `δ > 0` some `r ∈ (0, b]` has `C (r / b)^α < δ` (`Real.exists_mem_Ioc_mul_div_rpow_lt`);
this is how energy is shown not to concentrate at a point.

## Moving-point limits of powers

If `F · y` is eventually monotone near `c` and converges pointwise to `s ↦ s ^ p` near `c`, then
`F (x j) (nidx j) → c ^ p` whenever `x j → c` and `nidx j` tends to the index filter
(`TauCeti.tendsto_comp_nhds_of_monotoneOn_rpow`).
-/

public section

open Filter Real
open scoped Topology

/-- Rescaling the argument by a positive constant divides a power-weighted limit by the
corresponding power of that constant. The exponent may be any real number. -/
theorem Filter.Tendsto.rpow_mul_comp_const_mul {f : ℝ → ℝ} {α C c : ℝ}
    (hf : Tendsto (fun x : ℝ ↦ x ^ α * f x) atTop (𝓝 C)) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ α * f (c * x)) atTop (𝓝 (C / c ^ α)) := by
  have ht := hf.comp (tendsto_id.const_mul_atTop hc)
  apply (ht.div_const (c ^ α)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_apply, id_eq]
  rw [mul_rpow hc.le hx]
  field_simp [(rpow_pos_of_pos hc α).ne']

/-- A real function with a finite power-law limit of positive exponent tends to zero. -/
theorem Filter.Tendsto.tendsto_zero_of_rpow_mul {f : ℝ → ℝ} {α C : ℝ}
    (h : Tendsto (fun x : ℝ ↦ x ^ α * f x) atTop (𝓝 C)) (hα : 0 < α) :
    Tendsto f atTop (𝓝 0) := by
  have hlim := h.mul (tendsto_rpow_neg_atTop hα)
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_neg hx.le]
  field_simp [(Real.rpow_pos_of_pos hx α).ne']

/-- **Power laws at the scale `t ^ (1 / α)`.** If `x ^ α * f x → c` as `x → ∞`, where `α > 0`,
then `t * f (x * t ^ (1 / α)) → c * x ^ (-α)` as `t → ∞`, for every `x > 0`. -/
theorem Filter.Tendsto.mul_comp_mul_rpow_inv {f : ℝ → ℝ} {α c : ℝ}
    (h : Tendsto (fun x : ℝ ↦ x ^ α * f x) atTop (𝓝 c)) (hα : 0 < α) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ t * f (x * t ^ α⁻¹)) atTop (𝓝 (c * x ^ (-α))) := by
  rw [rpow_neg hx.le, ← div_eq_mul_inv]
  refine ((h.rpow_mul_comp_const_mul hx).comp (tendsto_rpow_atTop (inv_pos.2 hα))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Function.comp_apply, rpow_inv_rpow ht hα.ne']

/-- A fixed translation of a real function preserves its finite power-law constant at infinity,
for any real exponent. -/
theorem Filter.Tendsto.rpow_mul_comp_add {f : ℝ → ℝ} {α C : ℝ}
    (h : Tendsto (fun x : ℝ ↦ x ^ α * f x) atTop (𝓝 C)) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ α * f (x + c)) atTop (𝓝 C) := by
  have hshift : Tendsto (fun x : ℝ ↦ x + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c tendsto_id
  have hratio : Tendsto (fun x : ℝ ↦ x / (x + c)) atTop (𝓝 1) := by
    simpa using TauCeti.tendsto_add_div_add_atTop (0 : ℝ) c
  have hlim := (hratio.rpow_const (p := α) (Or.inl one_ne_zero)).mul (h.comp hshift)
  simp only [Real.one_rpow, one_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c)] with x hx hxc
  have hx' : 0 < x + c := by linarith
  simp only [Function.comp_apply]
  rw [Real.div_rpow hx.le hx'.le]
  field_simp [(Real.rpow_pos_of_pos hx' α).ne']

open Asymptotics Bornology

namespace TauCeti

/-- A positive power of `h` tends to `0` as `h → 0⁺`. -/
theorem tendsto_rpow_nhdsGT_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun h : ℝ ↦ h ^ θ) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_id.rpow_const_nhds_zero hθ).mono_left nhdsWithin_le_nhds

/-- On a seminormed group, a function that tends to zero at the origin is `o(‖x‖ ^ α)` there for
every `α ≤ 0`. -/
theorem _root_.Filter.Tendsto.isLittleO_norm_rpow_of_nonpos {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {α : ℝ} (hf : Tendsto f (𝓝 0) (𝓝 0)) (hα : α ≤ 0) :
    f =o[𝓝 0] fun x ↦ ‖x‖ ^ α := by
  have hf' : Tendsto (fun x ↦ ‖f x‖) (𝓝 0) (𝓝 0) := by simpa using hf.norm
  refine .of_bound fun ε hε ↦ ?_
  filter_upwards [hf'.eventually_le_const hε, Metric.ball_mem_nhds (0 : E) one_pos] with x hx hx1
  rw [mem_ball_zero_iff] at hx1
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · -- A point of norm zero has the same neighbourhoods as the origin, so `f` has norm zero there.
    have hnhds : 𝓝 x = 𝓝 0 := Metric.inseparable_iff.2 (by simpa using h0.symm)
    have : ‖f x‖ = 0 := tendsto_nhds_unique (tendsto_pure_nhds (fun x ↦ ‖f x‖) x)
      (hf'.mono_left (hnhds ▸ pure_le_nhds x))
    rw [this]
    positivity
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hx.trans (le_mul_of_one_le_right hε.le
      (one_le_rpow_of_pos_of_le_one_of_nonpos h0 hx1.le hα))

/-- A function bounded by a positive power of `h` is eventually below every positive bound as
`h → 0⁺`. -/
theorem eventually_lt_of_isBigO_rpow {f : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hf : f =O[𝓝[>] 0] fun h ↦ h ^ θ) {c : ℝ} (hc : 0 < c) : ∀ᶠ h in 𝓝[>] 0, f h < c :=
  (hf.trans_tendsto <| tendsto_rpow_nhdsGT_zero hθ).eventually (gt_mem_nhds hc)

/-- Near `0⁺`, a positive power of `h` with any coefficient is below any positive constant. -/
theorem eventually_mul_rpow_lt_nhdsGT_zero {θ : ℝ} (hθ : 0 < θ) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), A * h ^ θ < c :=
  eventually_lt_of_isBigO_rpow hθ (isBigO_const_mul_self A _ _) hc

/-- A positive power of `x`, divided by any constant, tends to `0` as `x → 0`. -/
theorem tendsto_rpow_div_const_nhds_zero {θ : ℝ} (hθ : 0 < θ) (a : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ θ / a) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_id.rpow_const_nhds_zero hθ).div_const a

/-- Along a filter eventually in `(0, ∞)`, the complex power `t ^ w` and the real power
`t ^ Re w` have the same norm, so each is `O` of the other. -/
theorem isTheta_ofReal_cpow_rpow {l : Filter ℝ} (hl : ∀ᶠ t in l, 0 < t) (w : ℂ) :
    (fun t : ℝ ↦ (t : ℂ) ^ w) =Θ[l] fun t ↦ t ^ w.re :=
  IsTheta.of_norm_eventuallyEq <| hl.mono fun _ ht ↦ Complex.norm_cpow_eq_rpow_re_of_pos ht _

/-- For `t > 0`, `‖x‖ = t ^ Re ν * ‖t ^ (-ν) • x‖`: a vector is bounded by `C t ^ Re ν` exactly
when its product with `t ^ (-ν)` is bounded by `C`. -/
theorem _root_.Complex.norm_eq_rpow_mul_norm_ofReal_cpow_neg_smul {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {ν : ℂ} {t : ℝ} (ht : 0 < t) (x : E) :
    ‖x‖ = t ^ ν.re * ‖(t : ℂ) ^ (-ν) • x‖ := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re, Real.rpow_neg ht.le,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne']

/-- If `t^{-ν} g(t)` converges along a filter eventually in `(0, ∞)`, such as `atTop` or `𝓝[>] 0`,
for any complex `ν`, then `g(t) = O(t^{Re ν})` along that filter. -/
theorem _root_.Filter.Tendsto.isBigO_rpow_re {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {l : Filter ℝ} {g : ℝ → E} {ν : ℂ} {A : E}
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • g t) l (𝓝 A)) (hl : ∀ᶠ t in l, 0 < t) :
    g =O[l] fun t ↦ t ^ ν.re := by
  refine IsBigO.of_bound (‖A‖ + 1) ?_
  filter_upwards [hA.norm.eventually (gt_mem_nhds (lt_add_one ‖A‖)), hl] with t hbound ht
  rw [Complex.norm_eq_rpow_mul_norm_ofReal_cpow_neg_smul (ν := ν) ht,
    Real.norm_of_nonneg (by positivity), mul_comm]
  gcongr

/-- For `ν ≠ -1` the real power `x ^ (Re ν + 1)` is `O(x ^ (ν + 1) / (ν + 1))` at `+∞`. -/
theorem isBigO_rpow_ofReal_cpow_div {ν : ℂ} (hn : ν + 1 ≠ 0) :
    (fun x : ℝ ↦ x ^ (ν.re + 1)) =O[atTop] fun x : ℝ ↦ (x : ℂ) ^ (ν + 1) / (ν + 1) := by
  have h := (isTheta_ofReal_cpow_rpow (eventually_gt_atTop 0) (ν + 1)).symm.isBigO
  replace h := h.const_mul_right (inv_ne_zero hn)
  simpa only [Complex.add_re, Complex.one_re, div_eq_inv_mul] using h

/-- The norm of `ρ ^ n * n ^ α` is `‖ρ‖ ^ n * n ^ Re α` for `n ≠ 0`. -/
theorem norm_pow_mul_cpow (ρ α : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ‖ρ ^ n * (n : ℂ) ^ α‖ = ‖ρ‖ ^ n * (n : ℝ) ^ α.re := by
  rw [norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]

/-- The norm of `ρ ^ n * n ^ α * n⁻ᴹ` is `‖ρ‖ ^ n * n ^ (Re α - M)` for `n ≠ 0`. -/
theorem norm_pow_mul_cpow_mul_inv_pow (ρ α : ℂ) (M : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ‖ρ ^ n * (n : ℂ) ^ α * (n : ℂ)⁻¹ ^ M‖ = ‖ρ‖ ^ n * (n : ℝ) ^ (α.re - M) := by
  have hn' : (0 : ℝ) < n := by positivity
  simp [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Real.rpow_sub hn',
    Real.rpow_natCast, div_eq_mul_inv, mul_assoc]

/-- The comparison `ρⁿ n^α = o(rⁿ)` for `‖ρ‖ < r`. -/
theorem isLittleO_pow_mul_cpow_pow_of_norm_lt {ρ : ℂ} (α : ℂ) {r : ℝ} (h : ‖ρ‖ < r) :
    (fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α) =o[atTop] fun n ↦ r ^ n := by
  have hlo := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (R := ℝ) ⌈α.re⌉₊
    (show ‖‖ρ‖‖ < r by rwa [norm_norm])
  refine IsBigO.trans_isLittleO ?_ hlo
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [norm_pow_mul_cpow ρ α (by omega), one_mul, Real.norm_of_nonneg (by positivity),
    mul_comm ((n : ℝ) ^ _)]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hn' (Nat.le_ceil _)).trans_eq
    (Real.rpow_natCast _ _)) (by positivity)

/-- The comparison `rⁿ = o(ρⁿ n^α)` for `‖r‖ < ‖ρ‖`. -/
theorem isLittleO_pow_pow_mul_cpow_of_norm_lt {ρ : ℂ} (α : ℂ) {r : ℝ} (h : ‖r‖ < ‖ρ‖) :
    (fun n : ℕ ↦ r ^ n) =o[atTop] fun n ↦ ρ ^ n * (n : ℂ) ^ α := by
  set k := ⌈-α.re⌉₊
  have hlo := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (R := ℝ) k h
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [hlo.bound hε, eventually_ge_atTop 1] with n hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  simp only [norm_mul, norm_pow, Real.norm_natCast, norm_norm] at hn
  rw [norm_pow_mul_cpow ρ α (by omega), norm_pow]
  -- `‖r‖ⁿ ≤ ε ‖ρ‖ⁿ n⁻ᵏ ≤ ε ‖ρ‖ⁿ n^{Re α}`
  have hpow : ((n : ℝ) ^ k)⁻¹ ≤ (n : ℝ) ^ α.re := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith [Nat.le_ceil (-α.re)])
  calc ‖r‖ ^ n = ((n : ℝ) ^ k * ‖r‖ ^ n) * ((n : ℝ) ^ k)⁻¹ := by field_simp
    _ ≤ (ε * ‖ρ‖ ^ n) * (n : ℝ) ^ α.re := mul_le_mul hn hpow (by positivity) (by positivity)
    _ = ε * (‖ρ‖ ^ n * (n : ℝ) ^ α.re) := by ring

/-- For `ρ ≠ 0`, `ρⁿ n^α` is eventually nonzero; it vanishes only at `n = 0` when `α ≠ 0`. -/
theorem eventually_pow_mul_cpow_ne_zero {ρ : ℂ} (α : ℂ) (hρ : ρ ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ρ ^ n * (n : ℂ) ^ α ≠ 0 :=
  (eventually_ne_atTop 0).mono fun n hn ↦ by simp [hρ, hn]

/-- If `u n ∼ ρⁿ n^α` with `ρ ≠ 0`, then `‖u n‖ / (‖ρ‖ⁿ n^{Re α}) → 1`. -/
theorem tendsto_norm_div_of_isEquivalent_pow_mul_cpow {u : ℕ → ℂ} {ρ α : ℂ} (hρ : ρ ≠ 0)
    (hu : u ~[atTop] fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α) :
    Tendsto (fun n : ℕ ↦ ‖u n‖ / (‖ρ‖ ^ n * (n : ℝ) ^ α.re)) atTop (𝓝 1) := by
  have h := ((isEquivalent_iff_tendsto_one (eventually_pow_mul_cpow_ne_zero α hρ)).1 hu).norm
  rw [norm_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Pi.div_apply, norm_div, norm_pow_mul_cpow ρ α hn]

/-- If `u n ∼ ρⁿ n^α` with `ρ ≠ 0`, then for every fixed shift `j`,
`‖ρ‖ᵏ k^{Re α} / ‖u (k + j)‖ → ‖ρ‖⁻ʲ`. -/
theorem tendsto_div_norm_add_of_isEquivalent_pow_mul_cpow {u : ℕ → ℂ} {ρ α : ℂ} (hρ : ρ ≠ 0)
    (hu : u ~[atTop] fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α) (j : ℕ) :
    Tendsto (fun k : ℕ ↦ ‖ρ‖ ^ k * (k : ℝ) ^ α.re / ‖u (k + j)‖) atTop (𝓝 (‖ρ‖ ^ j)⁻¹) := by
  have he := (tendsto_norm_div_of_isEquivalent_pow_mul_cpow hρ hu).comp (tendsto_add_atTop_nat j)
  have hc : Tendsto (fun k : ℕ ↦ ((k : ℝ) / (k + j)) ^ α.re) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (j : ℝ)).rpow_const (Or.inl one_ne_zero)
  have h := (hc.div he one_ne_zero).div_const (‖ρ‖ ^ j)
  rw [div_one, one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hR : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.2 hρ
  have hkj : ((k : ℝ) + j) ^ α.re ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  simp only [Pi.div_apply, Function.comp_apply]
  push_cast
  rw [Real.div_rpow hk'.le (by positivity)]
  rcases eq_or_ne ‖u (k + j)‖ 0 with h0 | h0
  · simp [h0]
  · field_simp [hR, hkj, h0]
    ring

/-- If `w n ∼ ρⁿ n^α` with `ρ ≠ 0` and `v n / w n = O(θⁿ)` with `0 ≤ θ < 1`, then
`v n = O(‖ρ‖ⁿ n^{Re α - N})` for every `N`: a geometric factor `θⁿ` beats every power of `n`. -/
theorem isBigO_norm_pow_mul_rpow_of_isBigO_div_pow {w v : ℕ → ℂ} {ρ α : ℂ} {θ : ℝ}
    (hρ : ρ ≠ 0) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hw : w ~[atTop] fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α)
    (hvw : (fun n ↦ v n / w n) =O[atTop] fun n ↦ θ ^ n) (N : ℕ) :
    v =O[atTop] fun n ↦ ‖ρ‖ ^ n * (n : ℝ) ^ (α.re - N) := by
  have h₁ : v =O[atTop] fun n ↦ θ ^ n * ‖ρ ^ n * (n : ℂ) ^ α‖ :=
    (hvw.mul hw.isBigO.norm_right).congr' (by
      filter_upwards [hw.eventually_ne_zero (eventually_pow_mul_cpow_ne_zero α hρ)] with n hn
      exact div_mul_cancel₀ (v n) hn) EventuallyEq.rfl
  refine h₁.trans (IsBigO.of_bound 1 ?_)
  have hθ : |θ| < 1 := by rwa [abs_of_nonneg hθ0]
  filter_upwards [eventually_ge_atTop 1, (tendsto_pow_const_mul_const_pow_of_abs_lt_one N
    hθ).eventually (eventually_le_nhds one_pos)] with n hn hθn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hθn' : θ ^ n ≤ 1 / (n : ℝ) ^ N := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hθn
  rw [norm_pow_mul_cpow ρ α (by omega), one_mul, Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg hθ0 n) (by positivity)), Real.norm_of_nonneg (by positivity),
    Real.rpow_sub hn', Real.rpow_natCast]
  calc θ ^ n * (‖ρ‖ ^ n * (n : ℝ) ^ α.re) ≤ 1 / (n : ℝ) ^ N * (‖ρ‖ ^ n * (n : ℝ) ^ α.re) :=
        mul_le_mul_of_nonneg_right hθn' (by positivity)
    _ = ‖ρ‖ ^ n * ((n : ℝ) ^ α.re / (n : ℝ) ^ N) := by ring

/-- For `a < b` and any constant `K`, eventually `K * x ^ a ≤ x ^ b` as `x → ∞`. -/
theorem eventually_const_mul_rpow_le_rpow {a b : ℝ} (hab : a < b) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop K,
    eventually_gt_atTop 0] with x hx hx0
  calc K * x ^ a ≤ x ^ (b - a) * x ^ a :=
        mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _)
    _ = x ^ b := by rw [← Real.rpow_add hx0, sub_add_cancel]

variable {E : Type*} [SeminormedAddCommGroup E]

/-- For `a < b` and any real `c`, `exp (c * ‖s‖ ^ a)` is `O(exp ‖s‖ ^ b)` as `‖s‖ → ∞`. -/
theorem isBigO_exp_mul_norm_rpow (c : ℝ) {a b : ℝ} (hab : a < b) :
    (fun s : E ↦ Real.exp (c * ‖s‖ ^ a)) =O[cobounded E] fun s ↦ Real.exp (‖s‖ ^ b) := by
  refine Real.isBigO_exp_comp_exp_comp.2 (isBoundedUnder_of_eventually_le (a := 0) ?_)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually
    (eventually_const_mul_rpow_le_rpow hab c)] with s hs
  simpa using hs

/-- For `b > 0`, every power `‖s‖ ^ n` is `O(exp ‖s‖ ^ b)` as `‖s‖ → ∞`. -/
theorem isBigO_norm_pow_exp_norm_rpow (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (fun s : E ↦ ‖s‖ ^ n) =O[cobounded E] fun s ↦ Real.exp (‖s‖ ^ b) := by
  have h : (fun x : ℝ ↦ x ^ n) =O[atTop] fun x ↦ Real.exp (x ^ b) := by
    refine ((isLittleO_rpow_exp_atTop (n / b)).comp_tendsto
      (tendsto_rpow_atTop hb)).isBigO.congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Function.comp_apply, ← Real.rpow_mul hx, mul_div_cancel₀ _ hb.ne', Real.rpow_natCast]
  exact h.comp_tendsto tendsto_norm_cobounded_atTop

/-- For `c > 0`, every power `‖s‖ ^ n` is `o(exp (c ‖s‖))` as `‖s‖ → ∞`. -/
theorem isLittleO_norm_pow_exp_mul_norm (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun s : E ↦ ‖s‖ ^ n) =o[cobounded E] fun s ↦ Real.exp (c * ‖s‖) :=
  (isLittleO_pow_exp_pos_mul_atTop n hc).comp_tendsto tendsto_norm_cobounded_atTop

/-- A polynomial weight costs an arbitrarily small part of an exponential decay rate: if `f` is
`O(exp (-c ‖s‖))` and `a < c`, then `‖s‖ ^ n • f s` is `O(exp (-a ‖s‖))` as `‖s‖ → ∞`. -/
theorem isBigO_norm_pow_smul_of_isBigO_exp_neg_mul_norm {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ) {a c : ℝ} (hac : a < c) {f : E → F}
    (hf : f =O[cobounded E] fun s ↦ Real.exp (-(c * ‖s‖))) :
    (fun s ↦ ‖s‖ ^ n • f s) =O[cobounded E] fun s ↦ Real.exp (-(a * ‖s‖)) := by
  refine ((isLittleO_norm_pow_exp_mul_norm n (sub_pos.2 hac)).isBigO.smul hf).congr_right
    fun s ↦ ?_
  rw [smul_eq_mul, ← Real.exp_add]
  ring_nf

/-- For `a < b`, the real power `x ^ a` is `o(x ^ b)` as `x → ∞`. -/
theorem isLittleO_rpow_rpow_atTop {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] fun x ↦ x ^ b := by
  refine (isLittleO_iff_tendsto' ?_).mpr ((tendsto_rpow_neg_atTop (sub_pos.2 hab)).congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with x hx h
    exact absurd h (Real.rpow_pos_of_pos hx b).ne'
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_sub hx, neg_sub]

/-- For `a ≤ b`, the real power `x ^ a` is `O(x ^ b)` as `x → ∞`. -/
theorem isBigO_rpow_rpow_atTop_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun x : ℝ ↦ x ^ a) =O[atTop] fun x ↦ x ^ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact isBigO_refl _ _
  · exact (isLittleO_rpow_rpow_atTop hlt).isBigO

/-- On a half-line `[t₀, ∞)` with `0 < t₀`, the real power `t ^ a` is `O(t ^ b)` whenever
`a ≤ b`. -/
theorem isBigO_rpow_rpow_Ici {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : 0 < t₀) :
    (fun t : ℝ ↦ t ^ a) =O[𝓟 (Set.Ici t₀)] fun t ↦ t ^ b :=
  (isBigO_rpow_rpow_atTop_of_le hab).isBigO_principal_Ici_of_continuousOn
    (fun _ ht ↦ (Real.continuousAt_rpow_const _ _
      (Or.inl (ht₀.trans_le ht).ne')).continuousWithinAt)
    (fun _ ht ↦ (Real.continuousAt_rpow_const _ _
      (Or.inl (ht₀.trans_le ht).ne')).continuousWithinAt)
    fun _ ht ↦ norm_ne_zero_iff.2 (Real.rpow_pos_of_pos (ht₀.trans_le ht) _).ne'

/-- On a half-line `[t₀, ∞)` with `1 < t₀`, `(t ^ 2 - 1)⁻¹` is `O(t ^ (-2))`, uniformly up to
the endpoint. -/
theorem isBigO_inv_sq_sub_one_Ici {t₀ : ℝ} (ht₀ : 1 < t₀) :
    (fun t : ℝ ↦ ((t : ℂ) ^ 2 - 1)⁻¹) =O[𝓟 (Set.Ici t₀)] fun t ↦ t ^ (-2 : ℝ) := by
  have h0 : 0 < t₀ ^ 2 := by positivity
  have hk : 0 < 1 - (t₀ ^ 2)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht₀ two_ne_zero))
  refine IsBigO.of_bound (1 - (t₀ ^ 2)⁻¹)⁻¹ (eventually_principal.2 fun t ht ↦ ?_)
  have ht0 : 0 < t := by linarith [ht.out]
  -- `t² - 1 ≥ (1 - t₀⁻²) t²` on `[t₀, ∞)`
  have hle : (1 - (t₀ ^ 2)⁻¹) * t ^ 2 ≤ t ^ 2 - 1 := by
    have h : t₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht.out 2
    have h' : 1 ≤ t ^ 2 * (t₀ ^ 2)⁻¹ := by rwa [le_mul_inv_iff₀ h0, one_mul]
    nlinarith
  have hpos : 0 < t ^ 2 - 1 := lt_of_lt_of_le (by positivity) hle
  have hn : ‖((t : ℂ) ^ 2 - 1)⁻¹‖ = (t ^ 2 - 1)⁻¹ := by
    rw [norm_inv, show (t : ℂ) ^ 2 - 1 = ((t ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hn, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg ht0.le,
    Real.rpow_two, ← mul_inv]
  exact inv_anti₀ (by positivity) hle

/-- For `0 < τ` and every real `A`, `(1 + x ^ τ) ^ A` is `Θ(x ^ (τ * A))` as `x → ∞`. -/
theorem isTheta_one_add_rpow_rpow_atTop {τ : ℝ} (hτ : 0 < τ) (A : ℝ) :
    (fun x : ℝ ↦ (1 + x ^ τ) ^ A) =Θ[atTop] fun x ↦ x ^ (τ * A) := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] fun x ↦ x ^ τ := by
    simpa using isLittleO_rpow_rpow_atTop hτ
  have h2 : (fun x : ℝ ↦ 1 + x ^ τ) ~[atTop] fun x ↦ x ^ τ :=
    h1.add_isEquivalent IsEquivalent.refl
  refine (h2.isTheta.rpow ?_ ?_).trans_eventuallyEq ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx using by positivity
  · filter_upwards [eventually_ge_atTop 0] with x hx using by positivity
  · filter_upwards [eventually_ge_atTop 0] with x hx using (Real.rpow_mul hx τ A).symm

/-- Suppose that for every natural `N` and every `τ ∈ (0, τ₀]`,
`g x = O(x ^ a * (1 + x ^ τ) ^ A + x ^ (B - N * τ))` as `x → ∞`, where the implied constant and
threshold may depend on `N` and `τ`. Then `g x = O(x ^ b)` for every `b > a`.

With `a = e - m` and `b = e - m / 2` this turns a saving `m` with a height loss `(1 + x ^ τ) ^ A`
and a tail `x ^ (B - N * τ)` into the saving `m / 2`, which does not depend on `A`, `B` or `τ₀`.
This is Lemma 11.1 of OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane
`Re(s) > 7/8`* (preprint, 30 September 2026). -/
theorem isBigO_rpow_atTop_of_forall_isBigO_rpow_mul_one_add_rpow_add_rpow {F : Type*} [Norm F]
    {g : ℝ → F} {a b A B τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hab : a < b)
    (h : ∀ (N : ℕ) (τ : ℝ), 0 < τ → τ ≤ τ₀ →
      g =O[atTop] fun x ↦ x ^ a * (1 + x ^ τ) ^ A + x ^ (B - N * τ)) :
    g =O[atTop] fun x ↦ x ^ b := by
  -- First the height exponent `τ`, so that the loss `x ^ (τ * A)` stays below `x ^ (b - a)` ...
  set τ := min τ₀ ((b - a) / (|A| + 1))
  have hτ : 0 < τ := lt_min hτ₀ (div_pos (sub_pos.2 hab) (by positivity))
  have hτA : a + τ * A ≤ b := by
    have h1 : τ * (|A| + 1) ≤ b - a := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [le_abs_self A]
  -- ... and only then the decay order `N`, so that `B - N * τ ≤ b`.
  obtain ⟨N, hN⟩ := exists_nat_ge ((B - b) / τ)
  have hNτ : B - N * τ ≤ b := by linarith [(div_le_iff₀ hτ).1 hN]
  refine (h N τ hτ (min_le_left _ _)).trans (IsBigO.add ?_ (isBigO_rpow_rpow_atTop_of_le hNτ))
  refine ((isBigO_refl _ _).mul (isTheta_one_add_rpow_rpow_atTop hτ A).1).trans ?_
  refine (EventuallyEq.isBigO ?_).trans (isBigO_rpow_rpow_atTop_of_le hτA)
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (Real.rpow_add hx a (τ * A)).symm

/-- The comparison `‖ρ‖ⁿ n^β = o(ρⁿ n^α)` for `β < Re α`. -/
theorem isLittleO_norm_pow_mul_rpow_pow_mul_cpow (ρ : ℂ) {α : ℂ} {β : ℝ} (h : β < α.re) :
    (fun n : ℕ ↦ ‖ρ‖ ^ n * (n : ℝ) ^ β) =o[atTop] fun n ↦ ρ ^ n * (n : ℂ) ^ α := by
  have hβ : (fun n : ℕ ↦ (n : ℝ) ^ β) =o[atTop] fun n ↦ (n : ℝ) ^ α.re :=
    (isLittleO_rpow_rpow_atTop h).comp_tendsto tendsto_natCast_atTop_atTop
  refine ((isBigO_refl (fun n : ℕ ↦ ‖ρ‖ ^ n) atTop).mul_isLittleO hβ).trans_isBigO
    (isBigO_norm_right.1 (isBigO_refl _ _ |>.congr' .rfl ?_))
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [norm_pow_mul_cpow ρ α hn]

/-- For `1 / 2 < a * k`, the square root is negligible against the `k`-th power of `x ^ a`:
`√x / (x ^ a) ^ k → 0` as `x → ∞`. -/
theorem tendsto_sqrt_div_rpow_pow_atTop_nhds_zero {a : ℝ} {k : ℕ} (h : 1 / 2 < a * k) :
    Tendsto (fun x : ℝ ↦ √x / (x ^ a) ^ k) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.2 h)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_sub hx, neg_sub]

/-- For `a < b`, `‖s‖ ^ a` is `o(‖s‖ ^ b)` as `‖s‖ → ∞`. -/
theorem isLittleO_norm_rpow_norm_rpow_cobounded {a b : ℝ} (hab : a < b) :
    (fun s : E ↦ ‖s‖ ^ a) =o[cobounded E] fun s ↦ ‖s‖ ^ b :=
  (isLittleO_rpow_rpow_atTop hab).comp_tendsto tendsto_norm_cobounded_atTop

/-- For `a ≤ b`, `‖s‖ ^ a` is `O(‖s‖ ^ b)` as `‖s‖ → ∞`. -/
theorem isBigO_norm_rpow_norm_rpow_cobounded {a b : ℝ} (hab : a ≤ b) :
    (fun s : E ↦ ‖s‖ ^ a) =O[cobounded E] fun s ↦ ‖s‖ ^ b := by
  rcases hab.lt_or_eq with hab | rfl
  · exact (isLittleO_norm_rpow_norm_rpow_cobounded hab).isBigO
  · exact isBigO_refl _ _

/-- For `a < 0`, `‖s‖ ^ a` tends to `0` as `‖s‖ → ∞`. -/
theorem tendsto_norm_rpow_cobounded {a : ℝ} (ha : a < 0) :
    Tendsto (fun s : E ↦ ‖s‖ ^ a) (cobounded E) (𝓝 0) :=
  (Asymptotics.isLittleO_one_iff ℝ).1
    ((isLittleO_norm_rpow_norm_rpow_cobounded ha).congr_right fun _ ↦ Real.rpow_zero _)

/-- For `σ < 1`, a map that is `O(‖s‖ ^ σ)` as `‖s‖ → ∞` is `o(‖s‖)`. -/
theorem isLittleO_norm_of_isBigO_norm_rpow {F : Type*} [SeminormedAddCommGroup F] {f : E → F}
    {σ : ℝ} (hσ : σ < 1) (hf : f =O[cobounded E] fun s ↦ ‖s‖ ^ σ) :
    f =o[cobounded E] fun s ↦ ‖s‖ :=
  hf.trans_isLittleO ((isLittleO_norm_rpow_norm_rpow_cobounded hσ).congr_right
    fun _ ↦ Real.rpow_one _)

/-- If `‖s‖ = O(‖ψ s‖)` as `‖s‖ → ∞`, then `ψ s` goes off to infinity as well. -/
theorem tendsto_cobounded_of_isBigO_id {F : Type*} [SeminormedAddCommGroup F] {ψ : E → F}
    (hψ : (fun s ↦ s) =O[cobounded E] ψ) : Tendsto ψ (cobounded E) (cobounded F) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa using hψ.norm_norm.trans_tendsto_norm_atTop
    (by simpa using tendsto_norm_cobounded_atTop (E := E))

/-- If `ψ s - s = o(‖s‖)` as `‖s‖ → ∞`, then `ψ s` goes off to infinity as well. -/
theorem tendsto_cobounded_of_isLittleO_sub {ψ : E → E}
    (hψ : (fun s ↦ ψ s - s) =o[cobounded E] fun s ↦ ‖s‖) :
    Tendsto ψ (cobounded E) (cobounded E) :=
  tendsto_cobounded_of_isBigO_id
    (hψ.of_norm_right.right_isBigO_add.congr_right fun s ↦ sub_add_cancel (ψ s) s)

/-- If `‖s‖ = O(‖ψ s‖)` as `‖s‖ → ∞`, then for `a ≤ 0`, `‖ψ s‖ ^ a` is `O(‖s‖ ^ a)`: a map going
off to infinity at least linearly turns a decay in `‖ψ s‖` into the same decay in `‖s‖`. -/
theorem isBigO_norm_comp_rpow_norm_rpow_cobounded {F : Type*} [SeminormedAddCommGroup F]
    {ψ : E → F} (hψ : (fun s ↦ s) =O[cobounded E] ψ) {a : ℝ} (ha : a ≤ 0) :
    (fun s ↦ ‖ψ s‖ ^ a) =O[cobounded E] fun s ↦ ‖s‖ ^ a := by
  obtain ⟨c, hc, h⟩ := hψ.exists_pos
  refine IsBigO.of_bound (c ^ (-a)) ?_
  filter_upwards [h.bound, tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with s hs hs1
  have hs0 : 0 < ‖s‖ / c := div_pos (by linarith) hc
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖ψ s‖ ^ a ≤ (‖s‖ / c) ^ a :=
        Real.rpow_le_rpow_of_nonpos hs0 (by rw [div_le_iff₀ hc, mul_comm]; exact hs) ha
    _ = c ^ (-a) * ‖s‖ ^ a := by
        rw [Real.div_rpow (norm_nonneg _) hc.le, Real.rpow_neg hc.le, div_eq_mul_inv, mul_comm]

/-- `√‖s‖` is `o(s)` as `‖s‖ → ∞`. -/
theorem isLittleO_sqrt_norm_id_cobounded : (fun s : E ↦ √‖s‖) =o[cobounded E] fun s ↦ s := by
  refine isLittleO_norm_right.mp ?_
  refine (isLittleO_norm_rpow_norm_rpow_cobounded (E := E) (show (1 / 2 : ℝ) < 1 by norm_num)).congr
    (fun s ↦ (Real.sqrt_eq_rpow _).symm) fun s ↦ Real.rpow_one _

/-- A family whose norms are bounded by `r ^ g a`, with `1 < r` and integer exponents `g a`
tending to `-∞`, tends to zero. -/
theorem tendsto_zero_of_norm_le_zpow {α F : Type*} [SeminormedAddGroup F] {l : Filter α}
    {f : α → F} {r : ℝ} (hr : 1 < r) {g : α → ℤ} (hf : ∀ a, ‖f a‖ ≤ r ^ g a)
    (hg : Tendsto g l atBot) : Tendsto f l (𝓝 0) := by
  refine squeeze_zero_norm hf ?_
  have h := (tendsto_rpow_atBot_of_base_gt_one r hr).comp
    ((tendsto_intCast_atBot_iff (R := ℝ)).2 hg)
  simpa [Function.comp_def, Real.rpow_intCast] using h

/-- For `q > 1`, the powers `b ^ (a / q ^ n)` of a fixed nonzero base `b` tend to one. -/
theorem tendsto_const_rpow_div_pow_atTop {b q : ℝ} (hb : b ≠ 0) (hq : 1 < q) (a : ℝ) :
    Tendsto (fun n : ℕ ↦ b ^ (a / q ^ n)) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt hq).const_div_atTop a
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hb (b := 0)).tendsto.comp h

/-- If `(n + 1) ^ a ≤ C (n + 1) ^ b` for every natural number `n`, then `a ≤ b`. -/
theorem le_of_forall_rpow_le_mul_rpow {a b C : ℝ}
    (h : ∀ n : ℕ, ((n : ℝ) + 1) ^ a ≤ C * ((n : ℝ) + 1) ^ b) : a ≤ b := by
  by_contra hab
  push Not at hab
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hab)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop C).exists
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have := h n
  rw [Real.rpow_sub hpos, lt_div_iff₀ (Real.rpow_pos_of_pos hpos _)] at hn
  linarith

/-- If `t ^ a ≤ C t ^ b` for every `t ∈ (0, T]`, with `T > 0`, then `b ≤ a`. -/
theorem le_of_forall_mem_Ioc_rpow_le_mul_rpow {a b C T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Set.Ioc 0 T, t ^ a ≤ C * t ^ b) : b ≤ a := by
  by_contra hab
  push Not at hab
  obtain ⟨t, hCt, ht⟩ := ((eventually_mul_rpow_lt_nhdsGT_zero (sub_pos.2 hab) C one_pos).and
    (Ioo_mem_nhdsGT hT)).exists
  have hsplit : C * t ^ b = C * t ^ (b - a) * t ^ a := by
    rw [mul_assoc, ← Real.rpow_add ht.1, sub_add_cancel]
  have hle := h t ⟨ht.1, ht.2.le⟩
  rw [hsplit] at hle
  nlinarith [Real.rpow_pos_of_pos ht.1 a]

/-- A fixed multiple of a real power of `log x` is eventually less than any positive power of
`x`. -/
theorem eventually_mul_log_rpow_lt_rpow (c r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, c * log x ^ r < x ^ δ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ((isLittleO_log_rpow_rpow_atTop r hδ).const_mul_left c).bound one_half_pos] with x hx₀ hx
  have hpos := rpow_pos_of_pos hx₀ δ
  rw [norm_of_nonneg hpos.le] at hx
  linarith [le_norm_self (c * log x ^ r)]

/-- A fixed multiple of `(log x) ^ k` is eventually at most any positive power of `x`. -/
theorem eventually_mul_log_pow_le_rpow (c : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, c * log x ^ k ≤ x ^ δ :=
  (eventually_mul_log_rpow_lt_rpow c k hδ).mono fun x hx ↦ by simpa only [rpow_natCast] using hx.le

/-- A power prefactor and a logarithmic summand are absorbed by an exponential of a larger
positive power: for `0 < δ` and `β < δ`, eventually
`x ^ κ * (A * log x + B * exp (D * x ^ β)) ≤ exp (x ^ δ)`. The coefficients and the exponent
of the prefactor may be signed. -/
theorem eventually_rpow_mul_log_add_exp_le_exp_rpow {β δ : ℝ} (hδ : 0 < δ) (hβ : β < δ)
    (A B D κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ κ * (A * log x + B * exp (D * x ^ β)) ≤ exp (x ^ δ) := by
  let C := |A| + |B| + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith [abs_nonneg A, abs_nonneg B]
  filter_upwards [eventually_ge_atTop (exp 1),
    eventually_mul_log_pow_le_rpow (2 * (|log C| + |κ + 1|)) 1 hδ,
    eventually_const_mul_rpow_le_rpow hβ (2 * max D 0)] with x hx hsmall hpow
  rw [pow_one] at hsmall
  have hx1 : 1 ≤ x := (one_le_exp (by norm_num)).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlogx : 1 ≤ log x := (le_log_iff_exp_le hx0).mpr hx
  have hlog_le : log x ≤ x := (log_le_sub_one_of_pos hx0).trans (by linarith)
  have hexp : 1 ≤ exp (max D 0 * x ^ β) := one_le_exp (by positivity)
  have hsum : A * log x + B * exp (D * x ^ β) ≤ C * x * exp (max D 0 * x ^ β) := by
    have hA : A * log x ≤ |A| * x * exp (max D 0 * x ^ β) := calc
      _ ≤ |A| * x := mul_le_mul (le_abs_self _) hlog_le (by linarith) (abs_nonneg _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hexp
    have hB : B * exp (D * x ^ β) ≤ |B| * x * exp (max D 0 * x ^ β) := by
      gcongr
      · exact (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg _) hx1)
      · exact le_max_left _ _
    dsimp only [C]
    nlinarith [mul_nonneg hx0.le (exp_nonneg (max D 0 * x ^ β))]
  have hlogsum : log C + log x * (κ + 1) ≤ (|log C| + |κ + 1|) * log x := calc
    _ ≤ |log C| * log x + |κ + 1| * log x := add_le_add
      ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogx))
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
    _ = _ := (add_mul ..).symm
  calc
    _ ≤ x ^ κ * (C * x * exp (max D 0 * x ^ β)) :=
      mul_le_mul_of_nonneg_left hsum (rpow_nonneg hx0.le κ)
    _ = C * x ^ (κ + 1) * exp (max D 0 * x ^ β) := by
      rw [rpow_add hx0, rpow_one]
      ring
    _ = exp (log C + log x * (κ + 1) + max D 0 * x ^ β) := by
      rw [exp_add, exp_add, exp_log (by linarith), ← rpow_def_of_pos hx0]
    _ ≤ exp (x ^ δ) := exp_le_exp.mpr (by linarith [hlogsum, hsmall, hpow])

/-- Every real power is eventually at most `exp (x ^ δ)` for `0 < δ`. -/
theorem eventually_rpow_le_exp_rpow (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, x ^ a ≤ exp (x ^ δ) := by
  filter_upwards [eventually_rpow_mul_log_add_exp_le_exp_rpow hδ hδ 0 1 0 a] with x hx
  simpa using hx

/-- A factor `1 + (log x) ^ 2` costs an arbitrarily small power: for `δ > 0`, eventually
`x ^ a * (1 + log x ^ 2) ≤ x ^ (a + δ)`. -/
theorem eventually_rpow_mul_one_add_log_sq_le_rpow (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, x ^ a * (1 + log x ^ 2) ≤ x ^ (a + δ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_mul_log_pow_le_rpow 2 2 hδ,
    (tendsto_rpow_atTop hδ).eventually_ge_atTop 2] with x hx hlog hpow
  calc
    _ ≤ x ^ a * x ^ δ := by gcongr; linarith
    _ = _ := (rpow_add hx _ _).symm

/-- A natural number whose logarithm is at least a positive power `x ^ a` exceeds every
fixed polynomial expression `K * x ^ r + C` in `x`, for all large `x`, uniformly in the
natural number. -/
theorem eventually_forall_natCast_gt_of_rpow_le_log {a : ℝ} (ha : 0 < a) (K r C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, x ^ a ≤ log (n : ℝ) → K * x ^ r + C < n := by
  let R := max r 0
  let B := |K| + |C| + 1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_rpow_mul_log_add_exp_le_exp_rpow ha ha 0 B 0 R] with x hx hcompare n hn
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hpoly : K * x ^ r + C < B * x ^ R := by
    have hR := one_le_rpow hx (show 0 ≤ R from le_max_right ..)
    have hr := rpow_le_rpow_of_exponent_le hx (show r ≤ R from le_max_left ..)
    have hK : K * x ^ r ≤ |K| * x ^ R :=
      mul_le_mul (le_abs_self K) hr (rpow_nonneg hx₀.le r) (abs_nonneg K)
    dsimp only [B]
    nlinarith [le_abs_self C, mul_nonneg (abs_nonneg C) (sub_nonneg.mpr hR)]
  have hbound : B * x ^ R ≤ exp (x ^ a) := by
    simpa [mul_comm (x ^ R) B] using hcompare
  have hpos : 0 < (n : ℝ) := (Nat.cast_nonneg n).lt_of_ne' fun he ↦ by
    rw [he, log_zero] at hn
    exact (rpow_pos_of_pos hx₀ _).not_ge hn
  exact hpoly.trans_le (hbound.trans (by simpa only [exp_log hpos] using exp_le_exp.mpr hn))

/-- A nonempty power window `[y, y ^ J]` with `1 < y` forces `0 < J`, and then every point `x`
of the window satisfies `x ^ (1 / J) ≤ y`. -/
theorem pos_and_rpow_one_div_le_of_mem_Icc_rpow {J y x : ℝ} (hy : 1 < y)
    (hx : x ∈ Set.Icc y (y ^ J)) : 0 < J ∧ x ^ (1 / J) ≤ y := by
  have hJ : 0 < J := by
    by_contra! h
    exact hy.not_ge (hx.1.trans (hx.2.trans (rpow_le_one_of_one_le_of_nonpos hy.le h)))
  have hy₀ : 0 ≤ y := zero_le_one.trans hy.le
  rw [one_div]
  exact ⟨hJ, (rpow_inv_le_iff_of_pos (hy₀.trans hx.1) hy₀ hJ).2 hx.2⟩

/-- Transfer across power windows: a statement holding eventually in `x` for all `y ≥ x ^ (1 / J)`
holds eventually in `y` for all `x ∈ [y, y ^ J]`. The hypothesis is only needed for `0 < J`,
since otherwise the windows are eventually empty. -/
theorem eventually_forall_mem_Icc_rpow_of_forall_ge_rpow_one_div {J : ℝ} {P : ℝ → ℝ → Prop}
    (h : 0 < J → ∀ᶠ x : ℝ in atTop, ∀ y ≥ x ^ (1 / J), P x y) :
    ∀ᶠ y : ℝ in atTop, ∀ x ∈ Set.Icc y (y ^ J), P x y := by
  rcases le_or_gt J 0 with hJ | hJ
  · filter_upwards [eventually_gt_atTop 1] with y hy x hx
    exact absurd (pos_and_rpow_one_div_le_of_mem_Icc_rpow hy hx).1 hJ.not_gt
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (h hJ)
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop x₀] with y hy hy₀ x hx
  exact hx₀ x (hy₀.trans hx.1) y (pos_and_rpow_one_div_le_of_mem_Icc_rpow hy hx).2

/-- **Moving-point limit with a power limit.** If `F · y` is eventually monotone on `I ∈ 𝓝 c`,
`F s y → s ^ p` eventually near `c`, `x j → c` and `nidx j` tends to the index filter `l'`, then
`F (x j) (nidx j) → c ^ p`. -/
theorem tendsto_comp_nhds_of_monotoneOn_rpow {ι κ : Type*} {l : Filter ι} {l' : Filter κ}
    {F : ℝ → κ → ℝ} {I : Set ℝ} {c p : ℝ} (hc : 0 < c) (hI : I ∈ 𝓝 c)
    (hmono : ∀ᶠ y in l', MonotoneOn (F · y) I)
    (hpoint : ∀ᶠ s in 𝓝 c, Tendsto (F s) l' (𝓝 (s ^ p)))
    {x : ι → ℝ} {nidx : ι → κ} (hx : Tendsto x l (𝓝 c)) (hn : Tendsto nidx l l') :
    Tendsto (fun j => F (x j) (nidx j)) l (𝓝 (c ^ p)) := by
  have hg : ContinuousAt (fun s : ℝ => s ^ p) c := Real.continuousAt_rpow_const c p (Or.inl hc.ne')
  exact tendsto_comp_nhds_of_monotoneOn (t := c) (g := fun s : ℝ => s ^ p) (F := F) (I := I)
    hI hmono hg hpoint hx hn

end TauCeti

namespace Asymptotics

/-- Power laws multiply near `0⁺`: if `f = O(h ^ a)` and `g = O(h ^ b)` as `h → 0⁺`, then
`f * g = O(h ^ c)` for every `c ≤ a + b`. This is the counterpart near zero of
`Asymptotics.IsBigO.mul_atTop_rpow_of_isBigO_rpow`. -/
theorem IsBigO.mul_nhdsGT_zero_rpow_of_isBigO_rpow {R : Type*} [SeminormedRing R] {f g : ℝ → R}
    {a b c : ℝ} (hf : f =O[𝓝[>] 0] fun h ↦ h ^ a) (hg : g =O[𝓝[>] 0] fun h ↦ h ^ b)
    (h : c ≤ a + b) : (f * g) =O[𝓝[>] 0] fun h ↦ h ^ c := by
  refine (hf.mul hg).trans (Eventually.isBigO ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  rw [← Real.rpow_add ht.1, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le (a + b))]
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le h

/-- Power laws weaken near `0⁺`: if `f = O(h ^ a)` as `h → 0⁺`, then `f = O(h ^ c)` for every
`c ≤ a`. -/
theorem IsBigO.nhdsGT_zero_rpow_of_le {R : Type*} [Norm R] {f : ℝ → R} {a c : ℝ}
    (hf : f =O[𝓝[>] 0] fun h ↦ h ^ a) (h : c ≤ a) : f =O[𝓝[>] 0] fun h ↦ h ^ c := by
  refine hf.trans (Eventually.isBigO ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le a)]
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le h

namespace IsBigO

variable {X Y V W U : Type*} {H : X → ℝ} {F : Y → ℝ}
  {f : X → V} {g : X → W} {u : X → U} {n m : ℝ}

section Norm

variable [Norm V]

/-- Raising the exponent preserves a power bound if the height is eventually at least one. -/
theorem rpow_right_of_le {l : Filter X} (hf : f =O[l] fun x ↦ H x ^ n)
    (hH : ∀ᶠ x in l, 1 ≤ H x) (hnm : n ≤ m) : f =O[l] fun x ↦ H x ^ m := by
  refine hf.trans (.of_norm_eventuallyLE (hH.mono fun x hx ↦ ?_))
  exact (Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) n)).le.trans
    (Real.rpow_le_rpow_of_exponent_le hx hnm)

/-- Pullback along a map tending to the filter of the original bound multiplies the
exponents when the map itself satisfies a power bound on heights. -/
theorem comp_rpow {l' : Filter X} (hf : f =O[l'] fun x ↦ H x ^ n) (hn : 0 ≤ n)
    {φ : Y → X} {l : Filter Y} (hφl : Tendsto φ l l') (hφ : (H ∘ φ) =O[l] fun y ↦ F y ^ m)
    (hF : ∀ᶠ y in l, 0 ≤ F y) : (f ∘ φ) =O[l] fun y ↦ F y ^ (m * n) := by
  have hp := hφ.rpow hn (hF.mono fun y hy ↦ Real.rpow_nonneg hy m)
  exact ((hf.comp_tendsto hφl).trans hp).congr' .rfl
    (hF.mono fun _ hy ↦ (Real.rpow_mul hy m n).symm)

end Norm

/-- A norm bounded by a product of two power bounds has order the sum of their exponents.
The exponents may be negative, even when the height can vanish. -/
theorem rpow_of_norm_le_mul [Norm V] [SeminormedAddGroup W] [Norm U]
    {l : Filter X} (hf : f =O[l] fun x ↦ H x ^ n) (hg : g =O[l] fun x ↦ H x ^ m)
    (hH : ∀ᶠ x in l, 0 ≤ H x) (h : ∀ᶠ x in l, ‖u x‖ ≤ ‖f x‖ * ‖g x‖) :
    u =O[l] fun x ↦ H x ^ (n + m) := by
  obtain ⟨C, hC, hc⟩ := hf.exists_nonneg
  obtain ⟨D, hD, hd⟩ := hg.exists_nonneg
  refine isBigO_iff.mpr ⟨C * D, ?_⟩
  filter_upwards [hc.bound, hd.bound, hH, h] with x hx hy hHx hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hHx n)] at hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hHx m)] at hy
  refine hu.trans ((mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hC
    (Real.rpow_nonneg hHx n))).trans ?_)
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left ((Real.le_rpow_add hHx n m).trans (Real.le_norm_self _))
    (mul_nonneg hC hD)

end IsBigO

/-- **A power law along the natural numbers holds in every degree.** If `u n = O(n ^ e)` as
`n → ∞`, then `‖u n‖ ≤ C * (1 + n) ^ e` for every `n`, including `n = 0`, for some constant `C`. -/
theorem IsBigO.exists_norm_le_mul_one_add_rpow {E : Type*} [Norm E] {u : ℕ → E} {e : ℝ}
    (hu : u =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ e) :
    ∃ C, ∀ n : ℕ, ‖u n‖ ≤ C * (1 + n : ℝ) ^ e := by
  have h : (fun n : ℕ ↦ (n : ℝ) ^ e) =O[atTop] fun n : ℕ ↦ (1 + n : ℝ) ^ e := by
    simpa [Function.comp_def] using
      (TauCeti.isTheta_one_add_rpow_rpow_atTop one_pos e).symm.isBigO.comp_tendsto
        tendsto_natCast_atTop_atTop
  obtain ⟨C, -, hC⟩ := bound_of_isBigO_nat_atTop (hu.trans h)
  refine ⟨C, fun n ↦ ?_⟩
  have hn : 0 < (1 + n : ℝ) ^ e := by positivity
  simpa only [Real.norm_of_nonneg hn.le] using hC hn.ne'

/-- Along a filter eventually in `(0, ∞)`, a bound `f = O(t ^ w)` by a complex power of the real
variable is a bound `f = O(t ^ a)` by the real power with exponent `a = Re w`. -/
theorem IsBigO.trans_ofReal_cpow_rpow {R : Type*} [Norm R] {f : ℝ → R} {l : Filter ℝ} {w : ℂ}
    {a : ℝ} (hf : f =O[l] fun t ↦ (t : ℂ) ^ w) (hl : ∀ᶠ t in l, 0 < t) (ha : w.re = a) :
    f =O[l] fun t ↦ t ^ a :=
  ha ▸ hf.trans (TauCeti.isTheta_ofReal_cpow_rpow hl w).isBigO

/-- Multiplying a function `f = O(t ^ a)` by the real variable `t` gives `t f(t) = O(t ^ b)` for
`b = a + 1`, along any filter. -/
theorem IsBigO.ofReal_mul_rpow {f : ℝ → ℂ} {l : Filter ℝ} {a b : ℝ}
    (hf : f =O[l] fun t ↦ t ^ a) (hb : a + 1 = b) :
    (fun t ↦ (t : ℂ) * f t) =O[l] fun t ↦ t ^ b := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg
  refine IsBigO.of_bound C ((isBigOWith_iff.1 hC).mono fun t ht ↦ ?_)
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  rw [norm_mul, Complex.norm_real, ← hb, Real.rpow_add_one ht0, norm_mul]
  calc ‖t‖ * ‖f t‖ ≤ ‖t‖ * (C * ‖t ^ a‖) := by gcongr
    _ = C * (‖t ^ a‖ * ‖t‖) := by ring

/-- A bound by the complex power `z ^ w` gives a bound by `‖z‖ ^ a` for `a = Re w`. -/
theorem IsBigO.trans_cpow_rpow {F : Type*} [Norm F] {f : ℂ → F} {l : Filter ℂ} {w : ℂ}
    {a : ℝ} (hf : f =O[l] fun z ↦ z ^ w) (ha : w.re = a) : f =O[l] fun z ↦ ‖z‖ ^ a :=
  ha ▸ hf.trans (Complex.isBigO_cpow_rpow isBoundedUnder_const)

/-- Power laws in the distance weaken near a point: if `f = O(‖x - w‖ ^ a)` as `x → w` within a
set `s` that does not contain `w`, then `f = O(‖x - w‖ ^ c)` there for every `c ≤ a`. -/
theorem IsBigO.nhdsWithin_norm_sub_rpow_of_le {E R : Type*} [NormedAddCommGroup E] [Norm R]
    {f : E → R} {s : Set E} {w : E} {a c : ℝ} (hf : f =O[𝓝[s] w] fun x ↦ ‖x - w‖ ^ a)
    (hw : w ∉ s) (h : c ≤ a) : f =O[𝓝[s] w] fun x ↦ ‖x - w‖ ^ c := by
  refine hf.trans (Eventually.isBigO ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds w one_pos)]
    with x hxs hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) a)]
  exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 (sub_ne_zero.2 fun hxw ↦ hw (hxw ▸ hxs)))
    (mem_ball_iff_norm.1 hx).le h

/-- An affine change of variable `x ↦ a + x c` with `c ≠ 0` preserves growth or decay of order
`|x| ^ s` at infinity, for every real exponent `s`. -/
theorem IsBigO.comp_add_mul_rpow_cocompact {E : Type*} [Norm E] {g : ℝ → E} {s : ℝ}
    (hg : g =O[cocompact ℝ] (|·| ^ s)) (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (fun x ↦ g (a + x * c)) =O[cocompact ℝ] (|·| ^ s) := by
  -- The affine map `x ↦ a + x c` goes off to infinity linearly: `x = O(a + x c)` and
  -- `a + x c = O(x)`.
  have hmul : (fun x : ℝ ↦ x) =O[cobounded ℝ] fun x ↦ x * c :=
    (isBigO_refl (fun x : ℝ ↦ x * c) _).const_mul_left c⁻¹ |>.congr_left
      fun x ↦ by rw [mul_comm x, inv_mul_cancel_left₀ hc]
  have hψ : (fun x : ℝ ↦ x) =O[cobounded ℝ] fun x ↦ a + x * c :=
    hmul.trans ((isLittleO_const_id_cobounded a).trans_isBigO hmul).right_isBigO_add
  have hψ' : (fun x : ℝ ↦ a + x * c) =O[cobounded ℝ] fun x ↦ x :=
    (isLittleO_const_id_cobounded a).isBigO.add
      ((isBigO_const_mul_self c _ _).congr_left fun x ↦ mul_comm c x)
  -- Hence `|a + x c| ^ s = O(|x| ^ s)`, whatever the sign of `s`.
  have hcomp : (fun x ↦ |a + x * c| ^ s) =O[cocompact ℝ] (|·| ^ s) := by
    rw [← Metric.cobounded_eq_cocompact]
    rcases le_total s 0 with hs | hs
    · simpa only [Real.norm_eq_abs] using
        TauCeti.isBigO_norm_comp_rpow_norm_rpow_cobounded hψ hs
    · exact hψ'.abs_abs.rpow hs (.of_forall fun x ↦ abs_nonneg x)
  exact (hg.comp_tendsto (Metric.cobounded_eq_cocompact (α := ℝ) ▸
    TauCeti.tendsto_cobounded_of_isBigO_id hψ)).trans hcomp

end Asymptotics

namespace Real

/-- The logarithm of an affine function is `O(log x)` at infinity: `log (a + b * x) = O(log x)`
as `x → ∞`, for all real `a` and `b`. -/
theorem isBigO_log_add_mul_log_atTop (a b : ℝ) :
    (fun x : ℝ ↦ log (a + b * x)) =O[atTop] log := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using (isLittleO_const_log_atTop (c := log a)).isBigO
  have hshift : (fun x : ℝ ↦ log (x + a / b)) =O[atTop] log :=
    (IsEquivalent.log ((IsEquivalent.refl (u := fun x : ℝ ↦ x)).add_const_of_norm_tendsto_atTop
      (c := a / b) tendsto_norm_atTop_atTop) tendsto_id).isBigO
  refine (((isBigO_log_const_mul_log_atTop b).comp_tendsto
    (tendsto_atTop_add_const_right atTop (a / b) tendsto_id)).trans hshift).congr_left fun x ↦ ?_
  simp only [Function.comp_apply, id_eq, mul_add, mul_div_cancel₀ a hb, add_comm]

/-- The Mellin growth scale `(1+r) log (2+r)` is negligible compared with every power above one. -/
theorem isLittleO_add_one_mul_log_add_two_rpow {p : ℝ} (hp : 1 < p) :
    (fun r : ℝ ↦ (1 + r) * log (2 + r)) =o[atTop] fun r ↦ r ^ p := by
  have hlin : (fun r : ℝ ↦ 1 + r) =O[atTop] fun r ↦ r := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  have hlog : (fun r : ℝ ↦ log (2 + r)) =O[atTop] log := by
    simpa using isBigO_log_add_mul_log_atTop 2 1
  refine (hlin.mul_isLittleO (hlog.trans_isLittleO
    (isLittleO_log_rpow_atTop (sub_pos.mpr hp)))).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  calc
    r * r ^ (p - 1) = r ^ (1 + (p - 1)) := by rw [rpow_add hr, rpow_one]
    _ = r ^ p := by congr 1; ring
/-- The logarithmic growth scale is stable under nonnegative affine majorants. -/
theorem add_one_mul_log_add_two_le {r t A : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (htA : t ≤ A * (1 + r)) :
    (1 + t) * log (2 + t) ≤ (A + 2) * (2 * (A + 2) + 1) * (1 + r) * log (2 + r) := by
  let M := A + 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hL := one_half_le_log_two_add hr
  have h1 : 1 + t ≤ M * (1 + r) := by dsimp [M]; nlinarith
  have h2 : 2 + t ≤ M * (2 + r) := by dsimp [M]; nlinarith
  have hlog : log (2 + t) ≤ log M + log (2 + r) := by
    rw [← log_mul hM.ne' (by positivity : 2 + r ≠ 0)]
    exact log_le_log (by positivity) h2
  have hlogM : log M ≤ M := (log_le_sub_one_of_pos hM).trans (by linarith)
  have hlog' : log (2 + t) ≤ (2 * M + 1) * log (2 + r) := by
    nlinarith [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * M)]
  calc
    _ ≤ (M * (1 + r)) * ((2 * M + 1) * log (2 + r)) :=
      mul_le_mul h1 hlog' (log_nonneg (by linarith)) (by positivity)
    _ = _ := by dsimp [M]; ring

/-- Any negative real power `x ^ r` (`r < 0`) is negligible compared with `(log x)⁻¹` as
`x → ∞`. -/
theorem isLittleO_rpow_inv_log_atTop {r : ℝ} (hr : r < 0) :
    (fun x : ℝ ↦ x ^ r) =o[atTop] fun x ↦ (log x)⁻¹ := by
  refine ((isLittleO_log_rpow_atTop (neg_pos.mpr hr)).inv_rev ?_).congr' ?_ .rfl
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx h
    exact absurd h (log_pos hx).ne'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← rpow_neg hx, neg_neg]

/-- For every real `C` and every natural number `r ≥ 4 C ^ 2`, `C ^ r r ^ ((1 - r) / 2) < 1`. -/
theorem pow_mul_rpow_lt_one_of_four_mul_sq_le (C : ℝ) {r : ℕ} (hCr : 4 * C ^ 2 ≤ r) :
    C ^ r * (r : ℝ) ^ ((1 - (r : ℝ)) / 2) < 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < r := zero_lt_one.trans_le hr₁
  set s := √(r : ℝ)
  have hs₀ : 0 < s := sqrt_pos.2 hr₀
  have hsr : s ≤ r := sqrt_le_self_iff.2 (Or.inr hr₁)
  -- `2 |C| ≤ s`, since `(2 |C|) ^ 2 = 4 C ^ 2 ≤ r`.
  have hCs : 2 * |C| ≤ s := le_sqrt_of_sq_le (by rw [mul_pow, sq_abs]; linarith)
  -- `r ^ ((1 - r) / 2) = s ^ (1 - r) = s / s ^ r`.
  have hrs : (r : ℝ) ^ ((1 - (r : ℝ)) / 2) = s / s ^ r := by
    rw [rpow_div_two_eq_sqrt _ hr₀.le, rpow_sub hs₀]
    simp
  have hCs' : |C| / s ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hs₀ two_pos]
    linarith
  calc C ^ r * (r : ℝ) ^ ((1 - (r : ℝ)) / 2) ≤ |C| ^ r * (r : ℝ) ^ ((1 - (r : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_pow C r)) (by positivity)
    _ = s * (|C| / s) ^ r := by
        rw [hrs, div_pow]
        field_simp
    _ ≤ s * (1 / 2) ^ r := by gcongr
    _ = s / 2 ^ r := by rw [one_div_pow, mul_one_div]
    _ < 1 := by
        rw [div_lt_one (by positivity)]
        exact hsr.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)

/-- Rounded-up logarithmic orders are negligible against every positive power: for every real `B`
and every `s > 0`, `⌈B * log x⌉₊ / x ^ s` tends to zero as `x → ∞`. -/
theorem tendsto_natCeil_mul_log_div_rpow_atTop_nhds_zero (B : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ ↦ (⌈B * log x⌉₊ : ℝ) / x ^ s) atTop (𝓝 0) := by
  have hlim := (((isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero).const_mul |B|).add
    (tendsto_rpow_atTop hs).inv_tendsto_atTop
  rw [mul_zero, zero_add] at hlim
  -- For `x ≥ 1`, `0 ≤ ⌈B * log x⌉₊ ≤ |B| * log x + 1`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with x hx
  · exact div_nonneg (Nat.cast_nonneg _) (rpow_nonneg (zero_le_one.trans hx) _)
  have hlog : 0 ≤ log x := log_nonneg hx
  have hceil : (⌈B * log x⌉₊ : ℝ) ≤ |B| * log x + 1 :=
    (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self B) hlog))).trans
      (Nat.ceil_lt_add_one (by positivity)).le
  calc (⌈B * log x⌉₊ : ℝ) / x ^ s ≤ (|B| * log x + 1) / x ^ s :=
        div_le_div_of_nonneg_right hceil (rpow_nonneg (zero_le_one.trans hx) _)
    _ = |B| * (log x / x ^ s) + (x ^ s)⁻¹ := by ring

/-- For every real `B`, the rounded-up order `⌈B * log x⌉₊` times `log x / x` tends to zero
as `x → ∞`. -/
theorem tendsto_natCeil_mul_log_div_mul_log_atTop_nhds_zero (B : ℝ) :
    Tendsto (fun x : ℝ ↦ (⌈B * log x⌉₊ : ℝ) / x * log x) atTop (𝓝 0) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hlim := (tendsto_natCeil_mul_log_div_rpow_atTop_nhds_zero B hhalf).mul
    (isLittleO_log_rpow_atTop hhalf).tendsto_div_nhds_zero
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [div_mul_div_comm, ← rpow_add hx, add_halves, rpow_one, div_mul_eq_mul_div]

/-- Shifting the logarithm keeps rounded-up logarithmic orders negligible against every positive
power: for all reals `B` and `c` and every `s > 0`, `⌈B * log (x + c)⌉₊ / x ^ s` tends to zero as
`x → ∞`. -/
theorem tendsto_natCeil_mul_log_add_div_rpow_atTop_nhds_zero (B c : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ ↦ (⌈B * log (x + c)⌉₊ : ℝ) / x ^ s) atTop (𝓝 0) := by
  -- Compare with `⌈B * log (x + c)⌉₊ / (x + c) ^ s`, as `((x + c) / x) ^ s` tends to `1`.
  have hratio := (TauCeti.tendsto_add_div_add_atTop c 0).rpow_const (p := s) (Or.inr hs.le)
  have hlim := ((tendsto_natCeil_mul_log_div_rpow_atTop_nhds_zero B hs).comp
    (tendsto_atTop_add_const_right atTop c tendsto_id)).mul hratio
  rw [one_rpow, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c)] with x hx hxc
  have hx' : 0 < x + c := by linarith
  simp only [Function.comp_apply, id, add_zero]
  rw [div_rpow hx'.le hx.le]
  field_simp [(rpow_pos_of_pos hx' s).ne']

/-- If `log (n + 1) ^ 2 * K n` tends to zero along the natural numbers, so does
`⌈B * log (n + 1)⌉₊ * √(max (K n) 0)` for every real `B`. -/
theorem tendsto_natCeil_mul_log_add_one_mul_sqrt_atTop_nhds_zero {K : ℕ → ℝ}
    (hK : Tendsto (fun n : ℕ ↦ log (n + 1) ^ 2 * K n) atTop (𝓝 0)) (B : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌈B * log (n + 1)⌉₊ : ℝ) * √(max (K n) 0)) atTop (𝓝 0) := by
  have hlog (n : ℕ) : 0 ≤ log (n + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  -- `log (n + 1) * √(max (K n) 0) = √(max (log (n + 1) ^ 2 * K n) 0)` tends to zero.
  have h₁ : Tendsto (fun n : ℕ ↦ log (n + 1) * √(max (K n) 0)) atTop (𝓝 0) := by
    have h := (hK.max (tendsto_const_nhds (x := (0 : ℝ)))).sqrt
    rw [max_self, Real.sqrt_zero] at h
    refine h.congr fun n ↦ ?_
    have hmax : max (log (n + 1) ^ 2 * K n) 0 = log (n + 1) ^ 2 * max (K n) 0 := by
      rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
    rw [hmax, Real.sqrt_mul' _ (le_max_right _ _), Real.sqrt_sq (hlog n)]
  -- Since `log (n + 1) ≥ log 2 > 0` for `n ≥ 1`, also `√(max (K n) 0)` tends to zero.
  have h₂ : Tendsto (fun n : ℕ ↦ √(max (K n) 0)) atTop (𝓝 0) := by
    have hlog₂ : 0 < log 2 := Real.log_pos one_lt_two
    have h := h₁.const_mul (log 2)⁻¹
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ ↦ Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : log 2 ≤ log (n + 1) := Real.log_le_log two_pos (by linarith)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (by rwa [inv_mul_eq_div, one_le_div hlog₂])
  -- `⌈B * log (n + 1)⌉₊ ≤ |B| * log (n + 1) + 1`.
  have h₃ := (h₁.const_mul |B|).add h₂
  rw [mul_zero, zero_add] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hceil : (⌈B * log (n + 1)⌉₊ : ℝ) ≤ |B| * log (n + 1) + 1 :=
    (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self B) (hlog n)))).trans
      (Nat.ceil_lt_add_one (by positivity [hlog n])).le
  calc (⌈B * log (n + 1)⌉₊ : ℝ) * √(max (K n) 0)
      ≤ (|B| * log (n + 1) + 1) * √(max (K n) 0) := by gcongr
    _ = _ := by ring

/-- Rounded-up powers of exponent below one are negligible against `x / log x`: for every `s < 1`,
`⌈x ^ s⌉₊ / x * log x` tends to zero as `x → ∞`. -/
theorem tendsto_natCeil_rpow_div_mul_log_atTop_nhds_zero {s : ℝ} (hs : s < 1) :
    Tendsto (fun x : ℝ ↦ (⌈x ^ s⌉₊ : ℝ) / x * log x) atTop (𝓝 0) := by
  have hlim := (isLittleO_log_rpow_atTop (sub_pos.2 hs)).tendsto_div_nhds_zero.add
    (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  rw [add_zero] at hlim
  -- For `x ≥ 1`, `0 ≤ ⌈x ^ s⌉₊ / x * log x ≤ (x ^ s + 1) / x * log x`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with x hx
  · have := log_nonneg hx
    positivity
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hceil : (⌈x ^ s⌉₊ : ℝ) ≤ x ^ s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hpow : x ^ s / x = (x ^ (1 - s))⁻¹ := by
    rw [rpow_sub hx₀, rpow_one, inv_div]
  calc (⌈x ^ s⌉₊ : ℝ) / x * log x ≤ (x ^ s + 1) / x * log x := by
        gcongr
        exact log_nonneg hx
    _ = log x / x ^ (1 - s) + log x / x ^ (1 : ℝ) := by
        rw [rpow_one, add_div, add_mul, hpow]
        ring

/-- For `β > 0`, rounding up `x ^ β⁻¹` does not change its power `β` to first order:
`⌈x ^ β⁻¹⌉₊ ^ β / x` tends to `1` as `x → ∞`. -/
theorem tendsto_natCeil_rpow_inv_rpow_div_atTop_nhds_one {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ (⌈x ^ β⁻¹⌉₊ : ℝ) ^ β / x) atTop (𝓝 1) := by
  have h := ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp
    (tendsto_rpow_atTop (inv_pos.2 hβ))).rpow_const (p := β) (.inr hβ.le)
  rw [one_rpow] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Function.comp_apply, div_rpow (Nat.cast_nonneg _) (rpow_nonneg hx _),
    rpow_inv_rpow hx hβ.ne']

/-- For `B ≠ 0`, the power `B ^ q⁻¹` tends to `1` as the real number `q` tends to `∞`. -/
theorem tendsto_const_rpow_inv_atTop {B : ℝ} (hB : B ≠ 0) :
    Tendsto (fun q : ℝ => B ^ q⁻¹) atTop (𝓝 1) := by
  simpa only [Function.comp_def, rpow_zero] using
    (continuousAt_const_rpow hB).tendsto.comp tendsto_inv_atTop_zero

/-- For `B ≠ 0`, the powers `B ^ (1 / n)` tend to `1` as the natural number `n` tends to `∞`. -/
theorem tendsto_const_rpow_one_div_natCast_atTop {B : ℝ} (hB : B ≠ 0) :
    Tendsto (fun n : ℕ ↦ B ^ (1 / n : ℝ)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, one_div] using
    (tendsto_const_rpow_inv_atTop hB).comp tendsto_natCast_atTop_atTop

/-- `(1 + n c)^{1/n}` tends to `1` for every `c ≥ 0`. -/
theorem tendsto_one_add_natCast_mul_rpow_inv {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (1 + n * c) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hf : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) * c) atTop atTop := by
    exact tendsto_atTop_add_const_left _ 1 (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  refine ((tendsto_rpow_div_mul_add c 1 (-1) zero_ne_one).comp hf).congr fun n ↦ ?_
  have hexp : c / (1 * (1 + n * c) + -1) = (n : ℝ)⁻¹ := by
    rw [show (1 : ℝ) * (1 + n * c) + -1 = n * c by ring, div_mul_cancel_right₀ hc.ne']
  simp only [Function.comp_apply, hexp]

/-- For `c ≥ 0` and `B ≠ 0`, the powers `(c ^ n * B) ^ (1 / n)` tend to `c` as the natural number
`n` tends to `∞`. -/
theorem tendsto_pow_mul_const_rpow_one_div_natCast_atTop {c B : ℝ} (hc : 0 ≤ c) (hB : B ≠ 0) :
    Tendsto (fun n : ℕ ↦ (c ^ n * B) ^ (1 / n : ℝ)) atTop (𝓝 c) := by
  have h := (tendsto_const_rpow_one_div_natCast_atTop hB).const_mul c
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [mul_rpow_of_nonneg_left (pow_nonneg hc n), one_div, pow_rpow_inv_natCast hc hn]

/-- For any real numbers `a` and `b`, `(1 + a / x) ^ (b * x)` converges to `exp (a * b)` as the
real number `x` tends to infinity. -/
theorem tendsto_one_add_div_rpow_mul_exp (a b : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 + a / x) ^ (b * x)) atTop (𝓝 (exp (a * b))) := by
  have h1 : Tendsto (fun x : ℝ ↦ ((1 + a / x) ^ x) ^ b) atTop (𝓝 (exp a ^ b)) :=
    (tendsto_one_add_div_rpow_exp a).rpow_const (Or.inl (exp_pos _).ne')
  rw [← exp_mul] at h1
  have hpos : ∀ᶠ x : ℝ in atTop, 0 ≤ 1 + a / x := by
    have h0 : Tendsto (fun x : ℝ ↦ 1 + a / x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))
    exact (h0.eventually (lt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine h1.congr' ?_
  filter_upwards [hpos] with x hbase
  rw [← rpow_mul hbase, mul_comm x b]

/-- If `N * t ^ 2 → 0` for natural numbers `N`, then `((1 - t) * exp t) ^ N → 1`: the power lies
between `1 - N * t ^ 2` and `1` as soon as `N * t ^ 2 < 1`. -/
theorem _root_.Filter.Tendsto.one_sub_mul_exp_pow {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {N : ι → ℕ} (h : Tendsto (fun i ↦ N i * t i ^ 2) l (𝓝 0)) :
    Tendsto (fun i ↦ ((1 - t i) * exp (t i)) ^ N i) l (𝓝 1) := by
  have hbd : ∀ᶠ i in l, 1 - N i * t i ^ 2 ≤ ((1 - t i) * exp (t i)) ^ N i ∧
      ((1 - t i) * exp (t i)) ^ N i ≤ 1 := by
    filter_upwards [h.eventually (gt_mem_nhds one_pos)] with i hi
    obtain h0 | h0 := Nat.eq_zero_or_pos (N i)
    · simp [h0]
    have hsq : t i ^ 2 < 1 := (le_mul_of_one_le_left (sq_nonneg _) (mod_cast h0)).trans_lt hi
    have ht := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hsq)).2
    constructor
    · rw [mul_pow, ← exp_natCast_mul, ← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg]
      exact one_sub_mul_sq_mul_exp_neg_le_one_sub_pow ht.le (N i)
    · refine pow_le_one₀ (mul_nonneg (by linarith) (exp_pos _).le) ?_
      simpa [← exp_add] using
        mul_le_mul_of_nonneg_right (one_sub_le_exp_neg (t i)) (exp_pos (t i)).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h.const_sub 1)
    tendsto_const_nhds (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)

/-- For all real `s` and `r`, `x ^ s = o(exp x * x ^ r)` as `x → +∞`. -/
theorem isLittleO_rpow_exp_mul_rpow (s r : ℝ) :
    (fun x : ℝ ↦ x ^ s) =o[atTop] fun x ↦ exp x * x ^ r := by
  refine ((isLittleO_rpow_exp_atTop (s - r)).mul_isBigO
    (isBigO_refl (fun x : ℝ ↦ x ^ r) _)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← rpow_add hx, sub_add_cancel]

/-- A polynomial times a faster exponential is eventually smaller than an exponential: if `b < c`
and `0 < a`, then `K * (1 + t ^ 2) ^ N * exp (-c * t) < a * exp (-b * t)` for large `t`. -/
theorem eventually_mul_one_add_sq_pow_mul_exp_lt (K : ℝ) (N : ℕ) {a b c : ℝ} (ha : 0 < a)
    (hbc : b < c) :
    ∀ᶠ t in atTop, K * (1 + t ^ 2) ^ N * exp (-c * t) < a * exp (-b * t) := by
  have h1 : (fun t : ℝ ↦ 1 + t ^ 2) =O[atTop] fun t ↦ t ^ 2 := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
    nlinarith
  have h2 : (fun t : ℝ ↦ K * (1 + t ^ 2) ^ N) =o[atTop] fun t ↦ exp ((c - b) * t) :=
    ((h1.pow N).const_mul_left K).trans_isLittleO <| by
      simpa only [← pow_mul] using isLittleO_pow_exp_pos_mul_atTop (k := 2 * N) (sub_pos.2 hbc)
  filter_upwards [h2.def (half_pos ha)] with t ht
  rw [norm_of_nonneg (exp_pos _).le] at ht
  have h3 : exp (-b * t) = exp ((c - b) * t) * exp (-c * t) := by
    rw [← exp_add]
    ring_nf
  rw [h3, ← mul_assoc]
  refine mul_lt_mul_of_pos_right (((le_norm_self _).trans ht).trans_lt ?_) (exp_pos _)
  exact mul_lt_mul_of_pos_right (half_lt_self ha) (exp_pos _)

/-- For `0 < b` and every real `s`, `x ^ s * exp (b * x ^ 2) → +∞` as `x → +∞`. -/
theorem tendsto_rpow_mul_exp_mul_sq_atTop (s : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ x ^ s * exp (b * x ^ 2)) atTop atTop := by
  refine ((tendsto_exp_mul_div_rpow_atTop (-(s / 2)) b hb).comp
    (tendsto_pow_atTop two_ne_zero)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, rpow_neg (sq_nonneg x), div_inv_eq_mul, mul_comm,
    ← rpow_natCast_mul hx.le, Nat.cast_ofNat, mul_div_cancel₀ s two_ne_zero]

/-- For `δ > 0` and every real `c`, the power saving `L ^ (-δ)` beats two logarithms:
`L ^ (1 - δ) * log (1 + L / c) = o(L / log L)` as `L → ∞`. -/
theorem isLittleO_rpow_one_sub_mul_log_one_add_div_div_log_atTop {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    (fun L : ℝ ↦ L ^ (1 - δ) * log (1 + L / c)) =o[atTop] fun L ↦ L / log L := by
  have hlog : (fun L : ℝ ↦ log (1 + L / c)) =O[atTop] log := by
    simpa [div_eq_inv_mul] using isBigO_log_add_mul_log_atTop 1 c⁻¹
  -- The two logarithms together are `o(L ^ δ)`.
  have h1 : (fun L : ℝ ↦ log L * log (1 + L / c)) =o[atTop] fun L ↦ L ^ δ :=
    (((isBigO_refl log atTop).mul hlog).congr_right fun L ↦ by
      rw [rpow_two, sq]).trans_isLittleO (isLittleO_log_rpow_rpow_atTop 2 hδ)
  -- Multiply by `L ^ (1 - δ)`, then move `log L` to the denominator.
  have h2 : (fun L : ℝ ↦ log L * (L ^ (1 - δ) * log (1 + L / c))) =o[atTop] fun L ↦ L := by
    refine (((isBigO_refl (fun L : ℝ ↦ L ^ (1 - δ)) atTop).mul_isLittleO h1).congr_left
      fun L ↦ by ring).congr' .rfl ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [← rpow_add hL, sub_add_cancel, rpow_one]
  exact (isLittleO_mul_iff_isLittleO_div
    ((tendsto_log_atTop.eventually_gt_atTop 0).mono fun _ h ↦ h.ne')).1 h2

/-- If `x ≤ C (r / b)^α` for every outer radius `b ≥ r`, where `0 ≤ r` and `0 < α`, then
`x ≤ 0`: the right-hand side `C r^α b^(-α)` tends to zero as `b → ∞`. -/
theorem nonpos_of_forall_le_mul_div_rpow {x C r α : ℝ} (hr : 0 ≤ r) (hα : 0 < α)
    (h : ∀ b, r ≤ b → x ≤ C * (r / b) ^ α) : x ≤ 0 := by
  have hlim : Tendsto (fun b : ℝ ↦ C * (r / b) ^ α) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hα).const_mul (r ^ α)).const_mul C
    rw [mul_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [Real.div_rpow hr hb.le, Real.rpow_neg hb.le, div_eq_mul_inv]
  exact ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop r] with b hb using h b hb)

/-- For an outer radius `b > 0`, an exponent `α > 0` and a threshold `δ > 0`, some inner radius
`r ∈ (0, b]` has `C (r / b)^α < δ`: the left-hand side tends to zero as `r → 0⁺`. -/
theorem exists_mem_Ioc_mul_div_rpow_lt (C : ℝ) {b α δ : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hδ : 0 < δ) : ∃ r ∈ Set.Ioc 0 b, C * (r / b) ^ α < δ := by
  -- Choose the ratio `s = r / b ∈ (0, 1]` near `0⁺`, then take `r = s * b`.
  obtain ⟨s, hsδ, hs0, hs1⟩ :=
    ((TauCeti.eventually_mul_rpow_lt_nhdsGT_zero hα C hδ).and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨s * b, ⟨mul_pos hs0 hb, mul_le_of_le_one_left hb.le hs1⟩,
    by rwa [mul_div_cancel_right₀ _ hb.ne']⟩

/-- If `t ^ s * exp (b * t)` has a nonzero limit as `t → ∞`, then `s = 0` and `b = 0`. -/
theorem eq_zero_and_eq_zero_of_tendsto_rpow_mul_exp {s b r : ℝ} (hr : r ≠ 0)
    (h : Tendsto (fun t : ℝ ↦ t ^ s * exp (b * t)) atTop (𝓝 r)) : s = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    rcases lt_trichotomy b 0 with hb | hb | hb
    · refine absurd (tendsto_nhds_unique h ?_) hr
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (-b) (neg_pos.2 hb)
    · exact hb
    · refine absurd h (not_tendsto_nhds_of_tendsto_atTop ?_ r)
      refine (tendsto_exp_mul_div_rpow_atTop (-s) b hb).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.rpow_neg ht.le, div_inv_eq_mul, mul_comm]
  refine ⟨?_, hb⟩
  simp only [hb, zero_mul, exp_zero, mul_one] at h
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exact absurd (tendsto_nhds_unique h (by simpa using tendsto_rpow_neg_atTop (neg_pos.2 hs))) hr
  · exact hs
  · exact absurd h (not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_atTop hs) r)

end Real
