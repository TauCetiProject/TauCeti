/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.Topology.Bornology.BoundedOperation

/-!
# Elementary asymptotic criteria

General criteria that supplement Mathlib's asymptotics API, elementary estimates, and an
elementary limit of ratios.

For functions into a normed division ring, `f` satisfies `f = a g + o(g)` exactly when `f / g`
tends to `a`, provided `g` is eventually nonzero. This criterion converts little-o error estimates
into limits of normalized functions, and conversely recovers error estimates from ratio limits.
The quotient is right division: multiplication need not be commutative. For ordered fields,
the ratio formulation also supports order arguments.

If `(σ - a) • f(σ)` is bounded along a filter on a normed division ring `𝕜` that eventually
avoids `a`, then `f(σ) = O((σ - a)⁻¹)` along it. When the values of `f` lie in a seminormed group,
whose norm is continuous, a limit of `(σ - a) • f(σ)` gives this boundedness. Here `𝕜` acts on
the values of `f` by a multiplicative action with `‖c • x‖ ≤ ‖c‖ * ‖x‖`, as every bounded scalar
action preserving zero on a seminormed additive group does. On the real line, for `a = 1` and the
right-sided limit `σ → 1⁺`, this is the growth bound near `s = 1` of a Dedekind zeta function or
an `L`-series with a simple pole there, read off from the limit of `(s - 1) L(s)` along the real
axis.

A map `u` between pseudometric spaces with `dist (u y) (u x) = O(dist y x)` as `y → x` is
continuous at `x`. This estimate follows from the difference estimate
`dist (u y) (u y') = O(dist y y')` near `(x, x)` of a strictly differentiable map. Only distances
are used, not differentiability or any additive structure.

In a seminormed group the norm is at most one on a neighbourhood of the origin, so there a higher
power of the norm is dominated by any lower one. This is the comparison that lets a Taylor
remainder of one order be read as a remainder of a smaller order. In particular a map within
`O(‖x‖ ^ k)`, `k ≥ 1`, of the identity is itself `O(‖x‖)` at the origin.

A bound `‖g x‖ ≤ A / ‖x - c‖ ^ n` outside a ball about any centre `c` of a normed division ring
gives `g = O(x⁻¹ ^ n)` at infinity: the decay rate of an inverse power does not depend on the
centre.

Near any point of a pseudometric space, larger powers of the inverse distance to a nonempty set `A`
dominate smaller ones, off the closure of `A`. If the distance to `A` is at most a constant times
`d`, the inverse powers of `d` are bounded by those of the distance to `A`.

A power bound `g = O(u ^ p)` survives the dilation `t ↦ x t` for `x > 0`, at infinity as well
as at `0+`. This is how rapid decay at infinity, `O(x ^ r)` for every `r`, passes to rescaled
functions such as the theta kernels of a lattice at a level. A bound `u n = O(n ^ r)` on a
sequence likewise passes to the step function `t ↦ u ⌊t⌋₊` as `O(t ^ r)`, since `⌊t⌋₊ ∼ t`;
this is how a bound on the partial sums of a sequence enters an integral against the partial-sum
step function.

Finitely many power bounds `O(t ^ e k)` as `t → 0+` hold with one constant on one interval
`(0, b]`, and `(c / x) ^ n = O(x ^ (-β))` as `x → +∞` for `β ≤ n`. These are the bookkeeping steps
of an asymptotic expansion obtained by repeated integration by parts.

A shift of the variable does not change the order of an inverse power at `+∞`:
`(x - c)⁻ⁿ = Θ(x⁻ⁿ)` as `x → +∞`.

On a set where a real function `g` is nonnegative, `f = O(g)` uniformly on the set means
`‖f x‖ ≤ c * g x` there for a constant `c`, with no norm on `g`. This is the form in which a big-O
hypothesis on a weight enters a pointwise estimate, such as the bound of a solution of a Volterra
integral equation by a multiple of its weight.

An eventual big-O bound at `atTop` is uniform on a whole half-line `[a, ∞)` of a linear order as
soon as it holds uniformly on every interval `[a, b]`. This is how an asymptotic estimate becomes
an explicit inequality valid at every point, which a summation argument can apply at infinitely
many points at once. The interval bounds hold when, on each interval `[a, b]`, the dominated
function is bounded and the norm of the dominating one is bounded below by a positive constant,
which may shrink as `b` grows. This holds when closed intervals are compact and both functions
take values in seminormed groups and are continuous on the half-line, where the norm of the
dominating function does not vanish: this covers exponentially decaying majorants such as
`exp (-p x)`. For the slowly decaying majorant `(log x)⁻¹` on `[a, ∞)` (`a > 1`), local
boundedness of `f` on compact intervals alone suffices, covering step functions such as summatory
functions.

If the weighted terms `aₙ qⁿ` of a real sequence are bounded by `A` at a radius `q > 0`, then at
a radius `c` they are bounded by `A * (|c| / q)ⁿ`. For `|c| < q` this geometric bound is the
estimate behind every loss of radius for power series.

In an ordered field, the ratio `(t + x) / (t + y)` of two translates tends to `1` as `t → ∞`. This
is the limit at infinity of antiderivatives built from such ratios, for example in elementary
evaluations of elliptic integrals.

A scalar function times a vector function with a nonzero limit is comparable to the scalar
function: this is how a rate `f` passes to `f • u` for a velocity `u = g' ∘ β` that tends to a
nonzero limit `g'(0)`.

A function asymptotically equivalent to an eventually nonvanishing function is itself eventually
nonvanishing; this lets one divide by a solution `w ∼ y` of a differential equation.

A power of a factor `F → 1` with `F = 1 + O(g)` can be removed from an expansion with error `O(g)`
and bounded main term. This is how an asymptotic normalisation of a function is divided out.

A function `g` with `f x ‖g x‖` eventually bounded along a filter on which `f → ∞` tends to `0`.
For `f y = y` on the real line, a bound on `y ‖g y‖` for large `y` also bounds `y |Im g y|` when
`g` is complex-valued. These are the decay estimates read off along the imaginary axis from
resolvent-type functions, which are `O(1 / y)` there.

If `f = O(g)` and `g → ∞`, then `(1 + ‖f‖) / g ^ 2 → 0`, so the scales `(1 + ‖f‖) ^ n g ^ (1 - 2n)`
decrease in order as `n` grows. These are the remainders of an expansion in powers of `g⁻²` whose
coefficients are polynomials in a slowly growing function `f`, such as a logarithm of `g`.

## Main results

* `Asymptotics.isLittleO_sub_mul_iff_tendsto_div`: `f - a g = o(g)` if and only if
  `f / g → a`, for an eventually nonzero `g`.
* `Asymptotics.isBigO_inv_sub_of_sub_smul_isBigO_one`: if `(σ - a) • f(σ) = O(1)` along a filter
  on which eventually `σ ≠ a`, for an action with `‖c • x‖ ≤ ‖c‖ * ‖x‖`, then
  `f(σ) = O((σ - a)⁻¹)` along it.
* `Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le`: `‖x‖ ^ m = O(‖x‖ ^ n)` at the origin
  whenever `n ≤ m`.
* `Asymptotics.isBigO_norm_sub_pow_norm_sub_pow_nhds_of_le`: `‖x - p‖ ^ m = O(‖x - p‖ ^ n)` at a
  point `p` whenever `n ≤ m`.
* `Asymptotics.eq_of_isLittleO_sub`: if `f - g = o(k)` at a point within a set containing it, then
  `f` and `g` have the same value there.
* `Asymptotics.isBigO_pow_pow_nhds_zero_of_le`: `x ^ m = O(x ^ n)` at the origin of a
  seminormed ring whenever `n ≤ m`.
* `Asymptotics.isBigO_inv_one_add_norm_div`: `g⁻¹ = O((1 + ‖f‖) / g)` for all `f` and `g`.
* `Asymptotics.IsBigO.tendsto_one_add_norm_div_sq`: if `f = O(g)` and `g → ∞`, then
  `(1 + ‖f‖) / g ^ 2 → 0`.
* `Asymptotics.IsBigO.one_add_norm_pow_mul_zpow`: if `f = O(g)` and `g → ∞`, then
  `(1 + ‖f‖) ^ m g ^ (1 - 2m) = O((1 + ‖f‖) ^ n g ^ (1 - 2n))` for `n ≤ m`.
* `Asymptotics.isBigO_mul_pow`: if `f = O(ε ^ m)`, `g = O(ε ^ n)` and `ε → 0`, then
  `f g = O(ε ^ k)` for `k ≤ m + n`.
* `Asymptotics.isBigO_smul_sum`: if each `w i` is `O(h ^ n)` along a filter on a normed division
  ring, then `h • ∑ i, a i • w i h` is `O(h ^ (n + 1))` along it.
* `Asymptotics.IsBigO.norm_pow_of_tendsto_zero`: if `f = O(g)` and `g → 0`, then
  `‖f‖ ^ m = O(g ^ n)` for `n ≤ m`.
* `Asymptotics.isBigO_norm_of_isBigO_sub_norm_pow`: `w x - x = O(‖x‖ ^ k)` at the origin with
  `k ≥ 1` implies `w x = O(‖x‖)` there.
* `Asymptotics.isBigO_sum_div_pow_cobounded`: a finite sum `∑ c_k z^{-e_k}` with every `e_k ≥ N`
  is `O(‖z‖ ^ (-N))` at infinity.
* `Asymptotics.isBigO_inv_pow_cobounded_of_norm_le`: a bound `‖g x‖ ≤ A / ‖x - c‖ ^ n` for
  `‖x - c‖ > R` gives `g = O(x⁻¹ ^ n)` at infinity.
* `Asymptotics.isBigO_inv_infDist_pow`: `(infDist y A)⁻¹ ^ M = O((infDist y A)⁻¹ ^ N)` as `y → x`
  off the closure of a nonempty set `A`, for `M ≤ N`.
* `Asymptotics.isBigO_inv_pow_of_infDist_le`: if `infDist y A ≤ c * d y` near `x` off the closure
  of a nonempty set `A`, then `(d y)⁻¹ ^ N = O((infDist y A)⁻¹ ^ N)` there.
* `Asymptotics.IsBigO.comp_mul_left_rpow`: `g = O(u ^ p)` along `l` implies
  `g (x t) = O(t ^ p)` along any `l'` that `t ↦ x t` maps to `l` and that lies eventually in
  `(0, ∞)`, for `x > 0`.
* `Asymptotics.IsBigO.comp_natFloor_rpow`: `u n = O(n ^ r)` implies `u ⌊t⌋₊ = O(t ^ r)` as
  `t → ∞`.
* `Asymptotics.isLittleO_smul_const_self_iff`: if `‖ψ‖` is eventually nonnegative and frequently
  nonzero, `c` lies in a normed (not merely seminormed) additive group and scalar multiplication
  satisfies `‖r • c‖ = ‖r‖ * ‖c‖` at `c`, then `ψ • c = o(ψ)` if and only if `c = 0`.
* `Asymptotics.isBigO_smul_const_self`: `u • c = O(u)` for a scalar function `u` and a constant
  vector `c` with `‖r • c‖ ≤ ‖r‖ * ‖c‖` for every scalar `r`.
* `Asymptotics.IsBigO.mul_norm_smul`: if `F = O(P)`, then `Q * ‖ψ • F‖ = O(P * Q * ‖ψ‖)`
  for a bounded scalar action and arbitrary real-valued weights `P` and `Q`.
* `Asymptotics.isBigO_principal_iff_of_nonneg`: for `g ≥ 0` on `s`, `f = O(g)` on `s` if and
  only if `‖f x‖ ≤ c * g x` on `s` for some `c`.
* `Asymptotics.IsBigO.isBigO_principal_Ici_of_isBigO_principal_Icc`: `f = O(g)` at `atTop` and
  on every `[a, b]` gives `f = O(g)` on `[a, ∞)`.
* `Filter.Tendsto.isTheta_smul`: `f • u =Θ f` when `u` tends to a nonzero limit.
* `Asymptotics.isBigO_inv_norm_smul_apply`: evaluating continuous linear maps `L a` at `x a` and
  dividing by `‖x a‖` gives `O(L)`.
* `Asymptotics.IsBigO.clm_apply`: continuous linear maps `L = O(a)` applied to vectors `v = O(b)`
  give `L x (v x) = O(a x * b x)`.
* `Asymptotics.IsBigO.isBigO_principal_Ici`: `f = O(g)` at `atTop` gives `f = O(g)` on `[a, ∞)`
  when, on each `[a, b]`, `f` is bounded and `‖g‖` is bounded below by a positive constant.
* `Asymptotics.IsBigO.isBigO_principal_Ici_of_continuousOn`: the same conclusion when closed
  intervals are compact, `f` and `g` take values in seminormed groups and are continuous on
  `[a, ∞)`, and `‖g‖` does not vanish there.
* `Asymptotics.IsBigO.isBigO_principal_Ioc_of_continuousOn`: the counterpart at a left endpoint:
  `f = O(g)` as `x → a⁺` gives `f = O(g)` on `(a, b]` under the same continuity and nonvanishing
  hypotheses on `(a, b]`.
* `Asymptotics.IsLittleO.eventually_le_mul`: for real functions, `f = o(g)` with `g` eventually
  nonnegative gives `f x ≤ C * g x` eventually, for every `C > 0`.
* `Asymptotics.IsBigO.eventually_ne_zero`: if `f = O(g)` and `f` is eventually nonzero, then so
  is `g`.
* `Asymptotics.IsEquivalent.eventually_ne_zero`: if `u ~ v` and `v` is eventually nonzero, then
  so is `u`.
* `Asymptotics.IsEquivalent.mul_of_tendsto_one`: if `u ~ v` and `f → 1`, then `u * f ~ v`.
* `Asymptotics.IsEquivalent.eventually_le_div`: for real functions, if `f ~ g`, `g * w → c` and `w`
  is eventually positive, then `f x ≤ K / w x` eventually, for every `K > c`.
* `Asymptotics.IsBigO.sub_of_pow_smul_sub`: if `F → 1` and `F = 1 + O(g)`, then
  `F ^ n • x = a + O(g)` with bounded `a` gives `x = a + O(g)`.
* `Asymptotics.IsBigO.exists_norm_le_div_log`: `f = O((log x)⁻¹)` at `atTop` gives a uniform bound
  `‖f x‖ ≤ C / log x` on `[a, ∞)` (`a > 1`) when `f` is bounded on each `[a, b]`.
* `Asymptotics.exists_forall_norm_le_mul_rpow_of_isBigO`: finitely many bounds `O(t ^ e k)` as
  `t → 0+` hold with one constant on one interval `(0, b]`.
* `Asymptotics.isBigO_const_div_pow_rpow_neg_atTop`: `(c / x) ^ n = O(x ^ (-β))` as `x → +∞` for
  `β ≤ n`.
* `Asymptotics.IsBigO.const_div_ofReal_smul`: `f = O(x ^ e)` implies
  `(c / x) • f x = O(x ^ (e - 1))` as `x → +∞`, for every complex `c`.
* `Asymptotics.isBigO_pow_mul_inv_pow_atTop`: `sᵐ / sⁿ = O(s⁻¹)` as `s → +∞` for `m < n`.
* `Asymptotics.IsBigO.comp_ofReal_of_norm_cexp_mul_rpow`: a bound `O(‖e^{s (z - a)}‖ ‖z‖ ^ p)`
  along a set containing all large positive reals, with `s` purely imaginary, restricts to
  `O(x ^ p)` as `x → +∞`.
* `TauCeti.exists_pos_mul_le_norm_add` bounds `‖a₀ + p k‖` below by a positive multiple of
  `1 + ‖p k‖` whenever the translate is nonzero and `‖p k‖ → ∞` along the cofinite filter.
* `TauCeti.mul_abs_pow_le_of_forall_mul_pow_le`: weighted terms bounded by `A` at a radius `q > 0`
  are bounded by `A * (|c| / q)ⁿ` at the radius `c`.
* `TauCeti.continuousAt_of_isBigO_dist`: `dist (u y) (u x) = O(dist y x)` as `y → x` implies
  continuity of `u` at `x`.
* `TauCeti.isLittleO_exp_neg_mul_inv_pow_atTop`: `e^{-c s} = o((s ^ k)⁻¹)` at `+∞` for `c > 0`.
* `TauCeti.tendsto_add_div_add_atTop`: `(t + x) / (t + y) → 1` as `t → ∞`.
* `TauCeti.tendsto_zero_of_eventually_mul_norm_le`: `f x ‖g x‖ ≤ K` eventually along a filter on
  which `f → ∞` implies `g → 0`.
* `TauCeti.tendsto_mul_I_pow_mul_add_sum_of_tendsto` extracts a coefficient of a complex
  expansion along the imaginary axis.
* `TauCeti.eventually_mul_abs_im_le_of_mul_norm_le`: an eventual bound on `y ‖f y‖` bounds
  `y |Im f y|`.

## Related results

Mathlib's `Asymptotics.isLittleO_iff_tendsto'` is the underlying zero-limit ratio criterion, and
`Asymptotics.isBigO_pow_pow_cobounded_of_le` is the comparison of powers at infinity. Mathlib's
`Mathlib/NumberTheory/LSeries/Nonvanishing.lean`, by Michael Stoll and David Loeffler, derives the
bound `f(σ) = O((σ - 1)⁻¹)` for the Dirichlet `L`-function of the trivial character in
`DirichletCharacter.LFunctionTrivChar_isBigO_near_one_horizontal`.
-/

public section

open Filter Topology

namespace Asymptotics

/-- **A linear asymptotic is a limit of ratios.** For an eventually nonzero `g`, `f = a g + o(g)`
if and only if `f / g` tends to `a`. -/
theorem isLittleO_sub_mul_iff_tendsto_div {α 𝕜 : Type*} [NormedDivisionRing 𝕜]
    {l : Filter α} {f g : α → 𝕜} {a : 𝕜} (hg : ∀ᶠ x in l, g x ≠ 0) :
    (fun x ↦ f x - a * g x) =o[l] g ↔ Tendsto (fun x ↦ f x / g x) l (𝓝 a) := by
  rw [isLittleO_iff_tendsto' (hg.mono fun x hx ↦ by simp [hx])]
  refine (tendsto_congr' (hg.mono fun x hx ↦ ?_)).trans tendsto_sub_nhds_zero_iff
  rw [sub_div, mul_div_cancel_right₀ _ hx]

/-- **A bounded `(σ - a) • f(σ)` bounds `f` by `(σ - a)⁻¹`.** If `(σ - a) • f(σ) = O(1)` along a
filter `l` on a normed division ring `𝕜` on which eventually `σ ≠ a`, then `f(σ) = O((σ - a)⁻¹)`
along `l`. The boundedness holds in particular when the values of `f` lie in a seminormed group,
whose norm is continuous, and `(σ - a) • f(σ)` has a limit along `l` (`Filter.Tendsto.isBigO_one`).
The action of `𝕜` need only be a multiplicative action with `‖c • x‖ ≤ ‖c‖ * ‖x‖`, as
`norm_smul_le` gives for any bounded scalar action preserving zero (`SMulZeroClass`) on a
seminormed additive group. Typical choices of `l` are the one-sided and punctured
neighbourhoods of `a`. For `𝕜 = ℝ`, `a = 1` and `l = 𝓝[>] 1` this is how such a bound is
usually obtained for a Dedekind zeta function or an `L`-series near `s = 1`, from the limit of
`(s - 1) L(s)` along the real axis. -/
theorem isBigO_inv_sub_of_sub_smul_isBigO_one {𝕜 E : Type*} [NormedDivisionRing 𝕜] [Norm E]
    [MulAction 𝕜 E] (hb : ∀ (c : 𝕜) (x : E), ‖c • x‖ ≤ ‖c‖ * ‖x‖)
    {l : Filter 𝕜} {f : 𝕜 → E} {a : 𝕜} (hne : ∀ᶠ σ in l, σ ≠ a)
    (h : (fun σ ↦ (σ - a) • f σ) =O[l] fun _ ↦ (1 : ℝ)) :
    f =O[l] fun σ ↦ (σ - a)⁻¹ := by
  obtain ⟨C, hC⟩ := h.bound
  refine .of_bound C ?_
  filter_upwards [hne, hC] with σ hσ hCσ
  rw [norm_one, mul_one] at hCσ
  rw [← inv_smul_smul₀ (sub_ne_zero.2 hσ) (f σ), mul_comm]
  exact (hb _ _).trans (mul_le_mul_of_nonneg_left hCσ (norm_nonneg _))

/-- **At the origin a higher power of the norm is dominated by a lower one.** The norm is at most
one near `0`, so `‖x‖ ^ m = O(‖x‖ ^ n)` whenever `n ≤ m`. -/
theorem isBigO_norm_pow_norm_pow_nhds_zero_of_le {E : Type*} [SeminormedAddGroup E]
    {m n : ℕ} (h : n ≤ m) :
    (fun x : E ↦ ‖x‖ ^ m) =O[𝓝 (0 : E)] fun x ↦ ‖x‖ ^ n := by
  refine isBigO_iff.2 ⟨1, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) one_pos] with x hx
  simp only [one_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg x)]
  exact pow_le_pow_of_le_one (norm_nonneg x) (by simpa [Metric.mem_closedBall] using hx) h

/-- At a point `p` a higher power of the distance is dominated by a lower one:
`‖x - p‖ ^ m = O(‖x - p‖ ^ n)` whenever `n ≤ m`. For `n < m` Mathlib's
`Asymptotics.isLittleO_pow_sub_pow_sub` gives little-o. -/
theorem isBigO_norm_sub_pow_norm_sub_pow_nhds_of_le {E : Type*} [SeminormedAddCommGroup E] (p : E)
    {m n : ℕ} (h : n ≤ m) : (fun x ↦ ‖x - p‖ ^ m) =O[𝓝 p] fun x ↦ ‖x - p‖ ^ n :=
  (isBigO_norm_pow_norm_pow_nhds_zero_of_le h).comp_tendsto
    (tendsto_sub_nhds_zero_iff.2 tendsto_id)

/-- Two functions whose difference is `o(k)` at a point within a set containing it have the same
value there. The comparison function `k` is arbitrary; it need not vanish at the point. -/
theorem eq_of_isLittleO_sub {α E F : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    [SeminormedAddCommGroup F] {s : Set α} {p : α} {f g : α → E} {k : α → F}
    (h : (fun x ↦ f x - g x) =o[𝓝[s] p] k) (hp : p ∈ s) : f p = g p := by
  have h₀ := isLittleO_pure.1 (h.norm_right.mono (pure_le_nhdsWithin hp))
  exact sub_eq_zero.1 h₀

/-- In a seminormed ring, `x ^ m = O(x ^ n)` at the origin whenever `n ≤ m`. For `n < m` in a
normed division ring Mathlib's `Asymptotics.isLittleO_pow_pow` gives little-o. -/
theorem isBigO_pow_pow_nhds_zero_of_le {𝕜 : Type*} [SeminormedRing 𝕜] {m n : ℕ} (h : n ≤ m) :
    (fun x : 𝕜 ↦ x ^ m) =O[𝓝 0] fun x ↦ x ^ n := by
  have hb : (fun x : 𝕜 ↦ x ^ (m - n)) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    ((continuous_pow (m - n)).tendsto (0 : 𝕜)).isBigO_one ℝ
  refine ((hb.mul (isBigO_refl (fun x : 𝕜 ↦ x ^ n) _).norm_right).congr
    (fun x ↦ ?_) fun x ↦ one_mul _).of_norm_right
  rw [← pow_add, Nat.sub_add_cancel h]

/-- A weight `1 + ‖f‖` in the numerator does not decrease the order of an inverse:
`g⁻¹ = O((1 + ‖f‖) / g)`. -/
theorem isBigO_inv_one_add_norm_div {α E : Type*} [SeminormedAddGroup E] (l : Filter α)
    (f : α → E) (g : α → ℝ) : (fun x ↦ (g x)⁻¹) =O[l] fun x ↦ (1 + ‖f x‖) / g x :=
  .of_bound' (.of_forall fun x ↦ by
    have hf : 1 ≤ 1 + ‖f x‖ := le_add_of_nonneg_right (norm_nonneg _)
    rw [div_eq_mul_inv, norm_mul, Real.norm_of_nonneg (zero_le_one.trans hf)]
    exact le_mul_of_one_le_left (norm_nonneg _) hf)

/-- If `f = O(g)` and `g → ∞`, then `(1 + ‖f‖) / g ^ 2 → 0`. -/
theorem IsBigO.tendsto_one_add_norm_div_sq {α E : Type*} [SeminormedAddCommGroup E] {l : Filter α}
    {f : α → E} {g : α → ℝ} (hf : f =O[l] g) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ (1 + ‖f x‖) / g x ^ 2) l (𝓝 0) := by
  have h : (fun x ↦ 1 + ‖f x‖) =O[l] g :=
    (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp hg))).isBigO.add hf.norm_left
  refine (h.mul (isBigO_refl (fun x ↦ (g x ^ 2)⁻¹) l)).trans_tendsto
    ((tendsto_inv_atTop_zero.comp hg).congr' ?_)
  filter_upwards [hg.eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply]
  field_simp

/-- If `f = O(g)` and `g → ∞`, then the scale `(1 + ‖f‖) ^ n g ^ (1 - 2n)` decreases in order as `n`
grows. -/
theorem IsBigO.one_add_norm_pow_mul_zpow {α E : Type*} [SeminormedAddCommGroup E] {l : Filter α}
    {f : α → E} {g : α → ℝ} (hf : f =O[l] g) (hg : Tendsto g l atTop) {m n : ℕ} (h : n ≤ m) :
    (fun x ↦ (1 + ‖f x‖) ^ m * g x ^ (1 - 2 * (m : ℤ)))
      =O[l] fun x ↦ (1 + ‖f x‖) ^ n * g x ^ (1 - 2 * (n : ℤ)) := by
  have hpow (k : ℕ) : (fun x ↦ g x * ((1 + ‖f x‖) / g x ^ 2) ^ k) =ᶠ[l]
      fun x ↦ (1 + ‖f x‖) ^ k * g x ^ (1 - 2 * (k : ℤ)) := by
    filter_upwards [hg.eventually_gt_atTop 0] with x hx
    rw [zpow_sub₀ hx.ne', zpow_one, zpow_mul, div_pow]
    norm_cast
    ring
  exact ((isBigO_refl g l).mul ((isBigO_pow_pow_nhds_zero_of_le h).comp_tendsto
    (hf.tendsto_one_add_norm_div_sq hg))).congr' (hpow m) (hpow n)

/-- The product of an `O(ε ^ m)` and an `O(ε ^ n)` is `O(ε ^ k)` for `k ≤ m + n`, along a filter on
which `ε → 0`. -/
theorem isBigO_mul_pow {α R 𝕜 : Type*} [SeminormedRing R] [NormedRing 𝕜] [NormMulClass 𝕜]
    {l : Filter α} {ε : α → 𝕜} {f g : α → R} {m n k : ℕ} (hε : Tendsto ε l (𝓝 0))
    (hf : f =O[l] fun a ↦ ε a ^ m) (hg : g =O[l] fun a ↦ ε a ^ n) (hk : k ≤ m + n) :
    (fun a ↦ f a * g a) =O[l] fun a ↦ ε a ^ k :=
  ((hf.mul hg).congr_right fun _ ↦ (pow_add _ _ _).symm).trans
    ((isBigO_pow_pow_nhds_zero_of_le hk).comp_tendsto hε)

/-- If each `w i` is `O(h ^ n)` along a filter `l` on a normed division ring, then
`h • ∑ i, a i • w i h` is `O(h ^ (n + 1))` along `l`. -/
theorem isBigO_smul_sum {𝕜 X : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] [IsBoundedSMul 𝕜 X] {ι : Type*} [Fintype ι] {l : Filter 𝕜} {w : ι → 𝕜 → X}
    {n : ℕ} (a : ι → 𝕜) (hw : ∀ i, w i =O[l] fun h ↦ h ^ n) :
    (fun h ↦ h • ∑ i, a i • w i h) =O[l] fun h ↦ h ^ (n + 1) :=
  ((isBigO_refl (fun h : 𝕜 ↦ h) l).smul (IsBigO.fun_sum (s := Finset.univ) fun i _ ↦
    (hw i).const_smul_left (a i))).congr_right fun h ↦ (pow_succ' h n).symm

/-- **A map within `O(‖x‖ ^ k)` of the identity is `O(‖x‖)` at the origin.** If
`w x - x = O(‖x‖ ^ k)` near `0` for some `k ≥ 1`, then `w x = O(‖x‖)` near `0`. -/
theorem isBigO_norm_of_isBigO_sub_norm_pow {E : Type*} [SeminormedAddCommGroup E] {w : E → E}
    {k : ℕ} (hk : 1 ≤ k) (hw : (fun x ↦ w x - x) =O[𝓝 0] fun x ↦ ‖x‖ ^ k) :
    w =O[𝓝 0] fun x ↦ ‖x‖ := by
  have hk1 : (fun x : E ↦ ‖x‖ ^ k) =O[𝓝 0] fun x ↦ ‖x‖ := by
    simpa using isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := E) hk
  simpa using (hw.trans hk1).add (isBigO_norm_right.2 (isBigO_refl (fun x : E ↦ x) (𝓝 0)))

/-- **A higher power of a function dominated by one tending to zero.** If `f = O(g)` along `l`
and `g` tends to `0`, then `‖f‖ ^ m = O(g ^ n)` whenever `n ≤ m`. -/
theorem IsBigO.norm_pow_of_tendsto_zero {α F : Type*} [SeminormedAddCommGroup F] {l : Filter α}
    {f : α → F} {g : α → ℝ} (h : f =O[l] g) (hg : Tendsto g l (𝓝 0)) {m n : ℕ} (hnm : n ≤ m) :
    (fun x ↦ ‖f x‖ ^ m) =O[l] fun x ↦ g x ^ n :=
  (h.norm_left.pow m).trans <| ((isBigO_refl (fun x ↦ g x ^ n) l).mul
    ((hg.pow (m - n)).isBigO_one ℝ)).congr (fun x ↦ by rw [← pow_add, Nat.add_sub_cancel' hnm])
      fun x ↦ mul_one _

/-- **An inverse-power bound about any centre is a decay bound at infinity.** If
`‖g x‖ ≤ A / ‖x - c‖ ^ n` whenever `R < ‖x - c‖`, then `g = O(x⁻¹ ^ n)` along `cobounded 𝕜`. -/
theorem isBigO_inv_pow_cobounded_of_norm_le {𝕜 E : Type*} [NormedDivisionRing 𝕜] [Norm E]
    {g : 𝕜 → E} {c : 𝕜} {R A : ℝ} (n : ℕ)
    (hg : ∀ x, R < ‖x - c‖ → ‖g x‖ ≤ A / ‖x - c‖ ^ n) :
    g =O[Bornology.cobounded 𝕜] fun x ↦ x⁻¹ ^ n := by
  -- `g = O((x - c)⁻¹ ^ n)`, as `‖x - c‖ → ∞` and so `R < ‖x - c‖` eventually
  have hR : ∀ᶠ x in Bornology.cobounded 𝕜, R < ‖x - c‖ :=
    (tendsto_norm_cobounded_atTop.comp (tendsto_sub_const_cobounded c)).eventually_gt_atTop R
  have hgc : g =O[Bornology.cobounded 𝕜] fun x ↦ (x - c)⁻¹ ^ n :=
    .of_bound A <| hR.mono fun x hx ↦ by simpa [div_eq_mul_inv] using hg x hx
  -- `x - c ∼ x`, as the constant `c` is `o(x)` by Mathlib's
  -- `Asymptotics.isLittleO_const_id_cobounded`; hence `x = O(x - c)`
  have hx : (fun x : 𝕜 ↦ x) =O[Bornology.cobounded 𝕜] fun x ↦ x - c :=
    IsEquivalent.isBigO_symm <| (isLittleO_const_id_cobounded (-c)).congr_left fun x ↦ by simp
  exact hgc.trans ((hx.inv_rev ((Bornology.eventually_ne_cobounded 0).mono
    fun _ h h0 ↦ absurd h0 h)).pow n)

/-- **A finite sum of inverse powers decays like the lowest one.** If every exponent `e k`, for
`k ∈ t`, is at least `N`, then `∑ k ∈ t, c k / z ^ e k = O(‖z‖ ^ (-N))` along `cobounded 𝕜`. -/
theorem isBigO_sum_div_pow_cobounded {ι 𝕜 : Type*} [NormedDivisionRing 𝕜] {c : ι → 𝕜}
    {e : ι → ℕ} {t : Finset ι} {N : ℕ} (he : ∀ k ∈ t, N ≤ e k) :
    (fun z : 𝕜 ↦ ∑ k ∈ t, c k / z ^ e k)
      =O[Bornology.cobounded 𝕜] fun z ↦ ‖z‖ ^ (-(N : ℝ)) := by
  refine IsBigO.fun_sum fun k hk ↦ IsBigO.of_bound ‖c k‖ ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz
  rw [norm_div, norm_pow, Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg z),
    Real.rpow_natCast, div_eq_mul_inv]
  gcongr
  exact he k hk

/-- **A power bound survives a dilation of the variable.** If `g = O(u ^ p)` along `l`, `x > 0`,
and `t ↦ x t` tends to `l` along a filter `l'` eventually in `(0, ∞)`, then `t ↦ g (x t)` is
`O(t ^ p)` along `l'`. For instance `l = l' = atTop`, or `l = l' = 𝓝[>] 0`. -/
theorem IsBigO.comp_mul_left_rpow {R : Type*} [Norm R] {l l' : Filter ℝ} {g : ℝ → R} {p x : ℝ}
    (hg : g =O[l] fun u ↦ u ^ p) (hx : 0 < x) (hl : Tendsto (x * ·) l' l)
    (hpos : ∀ᶠ t in l', 0 < t) : (fun t ↦ g (x * t)) =O[l'] fun t ↦ t ^ p := by
  refine (hg.comp_tendsto hl).trans (IsBigO.of_bound (x ^ p) (hpos.mono fun t ht ↦ ?_))
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.mul_rpow hx.le ht.le]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx p)]

/-- **A power bound on a sequence passes to its step function.** If `u n = O(n ^ r)` as
`n → ∞`, then `u ⌊t⌋₊ = O(t ^ r)` as `t → ∞`, for every real exponent `r`. -/
theorem IsBigO.comp_natFloor_rpow {E : Type*} [Norm E] {u : ℕ → E} {r : ℝ}
    (hu : u =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    (fun t : ℝ ↦ u ⌊t⌋₊) =O[atTop] (· ^ r) := by
  have hmax : (fun t : ℝ ↦ max t 0) =ᶠ[atTop] fun t ↦ t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact max_eq_left ht
  have hequiv : (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) ~[atTop] fun t ↦ max t 0 :=
    isEquivalent_nat_floor.congr_right hmax.symm
  exact (hu.comp_tendsto tendsto_nat_floor_atTop).trans <|
    (hequiv.rpow fun _ ↦ le_max_right _ _).isBigO.congr' EventuallyEq.rfl
      (hmax.fun_comp fun t ↦ t ^ r)

/-- For a bounded scalar action, weighting the norm of `ψ • F` by `Q` preserves a growth bound
on `F`, with comparison function `P * Q * ‖ψ‖`. No sign conditions on the weights are needed. -/
theorem IsBigO.mul_norm_smul {α R E : Type*} [SeminormedAddGroup R] [SeminormedAddGroup E]
    [SMulZeroClass R E] [IsBoundedSMul R E] {l : Filter α} {F : α → E} {P Q : α → ℝ} {ψ : α → R}
    (hFP : F =O[l] P) :
    (fun v ↦ Q v * ‖ψ v • F v‖) =O[l] fun v ↦ P v * Q v * ‖ψ v‖ := by
  obtain ⟨C, hC⟩ := hFP.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with v hv
  simp only [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖Q v‖ * ‖ψ v • F v‖ ≤ ‖Q v‖ * (‖ψ v‖ * (C * ‖P v‖)) :=
        mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- **A big-O bound on a set by a nonnegative real function.** If `g ≥ 0` on `s`, then
`f = O(g)` on `s` exactly when `‖f x‖ ≤ c * g x` on `s` for some constant `c`. -/
theorem isBigO_principal_iff_of_nonneg {α E : Type*} [Norm E] {f : α → E} {g : α → ℝ}
    {s : Set α} (hg : ∀ x ∈ s, 0 ≤ g x) :
    f =O[𝓟 s] g ↔ ∃ c, ∀ x ∈ s, ‖f x‖ ≤ c * g x :=
  isBigO_principal.trans <| exists_congr fun _ ↦ forall₂_congr fun x hx ↦ by
    rw [Real.norm_of_nonneg (hg x hx)]

/-- **An eventual big-O bound holds on a whole half-line once it holds on its intervals.** If
`f = O(g)` at `atTop` and `f = O(g)` uniformly on every interval `[a, b]`, then `f = O(g)`
uniformly on `[a, ∞)`. The norms need not be nonnegative. -/
theorem IsBigO.isBigO_principal_Ici_of_isBigO_principal_Icc {ι E F : Type*} [LinearOrder ι]
    [Norm E] [Norm F] {f : ι → E} {g : ι → F} {a : ι} (h : f =O[atTop] g)
    (hI : ∀ b, f =O[𝓟 (Set.Icc a b)] g) :
    f =O[𝓟 (Set.Ici a)] g := by
  -- `eventually_atTop` needs a nonempty order
  have : Nonempty ι := ⟨a⟩
  -- the bound at `atTop` holds with a constant `c` on some tail `[b, ∞)`, and the bound on
  -- `[a, b]` with a constant `c'`
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨b, hb⟩ := eventually_atTop.mp hc
  obtain ⟨c', hc'⟩ := isBigO_principal.mp (hI b)
  have h₀ (x : ι) (hx : a ≤ x) : ‖f x‖ ≤ c * ‖g x‖ ∨ ‖f x‖ ≤ c' * ‖g x‖ :=
    (le_total b x).imp (hb x) fun hxb ↦ hc' x ⟨hx, hxb⟩
  -- the norms may be negative, so the constraint `‖f x‖ ≤ C * ‖g x‖` is a lower bound on `C`
  -- where `‖g x‖ > 0` and an upper bound where `‖g x‖ < 0`. Take for `C` the supremum of the
  -- set `L` of the lower bounds `‖f x‖ / ‖g x‖` and of `min c c'`, which `max c c'` bounds.
  set L := insert (min c c') ((fun x ↦ ‖f x‖ / ‖g x‖) '' {x | a ≤ x ∧ 0 < ‖g x‖})
  have hL : BddAbove L := by
    refine ⟨max c c', ?_⟩
    rintro _ (rfl | ⟨y, ⟨hy, hgy⟩, rfl⟩)
    · exact min_le_max
    · dsimp only
      rw [div_le_iff₀ hgy]
      rcases h₀ y hy with h | h
      · exact h.trans (by gcongr; exact le_max_left _ _)
      · exact h.trans (by gcongr; exact le_max_right _ _)
  refine isBigO_principal.mpr ⟨sSup L, fun x (hx : a ≤ x) ↦ ?_⟩
  rcases lt_or_ge 0 ‖g x‖ with hgx | hgx
  · rw [← div_le_iff₀ hgx]
    exact le_csSup hL (.inr ⟨x, ⟨hx, hgx⟩, rfl⟩)
  -- where `‖g x‖ ≤ 0`, every `s ∈ L` satisfies the constraint at `x`: `min c c'` by the choice
  -- of `c` and `c'`, and a lower bound from `y` as `x` and `y` share the constant on `[a, max x y]`
  have hs : ∀ s ∈ L, ‖f x‖ ≤ s * ‖g x‖ := by
    rintro _ (rfl | ⟨y, ⟨hy, hgy⟩, rfl⟩)
    · rcases h₀ x hx with h | h
      · exact h.trans (mul_le_mul_of_nonpos_right (min_le_left _ _) hgx)
      · exact h.trans (mul_le_mul_of_nonpos_right (min_le_right _ _) hgx)
    · obtain ⟨d, hd⟩ := isBigO_principal.mp (hI (max x y))
      exact (hd x ⟨hx, le_max_left _ _⟩).trans <| mul_le_mul_of_nonpos_right
        ((div_le_iff₀ hgy).mpr (hd y ⟨hy, le_max_right _ _⟩)) hgx
  rcases hgx.lt_or_eq with hgx | hgx
  · rw [← le_div_iff_of_neg hgx]
    exact csSup_le (Set.insert_nonempty _ _) fun s hs' ↦ (le_div_iff_of_neg hgx).mpr (hs s hs')
  · simpa [hgx] using hs _ (Set.mem_insert _ _)

/-- **An eventual big-O bound holds on a whole half-line.** If `f = O(g)` at `atTop` and, on
every interval `[a, b]`, `‖g‖` is bounded below by a positive constant and `f` is bounded, then
`f = O(g)` uniformly on `[a, ∞)`. The lower bound on `‖g‖` may depend on `b`, so `‖g‖` may tend
to zero. -/
theorem IsBigO.isBigO_principal_Ici {ι E F : Type*} [LinearOrder ι] [Norm E] [Norm F]
    {f : ι → E} {g : ι → F} {a : ι} (h : f =O[atTop] g)
    (hg : ∀ b, ∃ c > 0, ∀ x ∈ Set.Icc a b, c ≤ ‖g x‖)
    (hf : ∀ b, ∃ B, ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ B) :
    f =O[𝓟 (Set.Ici a)] g := by
  -- on `[a, b]`, `‖f‖ ≤ B` and `‖g‖ ≥ c`
  refine h.isBigO_principal_Ici_of_isBigO_principal_Icc fun b ↦ ?_
  obtain ⟨c, hc, hgc⟩ := hg b
  obtain ⟨B, hB⟩ := hf b
  refine isBigO_principal.mpr ⟨max B 0 / c, fun x hx ↦ ?_⟩
  calc ‖f x‖ ≤ max B 0 := (hB x hx).trans (le_max_left _ _)
    _ ≤ max B 0 / c * ‖g x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (hgc x hx) (le_max_right _ _)

/-- **An eventual big-O bound holds on a whole half-line, continuous version.** In a linear
order whose closed intervals are compact, if `f = O(g)` at `atTop`, both functions take values in
seminormed groups and are continuous on `[a, ∞)`, and `‖g‖` does not vanish there, then
`f = O(g)` uniformly on `[a, ∞)`. The majorant `‖g‖` may tend to zero, as for an exponentially
decaying majorant. -/
theorem IsBigO.isBigO_principal_Ici_of_continuousOn {ι E F : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [CompactIccSpace ι] [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : ι → E} {g : ι → F} {a : ι} (h : f =O[atTop] g) (hf : ContinuousOn f (Set.Ici a))
    (hg : ContinuousOn g (Set.Ici a)) (hg0 : ∀ x ∈ Set.Ici a, ‖g x‖ ≠ 0) :
    f =O[𝓟 (Set.Ici a)] g := by
  -- on the compact `[a, b]`, the continuous positive `‖g‖` has a positive lower bound, and the
  -- continuous `f` is bounded
  exact h.isBigO_principal_Ici
    (fun b ↦ isCompact_Icc.exists_forall_le' (hg.norm.mono Set.Icc_subset_Ici_self)
      fun x hx ↦ (norm_nonneg _).lt_of_ne' (hg0 x hx.1))
    fun b ↦ isCompact_Icc.exists_bound_of_continuousOn (hf.mono Set.Icc_subset_Ici_self)

/-- **A big-O bound at `a⁺` holds on a whole interval `(a, b]`, continuous version.** In a
linear order with the order topology whose closed intervals are compact, if `f = O(g)` as
`x → a⁺`, both functions take values in seminormed groups and are continuous on `(a, b]`, and `‖g‖`
does not vanish there, then `f = O(g)` uniformly on `(a, b]`. This is the counterpart at a left
endpoint of `IsBigO.isBigO_principal_Ici_of_continuousOn`. -/
theorem IsBigO.isBigO_principal_Ioc_of_continuousOn {ι E F : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι] [SeminormedAddGroup E]
    [SeminormedAddGroup F] {f : ι → E} {g : ι → F} {a b : ι} (h : f =O[𝓝[>] a] g)
    (hf : ContinuousOn f (Set.Ioc a b)) (hg : ContinuousOn g (Set.Ioc a b))
    (hg0 : ∀ x ∈ Set.Ioc a b, ‖g x‖ ≠ 0) : f =O[𝓟 (Set.Ioc a b)] g := by
  rcases le_or_gt b a with hba | hab
  · simp only [Set.Ioc_eq_empty hba.not_gt, principal_empty, isBigO_bot]
  -- near `a` the bound holds on some `(a, u)`; on the compact `[u, b] ⊆ (a, b]` the continuous `f`
  -- is bounded and the continuous nonvanishing `‖g‖` is bounded below
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hab).mp hC
  have hK : Set.Icc u b ⊆ Set.Ioc a b := fun x hx ↦ ⟨lt_of_lt_of_le hu hx.1, hx.2⟩
  have hfar : f =O[𝓟 (Set.Icc u b)] g :=
    ((hf.mono hK).isBigO_principal isCompact_Icc (c := (1 : ℝ)) (by norm_num)).trans
      (((hg.norm.mono hK).isBigO_rev_principal isCompact_Icc (fun x hx ↦ hg0 x (hK hx))
        (1 : ℝ)).trans (IsBigO.of_bound' (Eventually.of_forall fun x ↦
          (Real.norm_of_nonneg (norm_nonneg (g x))).le)))
  obtain ⟨C', hC'⟩ := isBigO_principal.mp hfar
  refine isBigO_principal.mpr ⟨max C C', fun x hx ↦ ?_⟩
  rcases lt_or_ge x u with hxu | hux
  · exact (hsub ⟨hx.1, hxu⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (hC' x ⟨hux, hx.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **A constant multiple of `ψ` is `o(ψ)` only if it vanishes.** If `‖ψ‖` is eventually
nonnegative and frequently nonzero along `l`, the vector `c` lies in a normed additive group, whose
norm vanishes only at `0` (a seminorm does not suffice), and scalar multiplication satisfies
`‖r • c‖ = ‖r‖ * ‖c‖` at `c` for every scalar `r`, then `ψ • c = o(ψ)` along `l` if and only if
`c = 0`. Eventual nonnegativity holds whenever `𝕜` is a seminormed additive group (by
`norm_nonneg`), and the norm identity holds for every action with `NormSMulClass` (by
`norm_smul`). -/
@[simp]
theorem isLittleO_smul_const_self_iff {α 𝕜 E : Type*} [Norm 𝕜] [NormedAddGroup E] [SMul 𝕜 E]
    {l : Filter α} {ψ : α → 𝕜} {c : E} (hψ₀ : ∀ᶠ x in l, 0 ≤ ‖ψ x‖)
    (hψ : ∃ᶠ x in l, ‖ψ x‖ ≠ 0) (hc : ∀ r : 𝕜, ‖r • c‖ = ‖r‖ * ‖c‖) :
    (fun x => ψ x • c) =o[l] ψ ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun hc₀ ↦ isLittleO_iff.mpr fun ε hε ↦ hψ₀.mono fun x hx ↦ ?_⟩
  · by_contra hc₀
    -- `‖ψ x • c‖ = ‖c‖ * ‖ψ x‖`, so `‖c‖ * ‖ψ‖ = o(ψ)`; cancelling the nonzero constant `‖c‖`
    -- gives `‖ψ‖ = o(‖ψ‖)`, impossible as `‖ψ‖` is frequently nonzero
    have h₁ : (fun x ↦ ‖c‖ * ‖ψ x‖) =o[l] ψ :=
      (IsBigOWith.of_bound (c := 1) (g := fun x ↦ ψ x • c) <| hψ₀.mono fun x hx ↦ by
        rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hx), hc,
          mul_comm]).trans_isLittleO h one_pos
    exact isLittleO_irrefl' (hψ.mono fun x hx ↦ by simpa using hx)
      (((isLittleO_const_mul_left_iff (norm_ne_zero_iff.mpr hc₀)).mp h₁).trans_isBigO
        (isBigO_of_le l fun x ↦ Real.le_norm_self _))
  · rw [hc, hc₀, norm_zero, mul_zero]
    exact mul_nonneg hε.le hx

/-- **A scalar function times a constant vector is big-O of the scalar function:**
`(fun x => u x • c) =O[l] u`, with constant `‖c‖`, whenever scalar multiplication satisfies
`‖r • c‖ ≤ ‖r‖ * ‖c‖` at `c`. This holds for every bounded scalar action preserving zero
(`SMulZeroClass`) on seminormed additive groups, by `norm_smul_le`. -/
theorem isBigO_smul_const_self {α 𝕜 E : Type*} [Norm 𝕜] [Norm E] [SMul 𝕜 E]
    {l : Filter α} (u : α → 𝕜) (c : E) (hc : ∀ r : 𝕜, ‖r • c‖ ≤ ‖r‖ * ‖c‖) :
    (fun x => u x • c) =O[l] u :=
  IsBigO.of_bound ‖c‖ (Eventually.of_forall fun x => (hc (u x)).trans_eq (mul_comm _ _))

/-- **A scalar function times a vector function with a nonzero limit is comparable to the scalar
function.** If `u → v ≠ 0` along `l`, then `f • u =Θ f` along `l`. -/
theorem _root_.Filter.Tendsto.isTheta_smul {α 𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {f : α → 𝕜} {u : α → E} {v : E}
    (hu : Tendsto u l (𝓝 v)) (hv : v ≠ 0) : (fun x ↦ f x • u x) =Θ[l] f := by
  have hu₁ : u =Θ[l] fun _ ↦ (1 : 𝕜) :=
    ((isEquivalent_const_iff_tendsto hv).2 hu).isTheta.trans (isTheta_const_const hv one_ne_zero)
  simpa using (isTheta_refl f l).smul hu₁

/-- **Evaluation at a unit vector is bounded by the operator norm.** For continuous linear maps
`L a` and vectors `x a`, `‖x a‖⁻¹ • L a (x a) = O(L)`, along any filter. -/
theorem isBigO_inv_norm_smul_apply {α E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (l : Filter α) (L : α → E →L[ℝ] F)
    (x : α → E) : (fun a ↦ ‖x a‖⁻¹ • L a (x a)) =O[l] L := by
  refine IsBigO.of_bound' (Eventually.of_forall fun a ↦ ?_)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ((L a).le_opNorm (x a))

/-- **Applying operators to vectors.** If a family of continuous linear maps `L` is `O(a)` and a
family of vectors `v` is `O(b)` along `l`, then `L x (v x) = O(a x * b x)` along `l`. -/
theorem IsBigO.clm_apply {α 𝕜 E F R : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedRing R] [NormMulClass R] {l : Filter α} {L : α → E →L[𝕜] F} {v : α → E} {a b : α → R}
    (hL : L =O[l] a) (hv : v =O[l] b) : (fun x ↦ L x (v x)) =O[l] fun x ↦ a x * b x :=
  (IsBigO.of_bound' (Eventually.of_forall fun x ↦ ((L x).le_opNorm (v x)).trans
    (le_abs_self _))).trans (hL.norm_left.mul hv.norm_left)

/-- **A little-o bound as an eventual inequality.** For real functions with `g` eventually
nonnegative, `f = o(g)` gives `f x ≤ C * g x` eventually, for every `C > 0`. This drops the norms
from `IsLittleO.bound` on the side where they are not needed. -/
theorem IsLittleO.eventually_le_mul {α : Type*} {l : Filter α} {f g : α → ℝ} {C : ℝ}
    (h : f =o[l] g) (hC : 0 < C) (hg : ∀ᶠ x in l, 0 ≤ g x) : ∀ᶠ x in l, f x ≤ C * g x := by
  filter_upwards [h.bound hC, hg] with x hx hgx
  rw [Real.norm_of_nonneg hgx] at hx
  exact (Real.le_norm_self _).trans hx

/-- **A bound for an eventually nonvanishing function is eventually nonvanishing.** If
`f =O[l] g` and `f` is eventually nonzero along `l`, then so is `g`. -/
theorem IsBigO.eventually_ne_zero {α E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {l : Filter α} {f : α → E} {g : α → F} (h : f =O[l] g) (hf : ∀ᶠ x in l, f x ≠ 0) :
    ∀ᶠ x in l, g x ≠ 0 :=
  (h.eq_zero_imp.and hf).mono fun _ hx hg ↦ hx.2 (hx.1 hg)

/-- **An asymptotic equivalent of an eventually nonvanishing function is eventually nonvanishing.**
If `u ~[l] v` and `v` is eventually nonzero along `l`, then so is `u`, since `v = O(u)`. -/
theorem IsEquivalent.eventually_ne_zero {α β : Type*} [NormedAddCommGroup β] {l : Filter α}
    {u v : α → β} (h : u ~[l] v) (hv : ∀ᶠ x in l, v x ≠ 0) : ∀ᶠ x in l, u x ≠ 0 :=
  h.isBigO_symm.eventually_ne_zero hv

/-- **A factor tending to one preserves asymptotic equivalence.** If `u ~[l] v` and `f` tends
to `1` along `l`, then `u * f ~[l] v`, in any normed ring. -/
theorem IsEquivalent.mul_of_tendsto_one {α β : Type*} [NormedRing β] {l : Filter α}
    {u v f : α → β} (huv : u ~[l] v) (hf : Tendsto f l (𝓝 1)) : u * f ~[l] v := by
  refine IsEquivalent.trans (IsLittleO.of_bound fun c hc => ?_) huv
  filter_upwards [Metric.tendsto_nhds.1 hf c hc] with x hx
  rw [dist_eq_norm] at hx
  rw [Pi.sub_apply, Pi.mul_apply, ← mul_sub_one, mul_comm c]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _))

/-- **An asymptotic equivalent with a scaled limit gives an eventual upper bound.** For real
functions, if `f ~[l] g`, `g * w` tends to `c` and `w` is eventually positive along `l`, then
eventually `f x ≤ K / w x`, for every `K > c`. -/
theorem IsEquivalent.eventually_le_div {α : Type*} {l : Filter α} {f g w : α → ℝ} {c K : ℝ}
    (hfg : f ~[l] g) (hw : ∀ᶠ x in l, 0 < w x) (hg : Tendsto (fun x ↦ g x * w x) l (𝓝 c))
    (hK : c < K) : ∀ᶠ x in l, f x ≤ K / w x := by
  have hf : Tendsto (f * w) l (𝓝 c) := (hfg.mul .refl).symm.tendsto_nhds hg
  filter_upwards [hw, hf.eventually_le_const hK] with x h₀ h₁
  exact (le_div_iff₀ h₀).2 h₁

/-- **A factor `1 + O(g)` can be removed from an expansion.** If `F` tends to `1` along `l`,
`F = 1 + O(g)`, and `F ^ n • x = a + O(g)` with a bounded main term `a`, then `x = a + O(g)`. -/
theorem IsBigO.sub_of_pow_smul_sub {α 𝕜 E G : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [SeminormedAddCommGroup G]
    {l : Filter α} {F : α → 𝕜} {x a : α → E} {g : α → G} {n : ℕ}
    (h : (fun t ↦ F t ^ n • x t - a t) =O[l] g) (hF : Tendsto F l (𝓝 1))
    (hFg : (fun t ↦ F t - 1) =O[l] g) (ha : a =O[l] fun _ ↦ (1 : ℝ)) :
    (fun t ↦ x t - a t) =O[l] g := by
  -- `F ^ n - 1 = (∑ i < n, F ^ i) (F - 1)`, and the sum is bounded.
  have hpow : (fun t ↦ F t ^ n - 1) =O[l] fun t ↦ ‖g t‖ :=
    (((tendsto_finsetSum (Finset.range n) fun i _ ↦ hF.pow i).isBigO_one ℝ).mul
      hFg.norm_right).congr (fun t ↦ geom_sum_mul _ _) fun t ↦ one_mul _
  -- `x - a = (F ^ n)⁻¹ • ((F ^ n • x - a) - (F ^ n - 1) • a)`
  refine .of_norm_right <| ((((hF.pow n).inv₀ (by simp)).isBigO_one ℝ).smul
    (h.norm_right.sub ((hpow.smul ha).congr_right fun t ↦ mul_one _))).congr' ?_
      (.of_forall fun t ↦ one_mul _)
  filter_upwards [hF.eventually_ne one_ne_zero] with t ht
  rw [sub_smul, one_smul, sub_sub_sub_cancel_right, ← smul_sub, inv_smul_smul₀ (pow_ne_zero n ht)]

/-- **An eventual `O((log x)⁻¹)` bound holds on a whole half-line `[a, ∞)` (`a > 1`).** If
`f = O((log x)⁻¹)` at `atTop` and `f` is bounded on every compact interval `[a, b]`, then there is
a constant `C ≥ 0` with `‖f x‖ ≤ C / log x` for all `x ≥ a`. Unlike
`IsBigO.isBigO_principal_Ici_of_continuousOn`, `f` need not be continuous. -/
theorem IsBigO.exists_norm_le_div_log {E : Type*} [Norm E] {f : ℝ → E} {a : ℝ}
    (hO : f =O[atTop] fun x ↦ (Real.log x)⁻¹) (ha : 1 < a)
    (hbdd : ∀ b : ℝ, ∃ B : ℝ, ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, a ≤ x → ‖f x‖ ≤ C / Real.log x := by
  have hlog {x : ℝ} (hx : a ≤ x) : 0 < Real.log x := Real.log_pos (ha.trans_le hx)
  -- on `[a, b]`, `(log x)⁻¹ ≥ (log (max a b))⁻¹ > 0`, as `log` is increasing
  have hO' : f =O[𝓟 (Set.Ici a)] fun x ↦ (Real.log x)⁻¹ := by
    refine hO.isBigO_principal_Ici (fun b ↦ ⟨(Real.log (max a b))⁻¹,
      inv_pos.mpr (hlog (le_max_left a b)), fun x hx ↦ ?_⟩) hbdd
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hlog hx.1).le)]
    exact inv_anti₀ (hlog hx.1) (Real.log_le_log (zero_lt_one.trans (ha.trans_le hx.1))
      (hx.2.trans (le_max_right a b)))
  obtain ⟨C, hC0, hC⟩ := hO'.exists_pos
  refine ⟨C, hC0.le, fun x hx ↦ ?_⟩
  simpa [norm_inv, Real.norm_of_nonneg (hlog hx).le, div_eq_mul_inv] using
    isBigOWith_principal.mp hC x hx

/-- **Finitely many power bounds at `0+` hold uniformly near `0`.** If `f k = O(t ^ e k)` as
`t → 0+` for each `k ≤ n`, then a single constant `C` and a single interval `(0, b]` give
`‖f k t‖ ≤ C t ^ e k` for all `k ≤ n` and `t ∈ (0, b]`. -/
theorem exists_forall_norm_le_mul_rpow_of_isBigO {E : Type*} [Norm E] {f : ℕ → ℝ → E}
    {e : ℕ → ℝ} (n : ℕ) (hf : ∀ k ≤ n, f k =O[𝓝[>] 0] fun t ↦ t ^ e k) :
    ∃ C b : ℝ, 0 < b ∧ ∀ k ≤ n, ∀ t ∈ Set.Ioc 0 b, ‖f k t‖ ≤ C * t ^ e k := by
  have h : ∀ k ≤ n, ∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f k t‖ ≤ C * t ^ e k := fun k hk ↦ by
    obtain ⟨C, hC⟩ := (hf k hk).bound
    refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with t h (ht : 0 < t)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at h
  choose! C hC using h
  -- the sum of the `|C j|` is a common constant for the finitely many indices
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (n + 1),
      ‖f k t‖ ≤ (∑ j ∈ Finset.range (n + 1), |C j|) * t ^ e k := by
    refine (eventually_all_finset _).2 fun k hk ↦ ?_
    filter_upwards [hC k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), self_mem_nhdsWithin]
      with t h (ht : 0 < t)
    exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) hk)) (Real.rpow_nonneg ht.le _))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  have hu : 0 < u := hu
  exact ⟨_, u / 2, by positivity, fun k hk t ht ↦
    hsub ⟨ht.1, ht.2.trans_lt (half_lt_self hu)⟩ k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))⟩

/-- For a constant `c` and `β ≤ n`, `(c / x) ^ n = O(x ^ (-β))` as `x → +∞`. -/
theorem isBigO_const_div_pow_rpow_neg_atTop (c : ℂ) {β : ℝ} {n : ℕ} (hβn : β ≤ n) :
    (fun x : ℝ ↦ (c / (x : ℂ)) ^ n) =O[atTop] fun x ↦ x ^ (-β) := by
  refine IsBigO.of_bound (‖c‖ ^ n) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), div_pow, div_eq_mul_inv,
    ← Real.rpow_natCast x n, ← Real.rpow_neg hx0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hβn))
    (by positivity)

/-- **Multiplying a power bound by `c/x`.** If `f(x) = O(x^e)` as `x → ∞`, then
`(c/x) f(x) = O(x^{e-1})` as `x → ∞`, for every complex `c`. -/
theorem IsBigO.const_div_ofReal_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {e : ℝ} (hf : f =O[atTop] fun x ↦ x ^ e) (c : ℂ) :
    (fun x : ℝ ↦ (c / x) • f x) =O[atTop] fun x ↦ x ^ (e - 1) := by
  have hpos := eventually_gt_atTop (0 : ℝ)
  have hc : (fun x : ℝ ↦ c / x) =O[atTop] fun x ↦ x ^ (-1 : ℝ) :=
    IsBigO.of_bound ‖c‖ (hpos.mono fun x hx ↦ by
      rw [norm_div, Real.rpow_neg_one, Complex.norm_real, Real.norm_of_nonneg hx.le,
        Real.norm_of_nonneg (inv_nonneg.2 hx.le), div_eq_mul_inv])
  refine (hc.smul hf).congr' .rfl (hpos.mono fun x hx ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← Real.rpow_add hx, neg_add_eq_sub]

/-- Shifting the variable does not change the order of `s⁻ᵏ` at `+∞`:
`(s - s₁)⁻ᵏ = Θ(s⁻ᵏ)` as `s → +∞`. -/
theorem isTheta_inv_sub_pow_atTop (s₁ : ℝ) (k : ℕ) :
    (fun s : ℝ ↦ ((s - s₁) ^ k)⁻¹) =Θ[atTop] fun s ↦ (s ^ k)⁻¹ :=
  ((IsEquivalent.refl.sub_isLittleO (isLittleO_const_id_atTop s₁)).pow k).inv.isTheta

/-- For `m < n`, `sᵐ / sⁿ = O(s⁻¹)` as `s → +∞`. -/
theorem isBigO_pow_mul_inv_pow_atTop {m n : ℕ} (h : m < n) :
    (fun s : ℝ ↦ s ^ m * (s ^ n)⁻¹) =O[atTop] fun s ↦ s⁻¹ := by
  have h₁ : (fun s : ℝ ↦ s ^ 1) =O[atTop] fun s ↦ s ^ (n - m) := by
    rcases (show 1 ≤ n - m by omega).eq_or_lt with h' | h'
    · rw [← h']
    · exact (isLittleO_pow_pow_atTop_of_lt h').isBigO
  refine (h₁.inv_rev ?_).congr' ?_ (by simp)
  · filter_upwards [eventually_gt_atTop 0] with s hs h
    exact absurd h (pow_ne_zero 1 hs.ne')
  · filter_upwards [eventually_gt_atTop 0] with s hs
    rw [pow_sub₀ _ hs.ne' h.le, mul_inv, inv_inv, mul_comm]

/-- **Inverting a polynomial lower bound.** If `s⁻ⁿ = O(g s)` as `s → +∞`, then
`(g s)⁻¹ = O(sⁿ)`: a function decaying no faster than `s⁻ⁿ` has an inverse growing no faster than
`sⁿ`. -/
theorem IsBigO.inv_rev_pow {𝕜 : Type*} [NormedDivisionRing 𝕜] {g : ℝ → 𝕜} {n : ℕ}
    (h : (fun s : ℝ ↦ (s ^ n)⁻¹) =O[atTop] g) :
    (fun s ↦ (g s)⁻¹) =O[atTop] fun s : ℝ ↦ s ^ n := by
  simpa using h.inv_rev (by
    filter_upwards [eventually_gt_atTop 0] with s hs h
    exact absurd h (inv_ne_zero (pow_ne_zero n hs.ne')))

/-- **Restriction of an oscillatory exponential bound to the positive real axis.** For purely
imaginary `s` the factor `‖e^{s (z - a)}‖` is constant on the real axis, so a bound by it times
`‖z‖ ^ p`, as `z → ∞` along a set containing all large positive reals, becomes the bound `x ^ p`. -/
theorem IsBigO.comp_ofReal_of_norm_cexp_mul_rpow {E : Type*} [Norm E] {f : ℂ → E} {s a : ℂ}
    {p : ℝ} {S : Set ℂ}
    (h : f =O[Bornology.cobounded ℂ ⊓ 𝓟 S] fun z ↦ ‖Complex.exp (s * (z - a))‖ * ‖z‖ ^ p)
    (hs : s.re = 0) (hS : ∀ᶠ x : ℝ in atTop, (x : ℂ) ∈ S) :
    (fun x : ℝ ↦ f x) =O[atTop] fun x ↦ x ^ p := by
  have hlim : Tendsto (fun x : ℝ ↦ (x : ℂ)) atTop (Bornology.cobounded ℂ ⊓ 𝓟 S) :=
    tendsto_inf.2 ⟨RCLike.tendsto_ofReal_atTop_cobounded ℂ, tendsto_principal.2 hS⟩
  refine (h.comp_tendsto hlim).trans (IsBigO.of_bound (Real.exp (s.im * a.im)) ?_)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hre : (s * (x - a)).re = s.im * a.im := by simp [Complex.mul_re, hs]
  simp only [Function.comp_apply, norm_mul, Complex.norm_exp, hre, Complex.norm_real,
    Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (Real.exp_pos _).le, le_refl]

section InfDist

open Metric

variable {X : Type*} [PseudoMetricSpace X] {A : Set X} {x : X}

/-- Near any point, off the closure of a nonempty set `A`, larger powers of the inverse distance to
`A` dominate smaller ones. -/
theorem isBigO_inv_infDist_pow (hA : A.Nonempty) {M N : ℕ} (h : M ≤ N) :
    (fun y ↦ (infDist y A)⁻¹ ^ M) =O[𝓝[(closure A)ᶜ] x] fun y ↦ (infDist y A)⁻¹ ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  -- The quotient `infDist y A ^ k` is continuous, hence bounded near `x`.
  have hk : (fun y ↦ infDist y A ^ k) =O[𝓝[(closure A)ᶜ] x] fun _ ↦ (1 : ℝ) :=
    (((continuous_infDist_pt A).pow k).continuousAt.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
  refine (hk.mul (isBigO_refl (fun y ↦ (infDist y A)⁻¹ ^ (M + k)) _)).congr' ?_
    (.of_forall fun _ ↦ one_mul _)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [pow_add, mul_left_comm, ← mul_pow,
    mul_inv_cancel₀ ((infDist_pos_iff_notMem_closure hA).1 hy).ne', one_pow, mul_one]

/-- If the distance to a nonempty set `A` is at most a constant times `d` near `x`, off the closure
of `A`, then the powers of the inverse of `d` are bounded there by those of the inverse distance to
`A`. -/
theorem isBigO_inv_pow_of_infDist_le {d : X → ℝ} {c : ℝ} (hA : A.Nonempty)
    (h : ∀ᶠ y in 𝓝[(closure A)ᶜ] x, infDist y A ≤ c * d y) (N : ℕ) :
    (fun y ↦ (d y)⁻¹ ^ N) =O[𝓝[(closure A)ᶜ] x] fun y ↦ (infDist y A)⁻¹ ^ N := by
  have hd : (fun y ↦ infDist y A) =O[𝓝[(closure A)ᶜ] x] d := .of_bound |c| <| h.mono fun y hy ↦ by
    rw [Real.norm_of_nonneg infDist_nonneg, Real.norm_eq_abs, ← abs_mul]
    exact hy.trans (le_abs_self _)
  refine (hd.inv_rev ?_).pow N
  filter_upwards [self_mem_nhdsWithin] with y hy h0
  exact absurd h0 ((infDist_pos_iff_notMem_closure hA).1 hy).ne'

end InfDist

end Asymptotics

namespace TauCeti

section

open Asymptotics Set

variable {V F G : Type*} [SeminormedAddCommGroup V] [Norm F] [Norm G] {g : ℝ → V}

/-- Truncation to `(0, 1]` preserves any bound at `0+` and vanishes eventually at `+∞`. -/
theorem isBigO_indicator_Ioc {u : ℝ → F} (hg0 : g =O[𝓝[>] 0] u) (v : ℝ → G) :
    (Ioc 0 1).indicator g =O[atTop] v ∧ (Ioc 0 1).indicator g =O[𝓝[>] 0] u := by
  constructor
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact (indicator_of_notMem (fun (h : t ∈ Ioc 0 1) ↦ ht.not_ge h.2) g).symm
  · refine hg0.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (indicator_of_mem (Ioo_subset_Ioc_self ht) g).symm

/-- Truncation to `(r, ∞)` for `0 < r` preserves bounds at `+∞` and vanishes at `0+`. -/
theorem isBigO_indicator_Ioi {r : ℝ} (hr : 0 < r) {v : ℝ → G} (hg1 : g =O[atTop] v)
    (u : ℝ → F) :
    (Ioi r).indicator g =O[atTop] v ∧ (Ioi r).indicator g =O[𝓝[>] 0] u := by
  constructor
  · refine hg1.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop r] with t ht
    exact (indicator_of_mem ht g).symm
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact (indicator_of_notMem (fun (h : r < t) ↦ ht.2.not_gt h) g).symm

end

open Asymptotics in
/-- When `‖p k‖` tends to infinity, every nonzero translate `a₀ + p k` has norm at least
a fixed positive multiple of `1 + ‖p k‖`. -/
theorem exists_pos_mul_le_norm_add {ι E : Type*} [NormedAddCommGroup E] {p : ι → E}
    (hp : Tendsto (fun k ↦ ‖p k‖) cofinite atTop) (a₀ : E) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ k, a₀ + p k ≠ 0 → θ * (1 + ‖p k‖) ≤ ‖a₀ + p k‖ := by
  have hO : (fun k ↦ 1 + ‖p k‖) =O[cofinite] (fun k ↦ a₀ + p k) := by
    have h₁ := IsEquivalent.refl.const_add_of_norm_tendsto_atTop (c := (1 : ℝ))
      (v := fun k ↦ ‖p k‖) (tendsto_norm_atTop_atTop.comp hp)
    have h₂ := IsEquivalent.refl.const_add_of_norm_tendsto_atTop (c := a₀) (v := p) hp
    exact h₁.isBigO.trans h₂.isBigO_symm.norm_left
  obtain ⟨C, hC, hbound⟩ := bound_of_isBigO_cofinite hO
  refine ⟨C⁻¹, inv_pos.mpr hC, fun k hk ↦ (inv_mul_le_iff₀ hC).mpr ?_⟩
  simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖p k‖)] using
    hbound hk

/-- If the weighted terms `aₙ qⁿ` of a real sequence at a radius `q > 0` are bounded by `A`, then
at the radius `c` its weighted terms are bounded by `A * (|c| / q)ⁿ`. Applied to the coefficient
norms of a power series, this is the estimate behind every loss of radius. -/
theorem mul_abs_pow_le_of_forall_mul_pow_le {a : ℕ → ℝ} {q A c : ℝ} (hq : 0 < q)
    (hA : ∀ n, a n * q ^ n ≤ A) (n : ℕ) : a n * |c| ^ n ≤ A * (|c| / q) ^ n :=
  calc a n * |c| ^ n = a n * q ^ n * (|c| / q) ^ n := by
        rw [div_pow]; field_simp
    _ ≤ A * (|c| / q) ^ n := by gcongr; exact hA n

/-- **Exponential decay beats every power.** For `c > 0`, `e^{-c s} = o((s ^ k)⁻¹)` at `+∞`: the
natural-power form of Mathlib's `isLittleO_exp_neg_mul_rpow_atTop`. -/
theorem isLittleO_exp_neg_mul_inv_pow_atTop {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (fun s ↦ Real.exp (-c * s)) =o[atTop] fun s ↦ (s ^ k)⁻¹ :=
  (isLittleO_exp_neg_mul_rpow_atTop hc (-k)).congr' EventuallyEq.rfl
    ((eventually_gt_atTop 0).mono fun s hs ↦ by simp [Real.rpow_neg hs.le, Real.rpow_natCast])

/-- A map between pseudometric spaces with `dist (u y) (u x) = O(dist y x)` as `y → x` is
continuous at `x`. The difference estimate `dist (u y) (u y') = O(dist y y')` near `(x, x)` of a
strictly differentiable map gives this estimate by fixing `y' = x`. -/
theorem continuousAt_of_isBigO_dist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {u : X → Y} {x : X} (hu : (fun y ↦ dist (u y) (u x)) =O[𝓝 x] fun y ↦ dist y x) :
    ContinuousAt u x := by
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact hu.trans_tendsto (tendsto_iff_dist_tendsto_zero.mp tendsto_id)

/-- In an ordered field, the ratio `(t + x) / (t + y)` of two translates of `t` tends to `1` as
`t → ∞`. -/
theorem tendsto_add_div_add_atTop {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [TopologicalSpace 𝕜] [OrderTopology 𝕜] (x y : 𝕜) :
    Tendsto (fun t : 𝕜 ↦ (t + x) / (t + y)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := x - y)).div_atTop
    (tendsto_atTop_add_const_right atTop y tendsto_id)
  rw [show (1 : 𝕜) = 1 + 0 by simp]
  refine (h.const_add 1).congr' ?_
  filter_upwards [eventually_gt_atTop (-y)] with t ht
  have : t + y ≠ 0 := by linarith
  simp only [id]
  field_simp
  ring

/-- If `f x ‖g x‖` is eventually bounded along a filter on which `f` tends to infinity, then `g`
tends to `0`. -/
theorem tendsto_zero_of_eventually_mul_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {l : Filter α} {f : α → ℝ} {g : α → E} {K : ℝ} (hf : Tendsto f l atTop)
    (h : ∀ᶠ x in l, f x * ‖g x‖ ≤ K) : Tendsto g l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x ↦ K / f x) ?_ (tendsto_const_nhds.div_atTop hf)
  filter_upwards [h, hf.eventually_gt_atTop 0] with x hx hx0
  rw [le_div_iff₀ hx0, mul_comm]
  exact hx

/-- A bound on `y ‖f y‖` for large `y` bounds `y |Im f y|`. -/
theorem eventually_mul_abs_im_le_of_mul_norm_le {f : ℝ → ℂ} {C : ℝ}
    (h : ∀ᶠ y : ℝ in atTop, y * ‖f y‖ ≤ C) : ∀ᶠ y : ℝ in atTop, y * |(f y).im| ≤ C := by
  filter_upwards [h, eventually_gt_atTop 0] with y hy hy0
  exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hy0.le).trans hy

open Complex Finset in
/-- Extract the coefficient of order `n` from a little-oh expansion along the imaginary axis. -/
theorem tendsto_mul_I_pow_mul_add_sum_of_tendsto {s : ℕ → ℂ}
    {F : ℂ → ℂ} {n : ℕ}
    (h : Tendsto (fun y : ℝ ↦ (y : ℂ) ^ (n + 1) *
      (F (y * I) + ∑ k ∈ range (n + 1), s k * (y * I)⁻¹ ^ (k + 1))) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ ↦ (y * I) ^ (n + 1) *
      (F (y * I) + ∑ k ∈ range n, s k * (y * I)⁻¹ ^ (k + 1))) atTop (𝓝 (-s n)) := by
  have ht := (h.const_mul (I ^ (n + 1))).sub_const (s n)
  rw [mul_zero, zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with y hy
  have hz : (y : ℂ) * I ≠ 0 := by simpa using hy
  rw [sum_range_succ, ← add_assoc, ← mul_assoc, mul_comm (I ^ _), ← mul_pow]
  rw [mul_add, mul_left_comm _ (s n), inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz)]
  simp

end TauCeti
