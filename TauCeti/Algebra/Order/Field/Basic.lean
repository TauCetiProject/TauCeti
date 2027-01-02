/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Interval.Set.Ring
import TauCeti.Algebra.Order.Ring.Basic

/-!
# Inequalities in ordered fields

This file records a bound on a sum of two reciprocals in a linearly ordered field. It turns a lower
bound on a reciprocal sum `1 / b + 1 / c` with `b ≤ c` into an upper bound on the smaller
denominator `b`; the classifications of sorted triangle-group signatures use it to bound their
second parameter.

It also records an a priori bound from a difference of two quadratic penalties
`b² / (2τ) - a² / (2τ₀)` with `τ < τ₀`: if `a ≤ R + b`, a bound on this difference bounds `a`.
This is the arithmetic behind the equicoercivity of penalized energies in Moreau–Yosida
regularization.

It records that for `0 < d`, `0 < a` and `e < a`, the time `d * e / a` lies strictly before `d`;
this is where a timed piece of duration `d` running across `[0, a]` reaches `e`.

It also records how to remove a term `ε * C` from a bound valid for every `ε ∈ (0, δ₀]`, that a
bound `a * r ^ 2 * t ≤ C` for every `r > 0` with `0 < a` forces `t ≤ 0`, and how to transfer
bounds from maximizers of `f + εw` when the barrier `w` is bounded above.

Finally, it records the rescaling identity `q |q x - m| = q² |x - m / q|` for `q > 0`, which
converts between the two usual forms of an approximation `x ≈ m / q`.

It also records a perturbation bound for quotients, `|x / a - y / b| ≤ 2 (e + y δ) / b` when
`(1 - δ) b ≤ a ≤ b`, `δ ≤ 1 / 2` and `|x - y| ≤ e`, the comparison
`2 t / (t² + ρ²) ≤ (2 t / r) (2 r / (r² + ρ²))` for `0 < t`, `0 < r ≤ ρ`, which compares the
profiles `2 t / (t² + ρ²)` of two scales `t` and `r` outside the radius `r`, and the clearing
bound `a * b ≤ 1` from `a ≤ (1 + b)⁻¹` for `0 ≤ b`, the identity `min 1 y * max 1 y⁻¹ = 1` for
`0 < y`, and an error-budget bound: if `0 ≤ ε`, `0 < K` and `K` dominates `a + b` then
`ε / (2 K) * a + b * (ε / (2 K)) ≤ ε / 2`, with its consequence `a x ≤ r / 2` for
`x ≤ r / (2 (a + 1))`. It also records the absorption bound
`C (K₀ + N) ≤ 2 C (1 + γ) (K + N)` from `K₀ + N = K + γ N + 2 β e H`, `H ≤ C (K₀ + N)` and
`2 C β e H ≤ H / 2`, together with the bookkeeping bound
`C (M + N P + N) ≤ C (1 + P) (M + N)` for nonnegative `C`, `M` and `P`.

It records that `(b - a)⁻¹ ≤ 2 / b` for `0 < b` and `2 a < b`, and that
`a / ((b - a) b) ≤ 2 a / b²` for `0 ≤ a` and `2 a < b`, the form in which a kernel estimate
`a / ((b - a) b)` outside a disc of radius `a` becomes an inverse-square bound.

Finally, it records a polynomial barrier bound: if `r ≤ M`, `0 < ε`, `1 ≤ c` and `n` is larger
than `M / ε`, then the barrier `ε * (c * (1 + n ^ 2))` exceeds `r`.

It also records that `|p| * (C₀ * (Lam / lam)) ≤ A` follows from
`|p| ≤ A / (C₀ + 1) * (lam / Lam)`, the choice of exponent range in an estimate where `p` is
multiplied by a constant `C₀` times a ratio `Lam / lam` of ellipticity bounds.

It records that a quotient `p / q` with `0 < q` is bounded by `c` in absolute value once
`|p| ≤ c q` (`TauCeti.abs_div_le_of_abs_le`).

It also gives, for `s < r`, a step `0 < δ ≤ 1` with `s + δ < r`
(`TauCeti.exists_pos_le_one_add_lt`): inductions that shrink a window by a step at each order, with
constants that need the step to be at most one, take their steps this way.

It further records the power inequality `L * r ^ (n - 1) ≤ 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n)`
from `L / (2 r) < m + 1`, which bounds the volume of a convex set containing a ball and a point.

It also records how to bound a sum `U + Y` from `U ≤ 2 Z + 2 M² Y` and `c / 2 * Y ≤ a Z + b W`:
solve the second estimate for `Y` and substitute it into the first.

It also records that the normalized position `(c - a) / (b - a)` of a point `c ∈ [a, b]` lies in
`[0, 1]`, also when the interval is degenerate, that `x (1 - y) / (1 - x y)` lies in `(0, 1)` for
`x ∈ (0, 1)` and `y < 1`, and that for a finite family of nonnegative
elements the sum `1 + ∑ i ∈ s, (x i)⁻¹` is positive and bounds each reciprocal `(x j)⁻¹`.
Finally, a nonnegative quantity bounded by `A / t ^ k` with `0 < t` forces `0 ≤ A`, and for
nonnegative elements in a linearly ordered semifield the bounded-metric gauge `t ↦ t / (1 + t)` is
nonnegative, strictly below `1`, monotone, subadditive, subhomogeneous under factors `≥ 1`, and
zero only at `0`; it also reflects the strict order on `[0, ∞)`
(`TauCeti.div_one_add_lt_div_one_add_iff`) and is comparable to `min 1 t`:
`min 1 t / 2 ≤ t / (1 + t) ≤ min 1 t`. For `0 ≤ w` the truncation `w / (1 + ε w)` lies between
`0` and `w` when `0 ≤ ε`, and below `1 / ε` when `0 < ε`.
Finally, `C x² ≤ F x` with `0 < C` and `x, F ≥ 0` gives `x ≤ F / C`, the last step of an energy
estimate.

It also records the quadratic absorption bound `S ≤ ((M + B) / q + 1) * P` from
`q * S ^ 2 ≤ B * P ^ 2 + M * S * P` for positive `q` and nonnegative `B`, `M`, `P`.

For `0 < ε` and a natural number `n` there is a radius `0 < r ≤ ε` with `n r² < ε²`, namely
`r = ε / (n + 1)`; with `n` the dimension, this picks a cube of side `2 r` inside a ball of
radius `ε`.

An entrywise bound `|A| ≤ C` gives the weighted Young bound `|A * u * v| ≤ C / 2 * (u² + v²)`.

## Main results

* `TauCeti.abs_mul_mul_le_half_mul_add_sq_of_abs_le`: weighted Young's inequality.
* `TauCeti.mul_le_iff_bounds`: characterize `a * t ≤ b` by the lower or upper bound on `t`
  determined by the sign of `a`, including the zero-coefficient case.
* `TauCeti.le_of_forall_mem_Ioc_mul_le`: if `a ≤ m + ε * C` for every `ε ∈ (0, δ₀]`, then
  `a ≤ m`.
* `TauCeti.add_le_of_le_affine_sub`: an affine quadratic interpolation bound above its initial
  value forces the corresponding endpoint lower bound.
* `TauCeti.nonpos_of_forall_pos_mul_sq_mul_le`: if `0 < a` and `a * r ^ 2 * t ≤ C` for every
  `r > 0`, then `t ≤ 0`.
* `BddAbove.le_of_forall_pos_exists_add_mul_le`: transfer a bound at maximizers of
  `f + εw` to `f` when `w` is bounded above.
* `TauCeti.one_div_add_one_div_le_two_div`: for `0 < b ≤ c`, the sum `1 / b + 1 / c` is at most
  `2 / b`.
* `TauCeti.lt_add_div_two_iff_sub_add_sub_pos`: a midpoint `(a + b) / 2` exceeds `θ` exactly when
  `(a - θ) + (b - θ)` is positive.
* `TauCeti.le_of_sq_div_sub_sq_div_le`: an upper bound on `a` from `a ≤ R + b` and an upper bound
  on `b² / (2τ) - a² / (2τ₀)`, for `0 < τ < τ₀`.
* `TauCeti.pos_of_mem_Ioo_neg_one_div`: if `t ∈ (-1 / s, 1 / s)` then `0 < s`.
* `TauCeti.mul_div_lt_self`: `d * e / a < d` for `0 < d`, `0 < a` and `e < a`.
* `TauCeti.mul_abs_mul_sub_eq_sq_mul_abs_sub_div`: `q |q x - m| = q² |x - m / q|` for `q > 0`.
* `TauCeti.abs_div_sub_div_le`: `|x / a - y / b| ≤ 2 (e + y δ) / b` for a relative perturbation
  `(1 - δ) b ≤ a ≤ b` of the denominator with `δ ≤ 1 / 2` and `|x - y| ≤ e`.
* `TauCeti.two_mul_div_add_sq_le_mul`: `2 t / (t² + ρ²) ≤ (2 t / r) (2 r / (r² + ρ²))` for
  `0 < t` and `0 < r ≤ ρ`.
* `TauCeti.min_one_mul_max_one_inv`: `min 1 y * max 1 y⁻¹ = 1` for `0 < y`.
* `TauCeti.mul_le_one_of_le_inv_one_add`: `a * b ≤ 1` for `0 ≤ b` and `a ≤ (1 + b)⁻¹`.
* `TauCeti.abs_mul_le_of_abs_le_mul_inv`: `|s * a| ≤ C` for `|a| ≤ C * (1 + |s|)⁻¹`.
* `TauCeti.pow_five_lt_of_mul_div_le`: `ε ^ 5 < g` from `0 < ε`, `ε * n ^ 2 < M`,
  `0 < D ≤ n ^ 2` and `ε ^ 2 * ε ^ 2 * (M / D) ≤ g`.
* `TauCeti.sub_mul_mul_one_add_sq_neg_of_lt`: the strict inequality
  `r - ε * (c * (1 + n ^ 2)) < 0` for `r ≤ M`, `0 < ε`, `1 ≤ c` and `M / ε < n`.
* `TauCeti.sub_div_sub_mem_Icc`: `(c - a) / (b - a) ∈ [0, 1]` for `c ∈ [a, b]`.
* `TauCeti.mul_one_sub_div_one_sub_mul_mem_Ioo`: `x (1 - y) / (1 - x y) ∈ (0, 1)` for
  `x ∈ (0, 1)` and `y < 1`.
* `TauCeti.one_add_sum_inv_pos`, `TauCeti.inv_le_one_add_sum_inv`: for nonnegative `x i`,
  `0 < 1 + ∑ i ∈ s, (x i)⁻¹` and `(x j)⁻¹ ≤ 1 + ∑ i ∈ s, (x i)⁻¹` for `j ∈ s`.
* `TauCeti.nonneg_of_le_div_pow`: `0 ≤ A` from `0 ≤ a` and `a ≤ A / t ^ k` with `0 < t`.
* `TauCeti.div_two_le_mul_one_sub_mul_div_two`: for a nonnegative step with `η * K ≤ 1`,
  the sufficient decrease coefficient is at least `η / 2`.
* `TauCeti.div_mul_add_mul_div_le_half`: `ε / (2 K) * a + b * (ε / (2 K)) ≤ ε / 2` when
  `0 ≤ ε`, `0 < K` and `a + b ≤ K`.
* `TauCeti.mul_le_half_of_le_div`: `a * x ≤ r / 2` for `0 ≤ a`, `0 ≤ r` and
  `x ≤ r / (2 (a + 1))`.
* `TauCeti.inv_sub_le_two_div`: `(b - a)⁻¹ ≤ 2 / b` for `0 < b` and `2 a < b`.
* `TauCeti.div_sub_mul_le_two_mul_div_sq`: `a / ((b - a) b) ≤ 2 a / b²` for `0 ≤ a` and
  `2 a < b`.
* `TauCeti.mul_pow_le_two_pow_mul_succ_mul_pow`: `L * r ^ (n - 1) ≤ 2 ^ (n + 1) * ((m + 1) *
  (r / 2) ^ n)` for `0 < r`, `1 ≤ n` and `L / (2 r) < m + 1`.
* `TauCeti.add_le_mul_add_mul_of_le_of_le`: `U + Y ≤ (2 + (2 M² + 1) (2 / c) (a + b)) (Z + W)` from
  `U ≤ 2 Z + 2 M² Y` and `c / 2 * Y ≤ a Z + b W`.
* `TauCeti.le_two_mul_of_le_add_mul`: `J ≤ 2 * Y` from `J ≤ Y + X * J`, `X ≤ 1 / 2` and `0 ≤ J`.
* `TauCeti.le_div_of_le_add_mul`: `x ≤ R / (1 - c)` from `x ≤ R + c * x` and `c < 1`.
* `TauCeti.exists_pos_le_mul_and_mul_lt_mul_inv`: choosing a uniform cutoff constant `c > 0`
  yielding both `δ ≤ cutoff` and `M * L < weight * δ⁻¹` from `δ ≤ c / L`.
* `TauCeti.ciSup_le_two_mul_of_le_add_mul`: the same absorption for the supremum of a bounded
  nonnegative family `Φ` with `Φ i ≤ X + c * Φ (f i)` and `c ≤ 1 / 2`.
* `TauCeti.div_one_add_nonneg`, `TauCeti.div_one_add_lt_one`, `TauCeti.div_one_add_le_one`,
  `TauCeti.div_one_add_mono`, `TauCeti.div_one_add_add_le`, `TauCeti.mul_div_one_add_mul_le`,
  `TauCeti.div_one_add_eq_zero_iff`: nonnegativity, unit bound, monotonicity, subadditivity,
  scaling bound, and zero characterization of the gauge `t / (1 + t)` for `0 ≤ t`.
* `TauCeti.div_one_add_mul_nonneg`, `TauCeti.div_one_add_mul_le_self`,
  `TauCeti.div_one_add_mul_le_one_div`: for `0 ≤ w`, the truncation `w / (1 + ε w)` lies between
  `0` and `w` when `0 ≤ ε`, and is at most `1 / ε` when `0 < ε`.
* `TauCeti.two_mul_sq_inv_mul_lt_one_iff`: `2 * (r ^ 2)⁻¹ * t < 1` iff `t < r ^ 2 / 2` for `r ≠ 0`.
* `TauCeti.exists_mem_Ioo_zero_one_sub_ne_intCast`: every element `r` of a linearly ordered field
  admits `δ ∈ (0, 1)` such that `r - δ` is not an integer.
* `TauCeti.ne_intCast_of_mem_Ioo_zero_one`, `TauCeti.neg_ne_intCast_of_mem_Ioo_zero_one`: neither
  an element of `(0, 1)` nor its negation is an integer.
* `TauCeti.ne_intCast_of_mem_Ioo_sub_one_intCast`: no integer lies in `(m - 1, m)` for integer `m`.
* `TauCeti.lt_of_eq_imp_intCast_of_mem_Ioo`: a nondecreasing step that fixes only integers
  strictly increases every value in this interval.
* `TauCeti.ne_intCast_of_mem_Ioo_neg_one_zero`: an element of `(-1, 0)` is never an integer.
* `TauCeti.ne_mul_intCast_of_mem_Ioo`: for `0 < p`, an element of `(p m, p (m + 1))` is not an
  integer multiple of `p`.
* `TauCeti.add_mul_div_le_add`: `t + m * M / t ≤ m + M` for `0 < t` and `m ≤ t ≤ M`.
* `TauCeti.mul_le_sq_div_of_add_mul_le`: `a * b ≤ c ^ 2 / (4 * k)` for `0 < k` and
  `0 ≤ a + k * b ≤ c`.
* `TauCeti.le_div_of_mul_sq_le_mul`: `x ≤ F / C` from `C x² ≤ F x` for `0 < C`, `0 ≤ F` and
  `0 ≤ x`, the last step of an energy estimate.
* `TauCeti.le_div_of_mul_sq_le`: `N ≤ Q * D / c` from `c G² ≤ D N` and `N² ≤ Q G²` for `0 < c` and
  `0 ≤ Q, D, N`, the arithmetic of a Lipschitz estimate.
* `TauCeti.mul_mem_Icc_inv_of_mem_Icc_mul_inv`: `k a ∈ [0, c⁻¹]` from `a ∈ [0, (k c)⁻¹]` for
  `0 ≤ c`.
* `TauCeti.strictMonoOn_add_inv`: the sum of an element and its inverse increases on `Set.Ici 1`.
* `TauCeti.exists_pos_le_mul_sq_lt`: a radius `0 < r ≤ ε` with `n r² < ε²`, for `0 < ε` and a
  natural number `n`.

It records that if `P * q` is a positive natural number, then `1 / P ≤ q`
(`TauCeti.one_div_le_of_pos_of_mul_eq_natCast`), and that `|a| ≤ b` gives `|a / b| ≤ 1`
(`TauCeti.abs_div_le_one_of_abs_le`).

It records that a family `u` between positive multiples of a positive family `w` has quotients
`u i / w i` in one interval `[C⁻¹, C]` (`TauCeti.exists_forall_div_mem_Icc_inv`).

It records the averaging inequality `a / b ≤ (a + a') / (b + b')` for `a ≤ c b` and `c b' ≤ a'`
(`TauCeti.div_le_add_div_add`).

It records that distinct numbers `1 / (m + 1)` and `1 / (n + 1)`, for natural `m` and `n`, are at
least `1 / ((n + 1) (n + 2))` apart (`TauCeti.one_div_mul_le_abs_one_div_sub_one_div`).

It records the product bound `a t / (r + 1) * (b r / (t + 1)) ≤ a b` for nonnegative `a, b, r, t`
in a linearly ordered semifield, strict when `a` and `b` are positive
(`TauCeti.mul_div_add_one_mul_mul_div_add_one_le_mul`,
`TauCeti.mul_div_add_one_mul_mul_div_add_one_lt_mul`); for natural numbers it bounds the product of
the two occupancy ratios of an Eulerian exterior power at the weight one above the least.

It records that `K * (ε / (K + 1)) ≤ ε` for nonnegative `ε` and `K` (`TauCeti.mul_div_add_one_le`).

It records that `n (1 / ((n + 1) c)) c < 1` for a natural number `n` and any `c`
(`TauCeti.mul_one_div_mul_lt_one`).

It also records that in a linearly ordered field, distinct fractions `a/q ≠ a'/q'` with integer
denominators satisfy `1/(q q') ≤ |a/q - a'/q'|` (`TauCeti.one_div_mul_le_abs_div_sub_div`).
-/

public section

namespace TauCeti

/-- For `0 < x` there is `e > 0` with `e * p ≤ x` and, if `0 < y`, also `e * q ≤ y`.
The factors `p` and `q` may have either sign. -/
theorem exists_pos_mul_le {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y p q : K} (hx : 0 < x) : ∃ e > 0, e * p ≤ x ∧ (0 < y → e * q ≤ y) := by
  obtain ⟨r, hr, hrx, hry⟩ : ∃ r > 0, r ≤ x ∧ (0 < y → r ≤ y) := by
    by_cases hy : 0 < y
    · exact ⟨min x y, lt_min hx hy, min_le_left _ _, fun _ ↦ min_le_right _ _⟩
    · exact ⟨x, hx, le_rfl, fun h ↦ absurd h hy⟩
  obtain ⟨e, he, h⟩ := exists_pos_mul_lt hr (max p q)
  rw [mul_comm] at h
  exact ⟨e, he, (mul_le_mul_of_nonneg_left (le_max_left _ _) he.le).trans (h.le.trans hrx),
    fun hy ↦ (mul_le_mul_of_nonneg_left (le_max_right _ _) he.le).trans (h.le.trans (hry hy))⟩

/-- Translating by `a⁻¹ - 1` and scaling by a positive `a` preserves the strict unit bound. -/
theorem mul_add_inv_sub_one_lt_one_iff {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : R} (ha : 0 < a) (t : R) :
    a * (t + (a⁻¹ - 1)) < 1 ↔ t < 1 := by
  have hscale : a * (t + (a⁻¹ - 1)) = a * (t - 1) + 1 := by
    field_simp
    ring
  rw [hscale, add_lt_iff_neg_right, ← mul_zero a, mul_lt_mul_iff_right₀ ha, sub_neg]

/-- A bound on a coefficient gives a quadratic bound on the absolute value of its product
with two scalars. -/
theorem abs_mul_mul_le_half_mul_add_sq_of_abs_le {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {A C : R} (u v : R) (hA : |A| ≤ C) :
    |A * u * v| ≤ C / 2 * (u ^ 2 + v ^ 2) := by
  have hquad : |u * v| ≤ (u ^ 2 + v ^ 2) / 2 := by
    rw [abs_mul]
    linarith only [two_mul_le_add_sq |u| |v|, sq_abs u, sq_abs v]
  calc
    _ = |A| * |u * v| := by rw [mul_assoc, abs_mul]
    _ ≤ C * |u * v| := mul_le_mul_of_nonneg_right hA (abs_nonneg _)
    _ ≤ C * ((u ^ 2 + v ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hquad ((abs_nonneg A).trans hA)
    _ = _ := by ring

/-- For a nonnegative step size `η` with `η * K ≤ 1`, the sufficient decrease coefficient
`η * (1 - η * K / 2)` is at least half the step size. -/
theorem div_two_le_mul_one_sub_mul_div_two {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {η K : 𝕜} (hη : 0 ≤ η) (hηK : η * K ≤ 1) :
    η / 2 ≤ η * (1 - η * K / 2) := by
  linarith only [mul_le_mul_of_nonneg_left hηK hη]

/-- For `0 < p ≤ q` and `2 ≤ q²`, the ratio `q / (q² - 1)` is at most `2 / p`. -/
theorem div_sq_sub_one_le_two_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p q : K} (hp : 0 < p) (hpq : p ≤ q) (hq : 2 ≤ q ^ 2) : q / (q ^ 2 - 1) ≤ 2 / p := by
  apply (div_le_div_iff₀ (by linarith) hp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hpq (hp.le.trans hpq), hq]

/-- If `q S² ≤ B P² + M S P` with `q > 0` and `B, M, P ≥ 0`, then `S ≤ ((M + B) / q + 1) P`. -/
theorem le_mul_of_mul_sq_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {q B M S P : α} (hq : 0 < q) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hP : 0 ≤ P) (h : q * S ^ 2 ≤ B * P ^ 2 + M * S * P) : S ≤ ((M + B) / q + 1) * P := by
  by_contra hlt
  rw [not_le] at hlt
  have hA0 : 0 ≤ (M + B) / q := by positivity
  have hSP : P < S := by nlinarith
  have h1 := mul_lt_mul_of_pos_left hlt (mul_pos hq (hP.trans_lt hSP))
  have h3 : q * S * (((M + B) / q + 1) * P) = (M + B + q) * P * S := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hSP.le (mul_nonneg hB hP),
    mul_nonneg (mul_nonneg hq.le hP) (hP.trans hSP.le)]

/-- Normalizing by a nonzero square converts a scale inequality into a bound on time. -/
theorem two_mul_sq_inv_mul_lt_one_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r t : K} (hr : r ≠ 0) :
    2 * (r ^ 2)⁻¹ * t < 1 ↔ t < r ^ 2 / 2 := by
  rw [mul_right_comm, ← div_eq_mul_inv, div_lt_one (sq_pos_of_ne_zero hr),
    lt_div_iff₀ zero_lt_two, mul_comm t]

/-- A scalar inequality is equivalent to its sign-dependent bounds: a negative coefficient
gives a lower bound, a positive coefficient gives an upper bound, and a zero coefficient
requires a nonnegative right-hand side. -/
theorem mul_le_iff_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b t : K} :
    a * t ≤ b ↔ (a = 0 → 0 ≤ b) ∧ (a < 0 → b / a ≤ t) ∧ (0 < a → t ≤ b / a) := by
  constructor
  · intro h
    refine ⟨?_, fun ha => (div_le_iff_of_neg' ha).mpr h,
      fun ha => (le_div_iff₀' ha).mpr h⟩
    intro ha
    simpa only [ha, zero_mul] using h
  · rintro ⟨hz, hlow, hupp⟩
    rcases lt_trichotomy a 0 with ha | ha | ha
    · exact (div_le_iff_of_neg' ha).mp (hlow ha)
    · simpa only [ha, zero_mul] using hz ha
    · exact (le_div_iff₀' ha).mp (hupp ha)

/-- If `a ≤ m + ε * C` for every `ε ∈ (0, δ₀]`, then `a ≤ m`. No sign assumption on `C` is
needed. -/
theorem le_of_forall_mem_Ioc_mul_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a m C δ₀ : α} (hδ₀ : 0 < δ₀)
    (h : ∀ ε ∈ Set.Ioc 0 δ₀, a ≤ m + ε * C) : a ≤ m := by
  by_cases hC : 0 < C
  · by_contra! ham
    have hε := h (min δ₀ ((a - m) / (2 * C))) ⟨lt_min hδ₀ (by positivity), min_le_left _ _⟩
    have hle : min δ₀ ((a - m) / (2 * C)) * C ≤ (a - m) / 2 :=
      calc min δ₀ ((a - m) / (2 * C)) * C ≤ (a - m) / (2 * C) * C := by
            gcongr
            exact min_le_right _ _
        _ = (a - m) / 2 := by field_simp
    linarith
  · have hε := h δ₀ ⟨hδ₀, le_rfl⟩
    nlinarith

/-- If a quadratic interpolation bound stays above its initial value `a`, its
endpoint value `b` is at least `a + D`. -/
theorem add_le_of_le_affine_sub {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b D : K}
    (h : ∀ t ∈ Set.Ioo (0 : K) 1, a ≤ (1 - t) * a + t * b - t * (1 - t) * D) :
    a + D ≤ b := by
  apply le_of_forall_mem_Ioc_mul_le (C := D) (δ₀ := 1 / 2) (by positivity)
  intro t ht
  have hbound : a + (1 - t) * D ≤ b :=
    le_of_mul_le_mul_left (by linarith [h t ⟨ht.1, by linarith [ht.2]⟩]) ht.1
  linarith

/-- If `a ≤ m + ε * C` for every positive `ε`, then `a ≤ m`. No sign assumption on `C` is
needed. -/
theorem le_of_forall_pos_mul_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a m C : α} (h : ∀ ε : α, 0 < ε → a ≤ m + ε * C) : a ≤ m :=
  le_of_forall_mem_Ioc_mul_le one_pos fun ε hε ↦ h ε hε.1

/-- If `0 < a` and `a * r ^ 2 * t ≤ C` for every `r > 0`, then `t ≤ 0`: for `t > 0` the left side
is unbounded in `r`. -/
theorem nonpos_of_forall_pos_mul_sq_mul_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a t C : α} (ha : 0 < a) (h : ∀ r : α, 0 < r → a * r ^ 2 * t ≤ C) :
    t ≤ 0 := by
  by_contra! ht
  have hat : 0 < a * t := mul_pos ha ht
  set r := max 1 ((|C| + 1) / (a * t))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr : |C| + 1 ≤ a * t * r := by
    rw [← div_le_iff₀' hat]
    exact le_max_right _ _
  nlinarith [h r (by linarith), le_abs_self C, mul_nonneg (mul_nonneg hat.le (by linarith : 0 ≤ r))
    (sub_nonneg.2 hr1)]

/-- For `0 < b ≤ c`, the sum `1 / b + 1 / c` is at most `2 / b`. -/
theorem one_div_add_one_div_le_two_div {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {b c : α} (hb : 0 < b) (hbc : b ≤ c) :
    1 / b + 1 / c ≤ 2 / b := by
  have hcb : 1 / c ≤ 1 / b := one_div_le_one_div_of_le hb hbc
  rw [div_eq_mul_one_div (2 : α)]
  linarith

/-- If `a ≤ R + b` and `b² / (2τ) - a² / (2τ₀) ≤ D` with `0 < τ < τ₀` and `R ≥ 0`, then `a` is
bounded by a constant depending only on `R`, `D`, `τ` and `τ₀`. -/
theorem le_of_sq_div_sub_sq_div_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {τ τ₀ a b R D : α} (hτ : 0 < τ) (hττ₀ : τ < τ₀) (hR : 0 ≤ R) (hab : a ≤ R + b)
    (h : b ^ 2 / (2 * τ) - a ^ 2 / (2 * τ₀) ≤ D) :
    a ≤ R + 1 + (2 * τ₀ * R + 2 * τ * τ₀ * |D|) / (τ₀ - τ) := by
  have hτ₀ : 0 < τ₀ := hτ.trans hττ₀
  have hs : 0 < τ₀ - τ := sub_pos.2 hττ₀
  have hq : 0 ≤ (2 * τ₀ * R + 2 * τ * τ₀ * |D|) / (τ₀ - τ) := by positivity
  by_contra! ha
  have ha₁ : 1 ≤ a := by linarith
  have hb : (a - R) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  -- Clearing denominators, `τ₀ b² - τ a² ≤ 2ττ₀ |D|`.
  have h' : τ₀ * b ^ 2 - τ * a ^ 2 ≤ 2 * τ * τ₀ * |D| := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)] at h
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self D) (by positivity : (0 : α) ≤ τ * τ₀)]
  -- Hence `(τ₀ - τ) a² ≤ (2τ₀ R + 2ττ₀ |D|) a`, and dividing by `a ≥ 1` contradicts `ha`.
  have key : (τ₀ - τ) * a ≤ 2 * τ₀ * R + 2 * τ * τ₀ * |D| := by
    have : (τ₀ - τ) * a * a ≤ (2 * τ₀ * R + 2 * τ * τ₀ * |D|) * a := by
      nlinarith [mul_le_mul_of_nonneg_left hb hτ₀.le, mul_nonneg hτ₀.le (sq_nonneg R),
        mul_le_mul_of_nonneg_left ha₁ (by positivity : (0 : α) ≤ 2 * τ * τ₀ * |D|)]
    exact le_of_mul_le_mul_right this (by linarith)
  rw [← le_div_iff₀' hs] at key
  linarith

/-- For `0 < d`, `0 < a` and `e < a`, scaling `d` by the fraction `e / a < 1` gives
`d * e / a < d`. -/
theorem mul_div_lt_self {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {d e a : α} (hd : 0 < d) (ha : 0 < a) (hea : e < a) : d * e / a < d := by
  rw [mul_div_assoc]
  exact mul_lt_of_lt_one_right hd ((div_lt_one ha).2 hea)

/-- The rescaling identity `q |q x - m| = q ^ 2 |x - m / q|` for `q > 0`. -/
theorem mul_abs_mul_sub_eq_sq_mul_abs_sub_div {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {q : α} (hq : 0 < q) (x m : α) :
    q * |q * x - m| = q ^ 2 * |x - m / q| := by
  have h : x - m / q = (q * x - m) / q := by field_simp
  rw [h, abs_div, abs_of_pos hq]
  field_simp

/-- A perturbation estimate for quotients: if `(1 - δ) b ≤ a ≤ b` with `δ ≤ 1 / 2` and
`|x - y| ≤ e`, then `|x / a - y / b| ≤ 2 (e + y δ) / b`. -/
theorem abs_div_sub_div_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {x y a b e δ : α} (hb : 0 < b) (hy : 0 ≤ y) (hδ : δ ≤ 1 / 2)
    (hab : (1 - δ) * b ≤ a) (hab' : a ≤ b) (hxy : |x - y| ≤ e) :
    |x / a - y / b| ≤ 2 * (e + y * δ) / b := by
  have hδ0 : 0 ≤ δ := by nlinarith
  have ha : b ≤ 2 * a := by nlinarith
  have he : 0 ≤ e + y * δ := add_nonneg ((abs_nonneg _).trans hxy) (mul_nonneg hy hδ0)
  have h1 : |x * b - a * y| ≤ (e + y * δ) * b := by
    calc
      |x * b - a * y| = |(x - y) * b + y * (b - a)| := by ring_nf
      _ ≤ |(x - y) * b| + |y * (b - a)| := abs_add_le _ _
      _ = |x - y| * b + y * (b - a) := by
        rw [abs_mul, abs_of_pos hb, abs_of_nonneg (mul_nonneg hy (by linarith))]
      _ ≤ e * b + y * (δ * b) :=
        add_le_add (mul_le_mul_of_nonneg_right hxy hb.le)
          (mul_le_mul_of_nonneg_left (by linarith) hy)
      _ = (e + y * δ) * b := by ring
  rw [div_sub_div _ _ (by linarith : a ≠ 0) hb.ne', abs_div, abs_of_pos (by nlinarith : 0 < a * b),
    div_le_div_iff₀ (by nlinarith) hb]
  calc
    |x * b - a * y| * b ≤ (e + y * δ) * b * b := mul_le_mul_of_nonneg_right h1 hb.le
    _ ≤ (e + y * δ) * b * (2 * a) := mul_le_mul_of_nonneg_left ha (mul_nonneg he hb.le)
    _ = 2 * (e + y * δ) * (a * b) := by ring

/-- For `0 < t` and `0 < r ≤ ρ`, the profile `2 t / (t² + ρ²)` of scale `t` is at most `2 t / r`
times the profile `2 r / (r² + ρ²)` of scale `r`. -/
theorem two_mul_div_add_sq_le_mul {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {t r ρ : α} (ht : 0 < t) (hr : 0 < r) (hρ : r ≤ ρ) :
    2 * t / (t ^ 2 + ρ ^ 2) ≤ 2 * t / r * (2 * r / (r ^ 2 + ρ ^ 2)) := by
  rw [div_mul_div_comm, mul_comm r, ← mul_assoc, mul_div_mul_right _ _ hr.ne',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul hρ hρ hr.le (hr.le.trans hρ)]

/-- For `0 < y`, the factors `min 1 y` and `max 1 y⁻¹` are inverse to each other. -/
theorem min_one_mul_max_one_inv {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {y : α} (hy : 0 < y) : min 1 y * max 1 y⁻¹ = 1 := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h, max_eq_right ((one_le_inv₀ hy).2 h), mul_inv_cancel₀ hy.ne']
  · rw [min_eq_left h, max_eq_left (inv_le_one_of_one_le₀ h), one_mul]

/-- The sum of an element and its inverse is strictly increasing on `Set.Ici 1`. -/
theorem strictMonoOn_add_inv {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] :
    StrictMonoOn (fun x : α => x + x⁻¹) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hp : 1 < a * b := by
    calc
      1 < b := lt_of_le_of_lt ha hab
      _ ≤ a * b := le_mul_of_one_le_left hb₀.le ha
  have hdiff : b + b⁻¹ - (a + a⁻¹) = (b - a) * (a * b - 1) / (a * b) := by
    field
  exact sub_pos.mp (hdiff ▸ div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hp))
    (mul_pos ha₀ hb₀))

/-- If `0 ≤ b` and `a ≤ (1 + b)⁻¹`, then `a * b ≤ 1`. -/
theorem mul_le_one_of_le_inv_one_add {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b : α} (hb : 0 ≤ b) (ha : a ≤ (1 + b)⁻¹) :
    a * b ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right ha hb).trans ?_
  rw [inv_mul_eq_div, div_le_one (add_pos_of_pos_of_nonneg zero_lt_one hb)]
  exact le_add_of_nonneg_left zero_le_one

/-- If `|a| ≤ C * (1 + |s|)⁻¹`, then `|s * a| ≤ C`. -/
theorem abs_mul_le_of_abs_le_mul_inv {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a s C : α} (h : |a| ≤ C * (1 + |s|)⁻¹) : |s * a| ≤ C := by
  have hp : 0 < 1 + |s| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg s)
  calc |s * a| = |s| * |a| := abs_mul _ _
    _ ≤ (1 + |s|) * |a| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
    _ ≤ (1 + |s|) * (C * (1 + |s|)⁻¹) := mul_le_mul_of_nonneg_left h hp.le
    _ = C := by rw [mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]

/-- The barrier `ε * (c * (1 + n ^ 2))` dominates an upper bound `r ≤ M` once the radius `n`
exceeds `M / ε`, for `c ≥ 1` and `ε > 0`. -/
theorem sub_mul_mul_one_add_sq_neg_of_lt {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {c ε M r n : α} (hc : 1 ≤ c) (hε : 0 < ε)
    (hr : r ≤ M) (hn : M / ε < n) :
    r - ε * (c * (1 + n ^ 2)) < 0 := by
  have h2 : M < ε * n := by
    rw [← div_lt_iff₀' hε]
    linarith
  have h3 : n ≤ 1 + n ^ 2 := by
    nlinarith [sq_nonneg (n - 1)]
  have h4 : ε * (1 + n ^ 2) ≤ ε * (c * (1 + n ^ 2)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hc) hε.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hε.le]

/-- The midpoint `(a + b) / 2` exceeds `θ` exactly when the deviations `a - θ` and `b - θ` have a
positive sum. -/
theorem lt_add_div_two_iff_sub_add_sub_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b θ : K} : θ < (a + b) / 2 ↔ 0 < a - θ + (b - θ) := by
  constructor <;> intro h <;> linarith

/-- The normalized position `(c - a) / (b - a)` of a point `c ∈ [a, b]` lies in `[0, 1]`. For a
degenerate interval `a = b` it is `0`. -/
theorem sub_div_sub_mem_Icc {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b c : α} (hc : c ∈ Set.Icc a b) : (c - a) / (b - a) ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (sub_nonneg.2 hc.1) (sub_nonneg.2 (hc.1.trans hc.2)),
    div_le_one_of_le₀ (sub_le_sub_right hc.2 a) (sub_nonneg.2 (hc.1.trans hc.2))⟩

/-- For `x ∈ (0, 1)` and `y < 1`, the quotient `x (1 - y) / (1 - x y)` lies in `(0, 1)`. This is
the shape of the arguments in the five-term relation of the dilogarithm. -/
theorem mul_one_sub_div_one_sub_mul_mem_Ioo {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {x y : α} (hx : x ∈ Set.Ioo 0 1) (hy : y < 1) :
    x * (1 - y) / (1 - x * y) ∈ Set.Ioo 0 1 := by
  have hxy : x * y < 1 := (mul_lt_of_lt_one_right hx.1 hy).trans hx.2
  have hden : 0 < 1 - x * y := by linarith
  refine ⟨div_pos (mul_pos hx.1 (by linarith)) hden, (div_lt_one hden).2 ?_⟩
  nlinarith [hx.2]

/-- If `0 ≤ c` and `a` lies in `[0, (k * c)⁻¹]`, then `k * a` lies in `[0, c⁻¹]`. The factor `k`
may have any sign: for `k * c ≤ 0` the first interval contains no nonzero element. -/
theorem mul_mem_Icc_inv_of_mem_Icc_mul_inv {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {a c k : α} (hc : 0 ≤ c) (ha : a ∈ Set.Icc 0 (k * c)⁻¹) :
    k * a ∈ Set.Icc 0 c⁻¹ := by
  rcases hc.eq_or_lt with rfl | hc
  · -- For `c = 0` both intervals are `{0}`, since `0⁻¹ = 0`.
    obtain rfl : a = 0 := le_antisymm (by simpa using ha.2) ha.1
    simp
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_left (inv_nonneg.1 (ha.1.trans ha.2)) hc
  refine ⟨mul_nonneg hk ha.1, ?_⟩
  exact mul_le_of_le_inv_mul₀ (inv_nonneg.2 hc.le) hk (by simpa only [mul_inv] using ha.2)

/-- For a finite family of nonnegative elements, `1 + ∑ i ∈ s, (x i)⁻¹` is positive. -/
theorem one_add_sum_inv_pos {α ι : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {s : Finset ι} {x : ι → α} (h : ∀ i ∈ s, 0 ≤ x i) : 0 < 1 + ∑ i ∈ s, (x i)⁻¹ :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i hi => inv_nonneg.2 (h i hi))

/-- For a finite family of nonnegative elements, each reciprocal `(x j)⁻¹` with `j ∈ s` is at
most `1 + ∑ i ∈ s, (x i)⁻¹`. -/
theorem inv_le_one_add_sum_inv {α ι : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {s : Finset ι} {x : ι → α} (h : ∀ i ∈ s, 0 ≤ x i) {j : ι}
    (hj : j ∈ s) : (x j)⁻¹ ≤ 1 + ∑ i ∈ s, (x i)⁻¹ :=
  (Finset.single_le_sum (fun i hi => inv_nonneg.2 (h i hi)) hj).trans
    (le_add_of_nonneg_left zero_le_one)

/-- If `0 < ε`, `ε * n ^ 2 < M`, `0 < D ≤ n ^ 2` and `ε ^ 2 * ε ^ 2 * (M / D) ≤ g`,
then `ε ^ 5 < g`: the gain `ε² ε² M / D` exceeds `ε⁵`. -/
theorem pow_five_lt_of_mul_div_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {ε M D n g : α} (hε : 0 < ε) (hD : 0 < D)
    (hDn : D ≤ n ^ 2) (hbad : ε * n ^ 2 < M) (hgain : ε ^ 2 * ε ^ 2 * (M / D) ≤ g) :
    ε ^ 5 < g := by
  have hn : 0 < n ^ 2 := hD.trans_le hDn
  have hM₀ : 0 ≤ M := hbad.le.trans' (by positivity)
  have hM : ε < M / D :=
    ((lt_div_iff₀ hn).2 hbad).trans_le (div_le_div_of_nonneg_left hM₀ hD hDn)
  have hε4 : 0 < ε ^ 2 * ε ^ 2 := by positivity
  nlinarith

/-- The error budget: for `0 ≤ ε` and `0 < K` dominating `a + b`, the two error terms
`ε / (2 K) * a` and `b * (ε / (2 K))` sum to at most `ε / 2`. -/
theorem div_mul_add_mul_div_le_half {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b K ε : α} (hε : 0 ≤ ε) (hK0 : 0 < K) (hK : a + b ≤ K) :
    ε / (2 * K) * a + b * (ε / (2 * K)) ≤ ε / 2 := by
  calc _ = ε / (2 * K) * (a + b) := by ring
    _ ≤ ε / (2 * K) * K :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε / 2 := by field_simp

/-- If `x ≤ r / (2 (a + 1))` then `a x ≤ r / 2`, for `a, r ≥ 0`: a choice of `x` that absorbs an
error term `a x` into half of the budget `r`. -/
theorem mul_le_half_of_le_div {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a r x : α} (ha : 0 ≤ a) (hr : 0 ≤ r) (hx : x ≤ r / (2 * (a + 1))) : a * x ≤ r / 2 := by
  have h := div_mul_add_mul_div_le_half (a := 0) (b := a) (K := a + 1) hr (by positivity)
    (by linarith)
  rw [mul_zero, zero_add] at h
  exact (mul_le_mul_of_nonneg_left hx ha).trans h

/-- Beyond twice `a`, where `b - a ≥ b / 2`, the inverse `(b - a)⁻¹` is at most `2 / b`. -/
theorem inv_sub_le_two_div {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b : α} (hb : 0 < b) (h : 2 * a < b) : (b - a)⁻¹ ≤ 2 / b := by
  rw [inv_le_iff_one_le_mul₀ (by linarith), div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith

/-- Beyond twice `a ≥ 0`, where `b - a ≥ b / 2`, the quotient `a / ((b - a) b)` is at most
`2 a / b²`. -/
theorem div_sub_mul_le_two_mul_div_sq {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b : α} (ha : 0 ≤ a) (h : 2 * a < b) :
    a / ((b - a) * b) ≤ 2 * a / b ^ 2 := by
  have hb : 0 < b := by linarith
  rw [div_le_div_iff₀ (mul_pos (by linarith) hb) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb.le) (sub_nonneg.mpr h.le)]

/-- The inequality behind the volume bound for a convex set containing a ball and a point: if
`L / (2 r) < m + 1` then `L * r ^ (n - 1) ≤ 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n)`. -/
theorem mul_pow_le_two_pow_mul_succ_mul_pow {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {L r : α} {m n : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hm : L / (2 * r) < m + 1) :
    L * r ^ (n - 1) ≤ 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n) := by
  have hrn : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have h2 : (2 : α) ^ (n + 1) * (r / 2) ^ n = 2 * r ^ n := by
    rw [div_pow, pow_succ]
    field_simp
  rw [div_lt_iff₀ (by positivity)] at hm
  calc L * r ^ (n - 1) ≤ (m + 1) * (2 * r) * r ^ (n - 1) := by gcongr
    _ = 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n) := by
      rw [mul_left_comm (2 ^ (n + 1) : α), h2, hrn]
      ring

/-- If `U ≤ 2 Z + 2 M² Y` and `c / 2 * Y ≤ a Z + b W`, where `a, b ≥ 0`, `c > 0` and `Z, W ≥ 0`,
then `U + Y ≤ (2 + (2 M² + 1) (2 / c) (a + b)) (Z + W)`. -/
theorem add_le_mul_add_mul_of_le_of_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {U Y Z W M a b c : α} (hc : 0 < c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hZ : 0 ≤ Z) (hW : 0 ≤ W)
    (hX : U ≤ 2 * Z + 2 * M ^ 2 * Y) (hY : c / 2 * Y ≤ a * Z + b * W) :
    U + Y ≤ (2 + (2 * M ^ 2 + 1) * (2 / c) * (a + b)) * Z +
      (2 + (2 * M ^ 2 + 1) * (2 / c) * (a + b)) * W := by
  have hY' : Y ≤ 2 / c * (a * Z + b * W) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hk : 0 ≤ (2 * M ^ 2 + 1) * (2 / c) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hY' (by positivity : (0 : α) ≤ 2 * M ^ 2 + 1),
    mul_nonneg (mul_nonneg hk hb) hZ, mul_nonneg (mul_nonneg hk ha) hW,
    mul_nonneg (mul_nonneg hk ha) hZ, mul_nonneg (mul_nonneg hk hb) hW]

/-- Absorbing the term `X * J` with `X ≤ 1 / 2` into the left side: `J ≤ Y + X * J` gives
`J ≤ 2 * Y` for `0 ≤ J`. -/
theorem le_two_mul_of_le_add_mul {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {J X Y : α} (hJ : 0 ≤ J) (hX : X ≤ 1 / 2) (h : J ≤ Y + X * J) : J ≤ 2 * Y := by
  nlinarith [mul_le_mul_of_nonneg_right hX hJ]

/-- Absorbing the term `c * x` with `c < 1` into the left side: `x ≤ R + c * x` gives
`x ≤ R / (1 - c)`. -/
theorem le_div_of_le_add_mul {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {x R c : α} (hc : c < 1) (h : x ≤ R + c * x) : x ≤ R / (1 - c) := by
  rw [le_div_iff₀ (sub_pos.2 hc)]
  linarith

/-- **Absorption of a supremum.** If `Φ ≥ 0` is bounded above and every value of `Φ` is at most
`X` plus `c ≤ 1 / 2` times another value, then the supremum of `Φ` is at most `2 X`. -/
theorem ciSup_le_two_mul_of_le_add_mul {α : Type*} [Field α] [ConditionallyCompleteLinearOrder α]
    [IsStrictOrderedRing α] {I : Sort*} [Nonempty I] {Φ : I → α} {X c : α}
    (hΦ : BddAbove (Set.range Φ)) (hΦ₀ : ∀ i, 0 ≤ Φ i) (hc : c ≤ 1 / 2) (f : I → I)
    (h : ∀ i, Φ i ≤ X + c * Φ (f i)) : ⨆ i, Φ i ≤ 2 * X := by
  have : ⨆ i, Φ i ≤ X + 1 / 2 * ⨆ i, Φ i := ciSup_le fun i ↦ (h i).trans <| by
    nlinarith [le_ciSup hΦ (f i), mul_nonneg (sub_nonneg.2 hc) (hΦ₀ (f i))]
  exact le_two_mul_of_le_add_mul
    ((hΦ₀ (Classical.arbitrary I)).trans (le_ciSup hΦ _)) le_rfl this

/-- The bookkeeping bound `C (M + N P + N) ≤ C (1 + P) (M + N)` for nonnegative `C`, `M` and
`P`. -/
theorem mul_add_mul_add_le_mul_one_add_mul_add {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {C M N P : R} (hC : 0 ≤ C) (hM : 0 ≤ M) (hP : 0 ≤ P) :
    C * (M + N * P + N) ≤ C * (1 + P) * (M + N) := by
  have h : M + N * P + N ≤ (1 + P) * (M + N) := by
    calc M + N * P + N ≤ M + N * P + N + P * M := le_add_of_nonneg_right (mul_nonneg hP hM)
      _ = (1 + P) * (M + N) := by ring
  calc C * (M + N * P + N) ≤ C * ((1 + P) * (M + N)) := mul_le_mul_of_nonneg_left h hC
    _ = C * (1 + P) * (M + N) := by ring

/-- The absorption step of an a priori estimate: if `K₀ + N = K + γ N + 2 β e H`, with
`H ≤ C (K₀ + N)` and `2 C β e H ≤ H / 2`, then `C (K₀ + N) ≤ 2 C (1 + γ) (K + N)`, for
nonnegative `C`, `K`, `N` and `γ`. -/
theorem mul_add_le_two_mul_one_add_mul_add {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {C K N γ β e H K₀ : R} (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hγ : 0 ≤ γ) (hK₀ : K₀ + N = K + γ * N + 2 * β * e * H)
    (hHle : H ≤ C * (K₀ + N)) (habs : 2 * C * β * e * H ≤ 1 / 2 * H) :
    C * (K₀ + N) ≤ 2 * C * (1 + γ) * (K + N) := by
  have hKγ : 0 ≤ C * (K + γ * N) := by positivity
  rw [hK₀] at hHle ⊢
  have hγN : K + γ * N ≤ (1 + γ) * (K + N) := by nlinarith
  have hsplit : C * (K + γ * N + 2 * β * e * H) = C * (K + γ * N) + 2 * C * β * e * H := by
    ring
  rw [hsplit] at hHle ⊢
  have hCγ : C * (K + γ * N) ≤ C * ((1 + γ) * (K + N)) :=
    mul_le_mul_of_nonneg_left hγN hC
  linarith

/-- A nonnegative quantity bounded by `A / t ^ k` with `t > 0` forces `0 ≤ A`. -/
theorem nonneg_of_le_div_pow {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a A t : α} {k : ℕ} (ht : 0 < t) (h : a ≤ A / t ^ k) (ha : 0 ≤ a) : 0 ≤ A := by
  simpa using (le_div_iff₀ (pow_pos ht k)).1 (ha.trans h)

/-- The interval `(-1 / s, 1 / s)` is nonempty only for a positive scale `s`: it is empty for
`s = 0` by the convention `1 / 0 = 0`, and for `s < 0` its endpoints are reversed. -/
theorem pos_of_mem_Ioo_neg_one_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s t : K} (ht : t ∈ Set.Ioo (-1 / s) (1 / s)) : 0 < s :=
  one_div_pos.1 (neg_lt_self_iff.1 (by simpa only [neg_div] using ht.1.trans ht.2))

/-- Given positive `cutoff`, threshold `L₀`, `weight`, and `M`, there is `c > 0` with
`c ≤ cutoff * L₀` such that whenever `0 < δ`, `L₀ ≤ L`, and `δ ≤ c / L`, we have both
`δ ≤ cutoff` and `M * L < weight * δ⁻¹`. -/
theorem exists_pos_le_mul_and_mul_lt_mul_inv {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {cutoff L₀ weight M : α}
    (hcutoff : 0 < cutoff) (hL₀ : 0 < L₀) (hweight : 0 < weight) (hM : 0 < M) :
    ∃ c : α, 0 < c ∧ c ≤ cutoff * L₀ ∧
      ∀ {δ L : α}, 0 < δ → L₀ ≤ L → δ ≤ c / L →
        δ ≤ cutoff ∧ M * L < weight * δ⁻¹ := by
  refine ⟨min (cutoff * L₀) (weight / (2 * M)), by positivity, min_le_left _ _,
    fun {δ L} hδ hL hδc ↦ ?_⟩
  have hLpos : 0 < L := hL₀.trans_le hL
  refine ⟨hδc.trans (div_le_of_le_mul₀ hLpos.le hcutoff.le
    ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hL hcutoff.le))), ?_⟩
  rw [lt_mul_inv_iff₀ hδ]
  calc M * L * δ ≤ M * L * (weight / (2 * M) / L) := by
        gcongr
        exact hδc.trans (div_le_div_of_nonneg_right (min_le_right _ _) hLpos.le)
    _ = weight / 2 := by field_simp
    _ < weight := half_lt_self hweight

/-- For `0 ≤ t`, the bounded-metric gauge `t / (1 + t)` is nonnegative. -/
theorem div_one_add_nonneg {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : 0 ≤ t / (1 + t) :=
  div_nonneg ht (add_nonneg zero_le_one ht)

/-- For `0 ≤ t`, the bounded-metric gauge `t / (1 + t)` is strictly less than `1`. -/
theorem div_one_add_lt_one {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : t / (1 + t) < 1 := by
  rw [div_lt_one (add_pos_of_pos_of_nonneg zero_lt_one ht)]
  exact lt_add_of_pos_left t zero_lt_one

/-- For `0 ≤ t`, the bounded-metric gauge `t / (1 + t)` is at most `1`. -/
theorem div_one_add_le_one {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : t / (1 + t) ≤ 1 :=
  (div_one_add_lt_one ht).le

/-- The bounded-metric gauge `t ↦ t / (1 + t)` is monotone on `[0, ∞)`. -/
theorem div_one_add_mono {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b : α} (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one ha)
    (add_pos_of_pos_of_nonneg zero_lt_one (ha.trans hab))]
  rw [mul_add, mul_one, mul_add, mul_one, mul_comm b a]
  gcongr

/-- The bounded-metric gauge `t ↦ t / (1 + t)` is subadditive on `[0, ∞)`. -/
theorem div_one_add_add_le {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b) := by
  have h1a : 0 < 1 + a := add_pos_of_pos_of_nonneg zero_lt_one ha
  have h1b : 0 < 1 + b := add_pos_of_pos_of_nonneg zero_lt_one hb
  calc (a + b) / (1 + (a + b))
      = a / (1 + (a + b)) + b / (1 + (a + b)) := add_div a b _
    _ ≤ a / (1 + a) + b / (1 + b) :=
        add_le_add
          (div_le_div_of_nonneg_left ha h1a (by rw [← add_assoc]; exact le_add_of_nonneg_right hb))
          (div_le_div_of_nonneg_left hb h1b (by rw [add_left_comm]; exact le_add_of_nonneg_left ha))

/-- For `1 ≤ c` and `0 ≤ t`, scaling the argument of the bounded-metric gauge by `c` satisfies
`c * t / (1 + c * t) ≤ c * (t / (1 + t))`. -/
theorem mul_div_one_add_mul_le {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {c t : α} (hc : 1 ≤ c) (ht : 0 ≤ t) :
    c * t / (1 + c * t) ≤ c * (t / (1 + t)) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hc) ht)
    (add_pos_of_pos_of_nonneg zero_lt_one ht)
    (add_le_add le_rfl (le_mul_of_one_le_left ht hc))

/-- For `0 ≤ t`, `t / (1 + t) = 0` if and only if `t = 0`. -/
theorem div_one_add_eq_zero_iff {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : t / (1 + t) = 0 ↔ t = 0 :=
  div_eq_zero_iff.trans (or_iff_left (add_pos_of_pos_of_nonneg zero_lt_one ht).ne')

/-- On `[0, ∞)`, the bounded-metric gauge `t ↦ t / (1 + t)` is strictly monotone and reflects
the strict order. -/
theorem div_one_add_lt_div_one_add_iff {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (1 + a) < b / (1 + b) ↔ a < b := by
  rw [div_lt_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one ha)
    (add_pos_of_pos_of_nonneg zero_lt_one hb)]
  rw [mul_add, mul_one, mul_add, mul_one, mul_comm b a, add_lt_add_iff_right]

/-- For `0 ≤ t`, the bounded-metric gauge `t / (1 + t)` is at most `min 1 t`. -/
theorem div_one_add_le_min_one {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : t / (1 + t) ≤ min 1 t :=
  le_min (div_one_add_le_one ht) (div_le_self ht (le_add_of_nonneg_right ht))

/-- For `0 ≤ t`, `min 1 t / 2` is at most the bounded-metric gauge `t / (1 + t)`. -/
theorem min_one_div_two_le_div_one_add {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {t : α} (ht : 0 ≤ t) : min 1 t / 2 ≤ t / (1 + t) := by
  rw [div_le_div_iff₀ two_pos (add_pos_of_pos_of_nonneg zero_lt_one ht)]
  rcases le_total t 1 with h | h
  · rw [min_eq_right h, ← one_add_one_eq_two]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h) ht
  · rw [min_eq_left h, one_mul, mul_two]
    exact add_le_add h le_rfl

/-- An element of `(0, 1)` is never an integer. -/
theorem ne_intCast_of_mem_Ioo_zero_one {R : Type*} [AddCommGroupWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] {δ : R} (hδ : δ ∈ Set.Ioo (0 : R) 1)
    (m : ℤ) : δ ≠ m := fun hm ↦ by
  have h1 : 0 < m := Int.cast_pos.mp (hm ▸ hδ.1)
  have h2 : m < (1 : ℤ) := Int.cast_lt (R := R).mp (by rw [Int.cast_one, ← hm]; exact hδ.2)
  omega

/-- An element strictly between consecutive integers `m - 1` and `m` is never an integer. -/
theorem ne_intCast_of_mem_Ioo_sub_one_intCast {A : Type*} [AddCommGroupWithOne A]
    [PartialOrder A] [AddLeftMono A] {x : A} {m : ℤ} (hx : x ∈ Set.Ioo ((m : A) - 1) m)
    (k : ℤ) : x ≠ k := by
  intro hk
  have hgap : (m : A) - x ∈ Set.Ioo 0 1 :=
    ⟨sub_pos.mpr hx.2, sub_lt_comm.mp hx.1⟩
  have h01 := hgap.1.trans hgap.2
  let : ZeroLEOneClass A := ⟨h01.le⟩
  let : NeZero (1 : A) := ⟨h01.ne'⟩
  exact ne_intCast_of_mem_Ioo_zero_one hgap (m - k) (by rw [hk, Int.cast_sub])

/-- A nondecreasing step that can fix only integral values strictly increases a
coordinate lying between consecutive integers. -/
theorem lt_of_eq_imp_intCast_of_mem_Ioo {A : Type*} [AddCommGroupWithOne A]
    [PartialOrder A] [AddLeftMono A] {x y : A} {m : ℤ} (h : x ≤ y)
    (hrigid : x = y → ∃ k : ℤ, x = k)
    (hx : x ∈ Set.Ioo ((m : A) - 1) m) : x < y := by
  refine h.lt_of_ne fun heq ↦ ?_
  obtain ⟨k, hk⟩ := hrigid heq
  exact ne_intCast_of_mem_Ioo_sub_one_intCast hx k hk

/-- The negation of an element of `(0, 1)` is never an integer. -/
theorem neg_ne_intCast_of_mem_Ioo_zero_one {R : Type*} [AddCommGroupWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] {δ : R} (hδ : δ ∈ Set.Ioo (0 : R) 1)
    (m : ℤ) : -δ ≠ m := fun hm ↦
  ne_intCast_of_mem_Ioo_zero_one hδ (-m) (by rw [Int.cast_neg, ← hm, neg_neg])

/-- An element of `(-1, 0)` is never an integer. -/
theorem ne_intCast_of_mem_Ioo_neg_one_zero {R : Type*} [AddCommGroupWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] {δ : R} (hδ : δ ∈ Set.Ioo (-1) 0)
    (m : ℤ) : δ ≠ m := by
  simpa only [neg_neg] using neg_ne_intCast_of_mem_Ioo_zero_one (δ := -δ)
    ⟨neg_pos.mpr hδ.2, by simpa only [neg_neg] using neg_lt_neg_iff.mpr hδ.1⟩ m

/-- For `0 < p`, an element strictly between the consecutive multiples `p m` and `p (m + 1)` of `p`
is not an integer multiple of `p`. -/
theorem ne_mul_intCast_of_mem_Ioo {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p c : R} (hp : 0 < p) {m : ℤ} (hc : c ∈ Set.Ioo (p * m) (p * (m + 1))) (k : ℤ) :
    c ≠ p * k := by
  rintro rfl
  have h₁ : (m : R) < k := lt_of_mul_lt_mul_left hc.1 hp.le
  have h₂ : (k : R) < m + 1 := lt_of_mul_lt_mul_left hc.2 hp.le
  norm_cast at h₁ h₂
  omega

/-- For any element `r` of a linearly ordered field, there exists `δ ∈ (0, 1)` such that
`r - δ` is not an integer. -/
theorem exists_mem_Ioo_zero_one_sub_ne_intCast {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r : K) :
    ∃ δ ∈ Set.Ioo (0 : K) 1, ∀ m : ℤ, r - δ ≠ m := by
  by_cases h : ∃ m : ℤ, r = (m : K) + 1 / 2
  · obtain ⟨m₀, hm₀⟩ := h
    have h14 : (1 / 4 : K) < 1 := by linarith [zero_lt_one' K]
    refine ⟨1 / 4, ⟨by positivity, h14⟩, fun m hm ↦ ?_⟩
    exact ne_intCast_of_mem_Ioo_zero_one ⟨by positivity, h14⟩ (m - m₀) (by push_cast; linarith)
  · have h12 : (1 / 2 : K) < 1 := by linarith [zero_lt_one' K]
    exact ⟨1 / 2, ⟨by positivity, h12⟩, fun m hm ↦ h ⟨m, by linarith⟩⟩

/-- For `0 < t` with `m ≤ t ≤ M`, `t + m * M / t ≤ m + M`: this is `(t - m) * (t - M) ≤ 0`
divided by `t`. -/
theorem add_mul_div_le_add {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {t m M : K} (ht : 0 < t) (hmt : m ≤ t) (htM : t ≤ M) : t + m * M / t ≤ m + M := by
  have key : m + M - (t + m * M / t) = (M - t) * (t - m) / t := by field_simp; ring
  rw [← sub_nonneg, key]
  exact div_nonneg (mul_nonneg (sub_nonneg.2 htM) (sub_nonneg.2 hmt)) ht.le

/-- If `0 < k` and `0 ≤ a + k * b ≤ c`, then `a * b ≤ c ^ 2 / (4 * k)`: the inequality of
arithmetic and geometric means for `a` and `k * b`. -/
theorem mul_le_sq_div_of_add_mul_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c k : K} (hk : 0 < k) (h₀ : 0 ≤ a + k * b)
    (h : a + k * b ≤ c) : a * b ≤ c ^ 2 / (4 * k) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - k * b), mul_self_le_mul_self h₀ h]

/-- The last step of an energy estimate: from `C x² ≤ F x` with `0 < C` and `0 ≤ x`, `0 ≤ F`, the
bound `x ≤ F / C`. -/
theorem le_div_of_mul_sq_le_mul {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x C F : K} (hC : 0 < C) (hF : 0 ≤ F) (hx : 0 ≤ x) (h : C * x ^ 2 ≤ F * x) : x ≤ F / C := by
  rcases hx.eq_or_lt with rfl | hpos
  · positivity
  · rw [le_div_iff₀ hC]
    nlinarith

/-- The arithmetic of a Lipschitz estimate: if `c > 0`, `Q, D, N ≥ 0`, `c G² ≤ D N` and
`N² ≤ Q G²`, then `N ≤ Q D / c`. -/
theorem le_div_of_mul_sq_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c G D N Q : K} (hc : 0 < c) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hmono : c * G ^ 2 ≤ D * N) (hnorm : N ^ 2 ≤ Q * G ^ 2) : N ≤ Q * D / c :=
  -- `c N² ≤ c Q G² ≤ Q D N`.
  le_div_of_mul_sq_le_mul hc (mul_nonneg hQ hD) hN <| by
    nlinarith [mul_le_mul_of_nonneg_left hnorm hc.le, mul_le_mul_of_nonneg_left hmono hQ]

/-- The truncation `w / (1 + ε w)` of `w ≥ 0`, `ε ≥ 0`, is nonnegative. -/
theorem div_one_add_mul_nonneg {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {w ε : α} (hw : 0 ≤ w) (hε : 0 ≤ ε) : 0 ≤ w / (1 + ε * w) :=
  div_nonneg hw (add_nonneg zero_le_one (mul_nonneg hε hw))

/-- The truncation `w / (1 + ε w)` of `w ≥ 0`, `ε ≥ 0`, is at most `w`. -/
theorem div_one_add_mul_le_self {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {w ε : α} (hw : 0 ≤ w) (hε : 0 ≤ ε) : w / (1 + ε * w) ≤ w :=
  div_le_self hw (le_add_of_nonneg_right (mul_nonneg hε hw))

/-- The truncation `w / (1 + ε w)` of `w ≥ 0`, `ε > 0`, is at most `1 / ε`. -/
theorem div_one_add_mul_le_one_div {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {w ε : α} (hw : 0 ≤ w) (hε : 0 < ε) : w / (1 + ε * w) ≤ 1 / ε := by
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hε.le hw)) hε, one_mul,
    mul_comm]
  exact le_add_of_nonneg_left zero_le_one

/-- A quotient with positive denominator `q` is bounded by `c` in absolute value as soon as its
numerator is bounded by `c * q`. -/
theorem abs_div_le_of_abs_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {p q c : α} (hq : 0 < q) (h : |p| ≤ c * q) : |p / q| ≤ c := by
  rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact h

/-- For `0 < ε` and a natural number `n` there is a radius `0 < r ≤ ε` with `n r² < ε²`, namely
`r = ε / (n + 1)`. -/
theorem exists_pos_le_mul_sq_lt {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {ε : α} (hε : 0 < ε) (n : ℕ) : ∃ r > 0, r ≤ ε ∧ (n : α) * r ^ 2 < ε ^ 2 :=
  ⟨ε / (n + 1), by positivity, div_le_self hε.le (le_add_of_nonneg_left (Nat.cast_nonneg n)),
    mul_sq_lt_sq_of_mul_add_one_le (Nat.cast_nonneg n) (by positivity) hε
      (div_mul_cancel₀ ε (by positivity)).le⟩

/-- A step `0 < δ ≤ 1` with `s + δ < r`, for `s < r`. -/
theorem exists_pos_le_one_add_lt {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {s r : α} (hs : s < r) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ s + δ < r :=
  ⟨min 1 ((r - s) / 2), lt_min one_pos (by linarith), min_le_left _ _,
    by linarith [min_le_right 1 ((r - s) / 2)]⟩

/-- If `P * q` is a positive natural number in an ordered field, then `q` is at least `1 / P`.
Positivity of `P` is derived from the hypotheses. -/
theorem one_div_le_of_pos_of_mul_eq_natCast {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (P t : ℕ) (q : K) (ht : 0 < t)
    (h : (P : K) * q = t) : (1 : K) / P ≤ q := by
  have hP : (0 : K) < P := Nat.cast_pos.2 <|
    Nat.pos_of_ne_zero <| by
      exact_mod_cast left_ne_zero_of_mul (h ▸ Nat.cast_ne_zero.2 ht.ne' : (P : K) * q ≠ 0)
  rw [one_div, inv_le_iff_one_le_mul₀' hP, h]
  exact Nat.one_le_cast.2 ht

/-- If `|a| ≤ b` in an ordered field, then `|a / b| ≤ 1`. For `b = 0` this is `|0| ≤ 1`. -/
theorem abs_div_le_one_of_abs_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (h : |a| ≤ b) : |a / b| ≤ 1 := by
  have hb : 0 ≤ b := (abs_nonneg a).trans h
  rw [abs_div, abs_of_nonneg hb]
  exact div_le_one_of_le₀ h hb

/-- If `a * w i ≤ u i ≤ b * w i` for all `i`, with `0 < a` and `0 < w i`, then the quotients
`u i / w i` lie in `[C⁻¹, C]` for a constant `C ≥ 1` that does not depend on `i`. -/
theorem exists_forall_div_mem_Icc_inv {ι K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] {u w : ι → K} (hw : ∀ i, 0 < w i) {a b : K} (ha : 0 < a)
    (hau : ∀ i, a * w i ≤ u i) (hub : ∀ i, u i ≤ b * w i) :
    ∃ C ≥ 1, ∀ i, u i / w i ∈ Set.Icc C⁻¹ C :=
  ⟨max 1 (max a⁻¹ b), le_max_left _ _, fun i ↦
    ⟨(inv_le_of_inv_le₀ ha ((le_max_left _ _).trans (le_max_right _ _))).trans
      ((le_div_iff₀ (hw i)).2 (hau i)),
    ((div_le_iff₀ (hw i)).2 (hub i)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- **An averaging inequality.** If `a ≤ c b` and `c b' ≤ a'` with `0 < b` and `0 ≤ b'`, then
`a / b ≤ (a + a') / (b + b')`: adding to `(a, b)` a pair of ratio at least `c ≥ a / b` does not
decrease the ratio. -/
theorem div_le_add_div_add {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b a' b' c : α} (hb : 0 < b) (hb' : 0 ≤ b') (h : a ≤ c * b) (h' : c * b' ≤ a') :
    a / b ≤ (a + a') / (b + b') := by
  rw [div_le_div_iff₀ hb (add_pos_of_pos_of_nonneg hb hb'), mul_add, add_mul]
  refine add_le_add_right ?_ _
  exact (mul_le_mul_of_nonneg_right h hb').trans
    ((mul_right_comm c b b').le.trans (mul_le_mul_of_nonneg_right h' hb.le))

/-- The mediant of two fractions whose denominators have the same strict sign lies between
the two fractions, in either order. -/
theorem mediant_mem_uIcc {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b u v : K} (h : 0 < u * v) : (a + b) / (u + v) ∈ Set.uIcc (a / u) (b / v) := by
  have huv : u + v ≠ 0 := by
    simpa only [one_mul] using
      mul_add_mul_ne_zero_of_mul_pos h zero_le_one zero_le_one (by positivity)
  rw [← sub_mul_sub_nonpos_iff_mem_uIcc, div_sub_div _ _ huv (left_ne_zero_of_mul h.ne'),
    div_sub_div _ _ huv (right_ne_zero_of_mul h.ne'), div_mul_div_comm]
  apply div_nonpos_of_nonpos_of_nonneg
  · -- The two cross differences are negatives of each other.
    convert neg_nonpos.mpr (sq_nonneg (a * v - b * u)) using 1
    ring
  · rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) h.le

/-- The distance from `1 / (n + 1)` to every other number `1 / (m + 1)` with `m` a natural number is
at least `1 / ((n + 1) (n + 2))`. -/
theorem one_div_mul_le_abs_one_div_sub_one_div {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} (h : m ≠ n) :
    1 / (((n : K) + 1) * ((n : K) + 2)) ≤ |1 / ((m : K) + 1) - 1 / ((n : K) + 1)| := by
  have hm : (0 : K) < (m : K) + 1 := by positivity
  have hn : (0 : K) < (n : K) + 1 := by positivity
  rcases h.lt_or_gt with h | h
  · have h1 : (m : K) + 1 ≤ n := by exact_mod_cast h
    refine le_trans ?_ (le_abs_self _)
    rw [div_sub_div _ _ hm.ne' hn.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by positivity : (0 : K) ≤ ((n : K) + 1) * ((n : K) + 2))
      (sub_nonneg.2 h1), mul_nonneg hn.le (sub_nonneg.2 h1)]
  · have h1 : (n : K) + 1 ≤ m := by exact_mod_cast h
    refine le_trans ?_ (neg_le_abs _)
    rw [neg_sub, div_sub_div _ _ hn.ne' hm.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hm hn, mul_nonneg hn.le (sub_nonneg.2 h1)]

section ProductBound
variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] {a b r t : K}

/-- **The product bound for occupancy ratios.** For nonnegative `a, b, r, t` in a linearly ordered
semifield, the product of `a t / (r + 1)` and `b r / (t + 1)` is at most `a b`. For natural numbers
this bounds the product of the two occupancy ratios `R_a` and `R_b` by `h(v - 1) h(v + 1)`. -/
theorem mul_div_add_one_mul_mul_div_add_one_le_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ht : 0 ≤ t) : a * t / (r + 1) * (b * r / (t + 1)) ≤ a * b := by
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  calc a * t * (b * r) = a * b * (r * t) := by ring
    _ ≤ a * b * ((r + 1) * (t + 1)) := by gcongr <;> exact le_add_of_nonneg_right zero_le_one

/-- **The strict product bound for occupancy ratios.** If `a` and `b` are positive and `r` and `t`
are nonnegative, the product of `a t / (r + 1)` and `b r / (t + 1)` is less than `a b`. For natural
numbers this bounds the product of the two occupancy ratios `R_a` and `R_b` strictly by
`h(v - 1) h(v + 1)` when both histogram values are positive. -/
theorem mul_div_add_one_mul_mul_div_add_one_lt_mul (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (ht : 0 ≤ t) : a * t / (r + 1) * (b * r / (t + 1)) < a * b := by
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
  calc a * t * (b * r) = a * b * (r * t) := by ring
    _ < a * b * ((r + 1) * (t + 1)) := by
      gcongr
      exacts [lt_add_of_pos_right r one_pos, lt_add_of_pos_right t one_pos]

end ProductBound

/-- A nonnegative quantity `ε` is at least `K * (ε / (K + 1))` for `0 ≤ K`: dividing by `K + 1`
absorbs the constant `K` without assuming `K ≠ 0`. -/
theorem mul_div_add_one_le {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {K ε : α} (hε : 0 ≤ ε) (hK : 0 ≤ K) : K * (ε / (K + 1)) ≤ ε := by
  rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

/-- For a natural number `n` and any `c`, the value `ε = 1 / ((n + 1) c)` satisfies `n ε c < 1`.
For `c ≠ 0` the left-hand side is `n / (n + 1)`, and for `c = 0` it is `0`. -/
theorem mul_one_div_mul_lt_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) (c : K) :
    n * (1 / ((n + 1) * c)) * c < 1 := by
  rcases eq_or_ne c 0 with hc | hc
  · simp [hc]
  rw [show n * (1 / ((n + 1) * c)) * c = (n / (n + 1) : K) by field_simp,
    div_lt_iff₀ (by positivity)]
  linarith

/-- In a linearly ordered field, distinct fractions `a/q ≠ a'/q'` with integer denominators are
at distance at least `1/(q q')`. When both denominators are nonzero, this holds because
`a q' - q a'` is a nonzero integer. -/
theorem one_div_mul_le_abs_div_sub_div {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a a' q q' : ℤ}
    (h : (a : K) / q ≠ a' / q') : 1 / ((q : K) * q') ≤ |(a : K) / q - a' / q'| := by
  by_cases hq : q = 0
  · simp [hq]
  by_cases hq' : q' = 0
  · simp [hq']
  have hq0 : (q : K) ≠ 0 := Int.cast_ne_zero.2 hq
  have hq0' : (q' : K) ≠ 0 := Int.cast_ne_zero.2 hq'
  have hne : a * q' - q * a' ≠ 0 := by
    refine fun h' => h ?_
    rw [div_eq_div_iff hq0 hq0', mul_comm (a' : K)]
    exact_mod_cast sub_eq_zero.1 h'
  have hone : (1 : K) ≤ |((a * q' - q * a' : ℤ) : K)| := by
    exact_mod_cast Int.one_le_abs hne
  push_cast at hone
  rw [div_sub_div _ _ hq0 hq0', abs_div]
  calc 1 / ((q : K) * q') ≤ |1 / ((q : K) * q')| := le_abs_self _
    _ = 1 / |(q : K) * q'| := by rw [abs_div, abs_one]
    _ ≤ _ := div_le_div_of_nonneg_right hone (abs_nonneg _)

end TauCeti

/-- If `w` is bounded above on `K` and every positive `ε` admits a point `z ∈ K` with
`f z ≤ m` and `f x + ε * w x ≤ f z + ε * w z`, then `f x ≤ m`. No sign condition on the
barrier or its upper bound is needed. -/
theorem BddAbove.le_of_forall_pos_exists_add_mul_le {X α : Type*}
    [Field α] [LinearOrder α] [IsStrictOrderedRing α] {K : Set X} {w : X → α}
    (hw : BddAbove (w '' K)) {f : X → α} {m : α} {x : X}
    (H : ∀ ε : α, 0 < ε → ∃ z ∈ K, f x + ε * w x ≤ f z + ε * w z ∧ f z ≤ m) :
    f x ≤ m := by
  obtain ⟨C, hC⟩ := hw
  refine TauCeti.le_of_forall_pos_mul_le (C := C - w x) fun ε hε => ?_
  obtain ⟨z, hzK, hxz, hfz⟩ := H ε hε
  have hwzC := mul_le_mul_of_nonneg_left (hC (Set.mem_image_of_mem w hzK)) hε.le
  nlinarith
