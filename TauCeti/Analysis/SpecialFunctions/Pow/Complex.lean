/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Principal complex powers: scaling, sector inversion, and estimates

Principal complex powers split across finite products of nonnegative reals (iterating
`Complex.ofReal_mul_cpow`), and across products whose arguments add in the principal range.

For real `r > 0` and nonzero `u`, raising the principal power `u ^ (r⁻¹ : ℝ)` back to `r`
recovers `u` on the sector `-(r * π) < arg u ≤ r * π` by `Complex.cpow_mul`.
For `k > 0`, `z₀ ≠ 0` and `c ^ k = z₀`, the local root `z ↦ c * (z / z₀) ^ (k⁻¹ : ℂ)` is complex
differentiable at `z₀` with value `c`, since `z / z₀` stays in the slit plane near `z₀`.

For Taylor coefficients see `TauCeti.Analysis.SpecialFunctions.Pow.Complex.ProductTaylor`.

For `x ∈ slitPlane ∪ {0}` and `r ≤ 0`, the translate `(t + x) ^ r` is `O(t ^ r)` for `t > 0`.
For `x ∈ slitPlane` it is also bounded on `t ≥ 0` and is `O((1 + t) ^ r)` for either sign of `r`.
More generally, for `z ∈ slitPlane`, `t ≥ 0`,
and any complex exponent `s` (with no sign restriction on `s.re`), `‖((t : ℂ) + w) ^ s‖` is bounded
above by `C * (1 + t) ^ s.re` (with `C > 0`) locally uniformly in `w` near `z`, and
`‖((t : ℂ) + z) ^ s‖` is bounded below by `c * (1 + t) ^ s.re` (with `c > 0`) at each fixed
`z ∈ slitPlane`. These bounds control the integrands and parametric derivatives of improper
integrals such as Carlson's elliptic integrals along `(0, ∞)`.

## Main results

* `Multiset.prod_map_cpow_sub` -- a product of `w ^ (x - c)` over a multiset `a` equals
  `w ^ (a.sum - a.card * c)` for `w ≠ 0`.
* `TauCeti.arg_cpow_of_arg_mul_mem_Ioc` -- the argument of a real principal power when its
  phase stays in the principal range, including at zero.
* `TauCeti.ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc` -- separate a nonnegative real scaling and
  composed principal powers under the same phase condition.
* `TauCeti.div_ofReal_cpow` -- a principal power splits across division by a nonnegative real.
* `TauCeti.ofReal_prod_cpow` -- a principal power splits across a finite product of nonnegative
  reals.
* `TauCeti.mul_cpow_of_re_pos` -- a principal power splits across a product of two numbers in the
  open right half-plane, a special case of Mathlib's `Complex.mul_cpow`.
* `TauCeti.div_cpow_of_arg_div_add_arg_mem` -- a principal power splits across a quotient
  `x / y` when the arguments of `x / y` and `y` add in the principal range.
* `TauCeti.ofReal_pow_cpow` -- a principal power of a natural power of a nonnegative real
  multiplies the exponents.
* `TauCeti.ofReal_cpow_conj` -- a principal power of a nonnegative real commutes with complex
  conjugation of the exponent; `TauCeti.ofNat_cpow_conj` is its case of a numeral base.
* `TauCeti.cpow_sum` -- a principal power of a finite sum splits into a product for a nonzero
  complex base.
* `TauCeti.ofReal_exp_cpow` -- a principal power of a positive real exponential is an exponential.
* `TauCeti.exp_cpow` -- the same for `exp z` with `z` a complex number whose imaginary part lies
  in `(-π, π]`.
* `TauCeti.ofReal_exp_cpow_smul` -- its action on a vector is the real scalar `exp (a x)`.
* `TauCeti.ofReal_cpow_mul_ofReal_inv_cpow` -- the powers `x ^ c` and `x⁻¹ ^ c` of a positive real
  cancel.
* `TauCeti.natCast_cpow_ofReal_mul` -- the power `n ^ (c s)` of a positive integer is the
  exponential of `(c log n) s`.
* `TauCeti.natCast_cpow_ofReal` -- at a real exponent `x`, the power `n ^ x` of a natural number
  is the real power `(n : ℝ) ^ x`.
* `TauCeti.exists_cpow_neg_eq_of_ne_zero` -- for `0 < q ≠ 1`, every `u ≠ 0` is some `q ^ (-s)`.
* `TauCeti.cpow_inv_cpow_of_arg_mem_Ioc` -- raising an inverse principal power recovers its
  base on a suitable sector.
* `TauCeti.exists_analyticAt_pow_eq` -- near a nonzero point, a prescribed `k`-th root
  extends to a `k`-th root function analytic at that point.
* `TauCeti.cpow_mul_inv`, `TauCeti.cpow_add_one'` -- multiplying a principal power by `w⁻¹` or `w`
  lowers or raises the exponent by one, including at the base `0`.
* `TauCeti.cpow_add_one_of_ne_zero` -- `w ^ (s + 1) = w ^ s * w` for every exponent at a nonzero
  base `w`.
* `TauCeti.hasDerivAt_sub_div_sub_cpow` -- the derivative of `w ↦ ((w - α) / (w - γ)) ^ a` where
  the quotient lies in the slit plane.
* `TauCeti.hasDerivAt_one_sub_mul_cpow`, `TauCeti.deriv_deriv_one_sub_mul_cpow` -- the first and
  second derivatives of `y ↦ (1 - κ y) ^ μ` where `1 - κ y` lies in the slit plane.
* `TauCeti.hasDerivAt_factorial_mul_choose_mul_cpow` -- the derivatives of `x ↦ x ^ α` at
  `x ≠ 0`: `i! C(α, i) x ^ (α - i)` has derivative `(i + 1)! C(α, i + 1) x ^ (α - (i + 1))`.
* `TauCeti.exists_norm_ofReal_add_cpow_le_mul_rpow`, `TauCeti.exists_norm_ofReal_add_cpow_le`,
  `TauCeti.exists_norm_ofReal_add_cpow_le_mul_one_add_rpow` -- bounds on `(t + x) ^ r` for
  real `r` along the positive real axis; only the last allows `r > 0`.
* `TauCeti.exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow`,
  `TauCeti.exists_pos_mul_one_add_rpow_le_norm_ofReal_add_cpow` -- locally uniform upper and
  pointwise lower bounds comparing `‖((t : ℂ) + w) ^ s‖` with `(1 + t) ^ s.re` for `w` near
  `z ∈ slitPlane`, `t ≥ 0`, and arbitrary `s : ℂ`.
* `TauCeti.exists_ball_slitPlane_cpow_le` -- locally uniform bounds on `w ^ (σ + i y)` and its
  `w`-derivative in `|y|` with exponential rate strictly below `π` around `w₀ ∈ slitPlane`.
* `TauCeti.exists_norm_cpow_strip_le` -- for `u ≠ 0` and `x` in a compact interval,
  `‖u ^ (x + i T)‖ ≤ C exp (|arg u| |T|)`.
* `TauCeti.continuousOn_ofReal_add_cpow`, `TauCeti.continuousOn_ofReal_add_cpow_Ici`,
  `TauCeti.continuous_ofReal_add_cpow_of_re_pos` -- continuity of `t ↦ (t + x) ^ s` on
  `(0, ∞)`, on `[0, ∞)`, and everywhere when `0 < s.re`.
* `TauCeti.ofReal_cpow_mul_inv_mul_inv_cpow` -- for `a > 0` and `w` off the negative real axis,
  `a ^ s * (a⁻¹ * w⁻¹) ^ s = w ^ (-s)`.
* `Complex.sq_div_two_cpow` -- principal powers of `z²/2` for `-π/2 < arg z ≤ π/2`.
* `Complex.arg_cpow_nat_inv` -- the argument of the principal natural root.
* `Complex.cpow_neg_mul_div_ofReal_cpow_add` -- cancel a principal power against a shifted
  power scaled by a nonnegative real, including at zero when the shift is nonzero.
* `Complex.normSq_rpow` -- `normSq z ^ σ = ‖z‖ ^ (2 σ)`.
* `Complex.mul_cpow_sub_one` -- `x * x ^ (s - 1) = x ^ s` for `x ≠ 0`.
* `Complex.exp_log_add_mul` -- split an exponential at a principal logarithm.
* `Complex.I_cpow`, `Complex.neg_I_cpow` -- the principal powers `i ^ s = e^{s π i / 2}` and
  `(-i) ^ s = e^{-s π i / 2}`.
* `Complex.cpow_half_mul_self`, `Complex.cpow_neg_half_mul_self`,
  `Complex.cpow_neg_half_mul_eq_cpow_half`, `Complex.neg_cpow_half_eq_or_eq_neg` -- algebraic
  identities for principal `±1/2` powers, including at `w = 0`, and the sign dichotomy
  `(-w) ^ (1/2) = ±(I * w ^ (1/2))`.
* `Complex.ofReal_cpow_neg_one_half` -- for `x ≥ 0`, `x ^ (-1 / 2) = (√x)⁻¹`.
* `HasDerivAt.cpow_half` -- derivative of `w ↦ f w ^ (1/2)` in the slit plane over any
  nontrivially normed field `𝕜` with `[NormedAlgebra 𝕜 ℂ]`.
* `Complex.tendsto_ofReal_add_cpow_neg` -- for any complex `x` and real `s > 0`,
  `(t + x) ^ (-s)` tends to `0` as the real number `t` tends to `∞`.
* `Complex.tendsto_natCast_cpow_neg_atTop` -- `N ^ (-y) → 0` as `N : ℕ` grows when `0 < re y`.
* `Complex.tendsto_natCast_sub_div_natCast_cpow` -- for fixed `i` and any complex `s`,
  `((n - i) / n) ^ s` tends to `1` along the natural numbers.
* `Complex.tendsto_cpow_nhds_zero` and `Complex.tendsto_ofReal_cpow_nhds_zero` -- for `0 < re s`,
  `z ^ s` tends to `0` as the complex or real base `z` tends to `0`.
* `Complex.continuousAt_neg_two_cpow_half_mul_inv`,
  `Complex.hasDerivAt_neg_two_cpow_half_mul_inv`,
  `Complex.tendsto_neg_two_cpow_half_mul_inv_atTop` -- continuity at `0`, derivative on `(0, ∞)` and
  limit at `∞` of `t ↦ -2 (t + x) ^ (1/2) (t + y)⁻¹`. Continuity holds for arbitrary `x` and
  `y ≠ 0`; the derivative needs `x, y ∈ slitPlane ∪ {0}`; the limit holds for arbitrary `x` and `y`.
* `Complex.cpow_sub_natCast_mul_sum_mul_pow` -- reversing a finite sum of powers:
  `z^{a−n} ∑_{k<n} f(n − 1 − k) z^k = z^{a−1} ∑_{k<n} f(k) / z^k` for `z ≠ 0`.
* `Complex.norm_ofReal_cpow_le_add_of_re_mem_Icc` -- for a positive real base, the norm of a
  complex power on a vertical strip is bounded by the sum of the norms at the real endpoints.
* `Complex.norm_ofReal_cpow_le_max_one` and `Complex.norm_ofReal_cpow_neg_le_max_one` -- for a
  real base `l ≥ 0` and `0 ≤ re z ≤ 1`, `‖l ^ z‖ ≤ max 1 l` and `‖l ^ (-z)‖ ≤ max 1 l⁻¹`.
* `Complex.norm_ofReal_cpow_ofReal_le` and `Complex.norm_one_sub_ofReal_cpow_le_max` -- for
  `0 ≤ x ≤ c`, `‖x ^ σ‖ ≤ c ^ σ` when `σ ≥ 0`, and `‖(1 - x) ^ μ‖ ≤ max 1 ((1 - c) ^ re μ)` when
  `c < 1`.
* `Complex.norm_ofReal_cpow_le_exp` -- for `a > 0`, `‖a ^ w‖ ≤ exp (|log a| ‖w‖)`.
* `AnalyticAt.const_cpow` -- `y ↦ w ^ f y` is analytic at `x` whenever `f` is analytic at `x` and
  either `w ≠ 0` or `f x ≠ 0`.
* `Complex.norm_cpow_le_rpow_mul_exp_abs_arg_mul_abs_im` -- for any `w, s : ℂ`,
  `‖w ^ s‖ ≤ ‖w‖ ^ s.re * exp (|arg w| * |Im s|)`.
* `Complex.norm_cpow_le_max_rpow_mul_exp` -- uniform upper bound on `‖w ^ s‖` when
  `0 < r₀ ≤ ‖w‖ ≤ r₁` and `|arg w| ≤ α`.
* `Complex.norm_mul_cpow_sub_one_le_max_rpow_mul_exp` -- uniform upper bound on `‖s * w ^ (s - 1)‖`
  when `0 < r₀ ≤ ‖w‖ ≤ r₁` and `|arg w| ≤ α`.
* `Complex.norm_cpow_deriv_smul_le` -- norm bound for `((σ + y * I) * w ^ (σ + y * I - 1)) • v`
  under polynomial–exponential decay on `v`.
* `Complex.norm_ofReal_cpow_sub_ofReal_cpow_le` -- for `b ≥ 1` and exponents with `re ≤ M`,
  `‖b ^ z - b ^ w‖ ≤ log b · b ^ M · ‖z - w‖`.
* `Complex.norm_sub_cpow_div_le_sub_rpow_div` -- for `1 ≤ a ≤ b`, a nonzero real `σ` and
  `re z ≤ σ`, `‖(b ^ z - a ^ z) / z‖ ≤ (b ^ σ - a ^ σ) / σ`, with no loss as `z → 0`.
* `Complex.hasDerivAt_add_cpow_mul_exp_mul` -- the derivative of `w ↦ (w + c) ^ b e^{k w}` where
  `z + c` is in the slit plane.
* `Complex.norm_one_sub_mul_ofReal_cpow_le` -- for `‖z‖ ≤ 1`, `0 ≤ t < 1`, and any `s : ℂ`,
  `‖(1 - z * t) ^ s‖ ≤ exp (π |s.im|) (2 ^ s.re + (1 - t) ^ s.re)`.
* `Complex.inv_cpow_half_cpow` -- `((z ^ (1/2))⁻¹) ^ w = z ^ (-w / 2)` for all `z, w : ℂ`.
* `Complex.one_sub_mul_cpow_eq_one_sub_cpow_mul`,
  `Complex.mul_cpow_one_sub_cpow_mul_div_cpow` -- rescaling `(1 - z * t) ^ s` and splitting
  powers of `t / (1 - t)` on `(0, 1)`.
* `Complex.norm_cpow_le_mul_exp` -- `‖w ^ d‖ ≤ ‖w‖ ^ d.re * exp (π |d.im|)`.
* `Complex.norm_cpow_add_mul_I_le` -- for `w ≠ 0`, `|log ‖w‖| ≤ M`, `|arg w| ≤ θ`, and `|σ| ≤ R`,
  `‖w ^ (σ + y i)‖ ≤ exp (R * M + θ * |y|)`.
* `Complex.norm_cpow_le_of_mem_closedBall` -- for `w ≠ 0`, a bound on `‖w ^ b‖` uniform for `b`
  in a closed ball.
* `Complex.norm_one_add_cpow_le`, `Complex.norm_one_add_ofReal_mul_exp_mul_I_cpow_le` --
  `‖(1 + z) ^ d‖ ≤ exp (π |d.im|) (1 + ‖z‖) ^ max 0 d.re` for `0 ≤ z.re`, and
  `‖(1 + r e^{iθ}) ^ d‖ ≤ exp (π |d.im|) (cos (θ / 2)) ^ min 0 d.re (1 + r) ^ max 0 d.re`
  for `|θ| < π` and `0 ≤ r`.
* `Complex.norm_neg_log_pow_mul_exp_neg_mul_log_le` -- uniform norm bound for
  `(-log w) ^ k * exp (-s * log w)` on an annulus `δ ≤ ‖w‖ ≤ B` with `‖s‖ ≤ S`.

The derivative `TauCeti.hasDerivAt_sub_div_sub_cpow` is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Hypergeometric/Riemann.lean`.
-/

public section

namespace Multiset

/-- For `w ≠ 0`, `∏_{x ∈ a} w^(x − c) = w^(Σ a − |a| c)`. -/
theorem prod_map_cpow_sub (a : Multiset ℂ) (c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (a.map fun x => w ^ (x - c)).prod = w ^ (a.sum - a.card * c) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Complex.cpow_add _ _ hw, Multiset.sum_cons,
      Multiset.card_cons]
    congr 1
    push_cast
    ring

end Multiset

open Complex ComplexConjugate Filter
open scoped Topology

namespace TauCeti

/-- A principal complex power splits across division by a nonnegative real scalar:
`(z / r) ^ w = z ^ w / (r : ℂ) ^ w` for all complex `z` and `w`, without a branch hypothesis on
`z`.  This generalizes `Complex.div_cpow_ofReal_nonneg` to a complex numerator. -/
theorem div_ofReal_cpow {r : ℝ} (hr : 0 ≤ r) (z w : ℂ) :
    (z / r) ^ w = z ^ w / (r : ℂ) ^ w := by
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.ofReal_mul_cpow (inv_nonneg.mpr hr),
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hr, inv_mul_eq_div]

/-- The argument of a principal real power is multiplied by its exponent when that
product stays in the principal range `(-π, π]`. -/
theorem arg_cpow_of_arg_mul_mem_Ioc {z : ℂ} {r : ℝ}
    (harg : arg z * r ∈ Set.Ioc (-Real.pi) Real.pi) :
    arg (z ^ (r : ℂ)) = arg z * r := by
  by_cases hz : z = 0
  · subst z; by_cases hr : r = 0 <;> simp [hr]
  rw [cpow_def_of_ne_zero hz, arg_exp]
  simp only [mul_im, log_im, ofReal_im, ofReal_re, mul_zero, zero_add]
  apply (toIocMod_eq_self _).2
  convert harg using 1; congr 1; ring

/-- A nonnegative real scaling and two principal powers separate when the intermediate
phase lies in `(-π, π]`. No nonvanishing hypothesis is needed. -/
theorem ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc {a r : ℝ} {z : ℂ} (ha : 0 ≤ a)
    (harg : arg z * r ∈ Set.Ioc (-Real.pi) Real.pi) (ν : ℂ) :
    ((a : ℂ) * z ^ (r : ℂ)) ^ ν = (a : ℂ) ^ ν * z ^ ((r : ℂ) * ν) := by
  rw [ofReal_mul_cpow ha, ← cpow_mul]
  · simpa [log_im] using harg.1
  · simpa [log_im] using harg.2

/-- A principal complex power splits across a finite product of nonnegative reals:
`((∏ i ∈ s, f i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (f i : ℂ) ^ z`. -/
theorem ofReal_prod_cpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (z : ℂ) : ((∏ i ∈ s, f i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (f i : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ofReal_mul,
      Complex.ofReal_mul_cpow (hf i (by simp)), ← ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- A principal power splits across a quotient `x / y` when the arguments of `x / y` and of `y`
add up to a value in the principal range `(-π, π]`, including when `y` is zero. -/
theorem div_cpow_of_arg_div_add_arg_mem {x y : ℂ}
    (h : arg (x / y) + arg y ∈ Set.Ioc (-Real.pi) Real.pi) (w : ℂ) :
    (x / y) ^ w = x ^ w * y ^ (-w) := by
  rcases eq_or_ne y 0 with rfl | hy
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp [zero_cpow hw, zero_cpow (neg_ne_zero.2 hw)]
  have h' := Complex.mul_cpow h w
  rw [div_mul_cancel₀ x hy] at h'
  rw [cpow_neg, h', mul_inv_cancel_right₀ (cpow_ne_zero_iff.2 (Or.inl hy))]

/-- A principal power splits across a product of two numbers in the open right half-plane.
Their arguments add without crossing the branch cut. -/
theorem mul_cpow_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (w : ℂ) :
    (x * y) ^ w = x ^ w * y ^ w := by
  have hax := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have hay := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  exact Complex.mul_cpow ⟨by linarith, by linarith⟩ w

/-- A principal complex power of a natural power of a nonnegative real multiplies the exponents:
`((r : ℂ) ^ n) ^ s = (r : ℂ) ^ (n * s)`.  The argument of `(r : ℂ)` is `0`, so the principal branch
is not crossed. -/
theorem ofReal_pow_cpow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (s : ℂ) :
    ((r : ℂ) ^ n) ^ s = (r : ℂ) ^ (n * s) := by
  have harg : (r : ℂ).arg = 0 := arg_ofReal_of_nonneg hr
  rw [cpow_nat_mul' (by simp [harg, Real.pi_pos]) (by simp [harg, Real.pi_pos.le])]

/-- A principal complex power of a nonnegative real commutes with conjugation of the exponent:
`(r : ℂ) ^ conj s = conj ((r : ℂ) ^ s)`.  The argument of `(r : ℂ)` is `0`, so this is
`Complex.cpow_conj` without its branch hypothesis. -/
theorem ofReal_cpow_conj {r : ℝ} (hr : 0 ≤ r) (s : ℂ) :
    (r : ℂ) ^ conj s = conj ((r : ℂ) ^ s) := by
  rw [Complex.cpow_conj _ _ (by simp [arg_ofReal_of_nonneg hr, Real.pi_pos.ne]), conj_ofReal]

/-- A principal complex power of a numeral base commutes with conjugation of the exponent:
`(n : ℂ) ^ conj s = conj ((n : ℂ) ^ s)`, the case `r = n` of `TauCeti.ofReal_cpow_conj`. -/
theorem ofNat_cpow_conj (n : ℕ) [n.AtLeastTwo] (s : ℂ) :
    (ofNat(n) : ℂ) ^ conj s = conj ((ofNat(n) : ℂ) ^ s) := by
  simpa using ofReal_cpow_conj (r := OfNat.ofNat n) (Nat.ofNat_nonneg _) s

/-- A principal complex power with nonzero base takes a finite sum of exponents to the
corresponding product. -/
theorem cpow_sum {ι : Type*} {x : ℂ} (hx : x ≠ 0) (f : ι → ℂ) (s : Finset ι) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i :=
  map_sum (⟨⟨fun y ↦ x ^ y, Complex.cpow_zero x⟩,
    fun y z ↦ Complex.cpow_add y z hx⟩ : ℂ →+ Additive ℂ) f s

/-- A principal complex power of the positive real `Real.exp t` is `exp (t * s)`: the principal
logarithm of `Real.exp t` is `t`. -/
theorem ofReal_exp_cpow (t : ℝ) (s : ℂ) : ((Real.exp t : ℝ) : ℂ) ^ s = exp (t * s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos t).ne'),
    ← ofReal_log (Real.exp_pos t).le, Real.log_exp]

/-- A principal complex power of `exp z` with `-π < z.im ≤ π` is the exponential of the product:
the principal logarithm of `exp z` is then `z`. -/
theorem exp_cpow {z : ℂ} (h₁ : -Real.pi < z.im) (h₂ : z.im ≤ Real.pi) (s : ℂ) :
    exp z ^ s = exp (s * z) := by
  rw [cpow_def_of_ne_zero (exp_ne_zero z), log_exp h₁ h₂, mul_comm]

/-- A complex power of `exp x` with real exponent `a` acts on a vector as the real scalar
`exp (a x)`. -/
theorem ofReal_exp_cpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x a : ℝ) (v : E) : ((Real.exp x : ℂ) ^ (a : ℂ)) • v = Real.exp (a * x) • v := by
  rw [ofReal_exp_cpow, ← ofReal_mul, ← Complex.ofReal_exp, Complex.coe_smul, mul_comm]

/-- For a positive integer `n` and real `c`, the power `n ^ (c s)` is the exponential of the
real multiple `(c log n) s`. -/
theorem natCast_cpow_ofReal_mul {n : ℕ} (hn : n ≠ 0) (c : ℝ) (s : ℂ) :
    (n : ℂ) ^ ((c : ℂ) * s) = exp (((c * Real.log n : ℝ) : ℂ) * s) := by
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← natCast_log]
  push_cast
  ring_nf

/-- At a real exponent `x`, the complex power `n ^ x` of a natural number is the real power
`(n : ℝ) ^ x`, regarded as a complex number. -/
theorem natCast_cpow_ofReal (n : ℕ) (x : ℝ) : (n : ℂ) ^ (x : ℂ) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
  rw [ofReal_cpow n.cast_nonneg, ofReal_natCast]

/-- For `0 < q` with `q ≠ 1`, every nonzero complex number `u` is `q ^ (-s)` for some `s` with
real part `-log ‖u‖ / log q`. -/
theorem exists_cpow_neg_eq_of_ne_zero {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) {u : ℂ} (hu : u ≠ 0) :
    ∃ s : ℂ, (q : ℂ) ^ (-s) = u ∧ s.re = -Real.log ‖u‖ / Real.log q := by
  refine ⟨-log u / (Real.log q : ℂ), ?_, ?_⟩
  · rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hq₀.ne'), ← ofReal_log hq₀.le, neg_div, neg_neg,
      mul_div_cancel₀ _ (ofReal_ne_zero.2 (Real.log_ne_zero_of_pos_of_ne_one hq₀ hq₁)), exp_log hu]
  · rw [div_ofReal_re, neg_re, log_re]

/-- The principal power `u ^ (r⁻¹ : ℝ)` raised to the real power `r` is again `u`, for a
positive `r` and a base whose argument lies in the sector `(-(r * π), r * π]`.  The intermediate
argument `arg u / r` then lies in `(-π, π]`, so the principal branch is not crossed. -/
theorem cpow_inv_cpow_of_arg_mem_Ioc {u : ℂ} {r : ℝ} (hr : 0 < r)
    (harg : u.arg ∈ Set.Ioc (-(r * Real.pi)) (r * Real.pi)) :
    (u ^ ((r⁻¹ : ℝ) : ℂ)) ^ (r : ℂ) = u := by
  rw [← Complex.cpow_mul]
  · norm_num [hr.ne']
  · simp only [Complex.mul_im, Complex.log_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    calc
      -Real.pi = (-(r * Real.pi)) * r⁻¹ := by field_simp
      _ < u.arg * r⁻¹ := mul_lt_mul_of_pos_right harg.1 (inv_pos.mpr hr)
  · simp only [Complex.mul_im, Complex.log_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    calc
      u.arg * r⁻¹ ≤ (r * Real.pi) * r⁻¹ := mul_le_mul_of_nonneg_right harg.2 (inv_nonneg.mpr hr.le)
      _ = Real.pi := by field_simp

/-- The power coordinate `I * f ^ (1 / β)` is injective on a set where `f` is injective and
`f` is recovered by raising its principal `β`-th root to the `β`-th power. -/
theorem injOn_I_mul_cpow_inv {S : Set ℂ} {f : ℂ → ℂ} {β : ℝ} (hinj : Set.InjOn f S)
    (hrecover : ∀ z ∈ S, (f z ^ ((β⁻¹ : ℝ) : ℂ)) ^ (β : ℂ) = f z) :
    Set.InjOn (fun z => I * f z ^ ((β⁻¹ : ℝ) : ℂ)) S := fun z hz w hw hzw => by
  have hp : f z ^ ((β⁻¹ : ℝ) : ℂ) = f w ^ ((β⁻¹ : ℝ) : ℂ) := mul_left_cancel₀ I_ne_zero hzw
  exact hinj hz hw (by rw [← hrecover z hz, ← hrecover w hw, hp])

/-- **A local holomorphic branch of the `k`-th root.** Near a nonzero `z₀` with a chosen `k`-th
root `c`, there is a `k`-th root function which is analytic at `z₀` and takes the value `c` there,
namely `z ↦ c * (z / z₀) ^ (k⁻¹ : ℂ)`. -/
theorem exists_analyticAt_pow_eq {z₀ c : ℂ} {k : ℕ} (hk : k ≠ 0) (hz₀ : z₀ ≠ 0)
    (hc : c ^ k = z₀) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z₀ ∧ f z₀ = c ∧ ∀ z, f z ^ k = z := by
  refine ⟨fun z ↦ c * (z / z₀) ^ (k⁻¹ : ℂ), ?_, by simp [div_self hz₀], fun z ↦ ?_⟩
  · exact analyticAt_const.mul
      ((analyticAt_id.div_const).cpow analyticAt_const (by simp [div_self hz₀]))
  · rw [mul_pow, cpow_nat_inv_pow _ hk, hc, mul_div_cancel₀ _ hz₀]

/-- Multiplying a principal power by the inverse of its base lowers the exponent by one:
`w ^ s * w⁻¹ = w ^ (s - 1)`. Away from `s = 1` this also holds at `w = 0`, where both sides
vanish. -/
theorem cpow_mul_inv {s : ℂ} (hs : s ≠ 1) (w : ℂ) : w ^ s * w⁻¹ = w ^ (s - 1) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [inv_zero, mul_zero, zero_cpow (sub_ne_zero.mpr hs)]
  · rw [cpow_sub _ _ hw, cpow_one, div_eq_mul_inv]

/-- Multiplying a principal power by its base raises the exponent by one:
`w ^ (s + 1) = w ^ s * w`. Away from `s + 1 = 0` this also holds at `w = 0`, where both sides
vanish. -/
theorem cpow_add_one' {s : ℂ} (hs : s + 1 ≠ 0) (w : ℂ) : w ^ (s + 1) = w ^ s * w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [zero_cpow hs, mul_zero]
  · rw [cpow_add _ _ hw, cpow_one]

/-- Multiplying a principal power by its nonzero base raises the exponent by one:
`w ^ (s + 1) = w ^ s * w` for every exponent `s`. -/
theorem cpow_add_one_of_ne_zero {w : ℂ} (hw : w ≠ 0) (s : ℂ) : w ^ (s + 1) = w ^ s * w := by
  rw [cpow_add _ _ hw, cpow_one]

/-- The derivative of the power `w ↦ ((w - α) / (w - γ)) ^ a` at a point `z` where the quotient
lies in the slit plane is the power times its logarithmic derivative
`a ((z - α)⁻¹ - (z - γ)⁻¹)`. -/
theorem hasDerivAt_sub_div_sub_cpow {α γ a z : ℂ} (h : (z - α) / (z - γ) ∈ slitPlane) :
    HasDerivAt (fun w ↦ ((w - α) / (w - γ)) ^ a)
      (((z - α) / (z - γ)) ^ a * (a * ((z - α)⁻¹ - (z - γ)⁻¹))) z := by
  have hq : (z - α) / (z - γ) ≠ 0 := slitPlane_ne_zero h
  obtain ⟨hzα, hzγ⟩ := div_ne_zero_iff.mp hq
  -- The quotient is the fractional-linear map with `k = m = 1`, `l = -α`, `n = -γ`.
  have hfun : (fun w : ℂ ↦ (1 * w + -α) / (1 * w + -γ)) = fun w ↦ (w - α) / (w - γ) := by
    funext w
    ring
  have hd := hasDerivAt_mul_add_div_mul_add (k := 1) (l := -α) (m := 1) (n := -γ) (z := z)
    (by rwa [one_mul, ← sub_eq_add_neg])
  rw [hfun] at hd
  have hd' : HasDerivAt (fun w ↦ (w - α) / (w - γ)) ((α - γ) / (z - γ) ^ 2) z :=
    hd.congr_deriv (by ring)
  refine (hd'.cpow_const h).congr_deriv ?_
  rw [cpow_sub _ _ hq, cpow_one]
  field_simp
  ring

/-- The derivative of the power `y ↦ (1 - κ y) ^ μ` at a point `z` with `1 - κ z` in the slit
plane is `-κ μ (1 - κ z) ^ (μ - 1)`. -/
theorem hasDerivAt_one_sub_mul_cpow {κ μ z : ℂ} (hz : 1 - κ * z ∈ slitPlane) :
    HasDerivAt (fun y ↦ (1 - κ * y) ^ μ) (-(κ * μ) * (1 - κ * z) ^ (μ - 1)) z :=
  ((((hasDerivAt_id' z).const_mul κ).const_sub 1).cpow_const hz).congr_deriv (by ring)

/-- The second derivative of the power `y ↦ (1 - κ y) ^ μ` at a point `z` with `1 - κ z` in the
slit plane is `κ² μ (μ - 1) (1 - κ z) ^ (μ - 2)`. -/
theorem deriv_deriv_one_sub_mul_cpow {κ μ z : ℂ} (hz : 1 - κ * z ∈ slitPlane) :
    deriv (deriv fun y ↦ (1 - κ * y) ^ μ) z = κ ^ 2 * μ * (μ - 1) * (1 - κ * z) ^ (μ - 2) := by
  have hev : deriv (fun y ↦ (1 - κ * y) ^ μ) =ᶠ[𝓝 z]
      fun y ↦ -(κ * μ) * (1 - κ * y) ^ (μ - 1) := by
    have hc : Continuous fun y : ℂ ↦ 1 - κ * y := by fun_prop
    filter_upwards [hc.continuousAt.eventually (isOpen_slitPlane.mem_nhds hz)] with y hy
    exact (hasDerivAt_one_sub_mul_cpow hy).deriv
  rw [hev.deriv_eq, ((hasDerivAt_one_sub_mul_cpow (μ := μ - 1) hz).const_mul _).deriv,
    show μ - 1 - 1 = μ - 2 by ring]
  ring

/-- The derivatives of `x ↦ x ^ α` at a nonzero real point: `i! C(α, i) x ^ (α - i)` has derivative
`(i + 1)! C(α, i + 1) x ^ (α - (i + 1))`, where `C(α, i) = Ring.choose α i`. -/
theorem hasDerivAt_factorial_mul_choose_mul_cpow (α : ℂ) (i : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (i.factorial : ℂ) * Ring.choose α i * (y : ℂ) ^ (α - i))
      (((i + 1).factorial : ℂ) * Ring.choose α (i + 1) * (x : ℂ) ^ (α - (i + 1 : ℕ))) x := by
  have hpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (α - i))
      ((α - i) * (x : ℂ) ^ (α - i - 1)) x := by
    by_cases hzero : α - i = 0
    · simp only [hzero, cpow_zero, zero_mul]
      exact hasDerivAt_const x (1 : ℂ)
    · exact hasDerivAt_ofReal_cpow_const hx hzero
  have h := hpow.const_mul ((i.factorial : ℂ) * Ring.choose α i)
  convert h using 1
  have hrec := _root_.Ring.choose_smul_choose α (n := i + 1) (k := i) (Nat.le_succ i)
  simp only [Nat.choose_succ_self_right, _root_.Ring.choose_one_right,
    Nat.add_sub_cancel_left] at hrec
  rw [nsmul_eq_mul] at hrec
  push_cast at hrec ⊢
  have hexp : α - (i + 1) = α - i - 1 := by ring
  rw [Nat.factorial_succ, Nat.cast_mul, hexp]
  push_cast
  linear_combination (i.factorial : ℂ) * (x : ℂ) ^ (α - i - 1) * hrec

/-- For `x ∈ slitPlane ∪ {0}` and a real exponent `r ≤ 0`, the principal power `(t + x) ^ r` is
`O(t ^ r)` for `t > 0`. -/
theorem exists_norm_ofReal_add_cpow_le_mul_rpow {x : ℂ} (hx : x ∈ slitPlane ∪ {0}) {r : ℝ}
    (hr : r ≤ 0) : ∃ C, ∀ t : ℝ, 0 < t → ‖((t : ℂ) + x) ^ (r : ℂ)‖ ≤ C * t ^ r := by
  simp only [Complex.norm_cpow_real]
  rcases hx with hx | hx
  · obtain ⟨c, hc, h⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hx
    refine ⟨c ^ r, fun t ht => ?_⟩
    have h1 : c * t ≤ ‖(t : ℂ) + x‖ := by
      have : c * (1 + t) ≤ ‖x + (t : ℂ)‖ := h x (Metric.mem_ball_self hc) ⟨t, ht.le⟩
      rw [add_comm]
      nlinarith
    rw [← Real.mul_rpow hc.le ht.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 hr
  · refine ⟨1, fun t ht => ?_⟩
    rw [Set.mem_singleton_iff.mp hx, add_zero, Complex.norm_real,
      Real.norm_of_nonneg ht.le, one_mul]

/-- Near any `z ∈ slitPlane`, the principal power `((t : ℂ) + w) ^ s` is bounded by a constant
multiple of `(1 + t) ^ s.re` uniformly in `w` and in `t ≥ 0`, with no sign restriction on `s`. -/
theorem exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow {z : ℂ} (hz : z ∈ slitPlane)
    (s : ℂ) :
    ∃ U ∈ 𝓝 z, U ⊆ slitPlane ∧ ∃ C, 0 < C ∧
      ∀ w ∈ U, ∀ t : ℝ, 0 ≤ t → ‖((t : ℂ) + w) ^ s‖ ≤ C * (1 + t) ^ s.re := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  set M : ℝ := 1 + ‖z‖ + c
  have hM : 1 ≤ M := by
    have : 0 ≤ ‖z‖ := norm_nonneg z
    linarith
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  refine ⟨Metric.ball z c ∩ slitPlane,
    Filter.inter_mem (Metric.ball_mem_nhds z hc) (isOpen_slitPlane.mem_nhds hz),
    Set.inter_subset_right,
    max (c ^ s.re) (M ^ s.re) * Real.exp (Real.pi * |s.im|), by positivity, ?_⟩
  intro w hw t ht
  have hw_ball : w ∈ Metric.ball z c := hw.1
  have h1t : 0 < 1 + t := by linarith
  -- Lower bound `c * (1 + t) ≤ ‖(t : ℂ) + w‖` from the uniform slit-plane distance estimate.
  have hlower : c * (1 + t) ≤ ‖(t : ℂ) + w‖ := by
    rw [add_comm (t : ℂ) w]
    exact hlow w hw_ball ⟨t, ht⟩
  -- Upper bound `‖(t : ℂ) + w‖ ≤ M * (1 + t)` from the triangle inequality on `ball z c`.
  have hupper : ‖(t : ℂ) + w‖ ≤ M * (1 + t) := by
    have h := one_add_norm_add_le (t : ℂ) w
    rw [Complex.norm_real, Real.norm_of_nonneg ht] at h
    have hw_norm : ‖w‖ ≤ ‖z‖ + c := (norm_lt_of_mem_ball hw_ball).le
    nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_right hw_norm h1t.le]
  -- Bound the radial factor `‖(t : ℂ) + w‖ ^ s.re` according to the sign of `s.re`.
  have hrpow : ‖(t : ℂ) + w‖ ^ s.re ≤ max (c ^ s.re) (M ^ s.re) * (1 + t) ^ s.re := by
    rcases le_or_gt s.re 0 with hs | hs
    · calc ‖(t : ℂ) + w‖ ^ s.re
          ≤ (c * (1 + t)) ^ s.re := Real.rpow_le_rpow_of_nonpos (by positivity) hlower hs
        _ = c ^ s.re * (1 + t) ^ s.re := Real.mul_rpow hc.le h1t.le
        _ ≤ max (c ^ s.re) (M ^ s.re) * (1 + t) ^ s.re := by
          gcongr
          exact le_max_left _ _
    · calc ‖(t : ℂ) + w‖ ^ s.re
          ≤ (M * (1 + t)) ^ s.re := Real.rpow_le_rpow (norm_nonneg _) hupper hs.le
        _ = M ^ s.re * (1 + t) ^ s.re := Real.mul_rpow hM0.le h1t.le
        _ ≤ max (c ^ s.re) (M ^ s.re) * (1 + t) ^ s.re := by
          gcongr
          exact le_max_right _ _
  -- Bound the angular factor `1 / exp (arg * s.im) ≤ exp (π * |s.im|)`.
  have hexp := Complex.inv_exp_arg_mul_le_exp_pi_mul_abs ((t : ℂ) + w) s.im
  calc ‖((t : ℂ) + w) ^ s‖
      ≤ ‖(t : ℂ) + w‖ ^ s.re / Real.exp (((t : ℂ) + w).arg * s.im) :=
        Complex.norm_cpow_le _ _
    _ = ‖(t : ℂ) + w‖ ^ s.re * (Real.exp (((t : ℂ) + w).arg * s.im))⁻¹ := div_eq_mul_inv _ _
    _ ≤ (max (c ^ s.re) (M ^ s.re) * (1 + t) ^ s.re) * Real.exp (Real.pi * |s.im|) :=
        mul_le_mul hrpow hexp (by positivity) (by positivity)
    _ = max (c ^ s.re) (M ^ s.re) * Real.exp (Real.pi * |s.im|) * (1 + t) ^ s.re := by ring

/-- For `x ∈ slitPlane` and any real exponent `r`, the principal power `(t + x) ^ r` is
`O((1 + t) ^ r)` for `t ≥ 0`. -/
theorem exists_norm_ofReal_add_cpow_le_mul_one_add_rpow {x : ℂ} (hx : x ∈ slitPlane) (r : ℝ) :
    ∃ C, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ‖((t : ℂ) + x) ^ (r : ℂ)‖ ≤ C * (1 + t) ^ r := by
  obtain ⟨U, hU, -, C, hC, h⟩ := exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow hx r
  exact ⟨C, hC, fun t ht => by simpa using h x (mem_of_mem_nhds hU) t ht⟩

/-- For `x ∈ slitPlane` and a real exponent `r ≤ 0`, the principal power `(t + x) ^ r` is bounded
for `t ≥ 0`. -/
theorem exists_norm_ofReal_add_cpow_le {x : ℂ} (hx : x ∈ slitPlane) {r : ℝ} (hr : r ≤ 0) :
    ∃ C, ∀ t : ℝ, 0 ≤ t → ‖((t : ℂ) + x) ^ (r : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_norm_ofReal_add_cpow_le_mul_one_add_rpow hx r
  exact ⟨C, fun t ht => (h t ht).trans <| mul_le_of_le_one_right hC.le <|
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hr⟩

/-- For `z ∈ slitPlane` and any `s : ℂ`, `‖((t : ℂ) + z) ^ s‖` is bounded below by a positive
multiple of `(1 + t) ^ s.re` for all `t ≥ 0`. -/
theorem exists_pos_mul_one_add_rpow_le_norm_ofReal_add_cpow {z : ℂ} (hz : z ∈ slitPlane)
    (s : ℂ) :
    ∃ c, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c * (1 + t) ^ s.re ≤ ‖((t : ℂ) + z) ^ s‖ := by
  obtain ⟨U, hU, _, C, hC, hbound⟩ :=
    exists_mem_nhds_norm_ofReal_add_cpow_le_mul_one_add_rpow hz (-s)
  have hzU : z ∈ U := mem_of_mem_nhds hU
  refine ⟨C⁻¹, inv_pos.mpr hC, fun t ht => ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hne : ((t : ℂ) + z) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (slitPlane_ne_zero (ofReal_add_mem_slitPlane hz ht))]
    exact Complex.exp_ne_zero _
  -- Rewrite `C * ((1 + t) ^ s.re)⁻¹ = (C⁻¹ * (1 + t) ^ s.re)⁻¹` and invert.
  have h' : ‖((t : ℂ) + z) ^ s‖⁻¹ ≤ (C⁻¹ * (1 + t) ^ s.re)⁻¹ := by
    calc ‖((t : ℂ) + z) ^ s‖⁻¹
        ≤ C * (1 + t) ^ (-s).re := by
          simpa [Complex.cpow_neg, norm_inv] using hbound z hzU t ht
      _ = (C⁻¹ * (1 + t) ^ s.re)⁻¹ := by
          rw [Complex.neg_re, Real.rpow_neg h1t.le, mul_inv_rev, inv_inv, mul_comm]
  exact (inv_le_inv₀ (norm_pos_iff.mpr hne) (by positivity)).mp h'

/-- On a vertical strip, the principal power of a nonzero base grows at most exponentially in the
imaginary part of the exponent: `‖u ^ (x + i T)‖ ≤ C exp (|arg u| |T|)` for `x ∈ [A, B]`. -/
theorem exists_norm_cpow_strip_le {u : ℂ} (hu : u ≠ 0) (A B : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Set.Icc A B, ∀ T : ℝ,
      ‖u ^ ((x : ℂ) + T * I)‖ ≤ C * Real.exp (|arg u| * |T|) := by
  refine ⟨max (‖u‖ ^ A) (‖u‖ ^ B), fun x hx T ↦ ?_⟩
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [norm_cpow_of_ne_zero hu]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  · rcases le_total 1 ‖u‖ with h | h
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le h hx.2)
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hpos h hx.1)
  · rw [← abs_mul]
    exact neg_le_abs _

/-- For `x ∈ slitPlane ∪ {0}` and any complex exponent `s`, the principal power `(t + x) ^ s` is
continuous in the real variable `t > 0`. -/
theorem continuousOn_ofReal_add_cpow {x : ℂ} (hx : x ∈ slitPlane ∪ {0}) (s : ℂ) :
    ContinuousOn (fun t : ℝ => ((t : ℂ) + x) ^ s) (Set.Ioi 0) := fun _ ht =>
  ((Complex.continuous_ofReal.add continuous_const).continuousAt.cpow continuousAt_const
    (ofReal_add_mem_slitPlane_of_mem_union hx ht)).continuousWithinAt

/-- For `x ∈ slitPlane` and any complex exponent `s`, the principal power `(t + x) ^ s` is
continuous in the real variable `t ≥ 0`. -/
theorem continuousOn_ofReal_add_cpow_Ici {x : ℂ} (hx : x ∈ slitPlane) (s : ℂ) :
    ContinuousOn (fun t : ℝ => ((t : ℂ) + x) ^ s) (Set.Ici 0) := fun _ ht =>
  ((Complex.continuous_ofReal.add continuous_const).continuousAt.cpow continuousAt_const
    (ofReal_add_mem_slitPlane hx ht)).continuousWithinAt

/-- For any `x` and a complex exponent `s` with `0 < s.re`, the principal power `(t + x) ^ s` is
continuous in the real variable `t`. -/
theorem continuous_ofReal_add_cpow_of_re_pos {x : ℂ} {s : ℂ} (hs : 0 < s.re) :
    Continuous (fun t : ℝ => ((t : ℂ) + x) ^ s) := by
  by_cases him : x.im = 0
  · -- `t + x` is the real number `t + x.re`, and real-base powers are continuous.
    have hx : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have h := (Complex.continuous_ofReal_cpow_const hs).comp
      (continuous_id.add (continuous_const (y := x.re)))
    convert h using 2 with t
    rw [hx]
    simp
  · refine continuous_iff_continuousAt.2 fun t => ?_
    exact ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + x)
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inr (by simpa using him)) hs) (by fun_prop)

/-- For `w` off the negative real axis and `p ≥ 0`, the principal powers combine:
`w⁻ʳ * pʳ = (p / w)ʳ`. -/
theorem one_div_cpow_mul_ofReal_rpow {w : ℂ} (hw : w.arg ≠ Real.pi) {p : ℝ} (hp : 0 ≤ p) (r : ℝ) :
    (1 / w ^ (r : ℂ)) * ((p ^ r : ℝ) : ℂ) = ((p : ℂ) / w) ^ (r : ℂ) := by
  rw [div_eq_mul_inv (p : ℂ) w, Complex.ofReal_mul_cpow hp, Complex.inv_cpow w (r : ℂ) hw,
    ← Complex.ofReal_cpow hp, one_div, mul_comm]

/-- For `a > 0` and `w` off the negative real axis, the principal powers combine:
`a ^ s * (a⁻¹ * w⁻¹) ^ s = w ^ (-s)`. -/
theorem ofReal_cpow_mul_inv_mul_inv_cpow {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w.arg ≠ Real.pi)
    (s : ℂ) : (a : ℂ) ^ s * ((a : ℂ)⁻¹ * w⁻¹) ^ s = w ^ (-s) := by
  have has : (a : ℂ) ^ s ≠ 0 := by simp [ha.ne']
  rw [mul_cpow (by simpa [← ofReal_inv, arg_ofReal_of_nonneg (inv_nonneg.2 ha.le)]
      using arg_mem_Ioc w⁻¹),
    inv_cpow_ofReal_nonneg ha.le, inv_cpow _ _ hw, cpow_neg]
  field_simp

/-- For `x > 0`, the complex powers `x ^ c` and `x⁻¹ ^ c` cancel. -/
theorem ofReal_cpow_mul_ofReal_inv_cpow {x : ℝ} (hx : 0 < x) (c : ℂ) :
    (x : ℂ) ^ c * ((x⁻¹ : ℝ) : ℂ) ^ c = 1 := by
  rw [← ofReal_mul_cpow hx.le]
  simp [hx.ne']

/-- Mean-value bound on `(y + 1) ^ (-w) - y ^ (-w)` along `(0, ∞)` when `-1 ≤ w.re`. -/
theorem norm_ofReal_add_one_cpow_neg_sub_le {w : ℂ} (hw : -1 ≤ w.re) {y : ℝ} (hy : 0 < y) :
    ‖((y : ℂ) + 1) ^ (-w) - (y : ℂ) ^ (-w)‖ ≤ ‖w‖ * y ^ (-w.re - 1) := by
  have hderiv : ∀ x ∈ Set.Ici y,
      HasDerivWithinAt (fun t : ℝ ↦ (t : ℂ) ^ (-w)) (-w * (x : ℂ) ^ (-w - 1)) (Set.Ici y) x :=
    fun x hx ↦ (((Complex.hasStrictDerivAt_cpow_const (c := -w)
      (Complex.ofReal_mem_slitPlane.mpr (hy.trans_le hx))).hasDerivAt).comp_ofReal).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ici y, ‖-w * (x : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * y ^ (-w.re - 1) := by
    intro x hx
    have hxpos : 0 < x := hy.trans_le hx
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxpos,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hy hx (by linarith)) (norm_nonneg w)
  have hmvt := (convex_Ici y).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (le_rfl : y ∈ Set.Ici y) (show y + 1 ∈ Set.Ici y by simp)
  simpa [Complex.ofReal_add, Complex.ofReal_one] using hmvt

/-- For `1 ≤ x` and `z.re ≤ 1`, the norm of `(x + 1) ^ z - x ^ z` is at most
`3 * x ^ z.re`. The constant is independent of the imaginary part of `z`. -/
theorem norm_ofReal_add_one_cpow_sub_le_three_mul {x : ℝ} (hx : 1 ≤ x) {z : ℂ}
    (hz : z.re ≤ 1) :
    ‖((x : ℂ) + 1) ^ z - (x : ℂ) ^ z‖ ≤ 3 * x ^ z.re := by
  have hx₀ := zero_lt_one.trans_le hx
  refine (norm_sub_le ..).trans ?_
  rw [← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < x + 1),
    Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
  have he := (Real.add_rpow_le_max_two_rpow_mul z.re zero_le_one hx).trans
    (mul_le_mul_of_nonneg_right (max_le one_le_two
      ((Real.rpow_le_rpow_of_exponent_le one_le_two hz).trans_eq (Real.rpow_one 2)))
      (by positivity))
  linarith

/-- For any `k : ℕ` and `0 ≤ z.re`, the principal power `(k : ℂ) ^ (-z)` has norm at most `1`. -/
theorem norm_natCast_cpow_neg_le_one {z : ℂ} (hz : 0 ≤ z.re) (k : ℕ) :
    ‖(k : ℂ) ^ (-z)‖ ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · simp [Complex.zero_cpow (neg_ne_zero.mpr hz0)]
  · rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)),
      Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Nat.pos_of_ne_zero hk) (by linarith)

/-- For `1 ≤ k` and `0 ≤ z.re`, `‖(k + 1) ^ (-z) - k ^ (-z)‖ ≤ ‖z‖`. -/
theorem norm_natCast_add_one_cpow_neg_sub_le_norm {z : ℂ} (hz : 0 ≤ z.re) {k : ℕ}
    (hk : 1 ≤ k) : ‖((k + 1 : ℕ) : ℂ) ^ (-z) - (k : ℂ) ^ (-z)‖ ≤ ‖z‖ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := norm_ofReal_add_one_cpow_neg_sub_le (w := z) (by linarith) (zero_lt_one.trans_le hk1)
  simpa only [Nat.cast_add, Nat.cast_one, Complex.ofReal_natCast] using
    h.trans (mul_le_of_le_one_right (norm_nonneg z)
      (Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)))

/-- Mean-value bound on the second forward difference
`((k + 2) ^ (-z) - (k + 1) ^ (-z)) - ((k + 1) ^ (-z) - k ^ (-z))` for `1 ≤ k` and `0 ≤ z.re`. -/
theorem norm_natCast_add_two_cpow_neg_sub_sub_le {z : ℂ} (hz : 0 ≤ z.re) {k : ℕ}
    (hk : 1 ≤ k) :
    ‖(((k + 2 : ℕ) : ℂ) ^ (-z) - ((k + 1 : ℕ) : ℂ) ^ (-z)) -
        (((k + 1 : ℕ) : ℂ) ^ (-z) - (k : ℂ) ^ (-z))‖ ≤
      ‖z‖ * ‖z + 1‖ / (k : ℝ) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hk1
  let g : ℝ → ℂ := fun y ↦ ((y : ℂ) + 1) ^ (-z) - (y : ℂ) ^ (-z)
  have hderiv : ∀ x ∈ Set.Ici (k : ℝ),
      HasDerivWithinAt g
        (-z * (((x : ℂ) + 1) ^ (-(z + 1)) - (x : ℂ) ^ (-(z + 1)))) (Set.Ici (k : ℝ)) x := by
    intro x (hx : (k : ℝ) ≤ x)
    have hxpos : 0 < x := hkpos.trans_le hx
    have hslit1 : ((x : ℂ) + 1) ∈ Complex.slitPlane := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_mem_slitPlane.mpr (by linarith)
    have h1 : HasDerivAt (fun w : ℂ ↦ (w + 1) ^ (-z))
        (-z * ((x : ℂ) + 1) ^ (-(z + 1))) (x : ℂ) :=
      (((hasDerivAt_id' (x : ℂ)).add_const (1 : ℂ)).cpow_const (c := -z) hslit1).congr_deriv
        (by ring_nf)
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ (-z))
        (-z * (x : ℂ) ^ (-(z + 1))) (x : ℂ) :=
      ((hasDerivAt_id' (x : ℂ)).cpow_const (c := -z)
        (Complex.ofReal_mem_slitPlane.mpr hxpos)).congr_deriv (by ring_nf)
    exact (((h1.comp_ofReal).sub (h2.comp_ofReal)).congr_deriv (by ring)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ici (k : ℝ),
      ‖-z * (((x : ℂ) + 1) ^ (-(z + 1)) - (x : ℂ) ^ (-(z + 1)))‖ ≤
        ‖z‖ * ‖z + 1‖ / (k : ℝ) ^ 2 := by
    intro x (hx : (k : ℝ) ≤ x)
    have hxpos : 0 < x := hkpos.trans_le hx
    have hdiff := norm_ofReal_add_one_cpow_neg_sub_le (w := z + 1)
      (by simp [Complex.add_re]; linarith) hxpos
    have hexp : x ^ (-(z + 1).re - 1) ≤ (k : ℝ) ^ (-2 : ℝ) := by
      calc x ^ (-(z + 1).re - 1)
          ≤ x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hk1.trans hx)
              (by simp [Complex.add_re]; linarith)
        _ ≤ (k : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hkpos hx (by norm_num)
    have hsq : (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hkpos.le, Real.rpow_natCast]
    rw [norm_mul, norm_neg, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hdiff.trans (by rw [← hsq]; exact mul_le_mul_of_nonneg_left hexp (norm_nonneg _)))
      (norm_nonneg z)
  have hmvt := (convex_Ici (k : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (le_rfl : (k : ℝ) ∈ Set.Ici (k : ℝ)) (show (k : ℝ) + 1 ∈ Set.Ici (k : ℝ) by simp)
  simpa [g, add_assoc, one_add_one_eq_two] using hmvt

end TauCeti

namespace Complex

/-- Principal powers of `z²/2` split for `-π/2 < arg z ≤ π/2`, including at zero. -/
theorem sq_div_two_cpow {z : ℂ} (h₁ : -(Real.pi / 2) < arg z) (h₂ : arg z ≤ Real.pi / 2)
    (s : ℂ) : (z ^ 2 / 2) ^ s = z ^ (2 * s) * 2 ^ (-s) := by
  rw [cpow_ofNat_mul' (by linarith) (by linarith), cpow_neg, ← div_eq_mul_inv]
  simpa only [ofReal_ofNat] using TauCeti.div_ofReal_cpow zero_le_two (z ^ 2) s

/-- For a positive real scale `r`, multiplying `(rz)^s` by `r^{-2s}` gives `(z/r)^s`
with principal powers, even on the branch cut. -/
theorem ofReal_mul_cpow_mul_ofReal_cpow_neg_two_mul (z s : ℂ) {r : ℝ} (hr : 0 < r) :
    (r * z) ^ s * (r : ℂ) ^ (-(2 * s)) = (z / r) ^ s := by
  rw [ofReal_mul_cpow hr.le, TauCeti.div_ofReal_cpow hr.le, div_eq_mul_inv, ← cpow_neg,
    mul_right_comm, ← cpow_add _ _ (ofReal_ne_zero.2 hr.ne')]
  ring_nf

/-- Taking a principal natural root divides the argument by the index, including on the
negative real axis. For index zero both sides are zero. -/
@[simp] theorem arg_cpow_nat_inv (z : ℂ) (n : ℕ) :
    (z ^ ((n : ℂ)⁻¹)).arg = z.arg / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpos := lt_of_lt_of_le zero_lt_one h
  have hπ := le_mul_of_one_le_right Real.pi_pos.le h
  have hphase : z.arg * (n : ℝ)⁻¹ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [← div_eq_mul_inv, Set.mem_Ioc, lt_div_iff₀ hpos, div_le_iff₀ hpos, neg_mul]
    exact ⟨(neg_le_neg hπ).trans_lt (neg_pi_lt_arg z), (arg_le_pi z).trans hπ⟩
  simpa only [ofReal_inv, ofReal_natCast, div_eq_mul_inv] using
    TauCeti.arg_cpow_of_arg_mul_mem_Ioc hphase

/-- Cancellation of a principal power against a shifted power scaled by a nonnegative real:
`z^{−s} (z/r)^{s+t} = z^t/r^{s+t}`. At zero this holds when `t ≠ 0`. -/
theorem cpow_neg_mul_div_ofReal_cpow_add (s t z : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : z ≠ 0 ∨ t ≠ 0) :
    z ^ (-s) * (z / r) ^ (s + t) = z ^ t / (r : ℂ) ^ (s + t) := by
  by_cases hz : z = 0
  · subst z
    have ht := h.resolve_left (not_not.mpr rfl)
    by_cases hs : s = 0
    · simp [hs, zero_cpow ht]
    · simp [zero_cpow (neg_ne_zero.mpr hs), zero_cpow ht]
  rw [TauCeti.div_ofReal_cpow hr, cpow_add _ _ hz, cpow_neg]
  have hp : z ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hz)
  field_simp

/-- A real power of `normSq z = ‖z‖ ^ 2` is a real power of the norm:
`normSq z ^ σ = ‖z‖ ^ (2 σ)`. -/
theorem normSq_rpow (z : ℂ) (σ : ℝ) : normSq z ^ σ = ‖z‖ ^ (2 * σ) := by
  rw [normSq_eq_norm_sq, Real.rpow_mul (norm_nonneg z), Real.rpow_two]

/-- Multiplying a principal power of a nonzero base by the base raises the exponent by one:
`x * x ^ (s - 1) = x ^ s`. -/
theorem mul_cpow_sub_one {x : ℂ} (hx : x ≠ 0) (s : ℂ) : x * x ^ (s - 1) = x ^ s := by
  rw [cpow_sub _ _ hx, cpow_one, mul_div_cancel₀ _ hx]

/-- The weight of the substitution `x = a y^{1/p}`: the Jacobian factor `a p⁻¹ y^{1/p − 1}` times
the power `x^{α − 1}` is `(a^α / p) y^{α/p − 1}`.

Adapted from B. Braams, `lean-DLMF`, `DLMF/Gamma/Multidimensional/Liouville.lean`. -/
theorem ofReal_mul_cpow_mul_rpow_inv_sub_one {a p y : ℝ} (ha : a ≠ 0) (hy : 0 < y) (α : ℂ) :
    ((a * p⁻¹ * y ^ (p⁻¹ - 1) : ℝ) : ℂ) * ((a * y ^ p⁻¹ : ℝ) : ℂ) ^ (α - 1) =
      (a : ℂ) ^ α / p * (y : ℂ) ^ (α / p - 1) := by
  have ha₀ : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  have hy₀ : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  simp only [ofReal_mul, mul_ofReal_cpow _ (Real.rpow_nonneg hy.le _),
    ← cpow_mul_ofReal_nonneg hy.le]
  rw [ofReal_cpow hy.le]
  push_cast
  have hY : (y : ℂ) ^ ((p : ℂ)⁻¹ - 1 : ℂ) * (y : ℂ) ^ ((p : ℂ)⁻¹ * (α - 1)) =
      (y : ℂ) ^ (α / p - 1) := by
    rw [← cpow_add _ _ hy₀]
    ring_nf
  rw [← mul_cpow_sub_one ha₀ α, ← hY]
  ring

/-- For `t > 0` and every complex `w`, `t (t²)^w = t^{2w+1}`. -/
theorem ofReal_mul_ofReal_sq_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ w = (t : ℂ) ^ (2 * w + 1) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [sq, ofReal_mul, ofReal_mul_cpow ht.le, cpow_add _ _ ht0, cpow_one, two_mul,
    cpow_add _ _ ht0]
  ring

/-- An exponential based at a principal logarithm splits into a principal power and the
exponential of the remaining summand. -/
theorem exp_log_add_mul {z : ℂ} (hz : z ≠ 0) (w e : ℂ) :
    exp ((log z + w) * e) = z ^ e * exp (w * e) := by
  rw [add_mul, exp_add, cpow_def_of_ne_zero hz]

/-- The principal power of `I` is `I ^ s = exp (s π i / 2)`, since `log I = π i / 2`. -/
theorem I_cpow (s : ℂ) : I ^ s = exp (s * Real.pi * I / 2) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I]
  ring_nf

/-- The principal power of `-I` is `(-I) ^ s = exp (-(s π i / 2))`, since `log (-I) = -π i / 2`. -/
theorem neg_I_cpow (s : ℂ) : (-I) ^ s = exp (-(s * Real.pi * I / 2)) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I]
  ring_nf

/-- The product of two principal powers `w ^ (-1/2)` is `w⁻¹`, including at `w = 0`. -/
theorem cpow_neg_half_mul_self (w : ℂ) : w ^ (-(1 / 2) : ℂ) * w ^ (-(1 / 2) : ℂ) = w⁻¹ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [← cpow_add _ _ hw]
    norm_num [cpow_neg_one]

/-- For `x ≥ 0`, `x ^ (-1 / 2) = (√x)⁻¹` as complex numbers. -/
theorem ofReal_cpow_neg_one_half {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (-1 / 2 : ℂ) = ((√x : ℝ) : ℂ)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← ofReal_inv, ← Real.rpow_neg hx, ofReal_cpow hx]
  norm_num

/-- Multiplying the principal power `w ^ (-1/2)` by `w` gives `w ^ (1/2)`, including at
`w = 0`. -/
theorem cpow_neg_half_mul_eq_cpow_half (w : ℂ) : w ^ (-(1 / 2) : ℂ) * w = w ^ (1 / 2 : ℂ) := by
  rw [← TauCeti.cpow_add_one' (by norm_num)]
  norm_num

/-- The product of two principal square roots `w ^ (1/2)` is `w`, including at `w = 0`. -/
theorem cpow_half_mul_self (w : ℂ) : w ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ) = w := by
  rw [← sq, one_div, cpow_ofNat_inv_pow]

/-- For any complex `x` and real `s > 0`, `(t + x) ^ (-s)` tends to `0` as the real number `t`
tends to `∞`. -/
theorem tendsto_ofReal_add_cpow_neg (x : ℂ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ => ((t : ℂ) + x) ^ (-(s : ℂ))) atTop (𝓝 0) := by
  -- `‖t + x‖ ≥ t - ‖x‖` by the triangle inequality.
  have hnorm : Tendsto (fun t : ℝ => ‖(t : ℂ) + x‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-‖x‖) tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h := norm_add_le ((t : ℂ) + x) (-x)
    rw [add_neg_cancel_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht] at h
    simp only [id]
    linarith
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [← Complex.ofReal_neg, Complex.norm_cpow_real]
  exact (tendsto_rpow_neg_atTop hs).comp hnorm

/-- For `0 < re y`, `N ^ (-y)` tends to `0` along the natural numbers. -/
theorem tendsto_natCast_cpow_neg_atTop {y : ℂ} (hy : 0 < y.re) :
    Tendsto (fun N : ℕ => (N : ℂ) ^ (-y)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [norm_natCast_cpow_of_pos hN, neg_re, Function.comp_apply]

/-- For a fixed shift `i` and any complex `s`, `((n - i) / n) ^ s` tends to `1` along the natural
numbers `n`. -/
theorem tendsto_natCast_sub_div_natCast_cpow (s : ℂ) (i : ℕ) :
    Tendsto (fun n : ℕ => (((n - i : ℕ) : ℂ) / n) ^ s) atTop (𝓝 1) := by
  have hq : Tendsto (fun n : ℕ => ((n - i : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).const_sub (1 : ℝ)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop i, eventually_ne_atTop 0] with n hi hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [Nat.cast_sub hi]
    field_simp
  simpa using hq.ofReal.cpow (tendsto_const_nhds (x := s)) (by simp)

/-- A complex power with exponent of positive real part tends to zero at the origin. -/
theorem tendsto_cpow_nhds_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun z : ℂ => z ^ s) (𝓝 0) (𝓝 0) := by
  simpa [zero_cpow (ne_zero_of_re_pos hs)] using
    (continuousAt_cpow_const_of_re_pos (z := 0) (by simp) hs).tendsto

/-- For `0 < re s`, `x ^ s` tends to `0` as the real number `x` tends to `0`. -/
theorem tendsto_ofReal_cpow_nhds_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ s) (𝓝 0) (𝓝 0) :=
  (tendsto_cpow_nhds_zero hs).comp (by simpa using (continuous_ofReal.tendsto 0))

/-- The function `t ↦ -2 (t + x)^(1/2) (t + y)⁻¹` is continuous at `0`, even when
`x = 0` (as `re (1/2) > 0`). -/
theorem continuousAt_neg_two_cpow_half_mul_inv {x y : ℂ} (hy : y ≠ 0) :
    ContinuousAt
      (fun t : ℝ => -2 * ((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y)⁻¹) 0 := by
  have hc2 : ContinuousAt (fun t : ℝ => ((t : ℂ) + y)⁻¹) 0 :=
    (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + y).continuousAt.inv₀
      (by rwa [ofReal_zero, zero_add])
  exact (continuousAt_const.mul
    (TauCeti.continuous_ofReal_add_cpow_of_re_pos (by norm_num)).continuousAt).mul hc2

/-- The derivative of `t ↦ -2 (t + x)^(1/2) (t + y)⁻¹` on `(0, ∞)`:
`(t + x)^(-1/2) (t + y)⁻¹ - 2 (y - x) (t + x)^(-1/2) (t + y)^(-1/2) (t + y)^(-1/2) (t + y)⁻¹`.
For the Carlson integrals this is the `R_C(x, y)` integrand minus `2 (y - x)` times the
`R_D(x, y, y)` integrand. -/
theorem hasDerivAt_neg_two_cpow_half_mul_inv {x y : ℂ}
    (hx : x ∈ slitPlane ∪ {0}) (hy : y ∈ slitPlane ∪ {0}) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -2 * ((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y)⁻¹)
      (((t : ℂ) + x) ^ (-(1 / 2) : ℂ) * ((t : ℂ) + y)⁻¹ -
        2 * (y - x) * (((t : ℂ) + x) ^ (-(1 / 2) : ℂ) * ((t : ℂ) + y) ^ (-(1 / 2) : ℂ) *
          ((t : ℂ) + y) ^ (-(1 / 2) : ℂ) * ((t : ℂ) + y)⁻¹)) t := by
  intro t ht
  have htx : (t : ℂ) + x ∈ slitPlane := TauCeti.ofReal_add_mem_slitPlane_of_mem_union hx ht
  have hty : (t : ℂ) + y ∈ slitPlane := TauCeti.ofReal_add_mem_slitPlane_of_mem_union hy ht
  have hty_ne : (t : ℂ) + y ≠ 0 := slitPlane_ne_zero hty
  have hd1 : HasDerivAt (fun s : ℝ => ((s : ℂ) + x) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * ((t : ℂ) + x) ^ ((1 / 2 : ℂ) - 1) * 1) t := by
    simpa using (((hasDerivAt_id (t : ℂ)).add_const x).cpow_const (c := (1 / 2 : ℂ))
      htx).comp_ofReal
  have hd2 : HasDerivAt (fun s : ℝ => ((s : ℂ) + y)⁻¹) (-(((t : ℂ) + y) ^ 2)⁻¹) t := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id (t : ℂ)).add_const y).inv hty_ne).comp_ofReal
  refine ((hd1.const_mul (-2 : ℂ)).fun_mul hd2).congr_deriv ?_
  simp only [mul_one]
  have hpow1 : ((t : ℂ) + x) ^ ((1 / 2 : ℂ) - 1) = ((t : ℂ) + x) ^ (-(1 / 2) : ℂ) := by norm_num
  have hpow2 := (cpow_neg_half_mul_eq_cpow_half ((t : ℂ) + x)).symm
  rw [hpow1, hpow2]
  set u : ℂ := ((t : ℂ) + x) ^ (-(1 / 2) : ℂ)
  set v : ℂ := (t : ℂ) + y
  have hv : v ^ (-(1 / 2) : ℂ) * v ^ (-(1 / 2) : ℂ) = v⁻¹ := cpow_neg_half_mul_self _
  have hv_inv : v * v⁻¹ = 1 := mul_inv_cancel₀ hty_ne
  have hv2 : (v ^ 2)⁻¹ = v⁻¹ * v⁻¹ := by rw [sq, mul_inv]
  have htx_eq : (t : ℂ) + x = v - (y - x) := by simp [v]; ring
  rw [hv2, htx_eq, mul_assoc u, hv]
  linear_combination (2 * u * v⁻¹) * hv_inv

/-- The function `t ↦ -2 (t + x)^(1/2) (t + y)⁻¹` tends to `0` as `t → ∞`. -/
theorem tendsto_neg_two_cpow_half_mul_inv_atTop {x y : ℂ} :
    Tendsto (fun t : ℝ => -2 * ((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y)⁻¹) atTop (𝓝 0) := by
  have h0 : Tendsto
      (fun t : ℝ => 2 * (1 + ‖x‖) ^ (1 / 2 : ℝ) * 4 * (1 + t) ^ (-(1 / 2) : ℝ))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul
      (2 * (1 + ‖x‖) ^ (1 / 2 : ℝ) * 4)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (max 1 (2 * ‖y‖))] with t ht'
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht'
  have hty : 2 * ‖y‖ ≤ t := (le_max_right _ _).trans ht'
  have ht : 0 ≤ t := by linarith
  have h1t : 0 < 1 + t := by linarith
  -- Far out, `‖t + y‖ ≥ t - ‖y‖ ≥ t / 2 ≥ (1 + t) / 4`.
  have hCy : ‖((t : ℂ) + y)⁻¹‖ ≤ 4 * (1 + t)⁻¹ := by
    have hlow : (1 + t) / 4 ≤ ‖(t : ℂ) + y‖ := by
      have h := norm_add_le ((t : ℂ) + y) (-y)
      rw [add_neg_cancel_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht] at h
      linarith
    rw [norm_inv]
    calc ‖(t : ℂ) + y‖⁻¹ ≤ ((1 + t) / 4)⁻¹ := inv_anti₀ (by positivity) hlow
      _ = 4 * (1 + t)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have htx_le : ‖(t : ℂ) + x‖ ≤ (1 + ‖x‖) * (1 + t) := by
    calc ‖(t : ℂ) + x‖ ≤ ‖(t : ℂ)‖ + ‖x‖ := norm_add_le _ _
      _ = t + ‖x‖ := by rw [norm_real, Real.norm_of_nonneg ht]
      _ ≤ (1 + ‖x‖) * (1 + t) := by nlinarith [norm_nonneg x]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hcpow_le : ‖((t : ℂ) + x) ^ (1 / 2 : ℂ)‖ ≤
      (1 + ‖x‖) ^ (1 / 2 : ℝ) * (1 + t) ^ (1 / 2 : ℝ) := by
    rw [hhalf, norm_cpow_real, ← Real.mul_rpow (by positivity) h1t.le]
    exact Real.rpow_le_rpow (norm_nonneg _) htx_le (by norm_num)
  have hrpow : (1 + t) ^ (1 / 2 : ℝ) * (1 + t)⁻¹ = (1 + t) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1t]; norm_num
  simp only [norm_mul, norm_neg, norm_ofNat]
  calc 2 * ‖((t : ℂ) + x) ^ (1 / 2 : ℂ)‖ * ‖((t : ℂ) + y)⁻¹‖
      ≤ 2 * ((1 + ‖x‖) ^ (1 / 2 : ℝ) * (1 + t) ^ (1 / 2 : ℝ)) * (4 * (1 + t)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcpow_le zero_le_two) hCy
          (norm_nonneg _) (by positivity)
    _ = 2 * (1 + ‖x‖) ^ (1 / 2 : ℝ) * 4 * ((1 + t) ^ (1 / 2 : ℝ) * (1 + t)⁻¹) := by ring
    _ = 2 * (1 + ‖x‖) ^ (1 / 2 : ℝ) * 4 * (1 + t) ^ (-(1 / 2) : ℝ) := by rw [hrpow]

/-- The principal power of a complex number `u` by a real exponent `r` has positive imaginary part
when `arg u * r` lies in `(0, π)`. -/
theorem im_cpow_ofReal_pos {u : ℂ} {r : ℝ} (h0 : 0 < arg u * r) (hπ : arg u * r < Real.pi) :
    0 < (u ^ (r : ℂ)).im := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at h0
  rw [cpow_ofReal_im]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _)
    (Real.sin_pos_of_pos_of_lt_pi h0 hπ)

/-- The principal power of a complex number by a real exponent `r` is real when `arg u * r` is `0`
or `π`. -/
theorem im_cpow_ofReal_eq_zero {u : ℂ} {r : ℝ} (h : arg u * r = 0 ∨ arg u * r = Real.pi) :
    (u ^ (r : ℂ)).im = 0 := by
  rw [cpow_ofReal_im]
  rcases h with h | h <;> rw [h] <;> simp

/-- The derivative of a shifted power times an exponential: where `z + c` lies in the slit plane,
`w ↦ (w + c) ^ b e^{k w}` has derivative `(b / (z + c) + k) (z + c) ^ b e^{k z}`. -/
theorem hasDerivAt_add_cpow_mul_exp_mul (b c k : ℂ) {z : ℂ} (hz : z + c ∈ slitPlane) :
    HasDerivAt (fun w => (w + c) ^ b * cexp (k * w))
      ((b / (z + c) + k) * ((z + c) ^ b * cexp (k * z))) z := by
  refine ((((hasDerivAt_id z).add_const c).cpow_const (c := b) hz).mul
    ((hasDerivAt_id z).const_mul k).cexp).congr_deriv ?_
  rw [id, cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one]
  field_simp

/-- For a positive real base `u` and `a ≤ s.re ≤ b`, the norm of `u ^ s` is bounded by the
sum of the norms of its powers at the real endpoints `a` and `b`. -/
theorem norm_ofReal_cpow_le_add_of_re_mem_Icc {u a b : ℝ} (hu : 0 < u) {s : ℂ}
    (hs : s.re ∈ Set.Icc a b) :
    ‖(u : ℂ) ^ s‖ ≤ ‖(u : ℂ) ^ (a : ℂ)‖ + ‖(u : ℂ) ^ (b : ℂ)‖ := by
  simp only [norm_cpow_eq_rpow_re_of_pos hu, ofReal_re]
  exact Real.rpow_le_rpow_add_rpow_of_mem_Icc hu hs

/-- For a real base `l ≥ 0` and `0 ≤ re z ≤ 1`, `‖l ^ z‖ ≤ max 1 l`. -/
theorem norm_ofReal_cpow_le_max_one {l : ℝ} (hl : 0 ≤ l) {z : ℂ} (hz : z.re ∈ Set.Icc 0 1) :
    ‖(l : ℂ) ^ z‖ ≤ max 1 l := by
  rcases hl.eq_or_lt with rfl | hl
  · by_cases hz0 : z = 0 <;> simp [hz0]
  rw [norm_cpow_eq_rpow_re_of_pos hl]
  simpa using TauCeti.rpow_mul_rpow_le_max zero_le_one hl.le hz

/-- For a real base `l ≥ 0` and `0 ≤ re z ≤ 1`, `‖l ^ (-z)‖ ≤ max 1 l⁻¹`. -/
theorem norm_ofReal_cpow_neg_le_max_one {l : ℝ} (hl : 0 ≤ l) {z : ℂ}
    (hz : z.re ∈ Set.Icc 0 1) : ‖(l : ℂ) ^ (-z)‖ ≤ max 1 l⁻¹ := by
  rw [cpow_neg, ← inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hl]; exact Real.pi_pos.ne),
    ← ofReal_inv]
  exact norm_ofReal_cpow_le_max_one (inv_nonneg.2 hl) hz

/-- For `0 ≤ x ≤ c` and `σ ≥ 0`, `‖x ^ σ‖ ≤ c ^ σ`. -/
theorem norm_ofReal_cpow_ofReal_le {x c σ : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hσ : 0 ≤ σ) :
    ‖(x : ℂ) ^ (σ : ℂ)‖ ≤ c ^ σ := by
  rw [← ofReal_cpow hx, Complex.norm_of_nonneg (Real.rpow_nonneg hx _)]
  exact Real.rpow_le_rpow hx hxc hσ

/-- For `0 ≤ x ≤ c < 1`, the weight `(1 - x) ^ μ` is bounded by `max 1 ((1 - c) ^ re μ)`. -/
theorem norm_one_sub_ofReal_cpow_le_max {x c : ℝ} (μ : ℂ) (hx₀ : 0 ≤ x) (hx : x ≤ c)
    (hc : c < 1) : ‖(1 - (x : ℂ)) ^ μ‖ ≤ max 1 ((1 - c) ^ μ.re) := by
  have h1 : 0 < 1 - x := by linarith
  rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring, norm_cpow_eq_rpow_re_of_pos h1]
  rcases le_or_gt 0 μ.re with h | h
  · exact (Real.rpow_le_one h1.le (by linarith) h).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) h.le).trans (le_max_right _ _)

/-- A real power of a positive real number grows at most exponentially in the exponent. -/
theorem norm_ofReal_cpow_le_exp {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ‖(a : ℂ) ^ w‖ ≤ Real.exp (|Real.log a| * ‖w‖) := by
  rw [norm_cpow_eq_rpow_re_of_pos ha, Real.rpow_def_of_pos ha]
  exact Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_re_le_norm w) (abs_nonneg _)

/-- For a fixed complex base `w`, the exponential `y ↦ w ^ f y` is analytic at `x` whenever `f` is
analytic at `x` and either `w ≠ 0` or `f x ≠ 0`. -/
theorem _root_.AnalyticAt.const_cpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} {w : ℂ} (hf : AnalyticAt ℂ f x) (h : w ≠ 0 ∨ f x ≠ 0) :
    AnalyticAt ℂ (fun y => w ^ f y) x := by
  rcases h with hw | hfx
  · exact ((differentiable_id.const_cpow (Or.inl hw)).analyticAt (f x)).comp hf
  · exact ((differentiableOn_id.const_cpow (Or.inr fun _ ht => ht)).analyticAt
      (isOpen_ne.mem_nhds hfx)).comp hf

/-- For any complex base `w` and complex exponent `s`,
`‖w ^ s‖ ≤ ‖w‖ ^ s.re * exp (|arg w| * |Im s|)`. The bound also holds at `w = 0`. -/
theorem norm_cpow_le_rpow_mul_exp_abs_arg_mul_abs_im (w s : ℂ) :
    ‖w ^ s‖ ≤ ‖w‖ ^ s.re * Real.exp (|w.arg| * |s.im|) := by
  refine (norm_cpow_le w s).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg]
  gcongr
  calc -(w.arg * s.im) ≤ |w.arg * s.im| := neg_le_abs _
    _ = |w.arg| * |s.im| := abs_mul _ _

/-- If `0 < r₀ ≤ ‖w‖ ≤ r₁` and `|arg w| ≤ α`, then
`‖w ^ s‖ ≤ max (r₀ ^ s.re) (r₁ ^ s.re) * exp (α * |Im s|)` for every `s : ℂ`. -/
theorem norm_cpow_le_max_rpow_mul_exp {w : ℂ} {r₀ r₁ α : ℝ} (hr₀ : 0 < r₀)
    (hw_lo : r₀ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ r₁) (hw_arg : |w.arg| ≤ α) (s : ℂ) :
    ‖w ^ s‖ ≤ max (r₀ ^ s.re) (r₁ ^ s.re) * Real.exp (α * |s.im|) := by
  refine (norm_cpow_le_rpow_mul_exp_abs_arg_mul_abs_im w s).trans ?_
  have hnorm : ‖w‖ ^ s.re ≤ max (r₀ ^ s.re) (r₁ ^ s.re) := by
    rcases le_or_gt 0 s.re with hσ | hσ
    · exact (Real.rpow_le_rpow (norm_nonneg w) hw_hi hσ).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr₀ hw_lo hσ.le).trans (le_max_left _ _)
  gcongr

/-- If `0 < r₀ ≤ ‖w‖ ≤ r₁` and `|arg w| ≤ α`, then for every `s : ℂ`,
`‖s * w ^ (s - 1)‖ ≤
  max |s.re| 1 * max (r₀ ^ (s.re - 1)) (r₁ ^ (s.re - 1)) * (1 + |s.im|) * exp (α * |s.im|)`. -/
theorem norm_mul_cpow_sub_one_le_max_rpow_mul_exp {w : ℂ} {r₀ r₁ α : ℝ} (hr₀ : 0 < r₀)
    (hw_lo : r₀ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ r₁) (hw_arg : |w.arg| ≤ α) (s : ℂ) :
    ‖s * w ^ (s - 1)‖ ≤
      max |s.re| 1 * max (r₀ ^ (s.re - 1)) (r₁ ^ (s.re - 1)) * (1 + |s.im|) *
        Real.exp (α * |s.im|) := by
  have hs_norm : ‖s‖ ≤ max |s.re| 1 * (1 + |s.im|) :=
    (norm_le_abs_re_add_abs_im s).trans <| by
      nlinarith [le_max_left |s.re| 1, le_max_right |s.re| 1, abs_nonneg s.im]
  have hw_pow : ‖w ^ (s - 1)‖ ≤
      max (r₀ ^ (s.re - 1)) (r₁ ^ (s.re - 1)) * Real.exp (α * |s.im|) := by
    simpa using norm_cpow_le_max_rpow_mul_exp hr₀ hw_lo hw_hi hw_arg (s - 1)
  rw [norm_mul]
  calc ‖s‖ * ‖w ^ (s - 1)‖
      ≤ (max |s.re| 1 * (1 + |s.im|)) *
          (max (r₀ ^ (s.re - 1)) (r₁ ^ (s.re - 1)) * Real.exp (α * |s.im|)) :=
        mul_le_mul hs_norm hw_pow (norm_nonneg _) (by positivity)
    _ = max |s.re| 1 * max (r₀ ^ (s.re - 1)) (r₁ ^ (s.re - 1)) * (1 + |s.im|) *
          Real.exp (α * |s.im|) := by ring

/-- If `0 < r₀ ≤ ‖w‖ ≤ r₁`, `|arg w| ≤ α'`, and `‖v‖ ≤ C * (1 + |y|) ^ R * exp (-α * |y|)`,
then `‖((σ + y * I) * w ^ (σ + y * I - 1)) • v‖` is bounded by
`(max |σ| 1 * max (r₀ ^ (σ - 1)) (r₁ ^ (σ - 1)) * C) *`
`((1 + |y|) ^ (R + 1) * exp (-((α - α') * |y|)))`. -/
theorem norm_cpow_deriv_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {σ y r₀ r₁ α' α C R : ℝ} {w : ℂ} {v : E} (hr₀ : 0 < r₀) (hw_lo : r₀ ≤ ‖w‖)
    (hw_hi : ‖w‖ ≤ r₁) (hw_arg : |w.arg| ≤ α')
    (hv : ‖v‖ ≤ C * (1 + |y|) ^ R * Real.exp (-α * |y|)) :
    ‖(((σ : ℂ) + y * I) * w ^ ((σ : ℂ) + y * I - 1)) • v‖ ≤
      (max |σ| 1 * max (r₀ ^ (σ - 1)) (r₁ ^ (σ - 1)) * C) *
        ((1 + |y|) ^ (R + 1) * Real.exp (-((α - α') * |y|))) := by
  have hmul : ‖((σ : ℂ) + y * I) * w ^ ((σ : ℂ) + y * I - 1)‖ ≤
      (max |σ| 1 * max (r₀ ^ (σ - 1)) (r₁ ^ (σ - 1))) * (1 + |y|) ^ (1 : ℝ) *
        Real.exp (α' * |y|) := by
    simpa only [add_re, ofReal_re, mul_I_re, neg_zero, add_zero, add_im, ofReal_im, mul_I_im,
      zero_add, Real.rpow_one, mul_assoc] using
      norm_mul_cpow_sub_one_le_max_rpow_mul_exp hr₀ hw_lo hw_hi hw_arg ((σ : ℂ) + y * I)
  have hdeg : (1 : ℝ) + R = R + 1 := add_comm 1 R
  have hrate : (α' + -α) * |y| = -((α - α') * |y|) := by ring
  rw [norm_smul]
  refine (TauCeti.mul_le_mul_one_add_abs_rpow_mul_exp (norm_nonneg _) (norm_nonneg _)
    hmul hv).trans_eq ?_
  rw [hdeg, hrate, mul_assoc]

/-- For a real base `b ≥ 1`, the principal power `b ^ z` is Lipschitz in the exponent on each
half-plane `re z ≤ M`, with constant `log b · b ^ M`:
`‖b ^ z - b ^ w‖ ≤ log b · b ^ M · ‖z - w‖` when `re z ≤ M` and `re w ≤ M`. -/
theorem norm_ofReal_cpow_sub_ofReal_cpow_le {b : ℝ} (hb : 1 ≤ b) {z w : ℂ} {M : ℝ}
    (hz : z.re ≤ M) (hw : w.re ≤ M) :
    ‖(b : ℂ) ^ z - (b : ℂ) ^ w‖ ≤ Real.log b * b ^ M * ‖z - w‖ := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℂ => (b : ℂ) ^ x)
    (s := {x : ℂ | x.re ≤ M}) (fun x _ => ((hasStrictDerivAt_const_cpow
      (Or.inl (ofReal_ne_zero.2 hb0.ne'))).hasDerivAt).hasDerivWithinAt) (fun x hx => ?_)
    (convex_halfSpace_re_le M) hw hz
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hb0, ← ofReal_log hb0.le, norm_real,
    Real.norm_of_nonneg (Real.log_nonneg hb), mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb hx) (Real.log_nonneg hb)

/-- For `1 ≤ a ≤ b`, a nonzero real `σ` and `re z ≤ σ`,
`‖(b ^ z - a ^ z) / z‖ ≤ (b ^ σ - a ^ σ) / σ`. Both sides are integrals of the power
derivative over `[a, b]`, so the bound does not degrade as `z → 0`, unlike bounding the two
endpoint powers separately. At `z = 0` the quotient is totalized to zero. -/
theorem norm_sub_cpow_div_le_sub_rpow_div {a b σ : ℝ} {z : ℂ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hσ : σ ≠ 0) (hz : z.re ≤ σ) :
    ‖((b : ℂ) ^ z - (a : ℂ) ^ z) / z‖ ≤ (b ^ σ - a ^ σ) / σ := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hI : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h ↦ ha₀.not_ge h.1
  have hσ' : σ - 1 ≠ -1 := fun h ↦ hσ (by linarith)
  have hreal : ∫ t in a..b, t ^ (σ - 1) = (b ^ σ - a ^ σ) / σ := by
    simpa only [sub_add_cancel] using integral_rpow (.inr ⟨hσ', hI⟩)
  rw [← hreal]
  rcases eq_or_ne z 0 with rfl | hz₀
  · rw [div_zero, norm_zero]
    exact intervalIntegral.integral_nonneg hab fun t ht ↦ Real.rpow_nonneg (ha₀.le.trans ht.1) _
  have hcomp : ‖∫ t in a..b, (t : ℂ) ^ (z - 1)‖ ≤ ∫ t in a..b, t ^ (σ - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall ?_)
      (intervalIntegral.intervalIntegrable_rpow (.inr hI))
    intro t ht
    have ht₁ := ha.trans ht.1.le
    rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le ht₁), sub_re, one_re]
    exact Real.rpow_le_rpow_of_exponent_le ht₁ (sub_le_sub_right hz _)
  have hz' : z - 1 ≠ -1 := fun h ↦ hz₀ (by linear_combination h)
  simpa only [integral_cpow (.inr ⟨hz', hI⟩), sub_add_cancel] using hcomp

/-- On the closed unit disk `‖z‖ ≤ 1` and for `0 ≤ t < 1`, the principal power `(1 - z * t) ^ s`
has norm at most `exp (π * |s.im|) * (2 ^ s.re + (1 - t) ^ s.re)` for any complex exponent `s`. -/
theorem norm_one_sub_mul_ofReal_cpow_le (s : ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    ‖(1 - z * (t : ℂ)) ^ s‖ ≤
      Real.exp (Real.pi * |s.im|) * (2 ^ s.re + (1 - t) ^ s.re) := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht₁
  have hzt_le : ‖z * (t : ℂ)‖ ≤ t := by
    rw [norm_mul, Complex.norm_of_nonneg ht₀]
    exact mul_le_of_le_one_left ht₀ hz
  have h_low : 1 - t ≤ ‖(1 : ℂ) - z * (t : ℂ)‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) (z * (t : ℂ)), norm_one (α := ℂ)]
  have h_high : ‖(1 : ℂ) - z * (t : ℂ)‖ ≤ 2 :=
    (norm_sub_le 1 (z * (t : ℂ))).trans (by rw [norm_one]; linarith)
  have hexp := inv_exp_arg_mul_le_exp_pi_mul_abs (1 - z * (t : ℂ)) s.im
  have hrpow : ‖(1 : ℂ) - z * (t : ℂ)‖ ^ s.re ≤ 2 ^ s.re + (1 - t) ^ s.re := by
    rcases le_total 0 s.re with hre | hre
    · exact (Real.rpow_le_rpow (norm_nonneg _) h_high hre).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg h1t_pos.le _))
    · exact (Real.rpow_le_rpow_of_nonpos h1t_pos h_low hre).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg zero_le_two _))
  calc ‖(1 - z * (t : ℂ)) ^ s‖
      ≤ ‖(1 : ℂ) - z * (t : ℂ)‖ ^ s.re *
          (Real.exp (arg (1 - z * (t : ℂ)) * s.im))⁻¹ := by
        rw [← div_eq_mul_inv]; exact norm_cpow_le _ _
    _ ≤ (2 ^ s.re + (1 - t) ^ s.re) * Real.exp (Real.pi * |s.im|) :=
        mul_le_mul hrpow hexp (inv_nonneg.mpr (Real.exp_pos _).le)
          (add_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg h1t_pos.le _))
    _ = Real.exp (Real.pi * |s.im|) * (2 ^ s.re + (1 - t) ^ s.re) := mul_comm _ _

/-- Raising the reciprocal `(z ^ (1 / 2))⁻¹` of the principal half-power to any complex exponent `w`
gives `z ^ (-w / 2)` for all `z, w : ℂ`. -/
theorem inv_cpow_half_cpow (z w : ℂ) : (z ^ (1 / 2 : ℂ))⁻¹ ^ w = z ^ (-w / 2) := by
  have him : (log z * -(1 / 2 : ℂ)).im = -arg z / 2 := by simp [div_eq_mul_inv, log_im]
  rw [← cpow_neg, ← cpow_mul _ (by rw [him]; linarith [arg_le_pi z, Real.pi_pos])
    (by rw [him]; linarith [neg_pi_lt_arg z, Real.pi_pos])]
  congr 1
  ring

/-- Rescaling `(1 - z * t) ^ s = (1 - t) ^ s * (1 + (t / (1 - t)) * (1 - z)) ^ s` for `t < 1`. -/
theorem one_sub_mul_cpow_eq_one_sub_cpow_mul {z s : ℂ} {t : ℝ} (ht1 : t < 1) :
    (1 - z * (t : ℂ)) ^ s =
      (1 - (t : ℂ)) ^ s * (1 + ((t / (1 - t) : ℝ) : ℂ) * (1 - z)) ^ s := by
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have h1t_ne : (1 - (t : ℂ)) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht1.ne')
  have hfact : 1 - z * (t : ℂ) = ((1 - t : ℝ) : ℂ) * (1 + ((t / (1 - t) : ℝ) : ℂ) * (1 - z)) := by
    push_cast
    field_simp [h1t_ne]
    ring
  rw [hfact, Complex.ofReal_mul_cpow h1t.le, ofReal_sub, ofReal_one]

/-- Power-splitting for `t / (1 - t)` on `(0, 1)`:
`t ^ u * (1 - t) ^ v * ((t / (1 - t)) * w) ^ s = t ^ (u + s) * (1 - t) ^ (v - s) * w ^ s`. -/
theorem mul_cpow_one_sub_cpow_mul_div_cpow {u v s w : ℂ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    (t : ℂ) ^ u * (1 - (t : ℂ)) ^ v * (((t / (1 - t) : ℝ) : ℂ) * w) ^ s =
      (t : ℂ) ^ (u + s) * (1 - (t : ℂ)) ^ (v - s) * w ^ s := by
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
  have h1t_ne : (1 - (t : ℂ)) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht1.ne')
  have hq_pow : ((t / (1 - t) : ℝ) : ℂ) ^ s = (t : ℂ) ^ s * (1 - (t : ℂ)) ^ (-s) := by
    rw [ofReal_div, div_cpow_ofReal_nonneg ht0.le h1t.le, div_eq_mul_inv, ← cpow_neg]
    simp
  have hpow_t : (t : ℂ) ^ u * (t : ℂ) ^ s = (t : ℂ) ^ (u + s) :=
    (cpow_add u s ht_ne).symm
  have hpow_1t : (1 - (t : ℂ)) ^ v * (1 - (t : ℂ)) ^ (-s) = (1 - (t : ℂ)) ^ (v - s) := by
    rw [← cpow_add _ _ h1t_ne, ← sub_eq_add_neg]
  rw [Complex.ofReal_mul_cpow (div_pos ht0 h1t).le, hq_pow, ← hpow_t, ← hpow_1t]
  ring

/-- For any complex base `w` and exponent `d`, `‖w ^ d‖ ≤ ‖w‖ ^ d.re * exp (π * |d.im|)`. -/
theorem norm_cpow_le_mul_exp (w d : ℂ) :
    ‖w ^ d‖ ≤ ‖w‖ ^ d.re * Real.exp (Real.pi * |d.im|) := by
  refine (norm_cpow_le_rpow_mul_exp_abs_arg_mul_abs_im w d).trans ?_
  gcongr
  exact abs_arg_le_pi w

/-- Sector-sensitive vertical-line bound for a principal complex power: for `w ≠ 0`,
`|Real.log ‖w‖| ≤ M`, `|w.arg| ≤ θ`, and `|σ| ≤ R`,
`‖w ^ ((σ : ℂ) + y * I)‖ ≤ Real.exp (R * M + θ * |y|)`. -/
theorem norm_cpow_add_mul_I_le {w : ℂ} (hw : w ≠ 0) {R M θ : ℝ}
    (hM : |Real.log ‖w‖| ≤ M) (hθ : |w.arg| ≤ θ) {σ y : ℝ} (hσ : |σ| ≤ R) :
    ‖w ^ ((σ : ℂ) + y * I)‖ ≤ Real.exp (R * M + θ * |y|) := by
  have hre : ((σ : ℂ) + y * I).re = σ := by simp
  have him : ((σ : ℂ) + y * I).im = y := by simp
  rw [norm_cpow_of_ne_zero hw, hre, him, Real.rpow_def_of_pos (norm_pos_iff.2 hw), ← Real.exp_sub]
  refine Real.exp_le_exp.2 ?_
  have h1 : Real.log ‖w‖ * σ ≤ R * M :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul hM hσ (abs_nonneg _) ((abs_nonneg _).trans hM)).trans_eq (mul_comm M R)))
  have h2 : -(w.arg * y) ≤ θ * |y| :=
    (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hθ (abs_nonneg y)))
  linarith

/-- Uniform norm bound for `(-log w) ^ k * exp (-s * log w)` on an annulus `δ ≤ ‖w‖ ≤ B`
(`0 < δ`) with `‖s‖ ≤ S`. -/
theorem norm_neg_log_pow_mul_exp_neg_mul_log_le {s w : ℂ} {S δ B : ℝ} (hS : ‖s‖ ≤ S)
    (hδ0 : 0 < δ) (hw_lo : δ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ B) (k : ℕ) :
    ‖(-Complex.log w) ^ k * Complex.exp (-s * Complex.log w)‖ ≤
      (|Real.log δ| + Real.pi + B) ^ k * Real.exp (S * Real.pi) *
        (Real.exp (-S * Real.log δ) + B ^ S) := by
  have hS0 : 0 ≤ S := (norm_nonneg s).trans hS
  have hw0 : 0 < ‖w‖ := hδ0.trans_le hw_lo
  have hB0 : 0 < B := hw0.trans_le hw_hi
  have hne : w ≠ 0 := norm_pos_iff.mp hw0
  have hlog_norm : ‖Complex.log w‖ ≤ |Real.log δ| + Real.pi + B := by
    have h := norm_le_abs_re_add_abs_im (Complex.log w)
    rw [Complex.log_re, Complex.log_im] at h
    have h1 : -|Real.log δ| ≤ Real.log ‖w‖ :=
      (neg_abs_le (Real.log δ)).trans (Real.log_le_log hδ0 hw_lo)
    have h2 : Real.log ‖w‖ ≤ B :=
      (Real.log_le_log hw0 hw_hi).trans ((Real.log_le_sub_one_of_pos hB0).trans (by linarith))
    have habs : |Real.log ‖w‖| ≤ |Real.log δ| + B :=
      abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (Real.log δ)]⟩
    linarith [abs_arg_le_pi w]
  have hcpow : ‖w ^ (-s)‖ ≤ Real.exp (S * Real.pi) * (Real.exp (-S * Real.log δ) + B ^ S) := by
    have him : Real.exp (Real.pi * |(-s).im|) ≤ Real.exp (S * Real.pi) := by
      rw [Complex.neg_im, abs_neg, mul_comm Real.pi]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ((abs_im_le_norm s).trans hS) Real.pi_pos.le)
    have hrpow : ‖w‖ ^ (-s).re ≤ Real.exp (-S * Real.log δ) + B ^ S := by
      rw [Complex.neg_re]
      have hs_re : -S ≤ -s.re ∧ -s.re ≤ S :=
        abs_le.mp (by rw [abs_neg]; exact (abs_re_le_norm s).trans hS)
      rcases le_or_gt ‖w‖ 1 with hw1 | hw1
      · have h1 : ‖w‖ ^ (-s.re) ≤ ‖w‖ ^ (-S) :=
          Real.rpow_le_rpow_of_exponent_ge hw0 hw1 hs_re.1
        have h2 : ‖w‖ ^ (-S) ≤ δ ^ (-S) :=
          Real.rpow_le_rpow_of_nonpos hδ0 hw_lo (neg_nonpos.mpr hS0)
        rw [Real.rpow_def_of_pos hδ0, mul_comm (Real.log δ)] at h2
        linarith [Real.rpow_nonneg hB0.le S]
      · have h1 : ‖w‖ ^ (-s.re) ≤ ‖w‖ ^ S :=
          Real.rpow_le_rpow_of_exponent_le hw1.le hs_re.2
        have h2 : ‖w‖ ^ S ≤ B ^ S :=
          Real.rpow_le_rpow hw0.le hw_hi hS0
        linarith [Real.exp_pos (-S * Real.log δ)]
    exact (norm_cpow_le_mul_exp w (-s)).trans <|
      (mul_comm _ _).trans_le (mul_le_mul him hrpow (Real.rpow_nonneg hw0.le _) (Real.exp_pos _).le)
  rw [norm_mul, norm_pow, norm_neg, mul_comm (-s), ← Complex.cpow_def_of_ne_zero hne]
  calc ‖Complex.log w‖ ^ k * ‖w ^ (-s)‖
      ≤ (|Real.log δ| + Real.pi + B) ^ k *
          (Real.exp (S * Real.pi) * (Real.exp (-S * Real.log δ) + B ^ S)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlog_norm k) hcpow (norm_nonneg _)
          (by positivity)
    _ = (|Real.log δ| + Real.pi + B) ^ k * Real.exp (S * Real.pi) *
          (Real.exp (-S * Real.log δ) + B ^ S) := by ring

/-- For a nonzero base `w`, the norm of `w ^ b` is bounded uniformly for the exponent `b` in the
closed ball of radius `R` about `a₀`:
`‖w ^ b‖ ≤ e^{π (|Im a₀| + R)} (‖w‖^{Re a₀ − R} + ‖w‖^{Re a₀ + R})`. -/
theorem norm_cpow_le_of_mem_closedBall {w : ℂ} (hw : w ≠ 0) {a₀ b : ℂ} {R : ℝ}
    (hb : b ∈ Metric.closedBall a₀ R) :
    ‖w ^ b‖ ≤ Real.exp (Real.pi * (|a₀.im| + R)) * (‖w‖ ^ (a₀.re - R) + ‖w‖ ^ (a₀.re + R)) := by
  have hb' : ‖b - a₀‖ ≤ R := by
    have h := Metric.mem_closedBall.mp hb
    rwa [dist_eq_norm] at h
  have hre : |b.re - a₀.re| ≤ R := by simpa using (abs_re_le_norm (b - a₀)).trans hb'
  have him : |b.im| ≤ |a₀.im| + R := by
    have := (abs_im_le_norm (b - a₀)).trans hb'
    rw [sub_im] at this
    linarith [abs_sub_abs_le_abs_sub b.im a₀.im]
  have hpow : ‖w‖ ^ b.re ≤ ‖w‖ ^ (a₀.re - R) + ‖w‖ ^ (a₀.re + R) :=
    Real.rpow_le_rpow_add_rpow_of_mem_Icc (norm_pos_iff.mpr hw)
      ⟨by linarith [abs_le.mp hre], by linarith [abs_le.mp hre]⟩
  have hexp : Real.exp (Real.pi * |b.im|) ≤ Real.exp (Real.pi * (|a₀.im| + R)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him Real.pi_pos.le)
  calc ‖w ^ b‖ ≤ ‖w‖ ^ b.re * Real.exp (Real.pi * |b.im|) := norm_cpow_le_mul_exp w b
    _ ≤ (‖w‖ ^ (a₀.re - R) + ‖w‖ ^ (a₀.re + R)) * Real.exp (Real.pi * (|a₀.im| + R)) := by
        gcongr
    _ = _ := mul_comm _ _

/-- For `z` in the closed right half-plane (`0 ≤ z.re`) and any `d : ℂ`,
`‖(1 + z) ^ d‖ ≤ exp (π * |d.im|) * (1 + ‖z‖) ^ max 0 d.re`. -/
theorem norm_one_add_cpow_le {z : ℂ} (hz : 0 ≤ z.re) (d : ℂ) :
    ‖(1 + z) ^ d‖ ≤ Real.exp (Real.pi * |d.im|) * (1 + ‖z‖) ^ max 0 d.re := by
  have hrpow : ‖1 + z‖ ^ d.re ≤ (1 + ‖z‖) ^ max 0 d.re := by
    rcases le_or_gt d.re 0 with hd | hd
    · rw [max_eq_left hd, Real.rpow_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_norm_one_add hz) hd
    · rw [max_eq_right hd.le]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le 1 z).trans_eq (by simp)) hd.le
  exact (norm_cpow_le_mul_exp _ _).trans <|
    (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)

/-- Along any ray `1 + r * exp (θ * I)` avoiding the negative real axis (`|θ| < π`, `0 ≤ r`),
`‖(1 + r * exp (θ * I)) ^ d‖ ≤ exp (π * |d.im|) * (cos (θ / 2)) ^ min 0 d.re *
(1 + r) ^ max 0 d.re`. -/
theorem norm_one_add_ofReal_mul_exp_mul_I_cpow_le {θ r : ℝ} (hθ : |θ| < Real.pi)
    (hr : 0 ≤ r) (d : ℂ) :
    ‖(1 + (r : ℂ) * exp ((θ : ℂ) * I)) ^ d‖ ≤
      Real.exp (Real.pi * |d.im|) * (Real.cos (θ / 2)) ^ min 0 d.re *
        (1 + r) ^ max 0 d.re := by
  set w : ℂ := 1 + (r : ℂ) * exp ((θ : ℂ) * I)
  obtain ⟨hθ₁, hθ₂⟩ := abs_lt.mp hθ
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hw_lo : Real.cos (θ / 2) ≤ ‖w‖ :=
    (le_mul_of_one_le_left hc.le (by linarith)).trans
      (one_add_mul_cos_div_two_le_norm_one_add_ofReal_mul_exp_mul_I θ r)
  have hw_hi : ‖w‖ ≤ 1 + r :=
    (norm_one_add_ofReal_mul_exp_mul_I_le θ r).trans_eq (by rw [abs_of_nonneg hr])
  have hrpow : ‖w‖ ^ d.re ≤ (Real.cos (θ / 2)) ^ min 0 d.re * (1 + r) ^ max 0 d.re := by
    rcases le_or_gt d.re 0 with hd | hd
    · rw [min_eq_right hd, max_eq_left hd, Real.rpow_zero, mul_one]
      exact Real.rpow_le_rpow_of_nonpos hc hw_lo hd
    · rw [min_eq_left hd.le, max_eq_right hd.le, Real.rpow_zero, one_mul]
      exact Real.rpow_le_rpow (norm_nonneg _) hw_hi hd.le
  exact (norm_cpow_le_mul_exp w d).trans <|
    (mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le).trans_eq (by ring)

/-- For every complex number `w`, the principal square root `(-w) ^ (1 / 2 : ℂ)` equals either
`I * w ^ (1 / 2 : ℂ)` or `-(I * w ^ (1 / 2 : ℂ))`, since both sides square to `-w`. -/
theorem neg_cpow_half_eq_or_eq_neg (w : ℂ) :
    (-w) ^ (1 / 2 : ℂ) = I * w ^ (1 / 2 : ℂ) ∨
      (-w) ^ (1 / 2 : ℂ) = -(I * w ^ (1 / 2 : ℂ)) :=
  sq_eq_sq_iff_eq_or_eq_neg.mp <| by rw [mul_pow, I_sq]; simp [one_div]

/-- On the unit circle, `w ^ ((-k - 2) / 2)` is `w⁻¹` times the conjugate of `w ^ (k / 2)`. -/
theorem cpow_neg_sub_two_div_two_eq_inv_mul_conj_cpow {w : ℂ} (hw : ‖w‖ = 1) (k : ℤ) :
    w ^ (((-k - 2 : ℤ) : ℂ) / 2) = w⁻¹ * conj (w ^ ((k : ℂ) / 2)) := by
  have hw₀ := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
  have hn : ‖w ^ ((k : ℂ) / 2)‖ = 1 := by
    rw [norm_cpow_of_ne_zero hw₀, hw]
    simp
  have hexp : ((-k - 2 : ℤ) : ℂ) / 2 = -1 + -((k : ℂ) / 2) := by
    push_cast
    ring
  rw [hexp, cpow_add _ _ hw₀, cpow_neg_one, cpow_neg, inv_eq_conj hn]

/-- Reversing a finite sum of powers: for `z ≠ 0`,
`z^{a−n} ∑_{k<n} f(n − 1 − k) z^k = z^{a−1} ∑_{k<n} f(k) / z^k`. -/
theorem cpow_sub_natCast_mul_sum_mul_pow (a : ℂ) {z : ℂ} (hz : z ≠ 0) (n : ℕ) (f : ℕ → ℂ) :
    z ^ (a - n) * ∑ k ∈ Finset.range n, f (n - 1 - k) * z ^ k =
      z ^ (a - 1) * ∑ k ∈ Finset.range n, f k / z ^ k := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k < n := Finset.mem_range.mp hk
  -- The reflected index `n - 1 - k` and `k` add up to `n - 1`.
  have hidx : n - 1 - k + k = n - 1 := by omega
  have hpow : z ^ (a - n) * z ^ (n - 1 - k) * z ^ k = z ^ (a - 1) := by
    rw [mul_assoc, ← pow_add, hidx, ← cpow_natCast, ← cpow_add _ _ hz, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  -- The reflection `n - 1 - (n - 1 - k) = k` returns the original index.
  have hrefl : n - 1 - (n - 1 - k) = k := by omega
  rw [hrefl, ← hpow]
  field_simp

end Complex

namespace TauCeti

/-- Around any `w₀ ∈ slitPlane`, there is an open ball inside `slitPlane` on which
`w ^ (σ + i y)` and its `w`-derivative `(σ + i y) w ^ (σ + i y - 1)` satisfy uniform exponential
bounds in `|y|` with rate strictly below `Real.pi`. -/
theorem exists_ball_slitPlane_cpow_le {w₀ : ℂ} (hw₀ : w₀ ∈ slitPlane) (σ : ℝ) :
    ∃ ε > 0, ∃ θ < Real.pi, ∃ M > 0, ∀ w ∈ Metric.ball w₀ ε,
      w ∈ slitPlane ∧
        (∀ y : ℝ, ‖w ^ ((σ : ℂ) + y * I)‖ ≤ M * Real.exp (θ * |y|)) ∧
        (∀ y : ℝ, ‖((σ : ℂ) + y * I) * w ^ ((σ : ℂ) + y * I - 1)‖ ≤
          M * (1 + |y|) * Real.exp (θ * |y|)) := by
  obtain ⟨U, hU, r₀, r₁, θ, hr₀, hθ_lt, hU_bounds⟩ :=
    Complex.exists_mem_nhds_slitPlane_norm_and_arg_lt hw₀
      (Complex.abs_arg_lt_pi_of_mem_slitPlane hw₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  set M₀ : ℝ := max (r₀ ^ σ) (r₁ ^ σ)
  set M₁ : ℝ := max |σ| 1 * max (r₀ ^ (σ - 1)) (r₁ ^ (σ - 1))
  set M : ℝ := max M₀ M₁ + 1
  have hM₀_nonneg : 0 ≤ M₀ := le_max_of_le_left (Real.rpow_nonneg hr₀.le _)
  have hM : 0 < M := by
    have : 0 ≤ max M₀ M₁ := hM₀_nonneg.trans (le_max_left _ _)
    dsimp [M]; linarith
  have hre (y : ℝ) : ((σ : ℂ) + y * I).re = σ := by simp
  have him (y : ℝ) : ((σ : ℂ) + y * I).im = y := by simp
  refine ⟨ε, hε, θ, hθ_lt, M, hM, fun w hw ↦ ?_⟩
  obtain ⟨hws, hw_lo, hw_hi, hw_arg⟩ := hU_bounds w (hball hw)
  refine ⟨hws, fun y ↦ ?_, fun y ↦ ?_⟩
  · have h0 := Complex.norm_cpow_le_max_rpow_mul_exp hr₀ hw_lo hw_hi hw_arg ((σ : ℂ) + y * I)
    rw [hre, him] at h0
    exact h0.trans <| mul_le_mul_of_nonneg_right
      (by dsimp [M]; linarith [le_max_left M₀ M₁]) (Real.exp_pos _).le
  · have h1 := Complex.norm_mul_cpow_sub_one_le_max_rpow_mul_exp hr₀ hw_lo hw_hi hw_arg
      ((σ : ℂ) + y * I)
    rw [hre, him] at h1
    exact h1.trans <| by
      gcongr
      dsimp [M]; linarith [le_max_right M₀ M₁]

end TauCeti

/-- Derivative of the principal square root `w ↦ f w ^ (1 / 2 : ℂ)` at a point where `f x` lies
in `Complex.slitPlane`: the derivative is `f' / (2 * f x ^ (1 / 2 : ℂ))`. The variable ranges over
any nontrivially normed field `𝕜` over which `ℂ` is a normed algebra, such as `ℝ` or `ℂ`. -/
theorem HasDerivAt.cpow_half {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {f : 𝕜 → ℂ} {f' : ℂ} {x : 𝕜} (hf : HasDerivAt f f' x) (hx : f x ∈ Complex.slitPlane) :
    HasDerivAt (fun w : 𝕜 ↦ f w ^ (1 / 2 : ℂ)) (f' / (2 * f x ^ (1 / 2 : ℂ))) x := by
  have h := (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hx).hasDerivAt.comp x hf
  have hm : f x ^ ((1 / 2 : ℂ) - 1) * f x ^ (1 / 2 : ℂ) = 1 := by
    rw [← cpow_add _ _ (slitPlane_ne_zero hx)]
    norm_num
  have h0 : f x ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, slitPlane_ne_zero hx]
  exact h.congr_deriv (by rw [eq_inv_of_mul_eq_one_left hm]; field_simp [h0])

end
