/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.MeanInequalities.SchurTest
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.HolderEquality
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Measure.Haar.MultHaar.DilationInvariant

/-!
# Kernels homogeneous of degree `-1` on `(0, ∞)`

A kernel `K : ℝ → ℝ → ℝ≥0∞` is homogeneous of degree `-1` on `(0, ∞)²` when
`K (c x) (c y) = c⁻¹ K x y` for all `c, x, y > 0`; the Hardy kernel `y⁻¹ 1_{x ≤ y}`, the Hilbert
kernel `1 / (x + y)` and `1 / max x y` are examples. For such a kernel and an exponent `p`, the
constant `TauCeti.kernelConstant K p = ∫₀^∞ K(x, 1) x^(-1/p) dx` (possibly `∞`) governs the
operator `f ↦ ∫₀^∞ K(x, ·) f(x) dx` on `L^p(0, ∞)`:

* `TauCeti.kernelConstant_eq_lintegral_one_left`: the constant is also
  `∫₀^∞ K(1, y) y^(-1/q) dy` for the conjugate exponent `q`;
* `TauCeti.schurKernel`, `TauCeti.schurKernel_mul_mul`, `TauCeti.lintegral_schurKernel_row`,
  `TauCeti.lintegral_schurKernel_col`, `TauCeti.lintegral_rpow_lintegral_kernel_eq_multHaar`: the
  degree-`0` Schur kernel against `dt / t`, its constant row and column integrals, and the
  operator substitution;
* `TauCeti.lintegral_kernel_mul_rpow_neg_inv_eq`: the weighted column integral
  `∫₀^∞ K(x, y) y^(-1/q) dy` is `x^(-1/q) kernelConstant K p` for every `x > 0`;
* `TauCeti.lintegral_rpow_lintegral_kernel_le`: for `p ≥ 1`,
  `∫₀^∞ (∫₀^∞ K(x, y) f(x) dx)^p dy ≤ k^p ∫₀^∞ f^p` with `k = kernelConstant K p`;
* `TauCeti.lintegral_rpow_lintegral_kernel_transpose_le`: the same bound for the transposed
  operator on `L^q`, with the same constant `k`;
* `TauCeti.lintegral_lintegral_kernel_le`: the bilinear form,
  `∫₀^∞ ∫₀^∞ K(x, y) f(x) g(y) dx dy ≤ k ‖f‖_p ‖g‖_q`;
* `TauCeti.lintegral_rpow_lintegral_kernel_lt`: for `p > 1` and `0 < k < ∞`, the operator form is
  strict when `‖f‖_p` is finite and nonzero;
* `TauCeti.lintegral_rpow_lintegral_kernel_transpose_lt`: for `0 < k < ∞`, the transposed operator
  form is strict when `‖g‖_q` is finite and nonzero;
* `TauCeti.lintegral_lintegral_kernel_lt`: for `0 < k < ∞`, the bilinear form is strict when
  `‖f‖_p` and `‖g‖_q` are finite and nonzero.

These are Theorem 319 (a)–(c) of Hardy–Littlewood–Pólya, with the strictness stated in its last
sentence. There strictness is stated for a kernel positive on `(0, ∞)²`, whose constant is positive
(`TauCeti.kernelConstant_pos`); here `k ≠ 0` is enough, so kernels supported on part of `(0, ∞)²`,
such as the Hardy kernel, are included. For series, when the weighted sections
`x ↦ K(x, 1) x^(-1/p)` and `y ↦ K(1, y) y^(-1/q)` are decreasing on `(0, ∞)`:

* `TauCeti.tsum_kernel_mul_div_rpow_inv_le`: the weighted sums
  `∑ₘ K(m + 1, y) (y / (m + 1))^(1/p)` are at most `k` for every `y > 0`;
* `TauCeti.tsum_tsum_kernel_le`: the bilinear form for series,
  `∑ₘ ∑ₙ K(m + 1, n + 1) aₘ bₙ ≤ k ‖a‖_p ‖b‖_q` (Theorem 318 (a)). No measurability of `K` is
  assumed.

The constant is computed for the Hardy
kernel (`TauCeti.kernelConstant_hardy`, the constant `p / (p - 1)` of Hardy's inequality) and for
`1 / max x y` (`TauCeti.kernelConstant_max`, the constant `p + q` of Theorem 341).

Schur's test is also stated for the kernel `x ^ θ₀ y ^ θ₁ min(x⁻¹, y⁻¹) ^ (θ₀ + θ₁)`,
homogeneous of degree `0`, against `dt / t` in both variables
(`TauCeti.lintegral_lintegral_multHaar_rpow_mul_rpow_mul_min_inv_rpow_le`).

## Method

The three non-strict inequalities are Schur's test (`TauCeti.lintegral_rpow_lintegral_mul_le`) for
the multiplicative Haar measure `dt / t` (`TauCeti.multHaar`). The substitution `φ(x) = x^(1/p)
f(x)` turns `‖f‖_{L^p(dx)}` into `‖φ‖_{L^p(dx / x)}`, and the operator into the one with kernel
`y^(1/p) x^(1 - 1/p) K(x, y)` against `dx / x`. That kernel is homogeneous of degree `0`, so the
invariance of `dt / t` under dilations makes all its row integrals equal to `∫ K(t, 1) t^(1 - 1/p)
dt / t = k` and all its column integrals equal to `∫ K(1, s) s^(1/p) ds / s`, which is `k` again by
the invariance of `dt / t` under inversion. The bilinear form is Schur's test for bilinear forms
(`AEMeasurable.lintegral_lintegral_mul_mul_le_mul_eLpNorm_mul_eLpNorm`) for the same kernel.

For strictness of the operator form, write the kernel against `dt / t` as `L(y, x)` and the
substituted function as `φ`. For each `y`, Hölder's inequality for the measure `L(y, x) dx / x`, of
mass `k`, gives `(∫ L(y, x) φ(x) dx / x)^p ≤ k^(p - 1) ∫ L(y, x) φ(x)^p dx / x`, and by Tonelli the
right-hand side has integral `k^p ∫ φ^p`. Equality of the integrals forces equality for almost every
`y`, so (`TauCeti.rpow_lintegral_eq_measure_univ_rpow_mul_iff`) `φ` is almost everywhere constant on
the support of `L(y, ·)`. By homogeneity this support is `y S` for a fixed set `S` of positive
measure, so there are `s ≠ t` in `S` with `φ(y s) = φ(y t)` for almost every `y`: `φ` is invariant
under a dilation, and `∫ φ^p dt / t` is `0` or `∞`
(`TauCeti.lintegral_multHaar_eq_zero_or_eq_top_of_comp_mul_left_ae_eq`). For a positive kernel
`S = (0, ∞)` and this is the argument of Hardy–Littlewood–Pólya, p. 230. The strict bilinear form
follows by Hölder's inequality in `y`.

For series, homogeneity turns `∑ₘ K(m + 1, y) (y / (m + 1))^(1/p)` into a right-endpoint sum with
mesh `1 / y` of the integral defining `k`, which is at most the integral because the integrand
decreases (`AntitoneOn.tsum_ofReal_mul_le_setLIntegral_Ioi`); the same holds in the other variable
by transposition. The bilinear form is then Schur's test with weights for double series
(`ENNReal.tsum_tsum_mul_mul_le_of_tsum_le`) with the weights `((m + 1) / (n + 1))^(1/q)` and
`((n + 1) / (m + 1))^(1/p)`.

## References

* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 318, its proof and remark (1) after it, pp. 227–229; Theorem 319 and its proof,
  including strictness, pp. 229–230;
  Theorem 341, p. 254.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The constant `k = ∫₀^∞ K(x, 1) x^(-1/p) dx` of a kernel `K` on `(0, ∞)²`, homogeneous of
degree `-1`, for the exponent `p` (Hardy–Littlewood–Pólya, Theorems 318 and 319). It may be `∞`. -/
noncomputable def kernelConstant (K : ℝ → ℝ → ℝ≥0∞) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi 0, K x 1 * ENNReal.ofReal (x ^ (-p⁻¹))

/-- The defining formula of `TauCeti.kernelConstant`. -/
theorem kernelConstant_def (K : ℝ → ℝ → ℝ≥0∞) (p : ℝ) :
    kernelConstant K p = ∫⁻ x in Ioi 0, K x 1 * ENNReal.ofReal (x ^ (-p⁻¹)) := (rfl)

/-- The constant of a kernel as an integral against `dt / t`:
`kernelConstant K p = ∫ K(x, 1) x^(1 - 1/p) dx / x`. -/
theorem kernelConstant_eq_lintegral_multHaar (K : ℝ → ℝ → ℝ≥0∞) (p : ℝ) :
    kernelConstant K p = ∫⁻ x, K x 1 * ENNReal.ofReal (x ^ (1 - p⁻¹)) ∂multHaar := by
  rw [kernelConstant_def, lintegral_multHaar_eq_setLIntegral]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [mul_left_comm, ← Real.rpow_neg_one x, ← ENNReal.ofReal_rpow_add hx,
    show -1 + (1 - p⁻¹) = -p⁻¹ by ring]

variable {K : ℝ → ℝ → ℝ≥0∞}

/-- For a kernel homogeneous of degree `-1`, the constant computed in the second variable against
`dt / t`: `kernelConstant K p = ∫ K(1, y) y^(1/p) dy / y`. This is the substitution `y = 1 / x`,
under which `dt / t` is invariant. -/
theorem kernelConstant_eq_lintegral_multHaar_one_left
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) :
    kernelConstant K p = ∫⁻ y, K 1 y * ENNReal.ofReal (y ^ p⁻¹) ∂multHaar := by
  rw [kernelConstant_eq_lintegral_multHaar]
  conv_lhs => rw [← (MeasurePreserving.lintegral_comp_emb
    ⟨measurable_inv, map_multHaar_inv⟩ measurableEmbedding_inv)]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun y hy ↦ ?_)
  have h := hK y⁻¹ 1 y (inv_pos.2 hy) one_pos hy
  rw [mul_one, inv_mul_cancel₀ hy.ne', ENNReal.ofReal_inv_of_pos hy, inv_inv] at h
  dsimp only
  have hinv : ENNReal.ofReal (y ^ (1 - p⁻¹)) * ENNReal.ofReal (y ^ (-(1 - p⁻¹))) = 1 := by
    rw [← ENNReal.ofReal_rpow_add hy, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  rw [h, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le,
    ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow hy p⁻¹]
  calc _ = K 1 y * ENNReal.ofReal (y ^ p⁻¹) *
        (ENNReal.ofReal (y ^ (1 - p⁻¹)) * ENNReal.ofReal (y ^ (-(1 - p⁻¹)))) := by ring
    _ = _ := by rw [hinv, mul_one]

/-- **The second form of the constant** (Hardy–Littlewood–Pólya, remark (1) after Theorem 318):
for a kernel homogeneous of degree `-1` and conjugate exponents `p` and `q`,
`kernelConstant K p = ∫₀^∞ K(1, y) y^(-1/q) dy`. -/
theorem kernelConstant_eq_lintegral_one_left
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    kernelConstant K p = ∫⁻ y in Ioi 0, K 1 y * ENNReal.ofReal (y ^ (-q⁻¹)) := by
  rw [kernelConstant_eq_lintegral_multHaar_one_left hK, lintegral_multHaar_eq_setLIntegral]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [mul_left_comm, ← Real.rpow_neg_one y, ← ENNReal.ofReal_rpow_add hy, ← hpq.inv_sub_one,
    neg_add_eq_sub]

/-- The transposed kernel `(x, y) ↦ K(y, x)` has, for the conjugate exponent `q`, the same constant
as `K` for `p`. -/
theorem kernelConstant_transpose
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    kernelConstant (fun x y ↦ K y x) q = kernelConstant K p :=
  (kernelConstant_eq_lintegral_one_left hK hpq).symm

/-- The kernel `(y, x) ↦ y^(1/p) x^(1 - 1/p) K(x, y)` of Schur's test against `dt / t`: it is
homogeneous of degree `0` when `K` is homogeneous of degree `-1`. -/
noncomputable def schurKernel (K : ℝ → ℝ → ℝ≥0∞) (p y x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (y ^ p⁻¹) * ENNReal.ofReal (x ^ (1 - p⁻¹)) * K x y

/-- The defining formula of `TauCeti.schurKernel`. -/
theorem schurKernel_def (K : ℝ → ℝ → ℝ≥0∞) (p y x : ℝ) :
    schurKernel K p y x = ENNReal.ofReal (y ^ p⁻¹) * ENNReal.ofReal (x ^ (1 - p⁻¹)) * K x y :=
  (rfl)

/-- Joint measurability of `TauCeti.schurKernel` from joint measurability of `K`. -/
theorem measurable_uncurry_schurKernel (hKm : Measurable (Function.uncurry K)) (p : ℝ) :
    Measurable (Function.uncurry (schurKernel K p)) :=
  ((measurable_fst.pow_const _).ennreal_ofReal.mul (measurable_snd.pow_const _).ennreal_ofReal).mul
    (hKm.comp measurable_swap)

/-- `TauCeti.schurKernel` is homogeneous of degree `0` on `(0, ∞)²` when `K` is homogeneous of
degree `-1`. -/
theorem schurKernel_mul_mul
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    schurKernel K p (c * y) (c * x) = schurKernel K p y x := by
  have hc' : ENNReal.ofReal (c ^ p⁻¹) * ENNReal.ofReal (c ^ (1 - p⁻¹)) * (ENNReal.ofReal c)⁻¹ =
      1 := by
    rw [← ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow hc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  rw [schurKernel, schurKernel, hK c x y hc hx hy, Real.mul_rpow hc.le hy.le,
    Real.mul_rpow hc.le hx.le, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  calc _ = ENNReal.ofReal (c ^ p⁻¹) * ENNReal.ofReal (c ^ (1 - p⁻¹)) * (ENNReal.ofReal c)⁻¹ *
        (ENNReal.ofReal (y ^ p⁻¹) * ENNReal.ofReal (x ^ (1 - p⁻¹)) * K x y) := by ring
    _ = _ := by rw [hc', one_mul]

/-- The row integrals of `TauCeti.schurKernel K p` against `dt / t` all equal
`TauCeti.kernelConstant K p`. -/
theorem lintegral_schurKernel_row
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x, schurKernel K p y x ∂multHaar = kernelConstant K p := by
  rw [← (MeasurePreserving.lintegral_comp_emb ⟨measurable_const_mul y, map_multHaar_mul_left hy⟩
    (measurableEmbedding_mulLeft₀ hy.ne')), kernelConstant_eq_lintegral_multHaar]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun t ht ↦ ?_)
  have h := schurKernel_mul_mul hK p hy ht one_pos
  rw [mul_one] at h
  dsimp only
  rw [h, schurKernel, Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_comm]

/-- The column integrals of `TauCeti.schurKernel K p` against `dt / t` all equal
`TauCeti.kernelConstant K p`. -/
theorem lintegral_schurKernel_col
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫⁻ y, schurKernel K p y x ∂multHaar = kernelConstant K p := by
  rw [← (MeasurePreserving.lintegral_comp_emb ⟨measurable_const_mul x, map_multHaar_mul_left hx⟩
    (measurableEmbedding_mulLeft₀ hx.ne')), kernelConstant_eq_lintegral_multHaar_one_left hK]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun s hs ↦ ?_)
  have h := schurKernel_mul_mul hK p hx one_pos hs
  rw [mul_one] at h
  dsimp only
  rw [h, schurKernel, Real.one_rpow, ENNReal.ofReal_one, mul_one, mul_comm]

/-- For a kernel homogeneous of degree `-1` and conjugate exponents `p` and `q`, the weighted
column integral is a power: `∫₀^∞ K(x, y) y^(-1/q) dy = x^(-1/q) kernelConstant K p` for every
`x > 0`. -/
theorem lintegral_kernel_mul_rpow_neg_inv_eq
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q) {x : ℝ} (hx : 0 < x) :
    ∫⁻ y in Ioi 0, K x y * ENNReal.ofReal (y ^ (-q⁻¹)) =
      ENNReal.ofReal (x ^ (-q⁻¹)) * kernelConstant K p := by
  rw [← lintegral_schurKernel_col hK p hx, setLIntegral_Ioi_eq_lintegral_multHaar,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun y (hy : 0 < y) ↦ ?_)
  have hx1 : ENNReal.ofReal (x ^ (-q⁻¹)) * ENNReal.ofReal (x ^ q⁻¹) = 1 := by
    rw [← ENNReal.ofReal_rpow_add hx, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hy1 : ENNReal.ofReal y * ENNReal.ofReal (y ^ (-q⁻¹)) = ENNReal.ofReal (y ^ p⁻¹) := by
    rw [ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow hy p⁻¹, hpq.one_sub_inv, mul_assoc,
      ← ENNReal.ofReal_rpow_add hy, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  dsimp only
  rw [schurKernel, hpq.one_sub_inv]
  calc _ = ENNReal.ofReal y * ENNReal.ofReal (y ^ (-q⁻¹)) * K x y := by ring
    _ = ENNReal.ofReal (x ^ (-q⁻¹)) * ENNReal.ofReal (x ^ q⁻¹) *
        (ENNReal.ofReal (y ^ p⁻¹) * K x y) := by rw [hy1, hx1, one_mul]
    _ = _ := by ring

/-- After the substitutions `φ(x) = x^(1/p) f(x)` and `ψ(y) = y^(1/q) g(y)`, the bilinear form of
`K` is the bilinear form of `(x, y) ↦ schurKernel K p y x` against `dt / t` in both variables. -/
private theorem lintegral_lintegral_kernel_eq_multHaar {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, K x y * f x * g y =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (x ^ p⁻¹) * f x *
        (schurKernel K p y x * (ENNReal.ofReal (y ^ q⁻¹) * g y)) ∂multHaar ∂multHaar := by
  rw [setLIntegral_Ioi_eq_lintegral_multHaar]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun x hx ↦ ?_)
  dsimp only
  rw [setLIntegral_Ioi_eq_lintegral_multHaar, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun y hy ↦ ?_)
  dsimp only
  rw [schurKernel, ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow hx p⁻¹,
    ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow hy p⁻¹, hpq.one_sub_inv]
  ring

/-- After the substitution `φ(x) = x^(1/p) f(x)`, the operator of `K` is the operator with kernel
`TauCeti.schurKernel K p` against `dt / t`, for every real `p`:
`∫₀^∞ (∫₀^∞ K(x, y) f(x) dx)^p dy = ∫ (∫ schurKernel K p y x φ(x) dx / x)^p dy / y`. -/
theorem lintegral_rpow_lintegral_kernel_eq_multHaar (p : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p =
      ∫⁻ y, (∫⁻ x, schurKernel K p y x * (ENNReal.ofReal (x ^ p⁻¹) * f x) ∂multHaar) ^ p
        ∂multHaar := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [Real.volume_Ioi]
  rw [setLIntegral_Ioi_eq_lintegral_multHaar]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun y hy ↦ ?_)
  have hy' : ENNReal.ofReal (y ^ p⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hy _)).ne'
  dsimp only
  rw [show ENNReal.ofReal y * (∫⁻ x in Ioi 0, K x y * f x) ^ p =
      (ENNReal.ofReal (y ^ p⁻¹) * ∫⁻ x in Ioi 0, K x y * f x) ^ p by
    rw [mul_comm (ENNReal.ofReal (y ^ p⁻¹)),
      ENNReal.mul_rpow_of_ne_zero_of_ne_top _ hy' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy _),
      Real.rpow_inv_rpow hy.le hp0, mul_comm],
    setLIntegral_Ioi_eq_lintegral_multHaar, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun x hx ↦ ?_)
  dsimp only
  rw [schurKernel, ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow hx p⁻¹]
  ring

/-- **The operator form for a kernel homogeneous of degree `-1`** (Hardy–Littlewood–Pólya,
Theorem 319 (b)): for `p ≥ 1` and `k = kernelConstant K p`,
`∫₀^∞ (∫₀^∞ K(x, y) f(x) dx)^p dy ≤ k^p ∫₀^∞ f^p`. -/
theorem lintegral_rpow_lintegral_kernel_le (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p ≤
      kernelConstant K p ^ p * ∫⁻ x in Ioi 0, f x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [lintegral_rpow_lintegral_kernel_eq_multHaar,
    setLIntegral_Ioi_rpow_eq_lintegral_multHaar hp0]
  refine (lintegral_rpow_lintegral_mul_le (measurable_uncurry_schurKernel hKm p).aemeasurable
    ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul _).1
      hf.aestronglyMeasurable).aemeasurable
    hp (ae_pos_multHaar.mono fun y hy ↦ (lintegral_schurKernel_row hK p hy).le)
    (ae_pos_multHaar.mono fun x hx ↦ (lintegral_schurKernel_col hK p hx).le)).trans_eq ?_
  rw [mul_comm (_ ^ (p - 1)), ← ENNReal.rpow_eq_mul_rpow_sub_one _ hp]

/-- **The transposed operator form** (Hardy–Littlewood–Pólya, Theorem 319 (c)): for conjugate
exponents `p` and `q` and `k = kernelConstant K p`,
`∫₀^∞ (∫₀^∞ K(x, y) g(y) dy)^q dx ≤ k^q ∫₀^∞ g^q`. -/
theorem lintegral_rpow_lintegral_kernel_transpose_le (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, (∫⁻ y in Ioi 0, K x y * g y) ^ q ≤
      kernelConstant K p ^ q * ∫⁻ y in Ioi 0, g y ^ q := by
  rw [← kernelConstant_transpose hK hpq]
  exact lintegral_rpow_lintegral_kernel_le (K := fun x y ↦ K y x) (hKm.comp measurable_swap)
    (fun c x y hc hx hy ↦ hK c y x hc hy hx) hpq.symm.lt.le hg

/-- **The bilinear form for a kernel homogeneous of degree `-1`** (Hardy–Littlewood–Pólya,
Theorem 319 (a)): for conjugate exponents `p` and `q` and `k = kernelConstant K p`,
`∫₀^∞ ∫₀^∞ K(x, y) f(x) g(y) dy dx ≤ k ‖f‖_p ‖g‖_q`. -/
theorem lintegral_lintegral_kernel_le (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q) {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, K x y * f x * g y ≤
      kernelConstant K p * (∫⁻ x in Ioi 0, f x ^ p) ^ p⁻¹ *
        (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ := by
  -- `‖f‖_{L^r(dx)}` is the `L^r(dx / x)` seminorm of `x^(1/r) f(x)`.
  have hnorm {r : ℝ} (hr : 0 < r) {h : ℝ → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0))) :
      (∫⁻ x in Ioi 0, h x ^ r) ^ r⁻¹ =
        eLpNorm (fun x ↦ ENNReal.ofReal (x ^ r⁻¹) * h x) (ENNReal.ofReal r) multHaar := by
    have h' := eLpNorm_volume_Ioi_eq_eLpNorm_multHaar (p := ENNReal.ofReal r) h
    rw [ENNReal.toReal_ofReal hr.le] at h'
    rw [← h', eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top hh.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le, one_div]
    simp only [eNorm_eq_self]
  have hk : ∀ᵐ x ∂multHaar, ∫⁻ y, schurKernel K p y x ∂multHaar ≤ kernelConstant K p :=
    ae_pos_multHaar.mono fun x hx ↦ (lintegral_schurKernel_col hK p hx).le
  have hk' : ∀ᵐ y ∂multHaar, ∫⁻ x, schurKernel K p y x ∂multHaar ≤ kernelConstant K p :=
    ae_pos_multHaar.mono fun y hy ↦ (lintegral_schurKernel_row hK p hy).le
  have := hpq.ennrealOfReal
  rw [lintegral_lintegral_kernel_eq_multHaar hpq, hnorm hpq.pos hf, hnorm hpq.symm.pos hg]
  exact AEMeasurable.lintegral_lintegral_mul_mul_le_mul_eLpNorm_mul_eLpNorm
    (k := fun x y ↦ schurKernel K p y x)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
    ((measurable_uncurry_schurKernel hKm p).comp measurable_swap).aemeasurable
    hk hk'

/-- **Schur's test for the kernel `s ^ θ₀ r ^ θ₁ min(s⁻¹, r⁻¹) ^ (θ₀ + θ₁)`.** Let `θ₀, θ₁ > 0`,
let `p` and `p'` be Hölder conjugate and let `κ` denote this kernel. Then
`∫∫ f(s) κ(s, r) g(r) dr / r ds / s ≤ (θ₀⁻¹ + θ₁⁻¹) ‖f‖_{L^p(dt / t)} ‖g‖_{L^{p'}(dt / t)}`,
since `κ` has integral `θ₀⁻¹ + θ₁⁻¹` against `dt / t` in each variable. No measurability of `f` or
`g` is assumed. -/
theorem lintegral_lintegral_multHaar_rpow_mul_rpow_mul_min_inv_rpow_le {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₁ : 0 < θ₁) {p p' : ℝ≥0∞} [p.HolderConjugate p'] {f g : ℝ → ℝ≥0∞} :
    ∫⁻ s, ∫⁻ r, f s * (ENNReal.ofReal (s ^ θ₀ * r ^ θ₁ * min s⁻¹ r⁻¹ ^ (θ₀ + θ₁)) * g r)
        ∂multHaar ∂multHaar ≤
      ENNReal.ofReal (θ₀⁻¹ + θ₁⁻¹) * eLpNorm f p multHaar * eLpNorm g p' multHaar := by
  set κ : ℝ → ℝ → ℝ≥0∞ := fun s r => ENNReal.ofReal (s ^ θ₀ * r ^ θ₁ * min s⁻¹ r⁻¹ ^ (θ₀ + θ₁))
  have hκ : Measurable (Function.uncurry κ) := by
    simp only [κ, Function.uncurry_def]
    fun_prop
  have hrow : ∀ᵐ s ∂multHaar, ∫⁻ r, κ s r ∂multHaar ≤ ENNReal.ofReal (θ₀⁻¹ + θ₁⁻¹) := by
    filter_upwards [ae_pos_multHaar] with s hs using
      (lintegral_multHaar_rpow_mul_rpow_mul_min_inv_rpow_right hθ₀ hθ₁ hs).le
  have hcol : ∀ᵐ r ∂multHaar, ∫⁻ s, κ s r ∂multHaar ≤ ENNReal.ofReal (θ₀⁻¹ + θ₁⁻¹) := by
    filter_upwards [ae_pos_multHaar] with r hr using
      (lintegral_multHaar_rpow_mul_rpow_mul_min_inv_rpow_left hθ₀ hθ₁ hr).le
  exact hκ.aemeasurable.lintegral_lintegral_mul_mul_le_mul_eLpNorm_mul_eLpNorm
    (p := p) (q := p') hrow hcol

/-- The constant of a kernel whose section `x ↦ K(x, 1)` is measurable and positive on `(0, ∞)` is
positive. -/
theorem kernelConstant_pos (hKm : Measurable fun x ↦ K x 1) (hKpos : ∀ x, 0 < x → 0 < K x 1)
    (p : ℝ) : 0 < kernelConstant K p := by
  have hm : Measurable fun x ↦ K x 1 * ENNReal.ofReal (x ^ (-p⁻¹)) :=
    hKm.mul (measurable_id.pow_const _).ennreal_ofReal
  rw [kernelConstant_def, setLIntegral_pos_iff hm,
    inter_eq_right.2 fun x (hx : x ∈ Ioi 0) ↦ (ENNReal.mul_pos (hKpos x hx).ne'
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx _)).ne').ne', Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- If for almost every `y` the function `φ` is almost everywhere constant on the support of
`x ↦ schurKernel K p y x`, and `K` has nonzero constant, then `φ` is invariant under a dilation, so
`∫ φ^p dt / t` is `0` or `∞`. The support for `y` is `y S`, where `S` is the support for `y = 1`;
for almost every `(s, t) ∈ S × S` the values `φ(y s)` and `φ(y t)` agree for almost every `y`, and
`S`, which has positive measure, contains such a pair with `s ≠ t`. -/
private theorem lintegral_rpow_eq_zero_or_eq_top_of_ae_const
    (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hk0 : kernelConstant K p ≠ 0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (h : ∀ᵐ y ∂multHaar, ∃ c, ∀ᵐ x ∂multHaar, schurKernel K p y x ≠ 0 → φ x = c) :
    ∫⁻ x, φ x ^ p ∂multHaar = 0 ∨ ∫⁻ x, φ x ^ p ∂multHaar = ⊤ := by
  have hmul {c : ℝ} (hc : 0 < c) : MeasurePreserving (c * ·) multHaar multHaar :=
    ⟨measurable_const_mul c, map_multHaar_mul_left hc⟩
  set S : Set ℝ := {t | schurKernel K p 1 t ≠ 0}
  have hS : MeasurableSet S :=
    (measurable_uncurry_schurKernel hKm p).of_uncurry_left (measurableSet_singleton 0).compl
  -- Two values `φ (y s)` and `φ (y t)` with `s, t ∈ S` agree, first for almost every `y`, then,
  -- exchanging the quantifiers, for almost every `(s, t)`.
  have hpair : ∀ᵐ y ∂multHaar, ∀ᵐ z ∂multHaar.prod multHaar,
      z.1 ∈ S → z.2 ∈ S → φ (y * z.1) = φ (y * z.2) := by
    filter_upwards [h, ae_pos_multHaar] with y ⟨c, hc⟩ hy
    have hc' : ∀ᵐ t ∂multHaar, t ∈ S → φ (y * t) = c := by
      filter_upwards [(hmul hy).quasiMeasurePreserving.ae hc, ae_pos_multHaar] with t ht ht0 htS
      have hS' := schurKernel_mul_mul hK p hy ht0 one_pos
      rw [mul_one] at hS'
      exact ht (hS' ▸ htS)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc',
      Measure.quasiMeasurePreserving_snd.ae hc'] with z h₁ h₂ hz₁ hz₂
    rw [h₁ hz₁, h₂ hz₂]
  have hm : MeasurableSet {w : ℝ × ℝ × ℝ |
      w.2.1 ∈ S → w.2.2 ∈ S → φ (w.1 * w.2.1) = φ (w.1 * w.2.2)} := by
    have h₁ : MeasurableSet {w : ℝ × ℝ × ℝ | w.2.1 ∈ S} := measurable_snd.fst hS
    have h₂ : MeasurableSet {w : ℝ × ℝ × ℝ | w.2.2 ∈ S} := measurable_snd.snd hS
    exact h₁.imp (h₂.imp (measurableSet_eq_fun (hφ.comp (by fun_prop)) (hφ.comp (by fun_prop))))
  have hswap := Measure.ae_ae_of_ae_prod ((Measure.ae_ae_comm hm).1 hpair)
  -- The set `S` is not null, since the integral of `schurKernel K p 1` is the constant of `K`.
  have hSfreq : ∃ᵐ t ∂multHaar, t ∈ S := fun hS0 ↦ hk0 <| by
    rw [← lintegral_schurKernel_row hK p one_pos]
    exact lintegral_eq_zero_of_ae_eq_zero (hS0.mono fun t ht ↦ not_not.1 ht)
  obtain ⟨s, hsS, hs0, hs⟩ := (hSfreq.and_eventually (ae_pos_multHaar.and hswap)).exists
  obtain ⟨t, htS, ht0, ht, hts⟩ := (hSfreq.and_eventually
    (ae_pos_multHaar.and (hs.and (Measure.ae_ne multHaar s)))).exists
  -- So `φ` is invariant under the dilation by `t / s`.
  refine lintegral_multHaar_eq_zero_or_eq_top_of_comp_mul_left_ae_eq (div_pos ht0 hs0)
    (div_ne_one_of_ne hts) ?_
  filter_upwards [(hmul (inv_pos.2 hs0)).quasiMeasurePreserving.ae ht] with u hu
  have h₁ : s⁻¹ * u * s = u := by field_simp
  have h₂ : s⁻¹ * u * t = t / s * u := by field_simp
  rw [← h₂, ← hu hsS htS, h₁]

/-- Strictness of the operator form for `schurKernel K p` against `dt / t`: for each `y`, Hölder's
inequality for the finite measure `schurKernel K p y x dx / x` of total mass `k` gives
`(∫ schurKernel K p y x φ(x) dx / x)^p ≤ k^(p - 1) ∫ schurKernel K p y x φ(x)^p dx / x`, and the
right-hand side has integral `k^p ∫ φ^p`. If the integrals agreed, there would be equality for
almost every `y`, so `φ` would be constant on the support of almost every row. -/
private theorem lintegral_rpow_lintegral_schurKernel_lt (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hp : 1 < p) (hk0 : kernelConstant K p ≠ 0) (hk : kernelConstant K p ≠ ⊤)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hφ0 : ∫⁻ x, φ x ^ p ∂multHaar ≠ 0)
    (hφ1 : ∫⁻ x, φ x ^ p ∂multHaar ≠ ⊤) :
    ∫⁻ y, (∫⁻ x, schurKernel K p y x * φ x ∂multHaar) ^ p ∂multHaar <
      kernelConstant K p ^ p * ∫⁻ x, φ x ^ p ∂multHaar := by
  have hL := measurable_uncurry_schurKernel hKm p
  have hrow (y : ℝ) : Measurable (schurKernel K p y) := hL.of_uncurry_left
  set R : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ x, schurKernel K p y x * φ x ^ p ∂multHaar
  have hRm : Measurable R := (hL.mul ((hφ.pow_const p).comp measurable_snd)).lintegral_prod_right'
  -- By Tonelli, `∫ R = k ∫ φ^p`, so the bound for each `y` integrates to `k^p ∫ φ^p`.
  have hR : ∫⁻ y, R y ∂multHaar = kernelConstant K p * ∫⁻ x, φ x ^ p ∂multHaar := by
    rw [lintegral_lintegral_swap (hL.mul ((hφ.pow_const p).comp measurable_snd)).aemeasurable,
      ← lintegral_const_mul _ (hφ.pow_const p)]
    refine lintegral_congr_ae (ae_pos_multHaar.mono fun x hx ↦ ?_)
    dsimp only
    rw [lintegral_mul_const _ hL.of_uncurry_right, lintegral_schurKernel_col hK p hx]
  have hRk : ∫⁻ y, kernelConstant K p ^ (p - 1) * R y ∂multHaar =
      kernelConstant K p ^ p * ∫⁻ x, φ x ^ p ∂multHaar := by
    rw [lintegral_const_mul _ hRm, hR, ENNReal.rpow_eq_mul_rpow_sub_one _ hp.le]
    ring
  -- The row `y` as a measure `ν y` of total mass `k`.
  let ν (y : ℝ) : Measure ℝ := multHaar.withDensity (schurKernel K p y)
  have hν (y : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ x, g x ∂ν y = ∫⁻ x, schurKernel K p y x * g x ∂multHaar :=
    lintegral_withDensity_eq_lintegral_mul _ (hrow y) hg
  have hνu {y : ℝ} (hy : 0 < y) : ν y univ = kernelConstant K p := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_schurKernel_row hK p hy]
  have hle : ∀ᵐ y ∂multHaar, (∫⁻ x, schurKernel K p y x * φ x ∂multHaar) ^ p ≤
      kernelConstant K p ^ (p - 1) * R y := ae_pos_multHaar.mono fun y hy ↦ by
    have := rpow_lintegral_le_measure_univ_rpow_mul (μ := ν y) (u := φ) hp.le
    rwa [hνu hy, hν y hφ, hν y (hφ.pow_const p)] at this
  have htop : kernelConstant K p ^ p * ∫⁻ x, φ x ^ p ∂multHaar ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hk) hφ1
  refine ((lintegral_mono_ae hle).trans_eq hRk).lt_of_ne fun heq ↦ ?_
  have hae := ae_eq_of_ae_le_of_lintegral_le hle (heq ▸ htop) (hRm.const_mul _).aemeasurable
    (hRk.trans heq.symm).le
  have hRfin : ∀ᵐ y ∂multHaar, R y < ⊤ := ae_lt_top hRm (hR ▸ ENNReal.mul_ne_top hk hφ1)
  refine (lintegral_rpow_eq_zero_or_eq_top_of_ae_const hKm hK hk0 hφ ?_).elim hφ0 hφ1
  filter_upwards [hae, hRfin, ae_pos_multHaar] with y hy hyfin hy0
  have : IsFiniteMeasure (ν y) := ⟨(hνu hy0).trans_lt hk.lt_top⟩
  obtain ⟨c, hc⟩ := (rpow_lintegral_eq_measure_univ_rpow_mul_iff (μ := ν y) hφ.aemeasurable hp
    (by rw [hν y (hφ.pow_const p)]; exact hyfin.ne)).1
    (by rw [hνu hy0, hν y hφ, hν y (hφ.pow_const p)]; exact hy)
  exact ⟨c, (ae_withDensity_iff (hrow y)).1 hc⟩

/-- **Strictness of the operator form** (Hardy–Littlewood–Pólya, Theorem 319): for `p > 1` and a
kernel `K` homogeneous of degree `-1` whose constant `k = kernelConstant K p` is finite and nonzero,
`∫₀^∞ (∫₀^∞ K(x, y) f(x) dx)^p dy < k^p ∫₀^∞ f^p` whenever `∫₀^∞ f^p` is finite and nonzero. The
kernel may vanish on part of `(0, ∞)²`, as the Hardy kernel does. -/
theorem lintegral_rpow_lintegral_kernel_lt (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hp : 1 < p) (hk0 : kernelConstant K p ≠ 0) (hk : kernelConstant K p ≠ ⊤)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p ≠ 0) (hf1 : ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤) :
    ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p <
      kernelConstant K p ^ p * ∫⁻ x in Ioi 0, f x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hφ : AEMeasurable (fun x ↦ ENNReal.ofReal (x ^ p⁻¹) * f x) multHaar :=
    ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul _).1
      hf.aestronglyMeasurable).aemeasurable
  have hpow := lintegral_congr_ae (hφ.ae_eq_mk.mono fun x hx ↦ congrArg (· ^ p) hx)
  rw [setLIntegral_Ioi_rpow_eq_lintegral_multHaar hp0, hpow] at hf0 hf1
  rw [lintegral_rpow_lintegral_kernel_eq_multHaar,
    setLIntegral_Ioi_rpow_eq_lintegral_multHaar hp0, hpow]
  refine lt_of_eq_of_lt (lintegral_congr fun y ↦ ?_)
    (lintegral_rpow_lintegral_schurKernel_lt hKm hK hp hk0 hk hφ.measurable_mk hf0 hf1)
  rw [lintegral_congr_ae (hφ.ae_eq_mk.mono fun x hx ↦ congrArg (schurKernel K p y x * ·) hx)]

/-- **Strictness of the transposed operator form** (Hardy–Littlewood–Pólya, Theorem 319): for
conjugate exponents `p` and `q` and a kernel `K` homogeneous of degree `-1` whose constant
`k = kernelConstant K p` is finite and nonzero,
`∫₀^∞ (∫₀^∞ K(x, y) g(y) dy)^q dx < k^q ∫₀^∞ g^q` whenever `∫₀^∞ g^q` is finite and nonzero. -/
theorem lintegral_rpow_lintegral_kernel_transpose_lt (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hk0 : kernelConstant K p ≠ 0)
    (hk : kernelConstant K p ≠ ⊤) {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Ioi 0)))
    (hg0 : ∫⁻ y in Ioi 0, g y ^ q ≠ 0) (hg1 : ∫⁻ y in Ioi 0, g y ^ q ≠ ⊤) :
    ∫⁻ x in Ioi 0, (∫⁻ y in Ioi 0, K x y * g y) ^ q <
      kernelConstant K p ^ q * ∫⁻ y in Ioi 0, g y ^ q := by
  rw [← kernelConstant_transpose hK hpq] at hk0 hk ⊢
  exact lintegral_rpow_lintegral_kernel_lt (K := fun x y ↦ K y x) (hKm.comp measurable_swap)
    (fun c x y hc hx hy ↦ hK c y x hc hy hx) hpq.symm.lt hk0 hk hg hg0 hg1

/-- **Strictness of the bilinear form** (Hardy–Littlewood–Pólya, Theorem 319): for conjugate
exponents `p` and `q` and a kernel `K` homogeneous of degree `-1` whose constant
`k = kernelConstant K p` is finite and nonzero, and for `f`, `g` with `‖f‖_p` and `‖g‖_q` finite
and nonzero, `∫₀^∞ ∫₀^∞ K(x, y) f(x) g(y) dy dx < k ‖f‖_p ‖g‖_q`. The constant is nonzero in
particular when `K` is positive (`TauCeti.kernelConstant_pos`). -/
theorem lintegral_lintegral_kernel_lt (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hk0 : kernelConstant K p ≠ 0)
    (hk : kernelConstant K p ≠ ⊤) {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) (hg : AEMeasurable g (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p ≠ 0) (hf1 : ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤)
    (hg0 : ∫⁻ y in Ioi 0, g y ^ q ≠ 0) (hg1 : ∫⁻ y in Ioi 0, g y ^ q ≠ ⊤) :
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, K x y * f x * g y <
      kernelConstant K p * (∫⁻ x in Ioi 0, f x ^ p) ^ p⁻¹ *
        (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ := by
  have hKf : AEMeasurable (fun z : ℝ × ℝ ↦ K z.1 z.2 * f z.1)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    hKm.aemeasurable.mul hf.comp_fst
  have hT : AEMeasurable (fun y ↦ ∫⁻ x in Ioi 0, K x y * f x) (volume.restrict (Ioi 0)) :=
    hKf.lintegral_prod_left'
  have hlt := ENNReal.rpow_lt_rpow
    (lintegral_rpow_lintegral_kernel_lt hKm hK hpq.lt hk0 hk hf hf0 hf1) hpq.inv_pos
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.inv_nonneg, ENNReal.rpow_rpow_inv hpq.pos.ne'] at hlt
  have hg0' : (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hg0) hg1).ne'
  have hg1' : (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hpq.symm.inv_nonneg hg1
  calc ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, K x y * f x * g y
      = ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) * g y := by
        rw [lintegral_lintegral_swap (hKf.mul hg.comp_snd)]
        exact lintegral_congr fun y ↦
          lintegral_mul_const'' _ (hKm.of_uncurry_right.aemeasurable.mul hf)
    _ ≤ (∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p) ^ p⁻¹ *
          (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ := by
        simpa only [one_div, Pi.mul_apply] using ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hT hg
    _ < _ := (ENNReal.mul_lt_mul_iff_left hg0' hg1').2 hlt

/-- The Hardy kernel `K(x, y) = y⁻¹ 1_{x ≤ y}` has constant `p / (p - 1)`, the constant of Hardy's
inequality. -/
theorem kernelConstant_hardy {p : ℝ} (hp : 1 < p) :
    kernelConstant (fun x y ↦ if x ≤ y then (ENNReal.ofReal y)⁻¹ else 0) p =
      ENNReal.ofReal (p / (p - 1)) := by
  have hs : -1 < -p⁻¹ := neg_lt_neg (inv_lt_one_of_one_lt₀ hp)
  rw [kernelConstant_def, ← lintegral_indicator measurableSet_Ioi]
  have hind : (Ioi 0).indicator (fun x ↦ (if x ≤ 1 then (ENNReal.ofReal 1)⁻¹ else 0) *
      ENNReal.ofReal (x ^ (-p⁻¹))) = (Ioc 0 1).indicator fun x ↦ ENNReal.ofReal (x ^ (-p⁻¹)) := by
    ext x
    by_cases hx : x ≤ 1 <;> by_cases hx0 : 0 < x <;> simp [indicator, hx, hx0]
  rw [hind, lintegral_indicator measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    lintegral_ofReal_rpow_Ioo hs zero_le_one, Real.one_rpow]
  congr 1
  have hp0 : p ≠ 0 := by linarith
  have hp1 : -1 + p ≠ 0 := by linarith
  field_simp
  ring

/-- The kernel `1 / max x y` has constant `p + q` for conjugate exponents `p` and `q`
(Hardy–Littlewood–Pólya, Theorem 341, where it is written `p p'`). -/
theorem kernelConstant_max {p q : ℝ} (hpq : p.HolderConjugate q) :
    kernelConstant (fun x y ↦ (ENNReal.ofReal (max x y))⁻¹) p = ENNReal.ofReal (p + q) := by
  have h := lintegral_multHaar_rpow_mul_min_inv_rpow hpq.symm.inv_pos hpq.inv_pos
  rw [inv_inv, inv_inv, hpq.symm.inv_add_inv_eq_one] at h
  rw [kernelConstant_eq_lintegral_multHaar, hpq.one_sub_inv, add_comm, ← h]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun u (hu : 0 < u) ↦ ?_)
  have hmax : (ENNReal.ofReal (max u 1))⁻¹ = ENNReal.ofReal (min 1 u⁻¹) := by
    rcases le_total u 1 with h1 | h1
    · rw [max_eq_right h1, min_eq_left ((one_le_inv₀ hu).2 h1), ENNReal.ofReal_one, inv_one]
    · rw [max_eq_left h1, min_eq_right (inv_le_one_of_one_le₀ h1), ENNReal.ofReal_inv_of_pos hu]
  dsimp only
  rw [hmax, Real.rpow_one, ENNReal.ofReal_mul (by positivity), mul_comm]

/-! ### The series theorem -/

/-- For a kernel homogeneous of degree `-1` whose weighted section `x ↦ K(x, 1) x^(-1/p)` is
decreasing on `(0, ∞)`, the weighted sums over the first variable at the positive integers are at
most the constant: `∑ₘ K(m + 1, y) (y / (m + 1))^(1/p) ≤ kernelConstant K p` for every `y > 0`.
The sum is a right-endpoint sum with mesh `1 / y` of the integral defining the constant. -/
theorem tsum_kernel_mul_div_rpow_inv_le
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hdec : AntitoneOn (fun x ↦ K x 1 * ENNReal.ofReal (x ^ (-p⁻¹))) (Ioi 0)) {y : ℝ}
    (hy : 0 < y) :
    ∑' m : ℕ, K ((m : ℝ) + 1) y * ENNReal.ofReal ((y / ((m : ℝ) + 1)) ^ p⁻¹) ≤
      kernelConstant K p := by
  rw [kernelConstant_def]
  refine (tsum_congr fun m ↦ ?_).trans_le (hdec.tsum_ofReal_mul_le_setLIntegral_Ioi y⁻¹)
  have h := hK y (y⁻¹ * ((m : ℝ) + 1)) 1 hy (by positivity) one_pos
  rw [mul_one, mul_inv_cancel_left₀ hy.ne'] at h
  have hpow : (y⁻¹ * ((m : ℝ) + 1)) ^ (-p⁻¹) = (y / ((m : ℝ) + 1)) ^ p⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), mul_inv, inv_inv,
      div_eq_mul_inv]
  rw [h, hpow, ENNReal.ofReal_inv_of_pos hy, mul_assoc]

/-- **The series theorem for a kernel homogeneous of degree `-1`** (Hardy–Littlewood–Pólya,
Theorem 318 (a)): if the weighted sections `x ↦ K(x, 1) x^(-1/p)` and `y ↦ K(1, y) y^(-1/q)` are
decreasing on `(0, ∞)`, then for conjugate exponents `p` and `q` and `k = kernelConstant K p`,
`∑ₘ ∑ₙ K(m + 1, n + 1) aₘ bₙ ≤ k ‖a‖_p ‖b‖_q`. -/
theorem tsum_tsum_kernel_le
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hdec₁ : AntitoneOn (fun x ↦ K x 1 * ENNReal.ofReal (x ^ (-p⁻¹))) (Ioi 0))
    (hdec₂ : AntitoneOn (fun y ↦ K 1 y * ENNReal.ofReal (y ^ (-q⁻¹))) (Ioi 0))
    (a b : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, ∑' n : ℕ, K ((m : ℝ) + 1) ((n : ℝ) + 1) * a m * b n ≤
      kernelConstant K p * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by
  -- The weights `(x / y)^(1/q)` and `(y / x)^(1/p)` of Schur's test are reciprocal.
  have huv (m n : ℕ) :
      ENNReal.ofReal ((((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ q⁻¹) ^ p⁻¹ *
        ENNReal.ofReal ((((n : ℝ) + 1) / ((m : ℝ) + 1)) ^ p⁻¹) ^ q⁻¹ = 1 := by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hr : ((((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ q⁻¹) ^ p⁻¹ *
        ((((n : ℝ) + 1) / ((m : ℝ) + 1)) ^ p⁻¹) ^ q⁻¹ = 1 := by
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm q⁻¹,
        ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hn.ne',
        div_self hm.ne', Real.one_rpow]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.inv_nonneg,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.symm.inv_nonneg,
      ← ENNReal.ofReal_mul (by positivity), hr, ENNReal.ofReal_one]
  -- The weighted row sums are the sums of the transposed kernel for the exponent `q`.
  have hrow (m : ℕ) : ∑' n : ℕ, K ((m : ℝ) + 1) ((n : ℝ) + 1) *
      ENNReal.ofReal ((((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ q⁻¹) ≤ kernelConstant K p := by
    rw [← kernelConstant_transpose hK hpq]
    exact tsum_kernel_mul_div_rpow_inv_le (K := fun x y ↦ K y x)
      (fun c x y hc hx hy ↦ hK c y x hc hy hx) hdec₂ (by positivity)
  have h := ENNReal.tsum_tsum_mul_mul_le_of_tsum_le (fun m n : ℕ ↦ K ((m : ℝ) + 1) ((n : ℝ) + 1))
    a b hpq huv hrow fun n ↦ tsum_kernel_mul_div_rpow_inv_le hK hdec₁ (by positivity)
  rwa [← ENNReal.rpow_add_of_nonneg _ _ hpq.inv_nonneg hpq.symm.inv_nonneg,
    hpq.inv_add_inv_eq_one, ENNReal.rpow_one] at h

end TauCeti
