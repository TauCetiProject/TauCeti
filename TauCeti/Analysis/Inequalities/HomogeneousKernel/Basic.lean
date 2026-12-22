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
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Kernels homogeneous of degree `-1` on `(0, ∞)`

A kernel `K : ℝ → ℝ → ℝ≥0∞` is homogeneous of degree `-1` on `(0, ∞)²` when
`K (c x) (c y) = c⁻¹ K x y` for all `c, x, y > 0`; the Hardy kernel `y⁻¹ 1_{x ≤ y}`, the Hilbert
kernel `1 / (x + y)` and `1 / max x y` are examples. For such a kernel and an exponent `p`, the
constant `TauCeti.kernelConstant K p = ∫₀^∞ K(x, 1) x^(-1/p) dx` (possibly `∞`) governs the
operator `f ↦ ∫₀^∞ K(x, ·) f(x) dx` on `L^p(0, ∞)`:

* `TauCeti.kernelConstant_eq_lintegral_one_left`: the constant is also
  `∫₀^∞ K(1, y) y^(-1/q) dy` for the conjugate exponent `q`;
* `TauCeti.lintegral_kernel_mul_rpow_neg_inv_eq`: the weighted column integral
  `∫₀^∞ K(x, y) y^(-1/q) dy` is `x^(-1/q) kernelConstant K p` for every `x > 0`;
* `TauCeti.lintegral_rpow_lintegral_kernel_le`: for `p ≥ 1`,
  `∫₀^∞ (∫₀^∞ K(x, y) f(x) dx)^p dy ≤ k^p ∫₀^∞ f^p` with `k = kernelConstant K p`;
* `TauCeti.lintegral_rpow_lintegral_kernel_transpose_le`: the same bound for the transposed
  operator on `L^q`, with the same constant `k`;
* `TauCeti.lintegral_lintegral_kernel_le`: the bilinear form,
  `∫₀^∞ ∫₀^∞ K(x, y) f(x) g(y) dx dy ≤ k ‖f‖_p ‖g‖_q`;
* `TauCeti.lintegral_lintegral_kernel_lt`: for a kernel positive on `(0, ∞)²` with `k < ∞`, the
  bilinear form is strict when `‖f‖_p` and `‖g‖_q` are finite and nonzero; its constant is then
  positive (`TauCeti.kernelConstant_pos`).

These are Theorem 319 (a)–(c) of Hardy–Littlewood–Pólya, with the strictness stated in its last
sentence. For series, when the weighted sections
`x ↦ K(x, 1) x^(-1/p)` and `y ↦ K(1, y) y^(-1/q)` are decreasing on `(0, ∞)`:

* `TauCeti.tsum_kernel_mul_div_rpow_inv_le`: the weighted sums
  `∑ₘ K(m + 1, y) (y / (m + 1))^(1/p)` are at most `k` for every `y > 0`;
* `TauCeti.tsum_tsum_kernel_le`: the bilinear form for series,
  `∑ₘ ∑ₙ K(m + 1, n + 1) aₘ bₙ ≤ k ‖a‖_p ‖b‖_q` (Theorem 318 (a)). No measurability of `K` is
  assumed.

The constant is computed for the Hardy
kernel (`TauCeti.kernelConstant_hardy`, the constant `p / (p - 1)` of Hardy's inequality) and for
`1 / max x y` (`TauCeti.kernelConstant_max`, the constant `p + q` of Theorem 341).

## Method

All three inequalities are Schur's test (`TauCeti.lintegral_rpow_lintegral_mul_le`) for the
multiplicative Haar measure `dt / t` (`TauCeti.multHaar`). The substitution `φ(x) = x^(1/p) f(x)`
turns `‖f‖_{L^p(dx)}` into `‖φ‖_{L^p(dx / x)}`, and the operator into the one with kernel
`y^(1/p) x^(1 - 1/p) K(x, y)` against `dx / x`. That kernel is homogeneous of degree `0`, so the
invariance of `dt / t` under dilations makes all its row integrals equal to
`∫ K(t, 1) t^(1 - 1/p) dt / t = k` and all its column integrals equal to
`∫ K(1, s) s^(1/p) ds / s`, which is `k` again by the invariance of `dt / t` under inversion. The
bilinear form is Schur's test for bilinear forms (`TauCeti.lintegral_lintegral_mul_mul_le`) for
the same kernel.

For strictness, write the kernel against `dt / t` as `L(x, y)` and the substituted functions as
`φ`, `ψ`. The bilinear form is `∫∫ F G` on the product with `F(x, y) = φ(x) L(x, y)^(1/p)` and
`G(x, y) = L(x, y)^(1/q) ψ(y)`, and by Tonelli `∫∫ F^p = k ∫ φ^p` and `∫∫ G^q = k ∫ ψ^q`, so the
bound is Hölder's inequality on the product. In its equality case
(`ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top`) `F^p` and `G^q` are proportional
almost everywhere; cancelling `L`, which is positive and almost everywhere finite, `ψ^q` is
almost everywhere constant, and a constant has integral `0` or `∞` against `dt / t`
(Hardy–Littlewood–Pólya, p. 230).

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
private noncomputable def schurKernel (K : ℝ → ℝ → ℝ≥0∞) (p y x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (y ^ p⁻¹) * ENNReal.ofReal (x ^ (1 - p⁻¹)) * K x y

private theorem measurable_uncurry_schurKernel (hKm : Measurable (Function.uncurry K)) (p : ℝ) :
    Measurable (Function.uncurry (schurKernel K p)) :=
  ((measurable_fst.pow_const _).ennreal_ofReal.mul (measurable_snd.pow_const _).ennreal_ofReal).mul
    (hKm.comp measurable_swap)

private theorem schurKernel_mul_mul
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

/-- The row integrals of `schurKernel K p` against `dt / t` all equal `kernelConstant K p`. -/
private theorem lintegral_schurKernel_row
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

/-- The column integrals of `schurKernel K p` against `dt / t` all equal `kernelConstant K p`. -/
private theorem lintegral_schurKernel_col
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

/-- The `L^r(dx)` integral `∫₀^∞ h^r` as the `L^r(dx / x)` integral of `x^(1/r) h(x)`. -/
private theorem setLIntegral_Ioi_rpow_eq_lintegral_multHaar {r : ℝ} (hr : 0 < r)
    (h : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, h x ^ r = ∫⁻ x, (ENNReal.ofReal (x ^ r⁻¹) * h x) ^ r ∂multHaar := by
  rw [setLIntegral_Ioi_eq_lintegral_multHaar]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.le _) hr.le,
    Real.rpow_inv_rpow hx.le hr.ne']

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

/-- **The operator form for a kernel homogeneous of degree `-1`** (Hardy–Littlewood–Pólya,
Theorem 319 (b)): for `p ≥ 1` and `k = kernelConstant K p`,
`∫₀^∞ (∫₀^∞ K(x, y) f(x) dx)^p dy ≤ k^p ∫₀^∞ f^p`. -/
theorem lintegral_rpow_lintegral_kernel_le (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p ≤
      kernelConstant K p ^ p * ∫⁻ x in Ioi 0, f x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow {x : ℝ} (hx : 0 < x) (a : ℝ≥0∞) :
      (ENNReal.ofReal (x ^ p⁻¹) * a) ^ p = ENNReal.ofReal x * a ^ p := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.le _) hp0.le,
      Real.rpow_inv_rpow hx.le hp0.ne']
  -- `φ(x) = x^(1/p) f(x)` has `‖φ‖_{L^p(dx / x)} = ‖f‖_{L^p(dx)}`.
  set φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x ^ p⁻¹) * f x
  -- After the substitution, the operator is the one with kernel `schurKernel K p` against `dt / t`.
  have hop : ∀ y, 0 < y → (∫⁻ x in Ioi 0, K x y * f x) ^ p * ENNReal.ofReal y =
      (∫⁻ x, schurKernel K p y x * φ x ∂multHaar) ^ p := by
    intro y hy
    rw [setLIntegral_Ioi_eq_lintegral_multHaar, mul_comm, ← hpow hy, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr_ae (ae_pos_multHaar.mono fun x hx ↦ ?_)
    dsimp only
    rw [schurKernel, ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow hx p⁻¹]
    ring
  have hlhs : ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p =
      ∫⁻ y, (∫⁻ x, schurKernel K p y x * φ x ∂multHaar) ^ p ∂multHaar := by
    rw [setLIntegral_Ioi_eq_lintegral_multHaar]
    refine lintegral_congr_ae (ae_pos_multHaar.mono fun y hy ↦ ?_)
    dsimp only
    rw [mul_comm]
    exact hop y hy
  rw [hlhs, setLIntegral_Ioi_rpow_eq_lintegral_multHaar hp0]
  refine (lintegral_rpow_lintegral_mul_le (measurable_uncurry_schurKernel hKm p).aemeasurable
    ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul _).1
      hf.aestronglyMeasurable).aemeasurable
    hp (ae_pos_multHaar.mono fun y hy ↦ (lintegral_schurKernel_row hK p hy).le)
    (ae_pos_multHaar.mono fun x hx ↦ (lintegral_schurKernel_col hK p hx).le)).trans_eq ?_
  congr 1
  calc _ = kernelConstant K p ^ (p - 1 + 1) := by
        rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hp) zero_le_one, ENNReal.rpow_one]
    _ = _ := by rw [sub_add_cancel]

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
  refine (lintegral_lintegral_mul_mul_le (k := fun x y ↦ schurKernel K p y x)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
    ((measurable_uncurry_schurKernel hKm p).comp measurable_swap).aemeasurable
    ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul _).1
      hf.aestronglyMeasurable).aemeasurable
    ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul _).1
      hg.aestronglyMeasurable).aemeasurable
    hk hk').trans_eq ?_
  -- The exponents `1 - q⁻¹ = p⁻¹` and `q⁻¹` add up to `1`.
  rw [ENNReal.toReal_ofReal hpq.symm.nonneg, hpq.symm.one_sub_inv,
    ← ENNReal.rpow_add_of_nonneg _ _ hpq.inv_nonneg hpq.symm.inv_nonneg, hpq.inv_add_inv_eq_one,
    ENNReal.rpow_one]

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

/-- Tonelli's theorem for the first Hölder factor of the bilinear form: with
`L(x, y) = schurKernel K p y x`, `∫∫ (φ(x) L(x, y)^(1/p))^p = k ∫ φ^p` against `dt / t` in both
variables, since every column integral of `L` is `k`. -/
private theorem lintegral_prod_rpow_schurKernel_left (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ multHaar) :
    ∫⁻ z, (φ z.1 * schurKernel K p z.2 z.1 ^ p⁻¹) ^ p ∂multHaar.prod multHaar =
      kernelConstant K p * ∫⁻ x, φ x ^ p ∂multHaar := by
  have hL : Measurable fun z : ℝ × ℝ ↦ schurKernel K p z.2 z.1 :=
    (measurable_uncurry_schurKernel hKm p).comp measurable_swap
  have hF : AEMeasurable (fun z : ℝ × ℝ ↦ (φ z.1 * schurKernel K p z.2 z.1 ^ p⁻¹) ^ p)
      (multHaar.prod multHaar) := (hφ.comp_fst.mul (hL.pow_const _).aemeasurable).pow_const p
  rw [lintegral_prod _ hF, mul_comm (kernelConstant K p),
    ← lintegral_mul_const'' _ (hφ.pow_const p)]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun x hx ↦ ?_)
  have hrow (y : ℝ) : (φ x * schurKernel K p y x ^ p⁻¹) ^ p = φ x ^ p * schurKernel K p y x := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne']
  have hm : Measurable fun y ↦ schurKernel K p y x :=
    (measurable_uncurry_schurKernel hKm p).of_uncurry_right
  simp_rw [hrow]
  rw [lintegral_const_mul _ hm, lintegral_schurKernel_col hK p hx]

/-- Tonelli's theorem for the second Hölder factor of the bilinear form: with
`L(x, y) = schurKernel K p y x`, `∫∫ (L(x, y)^(1/q) ψ(y))^q = k ∫ ψ^q` against `dt / t` in both
variables, since every row integral of `L` is `k`. -/
private theorem lintegral_prod_rpow_schurKernel_right (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hq : 0 < q) {ψ : ℝ → ℝ≥0∞} (hψ : AEMeasurable ψ multHaar) :
    ∫⁻ z, (schurKernel K p z.2 z.1 ^ q⁻¹ * ψ z.2) ^ q ∂multHaar.prod multHaar =
      kernelConstant K p * ∫⁻ y, ψ y ^ q ∂multHaar := by
  have hL : Measurable fun z : ℝ × ℝ ↦ schurKernel K p z.2 z.1 :=
    (measurable_uncurry_schurKernel hKm p).comp measurable_swap
  have hG : AEMeasurable (fun z : ℝ × ℝ ↦ (schurKernel K p z.2 z.1 ^ q⁻¹ * ψ z.2) ^ q)
      (multHaar.prod multHaar) := ((hL.pow_const _).aemeasurable.mul hψ.comp_snd).pow_const q
  rw [lintegral_prod_symm _ hG, ← lintegral_const_mul'' _ (hψ.pow_const q)]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun y hy ↦ ?_)
  have hcol (x : ℝ) : (schurKernel K p y x ^ q⁻¹ * ψ y) ^ q = schurKernel K p y x * ψ y ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.rpow_inv_rpow hq.ne']
  have hm : Measurable fun x ↦ schurKernel K p y x :=
    (measurable_uncurry_schurKernel hKm p).of_uncurry_left
  simp_rw [hcol]
  rw [lintegral_mul_const _ hm, lintegral_schurKernel_row hK p hy]

/-- The equality case of Hölder's inequality is impossible for a positive kernel with finite
constant: if `a φ(x)^p L(x, y) = b L(x, y) ψ(y)^q` for almost every `(x, y)` against `dt / t` in
both variables, where `L(x, y) = schurKernel K p y x`, then `b ψ^q` is almost everywhere constant,
so `b ∫ ψ^q dt / t` is `0` or `∞`. -/
private theorem lintegral_rpow_eq_zero_or_eq_top_of_ae_eq (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (hKpos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < K x y) {p q : ℝ} (hk : kernelConstant K p ≠ ⊤)
    {φ ψ : ℝ → ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ᵐ z ∂multHaar.prod multHaar, a * (φ z.1 ^ p * schurKernel K p z.2 z.1) =
      b * (schurKernel K p z.2 z.1 * ψ z.2 ^ q)) :
    b * ∫⁻ y, ψ y ^ q ∂multHaar = 0 ∨ b * ∫⁻ y, ψ y ^ q ∂multHaar = ⊤ := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · rcases eq_or_ne (∫⁻ y, ψ y ^ q ∂multHaar) 0 with h0 | h0
    · exact .inl (by rw [h0, mul_zero])
    · exact .inr (ENNReal.top_mul h0)
  have : (ae multHaar).NeBot := ae_neBot.2 fun h0 ↦ by
    have h1 := multHaar_univ
    rw [h0] at h1
    exact ENNReal.zero_ne_top h1
  -- For almost every `x`, the column `y ↦ L(x, y)` has finite integral `k`, so is finite a.e.
  have hfin : ∀ᵐ x ∂multHaar, ∀ᵐ y ∂multHaar, schurKernel K p y x < ⊤ := by
    filter_upwards [ae_pos_multHaar] with x hx
    have hm : Measurable fun y ↦ schurKernel K p y x :=
      (measurable_uncurry_schurKernel hKm p).of_uncurry_right
    exact ae_lt_top hm ((lintegral_schurKernel_col hK p hx).trans_ne hk)
  obtain ⟨x₀, hx₀, hfin₀, h₀⟩ :=
    (ae_pos_multHaar.and (hfin.and (Measure.ae_ae_of_ae_prod h))).exists
  -- Cancelling `L(x₀, y)`, which is positive and finite, `b ψ(y)^q = a φ(x₀)^p` for a.e. `y`.
  have hc : ∀ᵐ y ∂multHaar, b * ψ y ^ q = a * φ x₀ ^ p := by
    filter_upwards [ae_pos_multHaar, hfin₀, h₀] with y hy hy₁ hy₂
    have hpos : schurKernel K p y x₀ ≠ 0 := by
      rw [schurKernel]
      exact (ENNReal.mul_pos (ENNReal.mul_pos
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hy _)).ne'
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx₀ _)).ne').ne' (hKpos x₀ y hx₀ hy).ne').ne'
    have hy₃ : a * (φ x₀ ^ p * schurKernel K p y x₀) = b * (schurKernel K p y x₀ * ψ y ^ q) := hy₂
    refine (ENNReal.mul_left_inj hpos hy₁.ne).1 ?_
    calc _ = b * (schurKernel K p y x₀ * ψ y ^ q) := by ring
      _ = _ := by rw [← hy₃]; ring
  -- A constant has integral `0` or `∞` against `dt / t`, which has infinite mass.
  rw [← lintegral_const_mul' _ _ hb, lintegral_congr_ae hc, lintegral_const, multHaar_univ]
  rcases eq_or_ne (a * φ x₀ ^ p) 0 with hc0 | hc0
  · exact .inl (by rw [hc0, zero_mul])
  · exact .inr (ENNReal.mul_top hc0)

/-- The bilinear form of `L(x, y) = schurKernel K p y x` against `dt / t` in both variables is the
integral over the product of `F G`, with the Hölder factors `F(x, y) = φ(x) L(x, y)^(1/p)` and
`G(x, y) = L(x, y)^(1/q) ψ(y)`. -/
private theorem lintegral_lintegral_schurKernel_eq_lintegral_prod {p q : ℝ}
    (hpq : p.HolderConjugate q) {φ ψ : ℝ → ℝ≥0∞}
    (hFG : AEMeasurable ((fun z : ℝ × ℝ ↦ φ z.1 * schurKernel K p z.2 z.1 ^ p⁻¹) *
      fun z : ℝ × ℝ ↦ schurKernel K p z.2 z.1 ^ q⁻¹ * ψ z.2) (multHaar.prod multHaar)) :
    ∫⁻ x, ∫⁻ y, φ x * (schurKernel K p y x * ψ y) ∂multHaar ∂multHaar =
      ∫⁻ z, ((fun z : ℝ × ℝ ↦ φ z.1 * schurKernel K p z.2 z.1 ^ p⁻¹) *
        fun z : ℝ × ℝ ↦ schurKernel K p z.2 z.1 ^ q⁻¹ * ψ z.2) z ∂multHaar.prod multHaar := by
  rw [lintegral_prod _ hFG]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  rw [Pi.mul_apply]
  calc _ = φ x * (schurKernel K p y x ^ (p⁻¹ + q⁻¹) * ψ y) := by
        rw [hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
    _ = _ := by
        rw [ENNReal.rpow_add_of_nonneg _ _ hpq.inv_nonneg hpq.symm.inv_nonneg]
        ring

/-- Strictness of the bilinear form of `(x, y) ↦ schurKernel K p y x` against `dt / t` in both
variables, for a positive kernel with finite constant and `φ`, `ψ` with finite nonzero norms. -/
private theorem lintegral_lintegral_schurKernel_lt (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (hKpos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < K x y) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hk : kernelConstant K p ≠ ⊤) {φ ψ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ multHaar)
    (hψ : AEMeasurable ψ multHaar) (hφ0 : ∫⁻ x, φ x ^ p ∂multHaar ≠ 0)
    (hφ1 : ∫⁻ x, φ x ^ p ∂multHaar ≠ ⊤) (hψ0 : ∫⁻ y, ψ y ^ q ∂multHaar ≠ 0)
    (hψ1 : ∫⁻ y, ψ y ^ q ∂multHaar ≠ ⊤) :
    ∫⁻ x, ∫⁻ y, φ x * (schurKernel K p y x * ψ y) ∂multHaar ∂multHaar <
      kernelConstant K p * (∫⁻ x, φ x ^ p ∂multHaar) ^ p⁻¹ *
        (∫⁻ y, ψ y ^ q ∂multHaar) ^ q⁻¹ := by
  have hL : Measurable fun z : ℝ × ℝ ↦ schurKernel K p z.2 z.1 :=
    (measurable_uncurry_schurKernel hKm p).comp measurable_swap
  have hk0 : kernelConstant K p ≠ 0 := (kernelConstant_pos (hKm.comp measurable_prodMk_right)
    (fun x hx ↦ hKpos x 1 hx one_pos) p).ne'
  -- The Hölder factors `F(x, y) = φ(x) L(x, y)^(1/p)` and `G(x, y) = L(x, y)^(1/q) ψ(y)`.
  set F : ℝ × ℝ → ℝ≥0∞ := fun z ↦ φ z.1 * schurKernel K p z.2 z.1 ^ p⁻¹ with hF
  set G : ℝ × ℝ → ℝ≥0∞ := fun z ↦ schurKernel K p z.2 z.1 ^ q⁻¹ * ψ z.2 with hG
  have hFm : AEMeasurable F (multHaar.prod multHaar) :=
    hφ.comp_fst.mul (hL.pow_const _).aemeasurable
  have hGm : AEMeasurable G (multHaar.prod multHaar) :=
    (hL.pow_const _).aemeasurable.mul hψ.comp_snd
  have hFp := lintegral_prod_rpow_schurKernel_left hKm hK hpq.pos hφ
  have hGq := lintegral_prod_rpow_schurKernel_right (p := p) hKm hK hpq.symm.pos hψ
  have hk1 : kernelConstant K p = kernelConstant K p ^ p⁻¹ * kernelConstant K p ^ q⁻¹ := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hpq.inv_nonneg hpq.symm.inv_nonneg,
      hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
  -- The bilinear form is `∫ F G` and the right-hand side is Hölder's bound for `F` and `G`.
  have hrhs : kernelConstant K p * (∫⁻ x, φ x ^ p ∂multHaar) ^ p⁻¹ *
      (∫⁻ y, ψ y ^ q ∂multHaar) ^ q⁻¹ = (∫⁻ z, F z ^ p ∂multHaar.prod multHaar) ^ (1 / p) *
        (∫⁻ z, G z ^ q ∂multHaar.prod multHaar) ^ (1 / q) := by
    rw [hFp, hGq, one_div, one_div, ENNReal.mul_rpow_of_nonneg _ _ hpq.inv_nonneg,
      ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.inv_nonneg]
    conv_lhs => rw [hk1]
    ring
  rw [lintegral_lintegral_schurKernel_eq_lintegral_prod hpq (hFm.mul hGm), hrhs]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hFm hGm).lt_of_ne fun heq ↦ ?_
  have hFp0 : ∫⁻ z, F z ^ p ∂multHaar.prod multHaar ≠ 0 := hFp ▸ mul_ne_zero hk0 hφ0
  have hFp1 : ∫⁻ z, F z ^ p ∂multHaar.prod multHaar ≠ ⊤ := hFp ▸ ENNReal.mul_ne_top hk hφ1
  have hGq0 : ∫⁻ z, G z ^ q ∂multHaar.prod multHaar ≠ 0 := hGq ▸ mul_ne_zero hk0 hψ0
  have hGq1 : ∫⁻ z, G z ^ q ∂multHaar.prod multHaar ≠ ⊤ := hGq ▸ ENNReal.mul_ne_top hk hψ1
  -- Equality in Hölder's inequality makes `F^p` and `G^q` proportional almost everywhere.
  have hae := (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hpq hFm hGm hFp1 hGq1
    hFp0 hGq0).1 heq
  have h := hae.mono fun z hz ↦ by
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, hF, hG] at hz
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le, ENNReal.rpow_inv_rpow hpq.pos.ne',
      ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.pos.le, ENNReal.rpow_inv_rpow hpq.symm.pos.ne'] at hz
  rcases lintegral_rpow_eq_zero_or_eq_top_of_ae_eq hKm hK hKpos hk h with h0 | htop
  · exact mul_ne_zero (ENNReal.inv_ne_zero.2 hGq1) hψ0 h0
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hGq0) hψ1 htop

/-- **Strictness for a positive kernel** (Hardy–Littlewood–Pólya, Theorem 319, with the proof on
p. 230): if `K` is positive on `(0, ∞)²` and `k = kernelConstant K p` is finite, then for
conjugate exponents `p` and `q` and `f`, `g` with `‖f‖_p` and `‖g‖_q` finite and nonzero,
`∫₀^∞ ∫₀^∞ K(x, y) f(x) g(y) dy dx < k ‖f‖_p ‖g‖_q`. -/
theorem lintegral_lintegral_kernel_lt (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (hKpos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < K x y) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hk : kernelConstant K p ≠ ⊤) {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) (hg : AEMeasurable g (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p ≠ 0) (hf1 : ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤)
    (hg0 : ∫⁻ y in Ioi 0, g y ^ q ≠ 0) (hg1 : ∫⁻ y in Ioi 0, g y ^ q ≠ ⊤) :
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, K x y * f x * g y <
      kernelConstant K p * (∫⁻ x in Ioi 0, f x ^ p) ^ p⁻¹ *
        (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ := by
  rw [setLIntegral_Ioi_rpow_eq_lintegral_multHaar hpq.pos] at hf0 hf1 ⊢
  rw [setLIntegral_Ioi_rpow_eq_lintegral_multHaar hpq.symm.pos] at hg0 hg1 ⊢
  rw [lintegral_lintegral_kernel_eq_multHaar hpq]
  exact lintegral_lintegral_schurKernel_lt hKm hK hKpos hpq hk
    ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul _).1
      hf.aestronglyMeasurable).aemeasurable
    ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul _).1
      hg.aestronglyMeasurable).aemeasurable hf0 hf1 hg0 hg1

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
