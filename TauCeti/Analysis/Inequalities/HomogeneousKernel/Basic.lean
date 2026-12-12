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
  `∫₀^∞ ∫₀^∞ K(x, y) f(x) g(y) dx dy ≤ k ‖f‖_p ‖g‖_q`.

These are Theorem 319 (a)–(c) of Hardy–Littlewood–Pólya. For series, when the weighted sections
`x ↦ K(x, 1) x^(-1/p)` and `y ↦ K(1, y) y^(-1/q)` are decreasing on `(0, ∞)`:

* `TauCeti.tsum_kernel_mul_div_rpow_inv_le`: the weighted sums
  `∑ₘ K(m + 1, y) (y / (m + 1))^(1/p)` are at most `k` for every `y > 0`;
* `TauCeti.tsum_tsum_kernel_le`: the bilinear form for series,
  `∑ₘ ∑ₙ K(m + 1, n + 1) aₘ bₙ ≤ k ‖a‖_p ‖b‖_q` (Theorem 318 (a)). No measurability of `K` is
  assumed.
* `TauCeti.tsum_tsum_kernel_lt`: the strict bilinear bound for nonzero sequences with finite
  power sums, when the constant is finite and the first weighted section strictly decreases.
  The second weighted section need only decrease.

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

For series, homogeneity turns `∑ₘ K(m + 1, y) (y / (m + 1))^(1/p)` into a right-endpoint sum with
mesh `1 / y` of the integral defining `k`, which is at most the integral because the integrand
decreases (`AntitoneOn.tsum_ofReal_mul_le_setLIntegral_Ioi`); the same holds in the other variable
by transposition. The bilinear form is then Schur's test with weights for double series
(`ENNReal.tsum_tsum_mul_mul_le_of_tsum_le`) with the weights `((m + 1) / (n + 1))^(1/q)` and
`((n + 1) / (m + 1))^(1/p)`.

## References

* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 318, its proof and remark (1) after it, pp. 227–229; Theorem 319 and its proof,
  pp. 229–230;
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
  have hrhs : ∫⁻ x in Ioi 0, f x ^ p = ∫⁻ x, φ x ^ p ∂multHaar := by
    rw [setLIntegral_Ioi_eq_lintegral_multHaar]
    exact lintegral_congr_ae (ae_pos_multHaar.mono fun x hx ↦
      (hpow hx (f x)).symm)
  rw [hlhs, hrhs]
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
  -- After the substitution, the bilinear form is the one of `(x, y) ↦ schurKernel K p y x`.
  have hlhs : ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, K x y * f x * g y =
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
  have hk : ∀ᵐ x ∂multHaar, ∫⁻ y, schurKernel K p y x ∂multHaar ≤ kernelConstant K p :=
    ae_pos_multHaar.mono fun x hx ↦ (lintegral_schurKernel_col hK p hx).le
  have hk' : ∀ᵐ y ∂multHaar, ∫⁻ x, schurKernel K p y x ∂multHaar ≤ kernelConstant K p :=
    ae_pos_multHaar.mono fun y hy ↦ (lintegral_schurKernel_row hK p hy).le
  have := hpq.ennrealOfReal
  rw [hlhs, hnorm hpq.pos hf, hnorm hpq.symm.pos hg]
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

private theorem kernel_mul_div_rpow_inv_eq
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) {y : ℝ} (hy : 0 < y) (m : ℕ) :
    K ((m : ℝ) + 1) y * ENNReal.ofReal ((y / ((m : ℝ) + 1)) ^ p⁻¹) =
      ENNReal.ofReal y⁻¹ *
        (K (y⁻¹ * ((m : ℝ) + 1)) 1 * ENNReal.ofReal ((y⁻¹ * ((m : ℝ) + 1)) ^ (-p⁻¹))) := by
  have h := hK y (y⁻¹ * ((m : ℝ) + 1)) 1 hy (by positivity) one_pos
  rw [mul_one, mul_inv_cancel_left₀ hy.ne'] at h
  have hpow : (y⁻¹ * ((m : ℝ) + 1)) ^ (-p⁻¹) = (y / ((m : ℝ) + 1)) ^ p⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), mul_inv, inv_inv,
      div_eq_mul_inv]
  rw [h, hpow, ENNReal.ofReal_inv_of_pos hy, mul_assoc]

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
  simp_rw [kernel_mul_div_rpow_inv_eq hK _ hy]
  exact hdec.tsum_ofReal_mul_le_setLIntegral_Ioi y⁻¹

/-- The weighted sum of a strictly decreasing section of a homogeneous kernel is strictly
smaller than its finite kernel constant at every positive value of the other variable. -/
theorem tsum_kernel_mul_div_rpow_inv_lt
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hdec : StrictAntiOn (fun x ↦ K x 1 * ENNReal.ofReal (x ^ (-p⁻¹))) (Ioi 0))
    (hfin : kernelConstant K p ≠ ⊤) {y : ℝ} (hy : 0 < y) :
    ∑' m : ℕ, K ((m : ℝ) + 1) y * ENNReal.ofReal ((y / ((m : ℝ) + 1)) ^ p⁻¹) <
      kernelConstant K p := by
  rw [kernelConstant_def] at hfin ⊢
  simp_rw [kernel_mul_div_rpow_inv_eq hK _ hy]
  exact hdec.tsum_ofReal_mul_lt_setLIntegral_Ioi y⁻¹ hfin

private theorem tsum_mul_tsum_kernel_lt
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hdec : StrictAntiOn (fun x ↦ K x 1 * ENNReal.ofReal (x ^ (-p⁻¹))) (Ioi 0))
    (hk : kernelConstant K p ≠ ⊤) {w : ℕ → ℝ≥0∞} (hw0 : w ≠ 0) (hw : ∑' n, w n ≠ ⊤) :
    (∑' n : ℕ, w n * ∑' m : ℕ, K ((m : ℝ) + 1) ((n : ℝ) + 1) *
      ENNReal.ofReal ((((n : ℝ) + 1) / ((m : ℝ) + 1)) ^ p⁻¹)) <
        (∑' n, w n) * kernelConstant K p := by
  have hcol (n : ℕ) := tsum_kernel_mul_div_rpow_inv_lt hK hdec hk
    (show 0 < (n : ℝ) + 1 from by positivity)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
  have hle n := mul_le_mul_right (hcol n).le (w n)
  have hfin := ENNReal.mul_ne_top hw hk
  have hlt := ENNReal.mul_lt_mul_right hj (ne_top_of_le_ne_top hw (le_tsum w j)) (hcol j)
  simpa only [ENNReal.tsum_mul_right] using ENNReal.tsum_lt_tsum
    (ne_top_of_le_ne_top hfin (by
      simpa only [ENNReal.tsum_mul_right] using tsum_le_tsum hle)) hle hlt

private theorem homogeneousKernel_schurWeights (p q : ℝ)
    (m n : ℕ) :
    ENNReal.ofReal ((((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ q⁻¹) ^ p⁻¹ *
      ENNReal.ofReal ((((n : ℝ) + 1) / ((m : ℝ) + 1)) ^ p⁻¹) ^ q⁻¹ = 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr : ((((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ q⁻¹) ^ p⁻¹ *
      ((((n : ℝ) + 1) / ((m : ℝ) + 1)) ^ p⁻¹) ^ q⁻¹ = 1 := by
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm q⁻¹,
      ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hn.ne',
      div_self hm.ne', Real.one_rpow]
  rw [ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), hr, ENNReal.ofReal_one]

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
  -- The weighted row sums are the sums of the transposed kernel for the exponent `q`.
  have hrow (m : ℕ) : ∑' n : ℕ, K ((m : ℝ) + 1) ((n : ℝ) + 1) *
      ENNReal.ofReal ((((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ q⁻¹) ≤ kernelConstant K p := by
    rw [← kernelConstant_transpose hK hpq]
    exact tsum_kernel_mul_div_rpow_inv_le (K := fun x y ↦ K y x)
      (fun c x y hc hx hy ↦ hK c y x hc hy hx) hdec₂ (by positivity)
  have h := ENNReal.tsum_tsum_mul_mul_le_of_tsum_le (fun m n : ℕ ↦ K ((m : ℝ) + 1) ((n : ℝ) + 1))
    a b hpq (homogeneousKernel_schurWeights p q) hrow
    fun n ↦ tsum_kernel_mul_div_rpow_inv_le hK hdec₁ (by positivity)
  rwa [← ENNReal.rpow_add_of_nonneg _ _ hpq.inv_nonneg hpq.symm.inv_nonneg,
    hpq.inv_add_inv_eq_one, ENNReal.rpow_one] at h

/-- **The strict series theorem for a homogeneous kernel** (Hardy–Littlewood–Pólya,
Theorem 318 (a)). If the first weighted section strictly decreases, the second decreases,
and the constant is finite, the bilinear bound is strict for nonzero sequences with finite
power sums. -/
theorem tsum_tsum_kernel_lt
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hdec₁ : StrictAntiOn (fun x ↦ K x 1 * ENNReal.ofReal (x ^ (-p⁻¹))) (Ioi 0))
    (hdec₂ : AntitoneOn (fun y ↦ K 1 y * ENNReal.ofReal (y ^ (-q⁻¹))) (Ioi 0))
    (hk : kernelConstant K p ≠ ⊤) {a b : ℕ → ℝ≥0∞} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ∑' m, a m ^ p ≠ ⊤) (hb : ∑' n, b n ^ q ≠ ⊤) :
    ∑' m : ℕ, ∑' n : ℕ, K ((m : ℝ) + 1) ((n : ℝ) + 1) * a m * b n <
      kernelConstant K p * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by
  let k (m n : ℕ) := K ((m : ℝ) + 1) ((n : ℝ) + 1)
  let u (m n : ℕ) := ENNReal.ofReal ((((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ q⁻¹)
  let v (m n : ℕ) := ENNReal.ofReal ((((n : ℝ) + 1) / ((m : ℝ) + 1)) ^ p⁻¹)
  have hrow (m : ℕ) : ∑' n, k m n * u m n ≤ kernelConstant K p := by
    rw [← kernelConstant_transpose hK hpq]
    exact tsum_kernel_mul_div_rpow_inv_le (K := fun x y ↦ K y x)
      (fun c x y hc hx hy ↦ hK c y x hc hy hx) hdec₂ (by positivity)
  have hcol (n : ℕ) : ∑' m, k m n * v m n < kernelConstant K p :=
    tsum_kernel_mul_div_rpow_inv_lt hK hdec₁ hk (by positivity)
  have hF : ∑' m, a m ^ p * ∑' n, k m n * u m n ≤
      (∑' m, a m ^ p) * kernelConstant K p := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun m ↦ mul_le_mul_right (hrow m) _
  have ha_pos : (∑' m, a m ^ p) ≠ 0 := by
    intro h
    apply ha0
    funext m
    exact (ENNReal.rpow_eq_zero_iff_of_pos hpq.pos).1 ((tsum_eq_zero_iff.1 h) m)
  have hb0' : (fun n ↦ b n ^ q) ≠ 0 := by
    simpa only [ne_eq, funext_iff, Pi.zero_apply,
      ENNReal.rpow_eq_zero_iff_of_pos hpq.symm.pos] using hb0
  have hGlt := tsum_mul_tsum_kernel_lt hK hdec₁ hk hb0' hb
  have hk_pos : kernelConstant K p ≠ 0 := (bot_le.trans_lt (hcol 0)).ne'
  have hA_pos := (ENNReal.rpow_pos_of_nonneg
    (pos_iff_ne_zero.2 (mul_ne_zero ha_pos hk_pos)) hpq.inv_nonneg).ne'
  have hA_fin := ENNReal.rpow_ne_top_of_nonneg hpq.inv_nonneg (ENNReal.mul_ne_top ha hk)
  refine (ENNReal.tsum_tsum_mul_mul_le_rpow_mul_rpow k a b hpq
    (homogeneousKernel_schurWeights p q)).trans_lt ?_
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow hF hpq.inv_nonneg) _).trans_lt ?_
  have hlt := ENNReal.mul_lt_mul_right hA_pos hA_fin
    (ENNReal.rpow_lt_rpow hGlt hpq.symm.inv_pos)
  refine hlt.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.inv_nonneg,
    ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.inv_nonneg]
  calc _ = (kernelConstant K p ^ p⁻¹ * kernelConstant K p ^ q⁻¹) *
        (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by ring
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hpq.inv_nonneg hpq.symm.inv_nonneg,
        hpq.inv_add_inv_eq_one, ENNReal.rpow_one]

end TauCeti
