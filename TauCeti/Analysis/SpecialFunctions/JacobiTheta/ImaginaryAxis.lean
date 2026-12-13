/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Landen
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# The theta constants on the imaginary axis, `K = (π/2) θ₃²` and Jacobi's inversion

For `τ = it` with `t > 0` the theta constants `θ₃(0|it)` and `θ₄(0|it)` are real and positive
(`θ₃(0|it) ≥ 1`), so the modulus `k = θ₂²(0|it)/θ₃²(0|it)` and the complementary modulus
`k′ = θ₄²(0|it)/θ₃²(0|it)` are real numbers in `(0, 1)` with `k² + k′² = 1`. Inversion `τ ↦ -1/τ`
maps `it` to `i/t` and interchanges `k` and `k′`.

The duplication identities `θ₃²(0|τ) + θ₄²(0|τ) = 2 θ₃²(0|2τ)` and `θ₃(0|τ) θ₄(0|τ) = θ₄²(0|2τ)`
say that one step of the arithmetic-geometric mean maps `(θ₃²(0|it), θ₄²(0|it))` to
`(θ₃²(0|2it), θ₄²(0|2it))`. Since both theta constants tend to `1` as `t → ∞`, the AGM of the pair
is `1`, and Gauss's formula `K(k) = π / (2 M(1, k′))` gives **Jacobi's formula**
`K(k) = (π/2) θ₃²(0|it)` (DLMF 20.9.2). Combined with `θ₃²(0|i/t) = t θ₃²(0|it)` it gives
`K(k′) = t K(k)`, so `t = K(k′)/K(k)` and the nome is `q = e^{-πt} = exp(-π K(k′)/K(k))`.

Consequently every `k ∈ (0, 1)` is `k(it)` for exactly one `t > 0` (**Jacobi's inversion** on the
imaginary axis): existence by the intermediate value theorem, uniqueness because `t = K(k′)/K(k)`
with `k′ = √(1 - k²)`.

## Main results

* `TauCeti.conj_jacobiThetaThree_zero_I_mul`, `TauCeti.conj_jacobiThetaFour_zero_I_mul`,
  `TauCeti.conj_thetaModulus_I_mul`, `TauCeti.conj_thetaComplModulus_I_mul`: the theta constants
  and the moduli are real on the imaginary axis.
* `TauCeti.one_le_jacobiThetaThree_zero_I_mul_re`, `TauCeti.jacobiThetaFour_zero_I_mul_re_pos`:
  `1 ≤ θ₃(0|it)` and `0 < θ₄(0|it)` for `t > 0`.
* `TauCeti.thetaModulus_I_mul_inv`, `TauCeti.thetaComplModulus_I_mul_inv`: `k(i/t) = k′(it)` and
  `k′(i/t) = k(it)`; `TauCeti.jacobiThetaThree_zero_I_mul_inv_sq`: `θ₃²(0|i/t) = t θ₃²(0|it)`.
* `TauCeti.thetaModulus_I_mul_re_pos`, `TauCeti.thetaModulus_I_mul_re_lt_one`,
  `TauCeti.thetaComplModulus_I_mul_re_pos`, `TauCeti.thetaComplModulus_I_mul_re_lt_one`,
  `TauCeti.thetaComplModulus_I_mul_re_eq_sqrt`: `k, k′ ∈ (0, 1)` and `k′ = √(1 - k²)` for `t > 0`.
* `TauCeti.tendsto_jacobiThetaFour_zero_comap_im_atTop`,
  `TauCeti.tendsto_thetaComplModulus_comap_im_atTop`: `θ₄(0|τ) → 1` and `k′(τ) → 1` as
  `im τ → ∞`; `TauCeti.differentiableAt_thetaComplModulus`: `k′` is holomorphic on the upper
  half-plane.
* `TauCeti.agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq_two_mul`: the AGM
  step maps the pair at `it` to the pair at `2it`;
  `TauCeti.agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq`:
  `M(θ₃²(0|it), θ₄²(0|it)) = 1` for `t > 0`.
* `TauCeti.legendreK_thetaModulus`: `K(k) = (π/2) θ₃²(0|it)` and `K(k′) = t K(k)` for `t > 0`;
  `TauCeti.legendreK_thetaComplModulus_div_legendreK_thetaModulus`: `K(k′)/K(k) = t`.
* `TauCeti.existsUnique_thetaModulus_eq`: Jacobi's inversion, every `k ∈ (0, 1)` is
  `thetaModulus (it)` for exactly one `t > 0`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §21.61 (Example 3, p. 479), §21.7 (pp. 480–481) and §21.8 (p. 486).
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.2.3), p. 27.
* J. V. Armitage, W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006,
  (4.36)–(4.38), p. 89, and §5.2, p. 109.
* NIST *Digital Library of Mathematical Functions*, 20.9.2 and 23.15.1.
* The AGM argument is adapted from B. Braams, `lean-DLMF`, files `DLMF/Elliptic/ThetaAGM.lean`
  and `DLMF/JacobiElliptic/ModulusInversion.lean`, <https://github.com/bjbraams/lean-DLMF>.
-/

public section

open Complex Filter Topology Set
open NNReal (agm)
open scoped Real ComplexConjugate

namespace TauCeti

open TauCeti.Real

/-! ### Realness and positivity of the theta constants -/

/-- `θ₃(0|it)` is real for real `t`. -/
theorem conj_jacobiThetaThree_zero_I_mul (t : ℝ) :
    conj (jacobiThetaThree 0 (I * t)) = jacobiThetaThree 0 (I * t) := by
  rw [← jacobiThetaThree_conj]
  simp

/-- `θ₄(0|it)` is real for real `t`. -/
theorem conj_jacobiThetaFour_zero_I_mul (t : ℝ) :
    conj (jacobiThetaFour 0 (I * t)) = jacobiThetaFour 0 (I * t) := by
  rw [← jacobiThetaFour_conj]
  simp

/-- `1 ≤ θ₃(0|it)` for `t > 0`: every term of `θ₃(0|it) = 1 + 2 ∑_{n≥1} e^{-πn²t}` is
positive. -/
theorem one_le_jacobiThetaThree_zero_I_mul_re {t : ℝ} (ht : 0 < t) :
    1 ≤ (jacobiThetaThree 0 (I * t)).re := by
  have h := hasSum_re (hasSum_jacobiThetaThree 0 (τ := I * t) (by simpa using ht))
  rw [sub_re, one_re] at h
  refine sub_nonneg.1 (h.nonneg fun n ↦ ?_)
  have e : (π : ℂ) * I * (I * t) * ((n : ℂ) + 1) ^ 2 = ((-(π * t * (n + 1) ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination (π * t * ((n : ℂ) + 1) ^ 2) * I_sq
  rw [mul_zero, Complex.cos_zero, mul_one, e, ← ofReal_exp, ← ofReal_ofNat, ← ofReal_mul,
    ofReal_re]
  positivity

/-- `0 < θ₄(0|it)` for `t > 0`: `θ₃(0|it) θ₄(0|it) = θ₄²(0|2it)` is a square of a real number,
`θ₃(0|it)` is positive and `θ₄(0|it)` does not vanish. -/
theorem jacobiThetaFour_zero_I_mul_re_pos {t : ℝ} (ht : 0 < t) :
    0 < (jacobiThetaFour 0 (I * t)).re := by
  obtain ⟨a, ha⟩ := conj_eq_iff_real.1 (conj_jacobiThetaThree_zero_I_mul t)
  obtain ⟨b, hb⟩ := conj_eq_iff_real.1 (conj_jacobiThetaFour_zero_I_mul t)
  obtain ⟨c, hc⟩ := conj_eq_iff_real.1 (conj_jacobiThetaFour_zero_I_mul (2 * t))
  have h := jacobiThetaThree_zero_mul_jacobiThetaFour_zero (I * t)
  have hb₀ := jacobiThetaFour_zero_ne_zero (τ := I * t) (by simpa using ht)
  have ha₁ := one_le_jacobiThetaThree_zero_I_mul_re ht
  rw [show 2 * (I * t) = I * ((2 * t : ℝ) : ℂ) by push_cast; ring, ha, hb, hc] at h
  rw [ha, ofReal_re] at ha₁
  rw [hb, ofReal_ne_zero] at hb₀
  rw [hb, ofReal_re]
  have h' : a * b = c ^ 2 := by exact_mod_cast h
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right (h' ▸ sq_nonneg c) (by linarith)) hb₀.symm

/-! ### The moduli on the imaginary axis -/

/-- `k′(it)` is real for real `t`. -/
theorem conj_thetaComplModulus_I_mul (t : ℝ) :
    conj (thetaComplModulus (I * t)) = thetaComplModulus (I * t) := by
  simp only [thetaComplModulus_def, map_div₀, map_pow, conj_jacobiThetaFour_zero_I_mul,
    conj_jacobiThetaThree_zero_I_mul]

/-- Inversion on the imaginary axis: `k(i/t) = k′(it)`, for every real `t`. -/
theorem thetaModulus_I_mul_inv (t : ℝ) :
    thetaModulus (I * ↑t⁻¹) = thetaComplModulus (I * t) := by
  rw [← thetaModulus_neg_inv]
  congr 1
  rw [ofReal_inv, neg_div, one_div, mul_inv, inv_I]
  ring

/-- Inversion on the imaginary axis: `k′(i/t) = k(it)`, for every real `t`. -/
theorem thetaComplModulus_I_mul_inv (t : ℝ) :
    thetaComplModulus (I * ↑t⁻¹) = thetaModulus (I * t) := by
  rw [← thetaModulus_I_mul_inv, inv_inv]

/-- `k(it)` is real for real `t`. -/
theorem conj_thetaModulus_I_mul (t : ℝ) :
    conj (thetaModulus (I * t)) = thetaModulus (I * t) := by
  rw [← thetaComplModulus_I_mul_inv, conj_thetaComplModulus_I_mul]

/-- Inversion of `θ₃` on the imaginary axis: `θ₃²(0|i/t) = t θ₃²(0|it)`, for every real `t`. -/
theorem jacobiThetaThree_zero_I_mul_inv_sq (t : ℝ) :
    jacobiThetaThree 0 (I * ↑t⁻¹) ^ 2 = t * jacobiThetaThree 0 (I * t) ^ 2 := by
  have h := jacobiThetaThree_zero_neg_inv (I * t)
  rw [neg_div, one_div, mul_inv, inv_I, show -I * (I * (t : ℂ)) = t by
    linear_combination (-(t : ℂ)) * I_sq] at h
  rw [ofReal_inv, ← neg_neg (I * (t : ℂ)⁻¹), ← neg_mul, h, mul_pow, one_div,
    cpow_ofNat_inv_pow]

/-- The complementary modulus on the imaginary axis as a quotient of real theta constants:
`k′(it) = θ₄²(0|it)/θ₃²(0|it)`. -/
theorem thetaComplModulus_I_mul_re (t : ℝ) :
    (thetaComplModulus (I * t)).re =
      (jacobiThetaFour 0 (I * t)).re ^ 2 / (jacobiThetaThree 0 (I * t)).re ^ 2 := by
  obtain ⟨a, ha⟩ := conj_eq_iff_real.1 (conj_jacobiThetaThree_zero_I_mul t)
  obtain ⟨b, hb⟩ := conj_eq_iff_real.1 (conj_jacobiThetaFour_zero_I_mul t)
  rw [thetaComplModulus_def, ha, hb, ← ofReal_pow, ← ofReal_pow, ← ofReal_div, ofReal_re,
    ofReal_re, ofReal_re]

/-- `0 < k′(it)` for `t > 0`. -/
theorem thetaComplModulus_I_mul_re_pos {t : ℝ} (ht : 0 < t) :
    0 < (thetaComplModulus (I * t)).re := by
  rw [thetaComplModulus_I_mul_re]
  have := one_le_jacobiThetaThree_zero_I_mul_re ht
  have := jacobiThetaFour_zero_I_mul_re_pos ht
  positivity

/-- `0 < k(it)` for `t > 0`. -/
theorem thetaModulus_I_mul_re_pos {t : ℝ} (ht : 0 < t) : 0 < (thetaModulus (I * t)).re := by
  rw [← thetaComplModulus_I_mul_inv]
  exact thetaComplModulus_I_mul_re_pos (inv_pos.2 ht)

/-- `k(it)² + k′(it)² = 1` for `t > 0`, for the real parts. -/
theorem thetaModulus_I_mul_re_sq_add_thetaComplModulus_I_mul_re_sq {t : ℝ} (ht : 0 < t) :
    (thetaModulus (I * t)).re ^ 2 + (thetaComplModulus (I * t)).re ^ 2 = 1 := by
  have h := thetaModulus_sq_add_thetaComplModulus_sq (τ := I * t) (by simpa using ht)
  rw [← conj_eq_iff_re.1 (conj_thetaModulus_I_mul t),
    ← conj_eq_iff_re.1 (conj_thetaComplModulus_I_mul t)] at h
  exact_mod_cast h

/-- `k(it) < 1` for every real `t` (for `t ≤ 0` the junk value is `0`). -/
theorem thetaModulus_I_mul_re_lt_one (t : ℝ) : (thetaModulus (I * t)).re < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [thetaModulus_undef (τ := I * t) (by simpa using ht)]
  have h := thetaModulus_I_mul_re_sq_add_thetaComplModulus_I_mul_re_sq ht
  have := thetaComplModulus_I_mul_re_pos ht
  nlinarith [thetaModulus_I_mul_re_pos ht]

/-- `k′(it) < 1` for every real `t` (for `t ≤ 0` the junk value is `0`). -/
theorem thetaComplModulus_I_mul_re_lt_one (t : ℝ) : (thetaComplModulus (I * t)).re < 1 := by
  rw [← thetaModulus_I_mul_inv]
  exact thetaModulus_I_mul_re_lt_one _

/-- `k′(it) = √(1 - k(it)²)` for `t > 0`. -/
theorem thetaComplModulus_I_mul_re_eq_sqrt {t : ℝ} (ht : 0 < t) :
    (thetaComplModulus (I * t)).re = √(1 - (thetaModulus (I * t)).re ^ 2) := by
  rw [← thetaModulus_I_mul_re_sq_add_thetaComplModulus_I_mul_re_sq ht, add_sub_cancel_left,
    _root_.Real.sqrt_sq (thetaComplModulus_I_mul_re_pos ht).le]

/-! ### Limits and continuity -/

/-- `θ₃(0|τ) → 1` as `im τ → ∞`. -/
theorem tendsto_jacobiThetaThree_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaThree 0 τ) (comap im atTop) (𝓝 1) :=
  tendsto_jacobiTheta_comap_im_atTop.congr fun τ ↦ (jacobiThetaThree_zero τ).symm

/-- `θ₄(0|τ) → 1` as `im τ → ∞`. -/
theorem tendsto_jacobiThetaFour_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaFour 0 τ) (comap im atTop) (𝓝 1) := by
  have h : Tendsto (· + 1 : ℂ → ℂ) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_comap)
  simpa [Function.comp_def, jacobiThetaThree_add_one] using
    tendsto_jacobiThetaThree_zero_comap_im_atTop.comp h

/-- `k′(τ) → 1` as `im τ → ∞`. -/
theorem tendsto_thetaComplModulus_comap_im_atTop :
    Tendsto thetaComplModulus (comap im atTop) (𝓝 1) := by
  have h₃ := tendsto_jacobiThetaThree_zero_comap_im_atTop
  have h := (tendsto_jacobiThetaFour_zero_comap_im_atTop.pow 2).div (h₃.pow 2) (by simp)
  rw [one_pow, div_one] at h
  exact h.congr fun τ ↦ (thetaComplModulus_def τ).symm

/-- The complementary modulus `k′` is holomorphic on the upper half-plane. -/
theorem differentiableAt_thetaComplModulus {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ thetaComplModulus τ := by
  have hU : {p : ℂ × ℂ | 0 < p.2.im} ∈ 𝓝 ((0 : ℂ), τ) :=
    (isOpen_lt continuous_const (continuous_im.comp continuous_snd)).mem_nhds hτ
  have h₃ : DifferentiableAt ℂ (fun σ ↦ jacobiThetaThree 0 σ) τ :=
    (differentiableOn_uncurry_jacobiThetaThree.differentiableAt hU).comp
      (f := fun σ : ℂ ↦ ((0 : ℂ), σ)) τ (by fun_prop)
  have h₄ : DifferentiableAt ℂ (fun σ ↦ jacobiThetaFour 0 σ) τ :=
    (differentiableOn_uncurry_jacobiThetaFour.differentiableAt hU).comp
      (f := fun σ : ℂ ↦ ((0 : ℂ), σ)) τ (by fun_prop)
  rw [show thetaComplModulus = fun σ ↦ jacobiThetaFour 0 σ ^ 2 / jacobiThetaThree 0 σ ^ 2 from
    funext thetaComplModulus_def]
  exact (h₄.pow 2).div (h₃.pow 2) (pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ))

/-! ### The arithmetic-geometric mean -/

/-- **The AGM step on the imaginary axis**: by the duplication formulas
`θ₃²(0|τ) + θ₄²(0|τ) = 2 θ₃²(0|2τ)` and `θ₃(0|τ) θ₄(0|τ) = θ₄²(0|2τ)`, one step of the
arithmetic-geometric mean maps `(θ₃²(0|is), θ₄²(0|is))` to `(θ₃²(0|2is), θ₄²(0|2is))`, so both
pairs have the same AGM, for every real `s`. -/
theorem agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq_two_mul (s : ℝ) :
    agm ((jacobiThetaThree 0 (I * s)).re ^ 2).toNNReal
        ((jacobiThetaFour 0 (I * s)).re ^ 2).toNNReal =
      agm ((jacobiThetaThree 0 (I * ↑(2 * s))).re ^ 2).toNNReal
        ((jacobiThetaFour 0 (I * ↑(2 * s))).re ^ 2).toNNReal := by
  obtain ⟨a, ha⟩ := conj_eq_iff_real.1 (conj_jacobiThetaThree_zero_I_mul s)
  obtain ⟨b, hb⟩ := conj_eq_iff_real.1 (conj_jacobiThetaFour_zero_I_mul s)
  obtain ⟨a', ha'⟩ := conj_eq_iff_real.1 (conj_jacobiThetaThree_zero_I_mul (2 * s))
  obtain ⟨b', hb'⟩ := conj_eq_iff_real.1 (conj_jacobiThetaFour_zero_I_mul (2 * s))
  have e : 2 * (I * s) = I * ((2 * s : ℝ) : ℂ) := by push_cast; ring
  have hA := jacobiThetaThree_zero_sq_add_jacobiThetaFour_zero_sq (I * s)
  have hG := jacobiThetaThree_zero_mul_jacobiThetaFour_zero (I * s)
  rw [e, ha, hb, ha'] at hA
  rw [e, ha, hb, hb'] at hG
  have hA' : a ^ 2 + b ^ 2 = 2 * a' ^ 2 := by exact_mod_cast hA
  have hG' : a * b = b' ^ 2 := by exact_mod_cast hG
  simp only [ha, hb, ha', hb', ofReal_re]
  rw [NNReal.agm_eq_agm_gm_am, NNReal.agm_comm]
  congr 1 <;> apply NNReal.eq
  · simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat,
      _root_.Real.coe_toNNReal _ (sq_nonneg _)]
    linarith
  · rw [_root_.Real.coe_sqrt, NNReal.coe_mul, _root_.Real.coe_toNNReal _ (sq_nonneg _),
      _root_.Real.coe_toNNReal _ (sq_nonneg _), _root_.Real.coe_toNNReal _ (sq_nonneg _),
      ← mul_pow, hG', _root_.Real.sqrt_sq (sq_nonneg _)]

/-- **The AGM of the theta constants**: `M(θ₃²(0|it), θ₄²(0|it)) = 1` for `t > 0`. One AGM
step maps the pair at `it` to the pair at `2it`, and both theta constants tend to `1` as
`t → ∞`. -/
theorem agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq {t : ℝ} (ht : 0 < t) :
    agm ((jacobiThetaThree 0 (I * t)).re ^ 2).toNNReal
      ((jacobiThetaFour 0 (I * t)).re ^ 2).toNNReal = 1 := by
  let X (s : ℝ) := ((jacobiThetaThree 0 (I * s)).re ^ 2).toNNReal
  let Y (s : ℝ) := ((jacobiThetaFour 0 (I * s)).re ^ 2).toNNReal
  have step (s : ℝ) : agm (X s) (Y s) = agm (X (2 * s)) (Y (2 * s)) :=
    agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq_two_mul s
  have hconst (n : ℕ) : agm (X t) (Y t) = agm (X (2 ^ n * t)) (Y (2 ^ n * t)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, step, pow_succ', mul_assoc]
  have hlim : Tendsto (fun n : ℕ ↦ I * ((2 ^ n * t : ℝ) : ℂ)) atTop (comap im atTop) :=
    tendsto_comap_iff.2 <| by
      simp only [Function.comp_def, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
        zero_add]
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const ht
  have hlim' {f : ℂ → ℂ} (hf : Tendsto f (comap im atTop) (𝓝 1)) :
      Tendsto (fun n : ℕ ↦ ((f (I * ((2 ^ n * t : ℝ) : ℂ))).re ^ 2).toNNReal) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto _).comp
      (((continuous_re.tendsto _).comp (hf.comp hlim)).pow 2)
  have hX : Tendsto (fun n : ℕ ↦ X (2 ^ n * t)) atTop (𝓝 1) :=
    hlim' tendsto_jacobiThetaThree_zero_comap_im_atTop
  have hY : Tendsto (fun n : ℕ ↦ Y (2 ^ n * t)) atTop (𝓝 1) :=
    hlim' tendsto_jacobiThetaFour_zero_comap_im_atTop
  apply le_antisymm
  · simpa using ge_of_tendsto' (hX.max hY) fun n ↦ (hconst n) ▸ NNReal.agm_le_max
  · simpa using le_of_tendsto' (hX.min hY) fun n ↦ (hconst n) ▸ NNReal.min_le_agm

/-! ### Jacobi's formula `K = (π/2) θ₃²` and the inversion -/

/-- **Jacobi's formula** in real form: `K(k) = (π/2) θ₃²(0|it)` for `t > 0`, where
`k = k(it)`. -/
theorem legendreK_thetaModulus_I_mul_re {t : ℝ} (ht : 0 < t) :
    legendreK (thetaModulus (I * t)).re = π / 2 * (jacobiThetaThree 0 (I * t)).re ^ 2 := by
  set a := (jacobiThetaThree 0 (I * t)).re
  set b := (jacobiThetaFour 0 (I * t)).re
  have ha : 0 < a := one_pos.trans_le (one_le_jacobiThetaThree_zero_I_mul_re ht)
  have hk := thetaModulus_I_mul_re_lt_one t
  have hk₀ := thetaModulus_I_mul_re_pos ht
  have hx : (1 : NNReal) = (a ^ 2).toNNReal⁻¹ * (a ^ 2).toNNReal :=
    (inv_mul_cancel₀ (by simpa using ha.ne')).symm
  have hy : (b ^ 2 / a ^ 2).toNNReal = (a ^ 2).toNNReal⁻¹ * (b ^ 2).toNNReal := by
    rw [Real.toNNReal_div (sq_nonneg _), div_eq_inv_mul]
  have hM : agm 1 (√(1 - (thetaModulus (I * t)).re ^ 2)).toNNReal = (a ^ 2).toNNReal⁻¹ := by
    rw [← thetaComplModulus_I_mul_re_eq_sqrt ht, thetaComplModulus_I_mul_re, hy, hx,
      NNReal.agm_mul_distrib, agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq ht,
      mul_one]
  rw [legendreK_eq_pi_div_two_mul_agm (by nlinarith), hM, NNReal.coe_inv,
    _root_.Real.coe_toNNReal _ (sq_nonneg _)]
  field_simp

/-- `K(k′)/K(k) = t` for `t > 0`, with `k = k(it)` and `k′ = k′(it)`: the nome `e^{-πt}` is
`exp(-π K(k′)/K(k))`. -/
theorem legendreK_thetaComplModulus_div_legendreK_thetaModulus {t : ℝ} (ht : 0 < t) :
    legendreK (thetaComplModulus (I * t)).re / legendreK (thetaModulus (I * t)).re = t := by
  obtain ⟨a, ha⟩ := conj_eq_iff_real.1 (conj_jacobiThetaThree_zero_I_mul t)
  obtain ⟨a', ha'⟩ := conj_eq_iff_real.1 (conj_jacobiThetaThree_zero_I_mul t⁻¹)
  have h := jacobiThetaThree_zero_I_mul_inv_sq t
  have ha₁ := one_le_jacobiThetaThree_zero_I_mul_re ht
  rw [ha, ha'] at h
  have h' : a' ^ 2 = t * a ^ 2 := by exact_mod_cast h
  rw [← thetaModulus_I_mul_inv, legendreK_thetaModulus_I_mul_re (inv_pos.2 ht),
    legendreK_thetaModulus_I_mul_re ht, ha, ha', ofReal_re, ofReal_re, h']
  rw [ha, ofReal_re] at ha₁
  field_simp

/-- **Jacobi's formula** `K(k) = (π/2) θ₃²(0|it)` and `K(k′) = t K(k)` for `t > 0`, with
`k = k(it)`, `k′ = k′(it)` (DLMF 20.9.2). -/
theorem legendreK_thetaModulus {t : ℝ} (ht : 0 < t) :
    ((legendreK (thetaModulus (I * t)).re : ℝ) : ℂ) = π / 2 * jacobiThetaThree 0 (I * t) ^ 2 ∧
      legendreK (thetaComplModulus (I * t)).re =
        t * legendreK (thetaModulus (I * t)).re := by
  refine ⟨?_, ?_⟩
  · rw [legendreK_thetaModulus_I_mul_re ht]
    push_cast
    rw [conj_eq_iff_re.1 (conj_jacobiThetaThree_zero_I_mul t)]
  · have h := legendreK_thetaComplModulus_div_legendreK_thetaModulus ht
    have := thetaModulus_I_mul_re_lt_one t
    rwa [div_eq_iff (legendreK_pos (by nlinarith [thetaModulus_I_mul_re_pos ht])).ne'] at h

/-- **Jacobi's inversion** on the imaginary axis: every `k ∈ (0, 1)` is `thetaModulus (it)` for
exactly one `t > 0`, namely `t = K(√(1 - k²))/K(k)`. -/
theorem existsUnique_thetaModulus_eq {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    ∃! t : ℝ, 0 < t ∧ thetaModulus (I * t) = k := by
  -- uniqueness: such a `t` is `K(√(1 - k²))/K(k)`
  have key (t : ℝ) (ht : 0 < t) (hkt : thetaModulus (I * t) = k) :
      t = legendreK √(1 - k ^ 2) / legendreK k := by
    have h := legendreK_thetaComplModulus_div_legendreK_thetaModulus ht
    rwa [thetaComplModulus_I_mul_re_eq_sqrt ht, hkt, ofReal_re, eq_comm] at h
  -- existence: the intermediate value theorem for `g(s) = k′(is)`, with `g(1/s) = k(is)`
  set g : ℝ → ℝ := fun s ↦ (thetaComplModulus (I * s)).re
  have hg : Tendsto g atTop (𝓝 1) := by
    simpa [Function.comp_def, g] using (continuous_re.tendsto _).comp
      (tendsto_thetaComplModulus_comap_im_atTop.comp (tendsto_comap_iff.2 <| by
        simp only [Function.comp_def, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
          zero_add]
        exact tendsto_id))
  have hgc : ContinuousOn g (Ioi 0) := fun s hs ↦
    (continuous_re.continuousAt.comp ((differentiableAt_thetaComplModulus
      (by simpa using hs)).continuousAt.comp (by fun_prop))).continuousWithinAt
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ := ((hg.eventually (lt_mem_nhds hk₁)).and
    ((hg.pow 2).eventually (lt_mem_nhds (by nlinarith : 1 - k ^ 2 < 1 ^ 2))) |>.and
    (eventually_gt_atTop 0)).exists
  have hinv : g s⁻¹ < k := by
    have h := thetaModulus_I_mul_re_sq_add_thetaComplModulus_I_mul_re_sq hs
    rw [← thetaComplModulus_I_mul_inv] at h
    exact lt_of_pow_lt_pow_left₀ 2 hk₀.le (by simp only [g] at hs₂ ⊢; linarith)
  have hsub : uIcc s⁻¹ s ⊆ Ioi 0 := fun x hx ↦ (lt_inf_iff.2 ⟨inv_pos.2 hs, hs⟩).trans_le hx.1
  obtain ⟨u, hu, hgu⟩ := intermediate_value_uIcc (hgc.mono hsub)
    (Set.mem_uIcc_of_le hinv.le hs₁.le)
  have hu₀ : 0 < u := hsub hu
  have hku : thetaModulus (I * ↑u⁻¹) = k := by
    rw [thetaModulus_I_mul_inv, ← conj_eq_iff_re.1 (conj_thetaComplModulus_I_mul u)]
    exact congrArg _ hgu
  exact ⟨u⁻¹, ⟨inv_pos.2 hu₀, hku⟩, fun t ⟨ht, hkt⟩ ↦ by
    rw [key t ht hkt, key _ (inv_pos.2 hu₀) hku]⟩

end TauCeti
