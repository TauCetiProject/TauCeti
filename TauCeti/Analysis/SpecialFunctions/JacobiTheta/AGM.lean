/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.ImaginaryAxis
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Landen
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity

/-!
# The arithmetic-geometric mean, Jacobi's formula and inversion

For `t > 0` write `k = k(it)` and `k′ = k′(it)` for the modulus and complementary modulus.

The duplication identities `θ₃²(0|τ) + θ₄²(0|τ) = 2 θ₃²(0|2τ)` and `θ₃(0|τ) θ₄(0|τ) = θ₄²(0|2τ)`
say that one step of the arithmetic-geometric mean maps `(θ₃²(0|it), θ₄²(0|it))` to
`(θ₃²(0|2it), θ₄²(0|2it))`. Since both theta constants tend to `1` as `t → ∞`, the AGM of the pair
is `1`, and Gauss's formula `K(k) = π / (2 M(1, k′))` gives **Jacobi's formula**
`K(k) = (π/2) θ₃²(0|it)` (DLMF 20.9.2). Combined with `θ₃²(0|i/t) = t θ₃²(0|it)` it gives
`K(k′) = t K(k)`, so `t = K(k′)/K(k)` and the nome is `q = e^{-πt} = exp(-π K(k′)/K(k))`.

Consequently every `k ∈ (0, 1)` is `k(it)` for exactly one `t > 0` (**Jacobi's inversion** on the
imaginary axis): existence by the intermediate value theorem, uniqueness because `t = K(k′)/K(k)`
with `k′ = √(1 - k²)`.

## Prerequisites

`TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity` supplies the limits of both
theta constants at imaginary infinity. `TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus`
supplies the limit and differentiability of the complementary modulus.

## Main results

* `Real.agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq_two_mul`: the AGM
  is invariant under doubling the imaginary argument;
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

/-! ### The arithmetic-geometric mean -/

/-- **The AGM step on the imaginary axis**: by the duplication formulas
`θ₃²(0|τ) + θ₄²(0|τ) = 2 θ₃²(0|2τ)` and `θ₃(0|τ) θ₄(0|τ) = θ₄²(0|2τ)`, one step of the
arithmetic-geometric mean maps `(θ₃²(0|is), θ₄²(0|is))` to `(θ₃²(0|2is), θ₄²(0|2is))`, so both
pairs have the same AGM, for every real `s`. -/
theorem _root_.Real.agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq_two_mul
    (s : ℝ) :
    agm ((jacobiThetaThree 0 (I * s)).re ^ 2).toNNReal
        ((jacobiThetaFour 0 (I * s)).re ^ 2).toNNReal =
      agm ((jacobiThetaThree 0 (I * ↑(2 * s))).re ^ 2).toNNReal
        ((jacobiThetaFour 0 (I * ↑(2 * s))).re ^ 2).toNNReal := by
  obtain ⟨a, ha⟩ := conj_eq_iff_real.1 (Real.conj_jacobiThetaThree_zero_I_mul s)
  obtain ⟨b, hb⟩ := conj_eq_iff_real.1 (Real.conj_jacobiThetaFour_zero_I_mul s)
  obtain ⟨a', ha'⟩ := conj_eq_iff_real.1 (Real.conj_jacobiThetaThree_zero_I_mul (2 * s))
  obtain ⟨b', hb'⟩ := conj_eq_iff_real.1 (Real.conj_jacobiThetaFour_zero_I_mul (2 * s))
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
    Real.agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq_two_mul s
  have hconst (n : ℕ) : agm (X t) (Y t) = agm (X (2 ^ n * t)) (Y (2 ^ n * t)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, step, pow_succ', mul_assoc]
  have hlim : Tendsto (fun n : ℕ ↦ I * ((2 ^ n * t : ℝ) : ℂ)) atTop (comap im atTop) :=
    tendsto_I_mul_comap_im_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const ht)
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
  have hk := Real.thetaModulus_I_mul_re_lt_one t
  have hk₀ := thetaModulus_I_mul_re_pos ht
  have hx : (1 : NNReal) = (a ^ 2).toNNReal⁻¹ * (a ^ 2).toNNReal :=
    (inv_mul_cancel₀ (by simpa using ha.ne')).symm
  have hy : (b ^ 2 / a ^ 2).toNNReal = (a ^ 2).toNNReal⁻¹ * (b ^ 2).toNNReal := by
    rw [Real.toNNReal_div (sq_nonneg _), div_eq_inv_mul]
  have hM : agm 1 (√(1 - (thetaModulus (I * t)).re ^ 2)).toNNReal = (a ^ 2).toNNReal⁻¹ := by
    rw [← thetaComplModulus_I_mul_re_eq_sqrt ht, Real.thetaComplModulus_I_mul_re, hy, hx,
      NNReal.agm_mul_distrib, agm_jacobiThetaThree_zero_I_mul_sq_jacobiThetaFour_zero_I_mul_sq ht,
      mul_one]
  rw [legendreK_eq_pi_div_two_mul_agm (by nlinarith), hM, NNReal.coe_inv,
    _root_.Real.coe_toNNReal _ (sq_nonneg _)]
  field_simp

/-- `K(k′)/K(k) = t` for `t > 0`, with `k = k(it)` and `k′ = k′(it)`: the nome `e^{-πt}` is
`exp(-π K(k′)/K(k))`. -/
theorem legendreK_thetaComplModulus_div_legendreK_thetaModulus {t : ℝ} (ht : 0 < t) :
    legendreK (thetaComplModulus (I * t)).re / legendreK (thetaModulus (I * t)).re = t := by
  obtain ⟨a, ha⟩ := conj_eq_iff_real.1 (Real.conj_jacobiThetaThree_zero_I_mul t)
  obtain ⟨a', ha'⟩ := conj_eq_iff_real.1 (Real.conj_jacobiThetaThree_zero_I_mul t⁻¹)
  have h := Real.jacobiThetaThree_zero_I_mul_inv_sq t
  have ha₁ := one_le_jacobiThetaThree_zero_I_mul_re ht
  rw [ha, ha'] at h
  have h' : a' ^ 2 = t * a ^ 2 := by exact_mod_cast h
  rw [← Real.thetaModulus_I_mul_inv, legendreK_thetaModulus_I_mul_re (inv_pos.2 ht),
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
    rw [conj_eq_iff_re.1 (Real.conj_jacobiThetaThree_zero_I_mul t)]
  · have h := legendreK_thetaComplModulus_div_legendreK_thetaModulus ht
    have := Real.thetaModulus_I_mul_re_lt_one t
    rwa [div_eq_iff (legendreK_pos (by nlinarith [thetaModulus_I_mul_re_pos ht])).ne'] at h

/-- **Jacobi's inversion** on the imaginary axis: every `k ∈ (0, 1)` is `thetaModulus (it)` for
exactly one `t > 0`. To compute it, combine
`TauCeti.legendreK_thetaComplModulus_div_legendreK_thetaModulus` with
`TauCeti.thetaComplModulus_I_mul_re_eq_sqrt`. -/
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
      (tendsto_thetaComplModulus_comap_im_atTop.comp tendsto_I_mul_comap_im_atTop)
  have hgc : ContinuousOn g (Ioi 0) := fun s hs ↦
    (continuous_re.continuousAt.comp ((differentiableAt_thetaComplModulus
      (by simpa using hs)).continuousAt.comp (by fun_prop))).continuousWithinAt
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ := ((hg.eventually (lt_mem_nhds hk₁)).and
    ((hg.pow 2).eventually (lt_mem_nhds (by nlinarith : 1 - k ^ 2 < 1 ^ 2))) |>.and
    (eventually_gt_atTop 0)).exists
  have hinv : g s⁻¹ < k := by
    have h := thetaModulus_I_mul_re_sq_add_thetaComplModulus_I_mul_re_sq hs
    rw [← Real.thetaComplModulus_I_mul_inv] at h
    exact lt_of_pow_lt_pow_left₀ 2 hk₀.le (by simp only [g] at hs₂ ⊢; linarith)
  have hsub : uIcc s⁻¹ s ⊆ Ioi 0 := fun x hx ↦ (lt_inf_iff.2 ⟨inv_pos.2 hs, hs⟩).trans_le hx.1
  obtain ⟨u, hu, hgu⟩ := intermediate_value_uIcc (hgc.mono hsub)
    (Set.mem_uIcc_of_le hinv.le hs₁.le)
  have hu₀ : 0 < u := hsub hu
  have hku : thetaModulus (I * ↑u⁻¹) = k := by
    rw [Real.thetaModulus_I_mul_inv, ← conj_eq_iff_re.1 (Real.conj_thetaComplModulus_I_mul u)]
    exact congrArg _ hgu
  exact ⟨u⁻¹, ⟨inv_pos.2 hu₀, hku⟩, fun t ⟨ht, hkt⟩ ↦ by
    rw [key t ht hkt, key _ (inv_pos.2 hu₀) hku]⟩

end TauCeti
