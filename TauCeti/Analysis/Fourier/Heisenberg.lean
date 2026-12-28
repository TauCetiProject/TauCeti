/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Heisenberg's uncertainty inequality

Let `V` be a real inner product space of finite dimension `n ≥ 1`, and let `f` be a Schwartz
function on `V` with values in a complex Hilbert space. Heisenberg's inequality bounds the mass
`∫ ‖f‖²` by the second moments of `‖f‖²` about any point `y` and of `‖𝓕 f‖²` about any point `z`:
`(∫ ‖f‖²)² ≤ (4π/n)² (∫ ‖x - y‖² ‖f(x)‖² dx) (∫ ‖ξ - z‖² ‖𝓕 f(ξ)‖² dξ)`.

The proof gives a sharper statement for each direction `v`, with the moments of `⟪x - y, v⟫` and
`⟪ξ - z, v⟫`. Let `X f = ⟪· - y, v⟫ f` and `D f = ∂_v f - 2πi ⟪z, v⟫ f`. Integrating by parts in the
direction `v` gives `‖v‖² ∫ ‖f‖² = -2 Re ∫ ⟪X f, D f⟫`: the term of `D f` with the centre `z` does
not contribute, because `⟪f, 2πi ⟪z, v⟫ f⟫` is purely imaginary. By the Cauchy–Schwarz inequality
this is at most `2 ‖X f‖₂ ‖D f‖₂`. The Fourier transform of `D f` is `2πi ⟪ξ - z, v⟫ 𝓕 f(ξ)`, so
Plancherel's theorem turns `‖D f‖₂` into a moment of `𝓕 f`. The inequality in dimension `n` is the
sum over an orthonormal basis. No translation or modulation of `f` is needed.

Equality holds exactly for the modulated Gaussians `f(x) = e^{2πi⟪x, z⟫} e^{-B‖x - y‖²} A` with
`B > 0`. For an orthonormal basis and `t = n ∫ ‖f‖² / (2 ∫ ‖x - y‖² ‖f‖²)`, the sum over the basis
directions of `‖t X f + D f‖₂²` is a positive multiple of the gap in the inequality, so equality
forces `D f = -t X f` in every direction. Then `e^{-2πi⟪x, z⟫} e^{(t/2)‖x - y‖²} f(x)` has zero
derivative and is constant. Conversely, a modulated Gaussian satisfies `D f = -2B X f` in every
direction, which turns each step of the proof into an equality.

## Main results

* `SchwartzMap.sq_norm_sq_mul_integral_norm_sq_le`: the inequality in one direction,
  `(‖v‖² ∫ ‖f‖²)² ≤ (4π)² (∫ ⟪x - y, v⟫² ‖f(x)‖² dx) (∫ ⟪ξ - z, v⟫² ‖𝓕 f(ξ)‖² dξ)`.
* `SchwartzMap.sq_integral_norm_sq_le`: Heisenberg's inequality in dimension `n ≥ 1`.
* `SchwartzMap.sq_integral_norm_sq_eq_iff`: equality holds exactly for modulated Gaussians.

## References

* E. M. Stein and R. Shakarchi, *Fourier Analysis: An Introduction*, Chapter 5, Theorem 4.1,
  pp. 158–159 (dimension one, with the equality case for `y = z = 0`), and Chapter 6, Exercise 6,
  p. 209 (dimension `n`).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Exercise 2.2.13, pp. 118–119.
* The proof by integration by parts in the directions of an orthonormal basis is adapted from
  B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Fourier/Uncertainty.lean`.
-/

public section

open MeasureTheory Module
open scoped FourierTransform LineDeriv Real SchwartzMap InnerProductSpace

namespace SchwartzMap

variable {V F H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Schwartz function `x ↦ ⟪x - y, v⟫ f(x)`, written `X f` below. -/
private noncomputable def position (v y : V) (f : 𝓢(V, F)) : 𝓢(V, F) :=
  smulLeftCLM F (fun x ↦ ⟪x - y, v⟫_ℝ) f

/-- The defining formula of `position`. -/
private theorem position_apply (v y : V) (f : 𝓢(V, F)) (x : V) :
    position v y f x = ⟪x - y, v⟫_ℝ • f x :=
  smulLeftCLM_apply_apply (by simp only [inner_sub_left]; fun_prop) f x

/-- Pull the real factor of `position` out of the first slot of the inner product. -/
private theorem inner_position_left (v y : V) (f : 𝓢(V, H)) (x : V) (w : H) :
    ⟪position v y f x, w⟫_ℂ = (⟪x - y, v⟫_ℝ : ℂ) * ⟪f x, w⟫_ℂ := by
  rw [position_apply, inner_smul_left_eq_smul, ← Complex.coe_smul, smul_eq_mul]

/-- The pointwise square of the norm of `position v y f`. -/
private theorem norm_position_apply_sq (v y : V) (f : 𝓢(V, F)) (x : V) :
    ‖position v y f x‖ ^ 2 = ⟪x - y, v⟫_ℝ ^ 2 * ‖f x‖ ^ 2 := by
  rw [position_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The Schwartz function `∂_v f - 2πi ⟪z, v⟫ f`, written `D f` below. -/
private noncomputable def momentum (v z : V) (f : 𝓢(V, F)) : 𝓢(V, F) :=
  ∂_{v} f - (2 * π * Complex.I * ⟪z, v⟫_ℝ : ℂ) • f

/-- The line derivative of `X f` in the direction `v` is `‖v‖² f + X ∂_v f`. -/
private theorem lineDerivOp_position (v y : V) (f : 𝓢(V, F)) :
    ∂_{v} (position v y f) = (‖v‖ ^ 2 : ℝ) • f + position v y (∂_{v} f) := by
  have hg : (fun x ↦ ⟪x - y, v⟫_ℝ).HasTemperateGrowth := by
    simp only [inner_sub_left]; fun_prop
  have hd (x : V) : fderiv ℝ (fun x ↦ ⟪x - y, v⟫_ℝ) x v = ‖v‖ ^ 2 := by
    rw [fderiv_inner_apply ℝ (by fun_prop) (by fun_prop)]
    simp [fderiv_sub_const]
  ext x
  unfold position
  rw [lineDerivOp_smulLeftCLM f hg, add_apply, add_apply, smul_apply,
    smulLeftCLM_apply_apply (hg.fderiv_apply v), hd]

/-- The phase-Gaussian factor `x ↦ exp (κ ⟪x, z⟫ + β ‖x - y‖²)` has a derivative which, in the
direction `v`, multiplies it by `κ ⟪v, z⟫ + 2β ⟪x - y, v⟫`. -/
private theorem hasFDerivAt_cexp_inner_add_norm_sq (κ : ℂ) (β : ℝ) (y z x : V) :
    ∃ L : V →L[ℝ] ℂ,
      HasFDerivAt (fun x ↦ Complex.exp (κ * ⟪x, z⟫_ℝ + (β * ‖x - y‖ ^ 2 : ℝ))) L x ∧
        ∀ v, L v = Complex.exp (κ * ⟪x, z⟫_ℝ + (β * ‖x - y‖ ^ 2 : ℝ)) *
          (κ * ⟪v, z⟫_ℝ + (2 * β * ⟪x - y, v⟫_ℝ : ℝ)) := by
  have h1 : HasFDerivAt (fun x : V ↦ ⟪x, z⟫_ℝ) (innerSL ℝ z) x := by
    simpa [real_inner_comm] using (innerSL ℝ z).hasFDerivAt
  have h2 := ((hasFDerivAt_id x).sub_const y).norm_sq.const_mul β
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp x h1).const_mul κ).add
    (Complex.ofRealCLM.hasFDerivAt.comp x h2)
  refine ⟨_, h.cexp, fun v ↦ ?_⟩
  simp [real_inner_comm z v, inner_sub_left]
  ring

/-- A modulated Gaussian `f(x) = e^{2πi⟪x, z⟫} e^{-B‖x - y‖²} A` satisfies `D f = -2B X f` in
every direction. -/
private theorem momentum_eq_of_apply_eq (f : 𝓢(V, H)) {y z : V} {A : H} {B : ℝ}
    (hf : ∀ x, f x = (Complex.exp (2 * π * Complex.I * ⟪x, z⟫_ℝ) *
      Complex.exp ((-(B * ‖x - y‖ ^ 2) : ℝ) : ℂ)) • A) (v : V) :
    momentum v z f = -((2 * B : ℝ) : ℂ) • position v y f := by
  have hE (x : V) : Complex.exp (2 * π * Complex.I * ⟪x, z⟫_ℝ) *
      Complex.exp ((-(B * ‖x - y‖ ^ 2) : ℝ) : ℂ) =
      Complex.exp (2 * π * Complex.I * ⟪x, z⟫_ℝ + (-B * ‖x - y‖ ^ 2 : ℝ)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hf' : ⇑f = fun x ↦
      Complex.exp (2 * π * Complex.I * ⟪x, z⟫_ℝ + (-B * ‖x - y‖ ^ 2 : ℝ)) • A := by
    funext x
    rw [hf, hE]
  ext x
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_cexp_inner_add_norm_sq (2 * π * Complex.I) (-B) y z x
  have hd : ∂_{v} f x = L v • A := by
    rw [lineDerivOp_apply_eq_fderiv, hf', (hL.smul_const A).fderiv]
    simp
  rw [momentum, sub_apply, smul_apply, hd, hLv, smul_apply, position_apply, hf x, hE,
    ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  rw [real_inner_comm z v]
  push_cast
  ring

/-- If `D f = -t X f` in the directions of a basis, then `f` is a modulated Gaussian
`f(x) = e^{2πi⟪x, z⟫} e^{-(t/2)‖x - y‖²} A`: the product `e^{-2πi⟪x, z⟫} e^{(t/2)‖x - y‖²} f(x)`
has zero derivative, so it is a constant `A`. -/
private theorem exists_apply_eq_of_momentum_eq {ι : Type*} (b : Module.Basis ι ℝ V)
    (f : 𝓢(V, H)) {y z : V} {t : ℝ}
    (h : ∀ i, momentum (b i) z f = -(t : ℂ) • position (b i) y f) :
    ∃ A : H, ∀ x, f x = (Complex.exp (2 * π * Complex.I * ⟪x, z⟫_ℝ) *
      Complex.exp ((-(t / 2 * ‖x - y‖ ^ 2) : ℝ) : ℂ)) • A := by
  set e : V → ℂ := fun x ↦
    Complex.exp (-(2 * π * Complex.I) * ⟪x, z⟫_ℝ + (t / 2 * ‖x - y‖ ^ 2 : ℝ)) with he
  have hg (x : V) : HasFDerivAt (fun x ↦ e x • f x) (0 : V →L[ℝ] H) x := by
    obtain ⟨L, hL, hLv⟩ :=
      hasFDerivAt_cexp_inner_add_norm_sq (-(2 * π * Complex.I)) (t / 2) y z x
    convert hL.smul (f.differentiableAt (x := x)).hasFDerivAt using 1
    -- The derivative of `e • f` vanishes on the basis, by the hypothesis on `D f`.
    have hval (i : ι) : e x • fderiv ℝ f x (b i) + L (b i) • f x = 0 := by
      have hi := congrArg (· x) (h i)
      simp only [momentum, position_apply, sub_apply, smul_apply] at hi
      rw [← lineDerivOp_apply_eq_fderiv, eq_add_of_sub_eq' hi, hLv, real_inner_comm z (b i),
        ← Complex.coe_smul, he]
      push_cast
      module
    exact ContinuousLinearMap.coe_injective (b.ext fun i ↦ by simpa [he] using (hval i).symm)
  have hconst (x : V) : e x • f x = e y • f y :=
    is_const_of_fderiv_eq_zero (fun x ↦ (hg x).differentiableAt) (fun x ↦ (hg x).fderiv) x y
  refine ⟨e y • f y, fun x ↦ ?_⟩
  have hinv : Complex.exp (2 * π * Complex.I * ⟪x, z⟫_ℝ) *
      Complex.exp ((-(t / 2 * ‖x - y‖ ^ 2) : ℝ) : ℂ) * e x = 1 := by
    rw [he, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [← hconst x, smul_smul, hinv, one_smul]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Integration by parts.** `‖v‖² ∫ ‖f‖² = -2 Re ∫ ⟪X f, D f⟫`. -/
private theorem norm_sq_mul_integral_norm_sq_eq (f : 𝓢(V, H)) (v y z : V) :
    ‖v‖ ^ 2 * ∫ x, ‖f x‖ ^ 2 =
      -(2 * (⟪(position v y f).toLp 2, (momentum v z f).toLp 2⟫_ℂ).re) := by
  set X := position v y f with hX
  -- `∫ ⟪X f, ∂_v f⟫ = -∫ ⟪∂_v (X f), f⟫`, and `⟪∂_v (X f), f⟫ = ‖v‖² ‖f‖² + conj ⟪X f, ∂_v f⟫`.
  have hibp := integral_inner_lineDerivOp_right_eq_neg_left (𝕜 := ℂ) (μ := volume) X f v
  have hpt (x : V) : ⟪∂_{v} X x, f x⟫_ℂ =
      ((‖v‖ ^ 2 * ‖f x‖ ^ 2 : ℝ) : ℂ) + (starRingEnd ℂ) ⟪X x, ∂_{v} f x⟫_ℂ := by
    rw [hX, lineDerivOp_position, add_apply, smul_apply, inner_add_left,
      inner_smul_left_eq_smul, ← Complex.coe_smul, smul_eq_mul]
    simp [inner_position_left, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hf : Integrable fun x ↦ ‖f x‖ ^ 2 := by
    simpa using f.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  simp_rw [hpt] at hibp
  rw [integral_add (hf.const_mul _).ofReal
    ((integrable_inner (∂_{v} f) X).congr
      (.of_forall fun x ↦ (inner_conj_symm _ _).symm)), integral_conj, integral_complex_ofReal,
    integral_const_mul] at hibp
  -- The term of `D f` with the centre `z` is `2πi ⟪z, v⟫ ∫ ⟪X f, f⟫`, with zero real part.
  have hc : (∫ x, ⟪X x, f x⟫_ℂ) = ((∫ x, ⟪x - y, v⟫_ℝ * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [hX, inner_position_left, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hmom : ⟪X.toLp 2, (momentum v z f).toLp 2⟫_ℂ = (∫ x, ⟪X x, ∂_{v} f x⟫_ℂ) -
      (2 * π * Complex.I * ⟪z, v⟫_ℝ : ℂ) * ∫ x, ⟪X x, f x⟫_ℂ := by
    rw [momentum, ← toLpCLM_apply (𝕜 := ℂ) (f := ∂_{v} f - _), map_sub, map_smul,
      inner_sub_right, inner_smul_right]
    simp only [toLpCLM_apply, inner_toL2_toL2_eq]
  rw [hmom, hc]
  have hre := congrArg Complex.re hibp
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.conj_re] at hre
  simp
  linarith

/-- The squared `L²` norm of `X f` is the second moment of `‖f‖²` in the direction `v`. -/
private theorem norm_toLp_position_sq (f : 𝓢(V, H)) (v y : V) :
    ‖(position v y f).toLp 2‖ ^ 2 = ∫ x, ⟪x - y, v⟫_ℝ ^ 2 * ‖f x‖ ^ 2 := by
  simp [norm_toLp_sq, norm_position_apply_sq]

/-- **Plancherel's theorem** for `D f`: its squared `L²` norm is `(2π)²` times the second moment of
`‖𝓕 f‖²` in the direction `v`. -/
private theorem norm_toLp_momentum_sq [CompleteSpace H] (f : 𝓢(V, H)) (v z : V) :
    ‖(momentum v z f).toLp 2‖ ^ 2 =
      (2 * π) ^ 2 * ∫ ξ, ⟪ξ - z, v⟫_ℝ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  have h (ξ : V) : 𝓕 (momentum v z f) ξ = (2 * π * Complex.I : ℂ) • position v z (𝓕 f) ξ := by
    simp [momentum, fourier_lineDerivOp_apply, position_apply, inner_sub_left, sub_smul,
      smul_sub, mul_smul, FourierTransform.fourier_sub, FourierTransform.fourier_smul]
  rw [norm_toLp_sq, ← integral_norm_sq_fourier, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp [h, norm_smul, mul_pow, norm_position_apply_sq, abs_of_pos Real.pi_pos]

/-- **Heisenberg's inequality in one direction.** For a Schwartz function `f` with values in a
complex Hilbert space, a direction `v` and centres `y` and `z`,
`(‖v‖² ∫ ‖f‖²)² ≤ (4π)² (∫ ⟪x - y, v⟫² ‖f(x)‖² dx) (∫ ⟪ξ - z, v⟫² ‖𝓕 f(ξ)‖² dξ)`. -/
theorem sq_norm_sq_mul_integral_norm_sq_le [CompleteSpace H] (f : 𝓢(V, H)) (v y z : V) :
    (‖v‖ ^ 2 * ∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π) ^ 2 * (∫ x, ⟪x - y, v⟫_ℝ ^ 2 * ‖f x‖ ^ 2) *
      ∫ ξ, ⟪ξ - z, v⟫_ℝ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  set X := (position v y f).toLp 2 with hX
  set D := (momentum v z f).toLp 2 with hD
  calc (‖v‖ ^ 2 * ∫ x, ‖f x‖ ^ 2) ^ 2 = 4 * (⟪X, D⟫_ℂ).re ^ 2 := by
        rw [norm_sq_mul_integral_norm_sq_eq f v y z]
        ring
    _ ≤ 4 * (‖X‖ * ‖D‖) ^ 2 := by
        rw [← sq_abs]
        gcongr
        exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm X D)
    _ = _ := by
        rw [mul_pow, hX, hD, norm_toLp_position_sq, norm_toLp_momentum_sq]
        ring

/-- **Heisenberg's uncertainty inequality.** For a Schwartz function `f` on a real inner product
space of finite dimension `n ≥ 1`, with values in a complex Hilbert space, and for any `y` and `z`,
`(∫ ‖f‖²)² ≤ (4π/n)² (∫ ‖x - y‖² ‖f(x)‖² dx) (∫ ‖ξ - z‖² ‖𝓕 f(ξ)‖² dξ)`. -/
theorem sq_integral_norm_sq_le [Nontrivial V] [CompleteSpace H] (f : 𝓢(V, H)) (y z : V) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π / finrank ℝ V) ^ 2 *
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ V
  let A (i : Fin (finrank ℝ V)) : ℝ := ∫ x, ⟪x - y, b i⟫_ℝ ^ 2 * ‖f x‖ ^ 2
  let B (i : Fin (finrank ℝ V)) : ℝ := ∫ ξ, ⟪ξ - z, b i⟫_ℝ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  have hA (i) : 0 ≤ A i := integral_nonneg fun _ ↦ by positivity
  have hB (i) : 0 ≤ B i := integral_nonneg fun _ ↦ by positivity
  have hn : (0 : ℝ) < finrank ℝ V := mod_cast finrank_pos
  have hsum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun _ ↦ ∫ x, ‖f x‖ ^ 2) (f := fun i ↦ (4 * π) ^ 2 * A i) (g := B)
    (fun i _ ↦ mul_nonneg (sq_nonneg _) (hA i)) (fun i _ ↦ hB i) (fun i _ ↦ by
      simpa [A, B] using f.sq_norm_sq_mul_integral_norm_sq_le (b i) y z)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    ← Finset.mul_sum, sum_integral_inner_sq_mul_norm_sq (ν := volume) f b y,
    sum_integral_inner_sq_mul_norm_sq (ν := volume) (𝓕 f) b z] at hsum
  rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  exact hsum

/-! ### The equality case -/

/-- Summed over an orthonormal basis, the squared `L²` norms of `X f` give the second moment of
`‖f‖²` about `y`. -/
private theorem sum_norm_toLp_position_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (f : 𝓢(V, H)) (y : V) :
    ∑ i, ‖(position (b i) y f).toLp 2‖ ^ 2 = ∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2 := by
  simp only [norm_toLp_position_sq]
  exact sum_integral_inner_sq_mul_norm_sq (ν := volume) f b y

/-- Summed over an orthonormal basis, the squared `L²` norms of `D f` give `(2π)²` times the
second moment of `‖𝓕 f‖²` about `z`. -/
private theorem sum_norm_toLp_momentum_sq [CompleteSpace H] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (f : 𝓢(V, H)) (z : V) :
    ∑ i, ‖(momentum (b i) z f).toLp 2‖ ^ 2 =
      (2 * π) ^ 2 * ∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  simp only [norm_toLp_momentum_sq, ← Finset.mul_sum]
  rw [sum_integral_inner_sq_mul_norm_sq (ν := volume) (𝓕 f) b z]

/-- The relation `D f = -t X f` between Schwartz functions passes to their classes in `L²`. -/
private theorem toLp_momentum_eq_neg_smul (f : 𝓢(V, H)) {v y z : V} {t : ℝ}
    (h : momentum v z f = -(t : ℂ) • position v y f) :
    (momentum v z f).toLp 2 = -(t : ℂ) • (position v y f).toLp 2 := by
  rw [h, ← toLpCLM_apply (𝕜 := ℂ), map_smul, toLpCLM_apply]

/-- If `D f = -t X f` in the directions of an orthonormal basis, then equality holds in
Heisenberg's inequality, in the form `(n ∫ ‖f‖²)² = (4π)² (∫ ‖x - y‖² ‖f‖²) (∫ ‖ξ - z‖² ‖𝓕 f‖²)`.
Indeed `‖v‖² ∫ ‖f‖² = -2 Re ⟪X, D⟫ = 2t ‖X‖²` and `‖D‖² = t² ‖X‖²` in each direction. -/
private theorem sq_card_mul_integral_norm_sq_eq_of_momentum_eq [CompleteSpace H] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ V) (f : 𝓢(V, H)) {y z : V} {t : ℝ}
    (h : ∀ i, momentum (b i) z f = -(t : ℂ) • position (b i) y f) :
    (Fintype.card ι * ∫ x, ‖f x‖ ^ 2) ^ 2 = (4 * π) ^ 2 *
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  set N := ∫ x, ‖f x‖ ^ 2
  set X := fun i ↦ (position (b i) y f).toLp 2
  have hN (i : ι) : N = 2 * t * ‖X i‖ ^ 2 := by
    have := norm_sq_mul_integral_norm_sq_eq f (b i) y z
    rw [toLp_momentum_eq_neg_smul f (h i), inner_smul_right, ← Complex.ofReal_neg,
      Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, one_mul] at this
    refine this.trans ?_
    ring
  have hB : t ^ 2 * ∑ i, ‖X i‖ ^ 2 = (2 * π) ^ 2 * ∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
    rw [← sum_norm_toLp_momentum_sq b f z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toLp_momentum_eq_neg_smul f (h i), norm_smul, mul_pow]
    simp [X]
  have hnN : (Fintype.card ι : ℝ) * N = 2 * t * ∑ i, ‖X i‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i _ ↦ hN i
  rw [← sum_norm_toLp_position_sq b f y]
  linear_combination ((Fintype.card ι : ℝ) * N + 2 * t * ∑ i, ‖X i‖ ^ 2) * hnN +
    4 * (∑ i, ‖X i‖ ^ 2) * hB

/-- If equality holds in Heisenberg's inequality in the form
`(n ∫ ‖f‖²)² = (4π)² (∫ ‖x - y‖² ‖f‖²) (∫ ‖ξ - z‖² ‖𝓕 f‖²)`, then `D f = -t X f` in the
directions of an orthonormal basis, for some `t > 0`. With `t = n ∫ ‖f‖² / (2 ∫ ‖x - y‖² ‖f‖²)`,
the sum over the basis of `‖t X + D‖²` vanishes, so each `t X + D` does. -/
private theorem exists_momentum_eq_of_sq_card_mul_integral_norm_sq_eq [CompleteSpace H]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {f : 𝓢(V, H)} {y z : V}
    (h : (Fintype.card ι * ∫ x, ‖f x‖ ^ 2) ^ 2 = (4 * π) ^ 2 *
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, momentum (b i) z f = -(t : ℂ) • position (b i) y f := by
  -- For `f = 0`, or a basis with no vectors, any `t` will do.
  by_cases hf : f = 0
  · exact ⟨1, one_pos, fun i ↦ by simp [hf, momentum, position]⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_pos, isEmptyElim⟩
  set N := ∫ x, ‖f x‖ ^ 2
  set A := ∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2
  set B := ∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  set n : ℝ := (Fintype.card ι : ℝ)
  set X := fun i ↦ (position (b i) y f).toLp 2
  set D := fun i ↦ (momentum (b i) z f).toLp 2
  have hn : 0 < n := by simp [n, Fintype.card_pos]
  have hN : 0 < N := (integral_nonneg fun _ ↦ by positivity).lt_of_ne
    (Ne.symm (integral_norm_sq_eq_zero_iff.not.2 hf))
  have hA : 0 < A := by
    refine (integral_nonneg fun _ ↦ by positivity).lt_of_ne fun hA ↦ ?_
    rw [show A = 0 from hA.symm, mul_zero, zero_mul] at h
    exact (pow_pos (mul_pos hn hN) 2).ne' h
  set t := n * N / (2 * A)
  have hXD (i : ι) : (⟪X i, D i⟫_ℂ).re = -(N / 2) := by
    have := norm_sq_mul_integral_norm_sq_eq f (b i) y z
    rw [b.orthonormal.1 i, one_pow, one_mul] at this
    simp only [X, D]
    linarith
  -- `‖t X + D‖² = t² ‖X‖² - t ∫ ‖f‖² + ‖D‖²` in each direction, and these sum to zero.
  have hterm (i : ι) : ‖(t : ℂ) • X i + D i‖ ^ 2 = t ^ 2 * ‖X i‖ ^ 2 - t * N + ‖D i‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.re_ofReal_mul, hXD, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hXsum : ∑ i, ‖X i‖ ^ 2 = A := sum_norm_toLp_position_sq b f y
  have hDsum : ∑ i, ‖D i‖ ^ 2 = (2 * π) ^ 2 * B := sum_norm_toLp_momentum_sq b f z
  have hsum : ∑ i, ‖(t : ℂ) • X i + D i‖ ^ 2 = 0 := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hXsum,
      hDsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [t]
    field_simp
    linear_combination -h
  refine ⟨t, by positivity, fun i ↦ ?_⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 hsum i
    (Finset.mem_univ i)
  have h0 : toLpCLM ℂ H 2 volume ((t : ℂ) • position (b i) y f + momentum (b i) z f) =
      toLpCLM ℂ H 2 volume 0 := by
    rw [map_zero, map_add, map_smul]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hi)
  rw [← sub_eq_zero, neg_smul, sub_neg_eq_add, add_comm]
  exact injective_toLp two_ne_zero volume h0

/-- **The equality case of Heisenberg's inequality.** For a Schwartz function `f` on a real inner
product space of finite dimension `n ≥ 1`, with values in a complex Hilbert space, and for any `y`
and `z`, equality holds in `sq_integral_norm_sq_le` if and only if `f` is a modulated Gaussian
`f(x) = e^{2πi⟪x, z⟫} e^{-B‖x - y‖²} A` with `A` in the Hilbert space and `B > 0`; `A = 0` is
the case `f = 0`. -/
theorem sq_integral_norm_sq_eq_iff [Nontrivial V] [CompleteSpace H] (f : 𝓢(V, H)) (y z : V) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 = (4 * π / finrank ℝ V) ^ 2 *
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) ↔
      ∃ (A : H) (B : ℝ), 0 < B ∧ ∀ x, f x =
        (Complex.exp (2 * π * Complex.I * ⟪x, z⟫_ℝ) *
          Complex.exp ((-(B * ‖x - y‖ ^ 2) : ℝ) : ℂ)) • A := by
  let b := stdOrthonormalBasis ℝ V
  have hn : (finrank ℝ V : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
  have hcard : ((Fintype.card (Fin (finrank ℝ V)) : ℕ) : ℝ) = finrank ℝ V := by simp
  -- Clear the factor `n` from the equation.
  have key : (∫ x, ‖f x‖ ^ 2) ^ 2 = (4 * π / finrank ℝ V) ^ 2 *
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) ↔
      (Fintype.card (Fin (finrank ℝ V)) * ∫ x, ‖f x‖ ^ 2) ^ 2 = (4 * π) ^ 2 *
        (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
    rw [hcard, div_pow, mul_pow]
    constructor <;> intro h
    · rw [mul_pow, h]
      field_simp
    · field_simp
      linear_combination h
  rw [key]
  constructor
  · intro h
    obtain ⟨t, ht, hrel⟩ := exists_momentum_eq_of_sq_card_mul_integral_norm_sq_eq b h
    obtain ⟨A, hA⟩ := exists_apply_eq_of_momentum_eq b.toBasis f (t := t) (by simpa using hrel)
    exact ⟨A, t / 2, half_pos ht, hA⟩
  · rintro ⟨A, B, -, hf⟩
    exact sq_card_mul_integral_norm_sq_eq_of_momentum_eq b f fun i ↦
      momentum_eq_of_apply_eq f hf (b i)

end SchwartzMap
