/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.RieszThorin
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Riesz–Thorin theorem for real operators on `ℝⁿ`-valued Lebesgue spaces

Let `S₀ : L²(μ; ℝⁿ) → L²(ν; ℝᵐ)` and `S₁ : Lʳ(μ; ℝⁿ) → Lˢ(ν; ℝᵐ)` be bounded real-linear
operators that agree on common elements, with norms at most `M₀` and `M₁`. For `0 < θ < 1` put

`1 / p = (1 - θ) / 2 + θ / r` and `1 / q = (1 - θ) / 2 + θ / s`,

which are finite exponents.

This file proves that `‖S₀ f‖_q ≤ M₀ ^ (1 - θ) (2 M₁) ^ θ ‖f‖_p` for every `f ∈ L² ∩ Lᵖ`
(`TauCeti.eLpNorm_apply_le_rpow_mul_two_mul_rpow_mul_eLpNorm`).

The Riesz–Thorin theorem (`TauCeti.CompatibleCouple.lebesgueMap`) is a statement about complex
scalars; for real operators it holds in general only up to a factor `2`. The factor appears here
only at the endpoint `(r, s)`, raised to the power `θ`: at the endpoint `(2, 2)` the passage to
complex scalars loses nothing. So the constant tends to `M₀` as `θ → 0`, which is what perturbation
arguments around a Hilbert space estimate need, such as Meyers' estimate for elliptic equations
with exponents near `2`.

## The argument

A real operator `S` on `ℝⁿ`-valued functions extends to the complex-linear operator
`S_ℂ (f + i g) = S f + i S g` on `ℂⁿ`-valued functions. Since `‖f + i g‖ ≤ ‖f‖ + ‖g‖` and
the real and imaginary parts of `F` have norm at most `‖F‖`, the extension has norm at most
`2 ‖S‖` on every Lebesgue space. On `L²`, the pointwise identity `|f + i g|² = |f|² + |g|²` for
real vectors `f, g` gives `‖S_ℂ F‖₂² = ‖S (Re F)‖₂² + ‖S (Im F)‖₂² ≤ ‖S‖² ‖F‖₂²`, without loss.
The complex Riesz–Thorin theorem interpolates the two extensions, and on real functions the
interpolated operator is `S₀`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Theorem 1.3.4 and the remarks following its proof on real scalars.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Real and imaginary parts on `ℂⁿ` -/

section Pointwise

/-- The componentwise real part `ℂⁿ → ℝⁿ`. -/
private def reCLM : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun z := WithLp.toLp 2 fun i => (z.ofLp i).re
      map_add' z w := by ext i; simp
      map_smul' c z := by ext i; simp }

/-- The componentwise imaginary part `ℂⁿ → ℝⁿ`. -/
private def imCLM : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun z := WithLp.toLp 2 fun i => (z.ofLp i).im
      map_add' z w := by ext i; simp
      map_smul' c z := by ext i; simp }

/-- The componentwise embedding `ℝⁿ → ℂⁿ`. -/
private def ofRealCLM : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun i => (x.ofLp i : ℂ)
      map_add' x y := by ext i; simp
      map_smul' c x := by ext i; simp }

@[simp]
private theorem ofLp_reCLM (z : EuclideanSpace ℂ ι) (i : ι) :
    (reCLM z).ofLp i = (z.ofLp i).re :=
  rfl

@[simp]
private theorem ofLp_imCLM (z : EuclideanSpace ℂ ι) (i : ι) :
    (imCLM z).ofLp i = (z.ofLp i).im :=
  rfl

@[simp]
private theorem ofLp_ofRealCLM (x : EuclideanSpace ℝ ι) (i : ι) :
    (ofRealCLM x).ofLp i = (x.ofLp i : ℂ) :=
  rfl

private theorem norm_ofRealCLM_add_I_smul_sq (x y : EuclideanSpace ℝ ι) :
    ‖ofRealCLM x + Complex.I • ofRealCLM y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, ofLp_ofRealCLM, smul_eq_mul, Real.norm_eq_abs,
    sq_abs, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im,
    Complex.mul_im]
  ring

private theorem norm_ofRealCLM (x : EuclideanSpace ℝ ι) : ‖ofRealCLM x‖ = ‖x‖ := by
  have h := norm_ofRealCLM_add_I_smul_sq x 0
  rw [map_zero, smul_zero, add_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

private theorem ofRealCLM_reCLM_add_I_smul (z : EuclideanSpace ℂ ι) :
    ofRealCLM (reCLM z) + Complex.I • ofRealCLM (imCLM z) = z := by
  ext i
  simp [mul_comm Complex.I, Complex.re_add_im]

private theorem norm_reCLM_le (z : EuclideanSpace ℂ ι) : ‖reCLM z‖ ≤ ‖z‖ := by
  have h := norm_ofRealCLM_add_I_smul_sq (reCLM z) (imCLM z)
  rw [ofRealCLM_reCLM_add_I_smul] at h
  nlinarith [norm_nonneg (reCLM z), norm_nonneg z, sq_nonneg ‖imCLM z‖]

private theorem norm_imCLM_le (z : EuclideanSpace ℂ ι) : ‖imCLM z‖ ≤ ‖z‖ := by
  have h := norm_ofRealCLM_add_I_smul_sq (reCLM z) (imCLM z)
  rw [ofRealCLM_reCLM_add_I_smul] at h
  nlinarith [norm_nonneg (imCLM z), norm_nonneg z, sq_nonneg ‖reCLM z‖]

private theorem opNorm_reCLM_le : ‖(reCLM : EuclideanSpace ℂ ι →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact norm_reCLM_le z

private theorem opNorm_imCLM_le : ‖(imCLM : EuclideanSpace ℂ ι →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact norm_imCLM_le z

private theorem opNorm_ofRealCLM_le : ‖(ofRealCLM : EuclideanSpace ℝ ι →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul, norm_ofRealCLM]

@[simp]
private theorem reCLM_ofRealCLM (x : EuclideanSpace ℝ ι) : reCLM (ofRealCLM x) = x := by
  ext i
  simp

@[simp]
private theorem imCLM_ofRealCLM (x : EuclideanSpace ℝ ι) : imCLM (ofRealCLM x) = 0 := by
  ext
  simp

private theorem reCLM_smul (c : ℂ) (z : EuclideanSpace ℂ ι) :
    reCLM (c • z) = c.re • reCLM z - c.im • imCLM z := by
  ext i
  simp

private theorem imCLM_smul (c : ℂ) (z : EuclideanSpace ℂ ι) :
    imCLM (c • z) = c.im • reCLM z + c.re • imCLM z := by
  ext i
  simp [add_comm]

end Pointwise

/-! ### Complexification of real operators on Lebesgue spaces -/

section Complexify

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} {a b : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)]

private theorem norm_compLpL_apply_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} (hL : ‖L‖ ≤ 1) (G : Lp E a μ) :
    ‖L.compLpL a μ G‖ ≤ ‖G‖ :=
  ((L.compLpL a μ).le_opNorm G).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((L.norm_compLpL_le).trans hL))

private theorem reCLM_compLpL_smul (c : ℂ) (F : Lp (EuclideanSpace ℂ ι) a μ) :
    reCLM.compLpL a μ (c • F) =
      c.re • reCLM.compLpL a μ F - c.im • imCLM.compLpL a μ F := by
  refine Lp.ext ?_
  filter_upwards [reCLM.coeFn_compLpL (c • F), Lp.coeFn_smul c F,
    Lp.coeFn_sub (c.re • reCLM.compLpL a μ F) (c.im • imCLM.compLpL a μ F),
    Lp.coeFn_smul c.re (reCLM.compLpL a μ F), Lp.coeFn_smul c.im (imCLM.compLpL a μ F),
    reCLM.coeFn_compLpL F, imCLM.coeFn_compLpL F] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.sub_apply, Pi.smul_apply, reCLM_smul]

private theorem imCLM_compLpL_smul (c : ℂ) (F : Lp (EuclideanSpace ℂ ι) a μ) :
    imCLM.compLpL a μ (c • F) =
      c.im • reCLM.compLpL a μ F + c.re • imCLM.compLpL a μ F := by
  refine Lp.ext ?_
  filter_upwards [imCLM.coeFn_compLpL (c • F), Lp.coeFn_smul c F,
    Lp.coeFn_add (c.im • reCLM.compLpL a μ F) (c.re • imCLM.compLpL a μ F),
    Lp.coeFn_smul c.im (reCLM.compLpL a μ F), Lp.coeFn_smul c.re (imCLM.compLpL a μ F),
    reCLM.coeFn_compLpL F, imCLM.coeFn_compLpL F] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.add_apply, Pi.smul_apply, imCLM_smul]

/-- The complex-linear extension `S_ℂ (f + i g) = S f + i S g` of a real operator between
Lebesgue spaces of `ℝⁿ`- and `ℝᵐ`-valued functions. -/
private def complexify (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν) :
    Lp (EuclideanSpace ℂ ι) a μ →L[ℂ] Lp (EuclideanSpace ℂ κ) b ν where
  toFun F := ofRealCLM.compLpL b ν (S (reCLM.compLpL a μ F)) +
    Complex.I • ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F))
  map_add' F G := by
    simp only [map_add, smul_add]
    abel
  map_smul' c F := by
    rw [reCLM_compLpL_smul, imCLM_compLpL_smul]
    simp only [map_sub, map_add, map_smul, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    match_scalars <;> simp only [Complex.coe_algebraMap]
    · ring
    · linear_combination (-(c.im : ℂ)) * Complex.I_sq
  cont := by fun_prop

private theorem complexify_apply
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) :
    complexify S F = ofRealCLM.compLpL b ν (S (reCLM.compLpL a μ F)) +
      Complex.I • ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F)) :=
  rfl

/-- The complexification has norm at most `2 ‖S‖`. -/
private theorem norm_complexify_apply_le
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) : ‖complexify S F‖ ≤ 2 * ‖S‖ * ‖F‖ := by
  have hS (L : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι) (hL : ‖L‖ ≤ 1) :
      ‖ofRealCLM.compLpL b ν (S (L.compLpL a μ F))‖ ≤ ‖S‖ * ‖F‖ := by
    have h₁ := norm_compLpL_apply_le (μ := ν) (a := b) (opNorm_ofRealCLM_le (ι := κ))
      (S (L.compLpL a μ F))
    have h₂ := S.le_opNorm (L.compLpL a μ F)
    have h₃ := norm_compLpL_apply_le (μ := μ) (a := a) hL F
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)))
  rw [complexify_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, two_mul, add_mul]
  exact add_le_add (hS _ opNorm_reCLM_le) (hS _ opNorm_imCLM_le)

/-- A real function, read as a complex one, has real part itself and imaginary part zero. -/
private theorem reCLM_compLpL_ofRealCLM_compLpL (f : Lp (EuclideanSpace ℝ ι) a μ) :
    reCLM.compLpL a μ (ofRealCLM.compLpL a μ f) = f := by
  refine Lp.ext ?_
  filter_upwards [reCLM.coeFn_compLpL (ofRealCLM.compLpL a μ f), ofRealCLM.coeFn_compLpL f]
    with x h₁ h₂
  rw [h₁, h₂, reCLM_ofRealCLM]

private theorem imCLM_compLpL_ofRealCLM_compLpL (f : Lp (EuclideanSpace ℝ ι) a μ) :
    imCLM.compLpL a μ (ofRealCLM.compLpL a μ f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [imCLM.coeFn_compLpL (ofRealCLM.compLpL a μ f), ofRealCLM.coeFn_compLpL f,
    Lp.coeFn_zero (EuclideanSpace ℝ ι) a μ] with x h₁ h₂ h₃
  rw [h₁, h₂, imCLM_ofRealCLM, h₃, Pi.zero_apply]

/-- On real functions the complexification is the operator itself. -/
private theorem complexify_ofRealCLM_compLpL
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (f : Lp (EuclideanSpace ℝ ι) a μ) :
    complexify S (ofRealCLM.compLpL a μ f) = ofRealCLM.compLpL b ν (S f) := by
  rw [complexify_apply, reCLM_compLpL_ofRealCLM_compLpL, imCLM_compLpL_ofRealCLM_compLpL,
    map_zero, map_zero, smul_zero, add_zero]

/-- Two real operators that agree on common elements have complexifications that agree on common
elements. -/
private theorem complexify_ae_eq {a' b' : ℝ≥0∞} [Fact (1 ≤ a')] [Fact (1 ≤ b')]
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (S' : Lp (EuclideanSpace ℝ ι) a' μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b' ν)
    (h : ∀ (f : Lp (EuclideanSpace ℝ ι) a μ) (f' : Lp (EuclideanSpace ℝ ι) a' μ),
      ⇑f =ᵐ[μ] ⇑f' → ⇑(S f) =ᵐ[ν] ⇑(S' f'))
    (F : Lp (EuclideanSpace ℂ ι) a μ) (F' : Lp (EuclideanSpace ℂ ι) a' μ) (hF : ⇑F =ᵐ[μ] ⇑F') :
    ⇑(complexify S F) =ᵐ[ν] ⇑(complexify S' F') := by
  have hpart (L : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι) :
      ⇑(L.compLpL a μ F) =ᵐ[μ] ⇑(L.compLpL a' μ F') := by
    filter_upwards [L.coeFn_compLpL F, L.coeFn_compLpL F', hF] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [complexify_apply, complexify_apply]
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLpL b ν (S (reCLM.compLpL a μ F)))
      (Complex.I • ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F))),
    Lp.coeFn_add (ofRealCLM.compLpL b' ν (S' (reCLM.compLpL a' μ F')))
      (Complex.I • ofRealCLM.compLpL b' ν (S' (imCLM.compLpL a' μ F'))),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F))),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL b' ν (S' (imCLM.compLpL a' μ F'))),
    ofRealCLM.coeFn_compLpL (S (reCLM.compLpL a μ F)),
    ofRealCLM.coeFn_compLpL (S' (reCLM.compLpL a' μ F')),
    ofRealCLM.coeFn_compLpL (S (imCLM.compLpL a μ F)),
    ofRealCLM.coeFn_compLpL (S' (imCLM.compLpL a' μ F')),
    h _ _ (hpart reCLM), h _ _ (hpart imCLM)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  simp only [h₁, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, h₅, h₆, h₇, h₈, h₉, h₁₀]

end Complexify

/-! ### The complexification on `L²` -/

section Two

variable {β : Type*} {mβ : MeasurableSpace β} {ν : Measure β}

/-- For real `A, B ∈ L²`, `‖A + i B‖₂² = ‖A‖₂² + ‖B‖₂²`. -/
private theorem norm_ofRealCLM_compLpL_add_I_smul_sq (A B : Lp (EuclideanSpace ℝ κ) 2 ν) :
    ‖ofRealCLM.compLpL 2 ν A + Complex.I • ofRealCLM.compLpL 2 ν B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← Lp.integral_norm_sq_eq_norm_sq, ← integral_add
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable A)).1 (Lp.memLp A))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable B)).1 (Lp.memLp B))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLpL 2 ν A) (Complex.I • ofRealCLM.compLpL 2 ν B),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL 2 ν B), ofRealCLM.coeFn_compLpL A,
    ofRealCLM.coeFn_compLpL B] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, norm_ofRealCLM_add_I_smul_sq]

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- A complex `L²` function is its real part plus `i` times its imaginary part. -/
private theorem ofRealCLM_compLpL_reCLM_add_I_smul (F : Lp (EuclideanSpace ℂ ι) 2 μ) :
    ofRealCLM.compLpL 2 μ (reCLM.compLpL 2 μ F) +
      Complex.I • ofRealCLM.compLpL 2 μ (imCLM.compLpL 2 μ F) = F := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLpL 2 μ (reCLM.compLpL 2 μ F))
      (Complex.I • ofRealCLM.compLpL 2 μ (imCLM.compLpL 2 μ F)),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL 2 μ (imCLM.compLpL 2 μ F)),
    ofRealCLM.coeFn_compLpL (reCLM.compLpL 2 μ F), ofRealCLM.coeFn_compLpL (imCLM.compLpL 2 μ F),
    reCLM.coeFn_compLpL F, imCLM.coeFn_compLpL F] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, h₅, h₆, ofRealCLM_reCLM_add_I_smul]

/-- On `L²` the complexification has the norm bound of the operator itself. -/
private theorem norm_complexify_apply_le_of_two
    (S : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ κ) 2 ν)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) : ‖complexify S F‖ ≤ ‖S‖ * ‖F‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [complexify_apply, norm_ofRealCLM_compLpL_add_I_smul_sq, mul_pow,
    ← ofRealCLM_compLpL_reCLM_add_I_smul F, norm_ofRealCLM_compLpL_add_I_smul_sq,
    ofRealCLM_compLpL_reCLM_add_I_smul F, mul_add]
  have hle (G : Lp (EuclideanSpace ℝ ι) 2 μ) : ‖S G‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖G‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm G) 2
  exact add_le_add (hle _) (hle _)

end Two

/-! ### Interpolation -/

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [SigmaFinite ν] {r s p q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]

/-- **The Riesz–Thorin theorem for real operators with an `L²` endpoint.** Let
`S₀ : L²(μ; ℝⁿ) → L²(ν; ℝᵐ)` and `S₁ : Lʳ(μ; ℝⁿ) → Lˢ(ν; ℝᵐ)` be bounded real-linear operators
with `‖S₀‖ ≤ M₀` and `‖S₁‖ ≤ M₁` that agree almost everywhere on functions agreeing almost
everywhere. For `0 < θ < 1`, `1 / p = (1 - θ) / 2 + θ / r` and `1 / q = (1 - θ) / 2 + θ / s`,
every `f ∈ L²(μ; ℝⁿ) ∩ Lᵖ(μ; ℝⁿ)` satisfies

`‖S₀ f‖_q ≤ M₀ ^ (1 - θ) (2 M₁) ^ θ ‖f‖_p`.

The factor `2` is the price of real scalars at the endpoint `(r, s)`; there is none at `(2, 2)`. -/
theorem eLpNorm_apply_le_rpow_mul_two_mul_rpow_mul_eLpNorm
    (S₀ : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ κ) 2 ν)
    (S₁ : Lp (EuclideanSpace ℝ ι) r μ →L[ℝ] Lp (EuclideanSpace ℝ κ) s ν)
    (h : ∀ (f₀ : Lp (EuclideanSpace ℝ ι) 2 μ) (f₁ : Lp (EuclideanSpace ℝ ι) r μ),
      ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(S₀ f₀) =ᵐ[ν] ⇑(S₁ f₁))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * r⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹)
    {M₀ M₁ : ℝ≥0} (hM₀ : ‖S₀‖ ≤ M₀) (hM₁ : ‖S₁‖ ≤ M₁) (f : Lp (EuclideanSpace ℝ ι) 2 μ)
    (hf : MemLp f p μ) :
    eLpNorm (S₀ f) q ν ≤ (M₀ ^ (1 - θ) * (2 * M₁) ^ θ : ℝ≥0) * eLpNorm f p μ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq one_le_two Fact.out (Ioo_subset_Icc_self hθ) hp⟩
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq one_le_two Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  have hp_top : p ≠ ∞ := fun h => ENNReal.ofNat_ne_top ((eq_top_iff_of_inv_eq hθ hp).1 h).1
  have hq_top : q ≠ ∞ := fun h => ENNReal.ofNat_ne_top ((eq_top_iff_of_inv_eq hθ hq).1 h).1
  have hT := complexify_ae_eq (μ := μ) (ν := ν) (a := 2) (b := 2) (a' := r) (b' := s) S₀ S₁ h
  -- `f`, read as a complex function in `Lᵖ`.
  have hfp : MemLp (fun x => ofRealCLM (ι := ι) (f x)) p μ := (ofRealCLM (ι := ι)).comp_memLp' hf
  set F : Lp (EuclideanSpace ℂ ι) p μ := hfp.toLp _
  have hF : ⇑F =ᵐ[μ] ⇑(ofRealCLM.compLpL 2 μ f) :=
    hfp.coeFn_toLp.trans (ofRealCLM.coeFn_compLpL f).symm
  -- The interpolated operator maps `F` to `S₀ f`, read as a complex function.
  set T := CompatibleCouple.lebesgueMap (complexify S₀) (complexify S₁) hT hθ hp hp_top hq hq_top
  have hTF : ⇑(T F) =ᵐ[ν] fun x => ofRealCLM (S₀ f x) := by
    filter_upwards [CompatibleCouple.coeFn_lebesgueMap_of_ae_eq_fst _ _ hT hθ hp hp_top hq hq_top
      hF, ofRealCLM.coeFn_compLpL (S₀ f)] with x h₁ h₂
    rw [h₁, complexify_ofRealCLM_compLpL, h₂]
  have hnorm : ‖T F‖ ≤ M₀ ^ (1 - θ) * (2 * M₁) ^ θ * ‖F‖ :=
    CompatibleCouple.norm_lebesgueMap_le _ _ hT hθ hp hp_top hq hq_top M₀.coe_nonneg
      (by positivity)
      (fun G => (norm_complexify_apply_le_of_two S₀ G).trans
        (mul_le_mul_of_nonneg_right hM₀ (norm_nonneg _)))
      (fun G => (norm_complexify_apply_le S₁ G).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM₁ zero_le_two) (norm_nonneg _))) F
  have hS : eLpNorm (S₀ f) q ν = ‖T F‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hTF]
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (ofRealCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (.of_forall fun x => (norm_ofRealCLM _).symm)
  have hf' : eLpNorm f p μ = ‖F‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hfp.coeFn_toLp]
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (ofRealCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (.of_forall fun x => (norm_ofRealCLM _).symm)
  rw [hS, hf', ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hnorm.trans_eq ?_)
  push_cast
  rfl

end TauCeti
