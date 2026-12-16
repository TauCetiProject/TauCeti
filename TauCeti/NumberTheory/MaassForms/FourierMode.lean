/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MaassForms.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Fourier modes at a cusp and the mode equation

Let `f : ℍ → ℂ`, let `N` be a level and `σ ∈ SL₂(ℤ)`, and let `w = cuspWidthGamma0 N σ` be the
width of the cusp `σ ∞` of `Γ₀(N)`. In the coordinate of that cusp put `g (z) = f (σ z)`. For a
real frequency `ν` and a height `y`, the **Fourier mode**

`g_ν(y) = w⁻¹ ∫₀^w g(x + iy) e(-νx/w) dx`, `e(t) = exp(2πit)`,

is `TauCeti.MaassForms.fourierModeAt N σ f ν y`. Suppose `f` transforms under the generator
`σ T^w σ⁻¹ ∈ Γ₀(N)` of the stabilizer of `σ ∞` by the multiplier `e(ν₀)`, as an automorphic function
with nebentypus `χ` does for `e(ν₀) = cuspMultiplier χ σ`. Then `x ↦ g(x + iy) e(-ν₀x/w)` has period
`w`, the frequencies that occur are `ν₀ + ℤ`, and

* the **Fourier expansion** `g(x + iy) = ∑_{n ∈ ℤ} g_{ν₀ + n}(y) e((ν₀ + n)x/w)` holds at every
  point of `ℍ` when `f` is `C²` (`TauCeti.MaassForms.hasSum_fourierModeAt`), since the twisted
  horizontal slice is then a `C²` function on the circle `ℝ / wℤ`;
* if moreover `Δ f = λ f` for the hyperbolic Laplacian `Δ = -y² (∂ₓ² + ∂ᵧ²)`, then every mode
  solves the **mode equation** `-y² g_ν'' + (2πν/w)² y² g_ν = λ g_ν` on `y > 0`
  (`TauCeti.MaassForms.deriv_deriv_fourierModeAt`). Indeed `Δ` commutes with `σ`, so `g` is again
  an eigenfunction; differentiating under the integral gives the `∂ᵧ²` term, and two integrations
  by parts over a period, whose boundary terms cancel by the periodicity of the twisted slice,
  turn the `∂ₓ²` term into `-(2πν/w)² g_ν`.

The zeroth mode is the constant term (`TauCeti.MaassForms.fourierModeAt_eq_constantTerm`). For a
nonzero frequency the substitution `g_ν(y) = √y h(2π|ν|y/w)` turns the mode equation into the
modified Bessel equation of order `√(1/4 - λ)`; this is the route by which the `K`-Bessel
functions enter the Fourier–Whittaker expansion of a Maass form.

## Main definitions

* `TauCeti.MaassForms.fourierModeAt`: the Fourier mode `g_ν(y)` of `f` at the cusp `σ ∞`.

## Main results

* `TauCeti.MaassForms.hasSum_fourierModeAt`: the Fourier expansion at the cusp `σ ∞`.
* `TauCeti.MaassForms.contDiffOn_fourierModeAt`: the modes of a `Cⁿ` function are `Cⁿ` in `y > 0`.
* `TauCeti.MaassForms.deriv_deriv_fourierModeAt`: the mode equation
  `g_ν'' = ((2πν/w)² - λ/y²) g_ν`.
* `TauCeti.MaassForms.IsMaassForm.hasSum_fourierModeAt` and
  `TauCeti.MaassForms.IsMaassForm.deriv_deriv_fourierModeAt`: the same for a Maass form, at the
  frequencies `ν` with `e(ν) = cuspMultiplier χ σ`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
  **53**, AMS, 2002, Chapter 1 and §3.4 (the Fourier expansion of an eigenfunction of `Δ` at a
  cusp, mode by mode).
* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. **184** (2016), §5 (the spectral expansion of a Maass form in the modes at a cusp).
-/

public noncomputable section

open Complex UpperHalfPlane CongruenceSubgroup MeasureTheory Set Filter Topology InnerProductSpace
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Real Laplacian

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {σ : SL(2, ℤ)} {f g : ℍ → ℂ} {ν y : ℝ}

/-! ### The modes -/

variable (N) in
/-- **The Fourier mode** `g_ν(y) = w⁻¹ ∫₀^w f(σ(x + iy)) e(-νx/w) dx` of `f` at the cusp `σ ∞`, of
real frequency `ν` and at height `y`, where `w = cuspWidthGamma0 N σ` is the width of the cusp and
`e(t) = exp(2πit)`. The frequencies relevant to a function with multiplier `e(ν₀)` at the cusp are
`ν ∈ ν₀ + ℤ` (`TauCeti.MaassForms.hasSum_fourierModeAt`). -/
def fourierModeAt (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν y : ℝ) : ℂ :=
  (cuspWidthGamma0 N σ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..cuspWidthGamma0 N σ,
    cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) * f (σ • pt x y)

variable (N) in
theorem fourierModeAt_def (σ : SL(2, ℤ)) (f : ℍ → ℂ) (ν y : ℝ) :
    fourierModeAt N σ f ν y = (cuspWidthGamma0 N σ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..cuspWidthGamma0 N σ,
      cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) * f (σ • pt x y) := (rfl)

/-- The zeroth mode is the constant term. -/
@[simp]
theorem fourierModeAt_eq_constantTerm : fourierModeAt N σ f 0 = constantTerm N σ f := by
  ext y
  rw [fourierModeAt_def, constantTerm_def]
  simp

/-- At the cusp `∞`, of width one, the mode is `∫₀¹ f(x + iy) e(-νx) dx`. -/
theorem fourierModeAt_one [NeZero N] (f : ℍ → ℂ) (ν y : ℝ) :
    fourierModeAt N 1 f ν y = ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * ν * x)) * f (pt x y) := by
  simp [fourierModeAt_def, cuspWidthGamma0_one]

@[simp]
theorem fourierModeAt_zero : fourierModeAt N σ 0 ν y = 0 := by
  simp [fourierModeAt_def]

theorem fourierModeAt_const_smul (c : ℂ) :
    fourierModeAt N σ (c • f) ν y = c * fourierModeAt N σ f ν y := by
  simp only [fourierModeAt_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    intervalIntegral.integral_const_mul]

theorem fourierModeAt_add (hf : Continuous f) (hg : Continuous g) :
    fourierModeAt N σ (f + g) ν y = fourierModeAt N σ f ν y + fourierModeAt N σ g ν y := by
  have hc : Continuous fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / cuspWidthGamma0 N σ)) := by
    fun_prop
  rw [fourierModeAt_def, fourierModeAt_def, fourierModeAt_def, ← mul_add]
  congr 1
  simp only [Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add
    ((intervalIntegrable_smul_pt hf σ y _ _).continuousOn_mul hc.continuousOn)
    ((intervalIntegrable_smul_pt hg σ y _ _).continuousOn_mul hc.continuousOn)

/-! ### Calculus in the coordinates `x + iy` -/

/-- The mode of `G : ℂ → ℂ` along the horizontal line of height `y`, over a period `w`. -/
private def lineMode (G : ℂ → ℂ) (w ν y : ℝ) : ℂ :=
  (w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) * G (x + y * I)

private theorem mem_upperHalfPlaneSet (x : ℝ) (hy : 0 < y) :
    (x : ℂ) + y * I ∈ upperHalfPlaneSet := by
  simpa using hy

private theorem continuous_comp_ofReal_add {G : ℂ → ℂ} (hG : ContinuousOn G upperHalfPlaneSet)
    (hy : 0 < y) : Continuous fun x : ℝ ↦ G (x + y * I) :=
  hG.comp_continuous (by fun_prop) fun x ↦ mem_upperHalfPlaneSet x hy

private theorem hasDerivAt_cexp_twist (ν w x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / w)))
      (-(2 * π * I * ν / w) * cexp (-(2 * π * I * ν * x / w))) x := by
  have h := ((ofRealCLM.hasDerivAt (x := x)).const_mul (-(2 * π * I * ν / w))).cexp
  convert h using 1
  · ext t
    congr 1
    simp only [ofRealCLM_apply]
    ring
  · simp only [ofRealCLM_apply, ofReal_one, mul_one]
    rw [mul_comm]
    congr 2
    ring

private theorem contDiff_cexp_twist {n : WithTop ℕ∞} (ν w : ℝ) :
    ContDiff ℝ n fun x : ℝ ↦ cexp (-(2 * π * I * ν * x / w)) :=
  (((contDiff_const.mul ofRealCLM.contDiff).div_const _).neg).cexp

private theorem contDiff_ofReal_add_mul_I {n : WithTop ℕ∞} (y : ℝ) :
    ContDiff ℝ n fun x : ℝ ↦ (x : ℂ) + y * I :=
  ofRealCLM.contDiff.add contDiff_const

private theorem hasDerivAt_comp_ofReal_add {H : ℂ → ℂ} {x : ℝ}
    (hH : DifferentiableAt ℝ H (x + y * I)) :
    HasDerivAt (fun t : ℝ ↦ H (t + y * I)) (fderiv ℝ H (x + y * I) 1) x := by
  have hl : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + y * I) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  exact hH.hasFDerivAt.comp_hasDerivAt x hl

private theorem hasDerivAt_comp_add_ofReal_mul_I {H : ℂ → ℂ} {x : ℝ}
    (hH : DifferentiableAt ℝ H (x + y * I)) :
    HasDerivAt (fun t : ℝ ↦ H (x + t * I)) (fderiv ℝ H (x + y * I) I) y := by
  have hl : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + t * I) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  exact hH.hasFDerivAt.comp_hasDerivAt y hl

private theorem differentiableAt_of_contDiffOn {G : ℂ → ℂ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hG : ContDiffOn ℝ n G upperHalfPlaneSet) (x : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ G (x + y * I) :=
  (hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (mem_upperHalfPlaneSet x hy))).differentiableAt
    hn

private theorem contDiffOn_fderiv_apply {G : ℂ → ℂ} (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet)
    (v : ℂ) : ContDiffOn ℝ 1 (fun p ↦ fderiv ℝ G p v) upperHalfPlaneSet :=
  (hG.fderiv_of_isOpen isOpen_upperHalfPlaneSet (m := 1) (by norm_num)).clm_apply contDiffOn_const

private theorem fderiv_fderiv_apply {G : ℂ → ℂ} (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet)
    {p : ℂ} (hp : p ∈ upperHalfPlaneSet) (v u : ℂ) :
    fderiv ℝ (fun q ↦ fderiv ℝ G q v) p u = fderiv ℝ (fderiv ℝ G) p u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) p :=
    ((hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

private theorem continuousOn_fderiv_fderiv_apply {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) (u v : ℂ) :
    ContinuousOn (fun p ↦ fderiv ℝ (fderiv ℝ G) p u v) upperHalfPlaneSet := by
  have h := hG.fderiv_of_isOpen isOpen_upperHalfPlaneSet (m := 1) (by norm_num)
  exact ((h.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl).clm_apply
    continuousOn_const).clm_apply continuousOn_const

/-- Differentiation in `y` under the integral over a horizontal segment. -/
private theorem hasDerivAt_integral_cexp_mul {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H upperHalfPlaneSet)
    (ν w a b : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y : ℝ ↦ ∫ x in a..b, cexp (-(2 * π * I * ν * x / w)) * H (x + y * I))
      (∫ x in a..b, cexp (-(2 * π * I * ν * x / w)) * fderiv ℝ H (x + y * I) I) y := by
  set U : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  set Φ : ℝ × ℝ → ℂ := fun q ↦ cexp (-(2 * π * I * ν * q.2 / w)) * H (q.2 + q.1 * I)
  have hΦ : ContDiffOn ℝ 1 Φ U :=
    ((contDiff_cexp_twist ν w).comp contDiff_snd).contDiffOn.mul (hH.comp
      ((ofRealCLM.contDiff.comp contDiff_snd).add
        ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).contDiffOn
      fun q hq ↦ mem_upperHalfPlaneSet q.2 hq)
  have hsub : {y} ×ˢ uIcc a b ⊆ U := fun q hq ↦ by
    simp only [mem_prod, mem_singleton_iff] at hq
    simpa [U, hq.1] using hy
  refine ((hasDerivAt_intervalIntegral_of_contDiffOn hU hΦ hsub).2).congr_deriv
    (intervalIntegral.integral_congr fun x _ ↦ ?_)
  -- the partial derivative of `Φ` in the first variable is the derivative along `I`
  have hq : (y, x) ∈ U := hy
  have h₁ : HasDerivAt (fun t ↦ Φ (t, x)) (fderiv ℝ Φ (y, x) (1, 0)) y :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) y ((hΦ.differentiableOn one_ne_zero _ hq).differentiableAt
      (hU.mem_nhds hq)).hasFDerivAt (HasDerivAt.prodMk (hasDerivAt_id' y) (hasDerivAt_const y x))
  have h₂ : HasDerivAt (fun t ↦ Φ (t, x))
      (cexp (-(2 * π * I * ν * x / w)) * fderiv ℝ H (x + y * I) I) y :=
    (hasDerivAt_comp_add_ofReal_mul_I
      (differentiableAt_of_contDiffOn one_ne_zero hH x hy)).const_mul
      (cexp (-(2 * π * I * ν * x / w)))
  exact h₁.unique h₂

/-- The modes of a `Cⁿ` function are `Cⁿ` in the height. -/
private theorem contDiffOn_lineMode {G : ℂ → ℂ} {n : ℕ∞}
    (hG : ContDiffOn ℝ n G upperHalfPlaneSet) (w ν : ℝ) :
    ContDiffOn ℝ n (lineMode G w ν) (Ioi 0) := by
  refine contDiffOn_const.mul (ContDiffOn.parametric_intervalIntegral (μ := volume) isOpen_Ioi ?_)
  refine ContDiffOn.mul ((contDiff_cexp_twist ν w).comp contDiff_snd).contDiffOn
    (hG.comp ((ofRealCLM.contDiff.comp contDiff_snd).add
      ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).contDiffOn ?_)
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact mem_upperHalfPlaneSet x ht

/-- The `x`-derivative of a slice with multiplier `e(ν)` over the period `w` has the same
multiplier. -/
private theorem fderiv_ofReal_add_width_add_mul_I {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {w : ℝ} (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I))
    (x : ℝ) :
    fderiv ℝ G (((x + w : ℝ) : ℂ) + y * I) 1 = cexp (2 * π * I * ν) * fderiv ℝ G (x + y * I) 1 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ G (((t + w : ℝ) : ℂ) + y * I))
      (fderiv ℝ G (((x + w : ℝ) : ℂ) + y * I) 1) x :=
    (hasDerivAt_comp_ofReal_add
      (differentiableAt_of_contDiffOn two_ne_zero hG (x + w) hy)).comp_add_const x w
  have h2 : HasDerivAt (fun t : ℝ ↦ G (((t + w : ℝ) : ℂ) + y * I))
      (cexp (2 * π * I * ν) * fderiv ℝ G (x + y * I) 1) x := by
    simp only [hper]
    exact (hasDerivAt_comp_ofReal_add
      (differentiableAt_of_contDiffOn two_ne_zero hG x hy)).const_mul _
  exact h1.unique h2

/-- Integrating the second `x`-derivative against `e(-νx/w)` over a period of the twisted slice:
two integrations by parts, whose boundary terms cancel by periodicity. -/
private theorem integral_cexp_mul_fderiv_fderiv_one {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {w : ℝ} (hw : w ≠ 0) (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I)) :
    ∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) * fderiv ℝ (fderiv ℝ G) (x + y * I) 1 1 =
      -(2 * π * ν / w) ^ 2 *
        ∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) * G (x + y * I) := by
  set E : ℝ → ℂ := fun x ↦ cexp (-(2 * π * I * ν * x / w)) with hE
  set c : ℂ := 2 * π * I * ν / w with hc
  set s : ℝ → ℂ := fun x ↦ G (x + y * I)
  set s' : ℝ → ℂ := fun x ↦ fderiv ℝ G (x + y * I) 1
  set s'' : ℝ → ℂ := fun x ↦ fderiv ℝ (fderiv ℝ G) (x + y * I) 1 1
  have hd1 (x : ℝ) : HasDerivAt s (s' x) x :=
    hasDerivAt_comp_ofReal_add (differentiableAt_of_contDiffOn two_ne_zero hG x hy)
  have hd2 (x : ℝ) : HasDerivAt s' (s'' x) x := by
    have h := hasDerivAt_comp_ofReal_add
      (differentiableAt_of_contDiffOn one_ne_zero (contDiffOn_fderiv_apply hG 1) x hy)
    rwa [fderiv_fderiv_apply hG (mem_upperHalfPlaneSet x hy)] at h
  have hdE (x : ℝ) : HasDerivAt E (-c * E x) x := hasDerivAt_cexp_twist ν w x
  have hEw : E w * cexp (2 * π * I * ν) = 1 := by
    rw [hE, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  -- `ψ = E s' + c E s` has derivative `E s'' - c² E s`, and takes the same value at `0` and `w`
  set ψ : ℝ → ℂ := fun x ↦ E x * s' x + c * (E x * s x)
  have hψ (x : ℝ) : HasDerivAt ψ (E x * s'' x - c ^ 2 * (E x * s x)) x :=
    (((hdE x).mul (hd2 x)).add (((hdE x).mul (hd1 x)).const_mul c)).congr_deriv (by ring)
  have hψw : ψ w = ψ 0 := by
    have hs0 := hper 0
    have hs'0 := fderiv_ofReal_add_width_add_mul_I hG hy hper 0
    simp only [zero_add] at hs0 hs'0
    simp only [ψ, s, s'] at hs0 ⊢
    rw [hs0, hs'0, show E 0 = 1 by simp [hE] ]
    linear_combination
      (fderiv ℝ G (((0 : ℝ) : ℂ) + y * I) 1 + c * G (((0 : ℝ) : ℂ) + y * I)) * hEw
  have hcE : Continuous E := by fun_prop
  have hs : Continuous s := continuous_comp_ofReal_add hG.continuousOn hy
  have hs'' : Continuous s'' :=
    continuous_comp_ofReal_add (continuousOn_fderiv_fderiv_apply hG 1 1) hy
  have hint₁ : IntervalIntegrable (fun x ↦ E x * s'' x) volume 0 w :=
    (hcE.mul hs'').intervalIntegrable _ _
  have hint₂ : IntervalIntegrable (fun x ↦ E x * s x) volume 0 w :=
    (hcE.mul hs).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hψ x)
    (hint₁.sub (hint₂.const_mul _))
  rw [hψw, sub_self, intervalIntegral.integral_sub hint₁ (hint₂.const_mul _),
    intervalIntegral.integral_const_mul, sub_eq_zero] at hftc
  have hc2 : c ^ 2 = -(2 * π * ν / w) ^ 2 := by
    rw [hc, div_pow, mul_pow, mul_pow, mul_pow, I_sq, div_pow, mul_pow, mul_pow]
    ring
  rw [← hc2]
  exact hftc

/-- **The Fourier expansion of a twisted-periodic `C²` function along a horizontal line.** -/
private theorem hasSum_lineMode {G : ℂ → ℂ} (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet) {w : ℝ}
    (hw : 0 < w) (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I))
    (x : ℝ) :
    HasSum (fun n : ℤ ↦ lineMode G w (ν + n) y * cexp (2 * π * I * (ν + n) * x / w))
      (G (x + y * I)) := by
  have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  set φ : ℝ → ℂ := fun t ↦ cexp (-(2 * π * I * ν * t / w)) * G (t + y * I)
  have hφper : Function.Periodic φ w := by
    intro t
    simp only [φ, hper]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  have hφc : ContDiff ℝ 2 φ :=
    (contDiff_cexp_twist ν w).mul
      (hG.comp_contDiff (contDiff_ofReal_add_mul_I y) fun t ↦ mem_upperHalfPlaneSet t hy)
  have : Fact (0 < w) := ⟨hw⟩
  set F : AddCircle w → ℂ := hφper.lift
  have hF : (fun t : ℝ ↦ F t) = φ := funext fun t ↦ hφper.lift_coe t
  have hcoeff (n : ℤ) : AddCircle.fourierCoeffOn hw φ n = AddCircle.fourierCoeff F n := by
    have h := fourierCoeff_eq_fourierCoeffOn 0 F n
    simp only [zero_add, hF] at h
    exact h.symm
  have hsum : Summable fun n ↦ ‖AddCircle.fourierCoeffOn hw φ n‖ := by
    simp only [hcoeff]
    exact summable_norm_iff.mpr (summable_fourierCoeff_of_contDiff (hF ▸ hφc))
  have hφper' : Function.Periodic φ (w - 0) := by rwa [sub_zero]
  have h := hφper'.hasSum_fourier_smul_fourierCoeffOn hw
    (hφc.continuous.continuousOn) hsum x
  have hmode (n : ℤ) :
      AddCircle.fourierCoeffOn hw φ n = lineMode G w (ν + n) y := by
    rw [fourierCoeffOn_eq_integral_exp, lineMode, Complex.real_smul, sub_zero, ofReal_inv]
    congr 1
    refine intervalIntegral.integral_congr (μ := volume) fun t _ ↦ ?_
    simp only [φ, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hGx : G (x + y * I) = cexp (2 * π * I * ν * x / w) * φ x := by
    simp only [φ, ← mul_assoc, ← Complex.exp_add]
    rw [show 2 * π * I * ν * x / w + -(2 * π * I * ν * x / w) = 0 by ring, Complex.exp_zero,
      one_mul]
  rw [hGx]
  convert h.mul_left (cexp (2 * π * I * ν * x / w)) using 2 with n
  rw [AddCircle.fourier_coe_apply, sub_zero, hmode, smul_eq_mul, mul_left_comm, ← mul_assoc,
    ← Complex.exp_add, mul_comm]
  congr 2
  ring

/-- **The mode equation along horizontal lines**, for `G` with `-y² Δ G = λ G` on the line of
height `y`. -/
private theorem deriv_deriv_lineMode {G : ℂ → ℂ} (hG : ContDiffOn ℝ 2 G upperHalfPlaneSet)
    {w : ℝ} (hw : w ≠ 0) (hy : 0 < y)
    (hper : ∀ x : ℝ, G (((x + w : ℝ) : ℂ) + y * I) = cexp (2 * π * I * ν) * G (x + y * I))
    {lam : ℂ} (hΔ : ∀ x : ℝ, -((y : ℂ) ^ 2) * Δ G (x + y * I) = lam * G (x + y * I)) :
    deriv (deriv (lineMode G w ν)) y = ((2 * π * ν / w) ^ 2 - lam / y ^ 2) * lineMode G w ν y := by
  set E : ℝ → ℂ := fun x ↦ cexp (-(2 * π * I * ν * x / w))
  have hm1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (lineMode G w ν)
      ((w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ G (x + t * I) I) t := fun t ht ↦
    (hasDerivAt_integral_cexp_mul (hG.of_le (by norm_num)) ν w 0 w ht).const_mul _
  have hm2 : HasDerivAt (fun t : ℝ ↦ (w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ G (x + t * I) I)
      ((w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ (fderiv ℝ G) (x + y * I) I I) y := by
    have h := (hasDerivAt_integral_cexp_mul (contDiffOn_fderiv_apply hG I) ν w 0 w hy).const_mul
      (w : ℂ)⁻¹
    have hcongr : (∫ x in (0 : ℝ)..w, cexp (-(2 * π * I * ν * x / w)) *
        fderiv ℝ (fun p ↦ fderiv ℝ G p I) (x + y * I) I) =
        ∫ x in (0 : ℝ)..w, E x * fderiv ℝ (fderiv ℝ G) (x + y * I) I I :=
      intervalIntegral.integral_congr fun x _ ↦ by
        simp only [E, fderiv_fderiv_apply hG (mem_upperHalfPlaneSet x hy)]
    rwa [hcongr] at h
  have hderiv : deriv (lineMode G w ν) =ᶠ[𝓝 y]
      fun t : ℝ ↦ (w : ℂ)⁻¹ * ∫ x in (0 : ℝ)..w, E x * fderiv ℝ G (x + t * I) I := by
    filter_upwards [Ioi_mem_nhds hy] with t ht using (hm1 t ht).deriv
  rw [hderiv.deriv_eq, hm2.deriv]
  -- the eigenvalue equation trades `∂ᵧ²` for `-λ/y²` and `-∂ₓ²`
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hpt (x : ℝ) : E x * fderiv ℝ (fderiv ℝ G) (x + y * I) I I =
      -(lam / y ^ 2) * (E x * G (x + y * I)) - E x * fderiv ℝ (fderiv ℝ G) (x + y * I) 1 1 := by
    have h := hΔ x
    simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    field_simp
    linear_combination -(E x) * h
  have hcE : Continuous E := by fun_prop
  have hint₁ : IntervalIntegrable (fun x ↦ E x * G (x + y * I)) volume 0 w :=
    (hcE.mul (continuous_comp_ofReal_add hG.continuousOn hy)).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable
      (fun x ↦ E x * fderiv ℝ (fderiv ℝ G) (x + y * I) 1 1) volume 0 w :=
    (hcE.mul (continuous_comp_ofReal_add (continuousOn_fderiv_fderiv_apply hG 1 1)
      hy)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (μ := volume) fun x _ ↦ hpt x,
    intervalIntegral.integral_sub (hint₁.const_mul _) hint₂, intervalIntegral.integral_const_mul,
    integral_cexp_mul_fderiv_fderiv_one hG hw hy hper, lineMode]
  ring

/-! ### The expansion and the mode equation at a cusp -/

/-- The function `f` read in the coordinates `x + iy` of the cusp `σ ∞`, as a function on `ℂ`. -/
private def cuspCoord (σ : SL(2, ℤ)) (f : ℍ → ℂ) (p : ℂ) : ℂ :=
  f (σ • pt p.re p.im)

private theorem cuspCoord_ofReal_add (σ : SL(2, ℤ)) (f : ℍ → ℂ) (x y : ℝ) :
    cuspCoord σ f (x + y * I) = f (σ • pt x y) := by
  simp [cuspCoord]

private theorem fourierModeAt_eq_lineMode (σ : SL(2, ℤ)) (f : ℍ → ℂ) :
    fourierModeAt N σ f ν = lineMode (cuspCoord σ f) (cuspWidthGamma0 N σ) ν := by
  ext y
  simp [fourierModeAt_def, lineMode, cuspCoord_ofReal_add]

/-- On `ℍ` the coordinate function of the cusp `σ ∞` is `τ ↦ f (σ τ)` read through `ofComplex`. -/
private theorem cuspCoord_eqOn (σ : SL(2, ℤ)) (f : ℍ → ℂ) :
    EqOn (cuspCoord σ f) ((fun τ ↦ f (σ • τ)) ∘ ofComplex) upperHalfPlaneSet := by
  intro p hp
  have h : pt p.re p.im = ofComplex p := by
    ext1
    rw [coe_pt _ hp, ofComplex_apply_of_im_pos hp, coe_mk, Complex.re_add_im]
  simp [cuspCoord, h]

private theorem contDiffOn_cuspCoord {n : WithTop ℕ∞}
    (hf : ∀ z : ℍ, ContDiffAt ℝ n (f ∘ ofComplex) z) (σ : SL(2, ℤ)) :
    ContDiffOn ℝ n (cuspCoord σ f) upperHalfPlaneSet := by
  refine ContDiffOn.congr (fun p hp ↦ ?_) (cuspCoord_eqOn σ f)
  have h := contDiffAt_comp_psl_smul (QuotientGroup.mk (Matrix.SpecialLinearGroup.map
    (Int.castRingHom ℝ) σ)) (f := f) (z := ⟨p, hp⟩) (hf _)
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards with q
  simp [pslMk_smul]

/-- The quasi-periodicity of `f` under the generator of the stabilizer of `σ ∞`, read along a
horizontal line in the coordinate of the cusp. -/
private theorem cuspCoord_add_width
    (hζ : ∀ z, f ((cuspGeneratorGamma0 N σ : SL(2, ℤ)) • z) = cexp (2 * π * I * ν) * f z)
    (hy : 0 < y) (x : ℝ) :
    cuspCoord σ f (((x + cuspWidthGamma0 N σ : ℝ) : ℂ) + y * I) =
      cexp (2 * π * I * ν) * cuspCoord σ f (x + y * I) := by
  rw [cuspCoord_ofReal_add, cuspCoord_ofReal_add, pt_add x _ hy, ← cuspGeneratorGamma0_smul_smul,
    hζ]

/-- **The Fourier expansion at the cusp `σ ∞`.** Let `f` be `C²` and transform under the
generator `σ T^w σ⁻¹` of the stabilizer of `σ ∞` by the multiplier `e(ν)`, where
`w = cuspWidthGamma0 N σ` and `N` is positive. Then for `y > 0` and every real `x`,
`f(σ(x + iy)) = ∑_{n ∈ ℤ} g_{ν + n}(y) e((ν + n)x/w)` in terms of the Fourier modes
`g_μ = fourierModeAt N σ f μ`. -/
theorem hasSum_fourierModeAt [NeZero N] (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (f ∘ ofComplex) z)
    (hζ : ∀ z, f ((cuspGeneratorGamma0 N σ : SL(2, ℤ)) • z) = cexp (2 * π * I * ν) * f z)
    (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ fourierModeAt N σ f (ν + n) y *
      cexp (2 * π * I * (ν + n) * x / cuspWidthGamma0 N σ)) (f (σ • pt x y)) := by
  have h := hasSum_lineMode (contDiffOn_cuspCoord hf σ)
    (Nat.cast_pos.mpr (cuspWidthGamma0_pos N σ)) hy (cuspCoord_add_width hζ hy) x
  simpa only [fourierModeAt_eq_lineMode, ofReal_natCast, cuspCoord_ofReal_add] using h

/-- The Fourier modes of a `Cⁿ` function are `Cⁿ` functions of the height `y > 0`. -/
theorem contDiffOn_fourierModeAt {n : ℕ∞} (hf : ∀ z : ℍ, ContDiffAt ℝ n (f ∘ ofComplex) z)
    (σ : SL(2, ℤ)) (ν : ℝ) : ContDiffOn ℝ n (fourierModeAt N σ f ν) (Ioi 0) := by
  rw [fourierModeAt_eq_lineMode]
  exact contDiffOn_lineMode (contDiffOn_cuspCoord hf σ) _ _

/-- **The mode equation.** Let `f` be `C²`, transform under the generator `σ T^w σ⁻¹` of the
stabilizer of `σ ∞` by the multiplier `e(ν)`, where `w = cuspWidthGamma0 N σ`, and satisfy
`Δ f = λ f` for the hyperbolic Laplacian `Δ = -y² (∂ₓ² + ∂ᵧ²)`. Then for `y > 0` the Fourier mode
`g_ν = fourierModeAt N σ f ν` satisfies `g_ν'' = ((2πν/w)² - λ/y²) g_ν`, that is,
`-y² g_ν'' + (2πν/w)² y² g_ν = λ g_ν`. -/
theorem deriv_deriv_fourierModeAt (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (f ∘ ofComplex) z)
    (hζ : ∀ z, f ((cuspGeneratorGamma0 N σ : SL(2, ℤ)) • z) = cexp (2 * π * I * ν) * f z)
    {lam : ℂ} (hΔ : ∀ z, hyperbolicLaplacian f z = lam * f z) (hy : 0 < y) :
    deriv (deriv (fourierModeAt N σ f ν)) y =
      ((2 * π * ν / cuspWidthGamma0 N σ) ^ 2 - lam / y ^ 2) * fourierModeAt N σ f ν y := by
  rcases eq_zero_or_neZero N with rfl | _
  · have h0 : fourierModeAt 0 σ f ν = 0 := by
      ext t
      simp [fourierModeAt_def, cuspWidthGamma0_zero]
    simp [h0]
  have hw : (cuspWidthGamma0 N σ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cuspWidthGamma0_pos N σ).ne'
  -- `Δ` commutes with `σ`, so the coordinate function is again an eigenfunction
  have hΔG (x : ℝ) : -((y : ℂ) ^ 2) * Δ (cuspCoord σ f) (x + y * I) =
      lam * cuspCoord σ f (x + y * I) := by
    have h := hyperbolicLaplacian_comp_smul (g := (σ : GL (Fin 2) ℝ)) (z := pt x y) (hf _)
    rw [hyperbolicLaplacian_apply, coe_pt x hy, im_pt x hy, hΔ, ← ModularGroup.sl_moeb] at h
    rw [cuspCoord_ofReal_add, ← h, (laplacian_congr_nhds ((cuspCoord_eqOn σ f).eventuallyEq_of_mem
      (isOpen_upperHalfPlaneSet.mem_nhds (mem_upperHalfPlaneSet x hy)))).self_of_nhds]
    simp only [ModularGroup.sl_moeb]
  have h := deriv_deriv_lineMode (contDiffOn_cuspCoord hf σ) hw hy (cuspCoord_add_width hζ hy) hΔG
  simpa only [fourierModeAt_eq_lineMode, ofReal_natCast] using h

/-! ### Maass forms -/

/-- **The Fourier expansion of a Maass form at the cusp `σ ∞`**, at the frequencies `ν + ℤ` for
`e(ν) = cuspMultiplier χ σ`. -/
theorem IsMaassForm.hasSum_fourierModeAt [NeZero N] {lam : ℝ} (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (x : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ fourierModeAt N σ f (ν + n) y *
      cexp (2 * π * I * (ν + n) * x / cuspWidthGamma0 N σ)) (f (σ • pt x y)) :=
  MaassForms.hasSum_fourierModeAt (fun z ↦ hf.isSmooth.contDiffAt 2 z)
    (fun z ↦ by rw [hν, hf.isAutomorphic.apply_cuspGeneratorGamma0_smul]) x hy

/-- **The mode equation for a Maass form** of eigenvalue `λ`, at a frequency `ν` with
`e(ν) = cuspMultiplier χ σ`: `-y² g_ν'' + (2πν/w)² y² g_ν = λ g_ν`. -/
theorem IsMaassForm.deriv_deriv_fourierModeAt {lam : ℝ} (hf : IsMaassForm N χ lam f)
    (hν : cexp (2 * π * I * ν) = cuspMultiplier χ σ) (hy : 0 < y) :
    deriv (deriv (fourierModeAt N σ f ν)) y =
      ((2 * π * ν / cuspWidthGamma0 N σ) ^ 2 - lam / y ^ 2) * fourierModeAt N σ f ν y :=
  MaassForms.deriv_deriv_fourierModeAt (fun z ↦ hf.isSmooth.contDiffAt 2 z)
    (fun z ↦ by rw [hν, hf.isAutomorphic.apply_cuspGeneratorGamma0_smul])
    hf.hyperbolicLaplacian_eq hy

end TauCeti.MaassForms
