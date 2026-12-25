/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Distribution.TemperedDistribution.LinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.Algebra.Module.Equiv.SMul

/-!
# Translation and reflection of tempered distributions and their Fourier rules

For `a ∈ E`, the translation `T ↦ T (· + a)` of tempered distributions is the pullback
`TemperedDistribution.compCLM` along the bijection `Equiv.addRight a`, `x ↦ x + a`. It acts on a
test function `f` by `T (· + a) f = T (f (· - a))`
(`TemperedDistribution.compCLM_addRight_apply_apply`).

The Fourier transform turns a translation into multiplication by the character `𝐞 ⟪a, ·⟫`, which
commutes with multiplication by any symbol. Hence every Fourier multiplier commutes with every
translation (`TemperedDistribution.fourierMultiplierCLM_compCLM_addRight`). No hypothesis on the
symbol is needed: a symbol without temperate growth gives the zero multiplier. For Schwartz
functions this is `SchwartzMap.fourierMultiplierCLM_compSubConstCLM`, and the transposed form used
here is `SchwartzMap.fourier_smulLeftCLM_fourierInv_compSubConstCLM`.

In particular the inhomogeneous Littlewood–Paley blocks `Δⱼ` and the homogeneous blocks `Pⱼ`
commute with translations (`TemperedDistribution.littlewoodPaleyBlock_compCLM_addRight` and
`TemperedDistribution.homogeneousLittlewoodPaleyBlock_compCLM_addRight`). Since translation also
preserves every `Lᵖ` norm, translations are isometries of the Besov spaces built from these blocks
(`TauCeti.BesovSpace.norm_translateEquiv_apply`).

In the notation of distribution theory, the translate of `u` by `y` is `τ_y u = u (· - y)`, the
pullback along `x ↦ x - y` (`TemperedDistribution.translate`), and the reflection is
`R u = u (-·)`, the pullback along `x ↦ -x` (`TemperedDistribution.reflect`); on functions of
temperate growth both are composition with the map. On test functions
`(τ_y u) f = u (f (· + y))` (`TemperedDistribution.translate_apply_apply`) and
`(R u) f = u (f (-·))` (`TemperedDistribution.reflect_apply_apply`). They satisfy
`τ_y δ_x = δ_{x + y}` and `R δ_x = δ_{-x}`, cases of the pullback rule
`TemperedDistribution.compCLM_delta`. With the Fourier transform `𝓕 f ξ = ∫ e^{-2πi ⟪x, ξ⟫} f x dx`
they obey

* the translation rule `𝓕 (τ_y u) = e^{-2πi ⟪y, ξ⟫} 𝓕 u`
  (`TemperedDistribution.fourier_translate`),
* the modulation rule `𝓕 (e^{2πi ⟪x, y⟫} u) = τ_y 𝓕 u`
  (`TemperedDistribution.fourier_smulLeftCLM_exp_inner`), and
* the reflection rule `𝓕 (R u) = R (𝓕 u)` (`TemperedDistribution.fourier_reflect`), the case of the
  linear isometry `x ↦ -x` of `TemperedDistribution.fourier_compCLMOfContinuousLinearEquiv`
  (`TemperedDistribution.reflect_eq`).

These are the transposes of the corresponding identities for Schwartz functions, of which the
modulation identity is `SchwartzMap.fourier_smulLeftCLM_fourierChar_inner`. The translation,
modulation and reflection rules follow B. Braams, `lean-SFIT`, files
`SFIT/Fourier/Basic/Distribution.lean` and `SFIT/Fourier/Distribution.lean`
(<https://github.com/bjbraams/lean-SFIT>).

## Main declarations

* `TemperedDistribution.fourierMultiplierCLM_compCLM_addRight`: Fourier multipliers commute with
  translations.
* `TemperedDistribution.translate`, `TemperedDistribution.reflect`: translation and reflection,
  with their values on test functions `TemperedDistribution.translate_apply_apply`,
  `TemperedDistribution.reflect_apply_apply`, and their descriptions as pullbacks along linear
  equivalences `TemperedDistribution.reflect_eq`, `TemperedDistribution.reflect_eq_smulLeft`.
* `TemperedDistribution.translate_delta`, `TemperedDistribution.reflect_delta`: the images of
  point masses.
* `TemperedDistribution.fourier_translate`, `TemperedDistribution.fourier_smulLeftCLM_exp_inner`,
  `TemperedDistribution.fourier_reflect`: the translation, modulation and reflection rules.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, §2.2.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Definition 2.3.11 (p. 124)
  and Proposition 2.3.22 (p. 130).
-/

public noncomputable section

open FourierTransform
open scoped SchwartzMap Real RealInnerProductSpace

variable {E F : Type*}

namespace TemperedDistribution

section Multiplier

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Fourier multipliers commute with translations**: for every symbol `g`, the Fourier multiplier
`T_g` satisfies `T_g (T (· + a)) = (T_g T) (· + a)`. A symbol without temperate growth gives the
zero multiplier, so no hypothesis on `g` is needed. -/
theorem fourierMultiplierCLM_compCLM_addRight (g : E → ℂ) (a : E)
    (hφ : (Equiv.addRight a : E → E).HasTemperateGrowth)
    (hψ : ((Equiv.addRight a).symm : E → E).HasTemperateGrowth) (T : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (compCLM F (Equiv.addRight a) hφ hψ T) =
      compCLM F (Equiv.addRight a) hφ hψ (fourierMultiplierCLM F g T) := by
  ext f
  simp only [fourierMultiplierCLM_apply_apply, compCLM_addRight_apply_apply]
  by_cases hg : g.HasTemperateGrowth
  · rw [SchwartzMap.fourier_smulLeftCLM_fourierInv_compSubConstCLM hg]
  · simp [TauCeti.smulLeftCLM_of_not_hasTemperateGrowth hg]

end Multiplier

/-! ### Translation and reflection -/

section Operations

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

variable (F) in
/-- The **translation** `τ_y u = u (· - y)` of tempered distributions, the pullback
`TemperedDistribution.compCLM` along `x ↦ x - y`. It acts on test functions by
`(τ_y u) f = u (f (· + y))` (`TemperedDistribution.translate_apply_apply`), and on a function of
temperate growth it is composition with `x ↦ x - y`. -/
def translate (y : E) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  compCLM F (Equiv.subRight y) (Function.hasTemperateGrowth_sub_const y)
    (Function.hasTemperateGrowth_add_const y)

variable (F) in
/-- The **reflection** `R u = u (-·)` of tempered distributions, the pullback
`TemperedDistribution.compCLM` along `x ↦ -x`. It acts on test functions by `(R u) f = u (f (-·))`
(`TemperedDistribution.reflect_apply_apply`). -/
def reflect : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  compCLM F (Equiv.neg E) Function.hasTemperateGrowth_neg Function.hasTemperateGrowth_neg

/-- The translation is the pullback along `x ↦ x - y`. -/
theorem translate_def (y : E) :
    translate F y = compCLM F (Equiv.subRight y) (Function.hasTemperateGrowth_sub_const y)
      (Function.hasTemperateGrowth_add_const y) := (rfl)

/-- The reflection is the pullback along `x ↦ -x`. -/
theorem reflect_def :
    reflect F = compCLM F (Equiv.neg E) Function.hasTemperateGrowth_neg
      Function.hasTemperateGrowth_neg := (rfl)

/-- The reflection is the pullback along the linear equivalence `x ↦ (-1) • x`, the scalar
equivalence of the unit `-1`. -/
theorem reflect_eq_smulLeft :
    reflect F = compCLMOfContinuousLinearEquiv F
      (ContinuousLinearEquiv.smulLeft (-1 : ℝˣ) : E ≃L[ℝ] E) := by
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (-1 : ℝˣ)
  have h : e.toEquiv = Equiv.neg E := Equiv.ext fun x ↦ by simp [e]
  rw [reflect_def, ← compCLM_toEquiv e
    (by rw [ContinuousLinearEquiv.coe_toEquiv]; exact e.hasTemperateGrowth)
    (by rw [ContinuousLinearEquiv.coe_toEquiv_symm]; exact e.symm.hasTemperateGrowth)]
  simp only [h]

/-- The reflection `R u` of `u` is the pullback along the linear isometry `x ↦ -x`, so its Fourier
transform is computed by `TemperedDistribution.fourier_compCLMOfContinuousLinearEquiv`. -/
theorem reflect_eq :
    reflect F = compCLMOfContinuousLinearEquiv F
      (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv := by
  rw [reflect_eq_smulLeft]
  congr 1
  ext x
  simp

variable [FiniteDimensional ℝ E]

/-- The translate `τ_y u` acts on a test function `f` by `(τ_y u) f = u (f (· + y))`. -/
@[simp]
theorem translate_apply_apply (y : E) (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    translate F y u f = u (f.compSubConstCLM ℂ (-y)) := by
  have h : Equiv.subRight y = Equiv.addRight (-y) := Equiv.ext fun x ↦ sub_eq_add_neg x y
  rw [translate_def]
  simp only [h]
  exact compCLM_addRight_apply_apply (-y) _ _ u f

/-- The reflection `R u` acts on a test function `f` by `(R u) f = u (f (-·))`. -/
@[simp]
theorem reflect_apply_apply (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    reflect F u f = u (f.dilate (neg_ne_zero.mpr one_ne_zero)) := by
  rw [reflect_eq_smulLeft, compCLMOfContinuousLinearEquiv_apply_apply,
    ContinuousLinearEquiv.det_coe_smulLeft]
  simp only [Units.val_neg, Units.val_one, abs_pow, abs_neg, abs_one, one_pow, inv_one,
    Complex.ofReal_one, one_smul]
  congr 1
  ext x
  simp

/-- Reflecting twice gives back the distribution. -/
@[simp]
theorem reflect_reflect (u : 𝓢'(E, F)) : reflect F (reflect F u) = u := by
  rw [reflect_def]
  exact compCLM_symm_compCLM (φ := Equiv.neg E) _ _ _ u

end TVS

variable [FiniteDimensional ℝ E]

/-- The translate of the point mass at `x` by `y` is the point mass at `x + y`. -/
@[simp]
theorem translate_delta (y x : E) : translate ℂ y (delta x) = delta (x + y) := by
  have h := compCLM_delta (φ := Equiv.subRight y) (Function.hasTemperateGrowth_sub_const y)
    (Function.hasTemperateGrowth_add_const y) (x + y)
  rw [Equiv.subRight_apply, add_sub_cancel_right] at h
  have hd : fderiv ℝ (Equiv.subRight y : E → E) (x + y) = ContinuousLinearMap.id ℝ E := by
    rw [show (Equiv.subRight y : E → E) = fun z ↦ z - y from funext (Equiv.subRight_apply y),
      fderiv_sub_const, fderiv_fun_id]
  rw [translate_def, h, hd]
  simp [ContinuousLinearMap.det]

/-- The reflection of the point mass at `x` is the point mass at `-x`. -/
@[simp]
theorem reflect_delta (x : E) : reflect ℂ (delta x) = delta (-x) := by
  have hx : x = (ContinuousLinearEquiv.smulLeft (-1 : ℝˣ) : E ≃L[ℝ] E) (-x) := by simp
  rw [reflect_eq_smulLeft]
  conv_lhs => rw [hx]
  rw [compCLMOfContinuousLinearEquiv_delta, ContinuousLinearEquiv.det_coe_smulLeft]
  simp

end Operations

/-! ### The Fourier rules -/

section Rules

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The translation rule**: `𝓕 (τ_y u) = e^{-2πi ⟪y, ξ⟫} 𝓕 u`. -/
theorem fourier_translate (y : E) (u : 𝓢'(E, F)) :
    𝓕 (translate F y u) =
      smulLeftCLM F (fun ξ ↦ Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))) (𝓕 u) := by
  have hχ : (fun ξ : E ↦ Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))) =
      fun ξ ↦ (𝐞 ⟪ξ, -y⟫ : ℂ) := by
    ext ξ
    rw [Real.fourierChar_eq_exp_two_pi_I_mul, inner_neg_right, real_inner_comm]
    push_cast
    ring_nf
  ext f
  rw [fourier_apply, translate_apply_apply, smulLeftCLM_apply_apply, fourier_apply, hχ,
    SchwartzMap.fourier_smulLeftCLM_fourierChar_inner]

/-- **The modulation rule**: `𝓕 (e^{2πi ⟪x, y⟫} u) = τ_y 𝓕 u`. -/
theorem fourier_smulLeftCLM_exp_inner (y : E) (u : 𝓢'(E, F)) :
    𝓕 (smulLeftCLM F (fun x ↦ Complex.exp (2 * π * Complex.I * inner ℝ x y)) u) =
      translate F y (𝓕 u) := by
  ext f
  rw [fourier_apply, smulLeftCLM_apply_apply, translate_apply_apply, fourier_apply]
  congr 1
  ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (by simpa only [Real.fourierChar_eq_exp_two_pi_I_mul]
      using Real.hasTemperateGrowth_fourierChar_inner y),
    SchwartzMap.fourier_compSubConstCLM_apply, ← Real.fourierChar_eq_exp_two_pi_I_mul,
    inner_neg_left, neg_neg, real_inner_comm, Circle.smul_def]

/-- **The reflection rule**: `𝓕 (R u) = R (𝓕 u)`. -/
theorem fourier_reflect (u : 𝓢'(E, F)) : 𝓕 (reflect F u) = reflect F (𝓕 u) := by
  rw [reflect_eq]
  exact fourier_compCLMOfContinuousLinearEquiv _ u

end Rules

end TemperedDistribution
