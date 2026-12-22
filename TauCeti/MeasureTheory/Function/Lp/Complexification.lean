/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.RCLike
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex Lebesgue spaces as complexifications of real ones

Every complex function is `f + i g` for real functions `f` and `g`, its real and imaginary parts,
and `f + i g` lies in `Lᵖ(μ; ℂ)` exactly when `f` and `g` lie in `Lᵖ(μ; ℝ)`. So `Lᵖ(μ; ℂ)` is the
complexification of `Lᵖ(μ; ℝ)`. This file records it as the continuous complex-linear equivalence
`MeasureTheory.Lp.complexificationEquiv` from the `L²` complexification
`WithLp 2 (Complexification (Lᵖ(μ; ℝ)))` of `TauCeti.Analysis.InnerProductSpace.Complexification`,
sending `f + i g` to the complex function `f + i g`. Its inverse takes the real and imaginary parts
(`MeasureTheory.Lp.complexificationEquiv_symm_apply`).

Composed with the complexification `ContinuousLinearMap.complexifyL2` of a bounded real operator
`T : X →L[ℝ] Lᵖ(μ; ℝ)`, it turns `T` into the complex-linear operator `x + i y ↦ T x + i T y` from
the `L²` complexification of `X` into `Lᵖ(μ; ℂ)`. This is how a real space of functions, given
with its inclusion into `Lᵖ(μ; ℝ)`, becomes a complex space of complex functions.

The equivalence is not isometric for `p ≠ 2`: the `L²` complexification carries the norm
`√(‖f‖ₚ² + ‖g‖ₚ²)`, which is within a factor `√2` of `‖f + i g‖ₚ`
(`MeasureTheory.Lp.norm_complexificationEquiv_le`,
`MeasureTheory.Lp.norm_complexificationEquiv_symm_le`). For `p = 2`, it is isometric
(`MeasureTheory.Lp.norm_complexificationEquiv_two`,
`MeasureTheory.Lp.norm_complexificationEquiv_symm_two`).

## Main declarations

* `MeasureTheory.Lp.complexificationEquiv`: the equivalence
  `WithLp 2 (Complexification (Lᵖ(μ; ℝ))) ≃L[ℂ] Lᵖ(μ; ℂ)`.
* `MeasureTheory.Lp.complexificationEquiv_apply` and `MeasureTheory.Lp.coeFn_complexificationEquiv`:
  it sends `f + i g` to `f + i g`, as an element of `Lᵖ` and almost everywhere.
* `MeasureTheory.Lp.reCLM_compLp_complexificationEquiv` and
  `MeasureTheory.Lp.imCLM_compLp_complexificationEquiv`: the real and imaginary parts of the image
  of `f + i g` are `f` and `g`.
-/

public section

noncomputable section

open TauCeti WithLp
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} {_ : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α} [Fact (1 ≤ p)]

/-- The complex-linear map `f + i g ↦ f + i g` from the `L²` complexification of `Lᵖ(μ; ℝ)` to
`Lᵖ(μ; ℂ)`. -/
private def ofComplexificationₗ : WithLp 2 (Complexification (Lp ℝ p μ)) →ₗ[ℂ] Lp ℂ p μ where
  toFun z := (RCLike.ofRealCLM (K := ℂ)).compLpL p μ z.ofLp.re +
    Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLpL p μ z.ofLp.im
  map_add' z w := by
    simp only [ofLp_add, Complexification.add_re, Complexification.add_im, map_add, smul_add]
    abel
  map_smul' c z := by
    simp only [ofLp_smul, Complexification.smul_re, Complexification.smul_im, map_sub, map_add,
      map_smul, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    match_scalars <;> simp only [Complex.coe_algebraMap]
    · ring
    · linear_combination (-(c.im : ℂ)) * Complex.I_sq

/-- The complex-linear map `F ↦ Re F + i Im F` from `Lᵖ(μ; ℂ)` to the `L²` complexification of
`Lᵖ(μ; ℝ)`. -/
private def toComplexificationₗ : Lp ℂ p μ →ₗ[ℂ] WithLp 2 (Complexification (Lp ℝ p μ)) where
  toFun F := toLp 2 ⟨(RCLike.reCLM (K := ℂ)).compLpL p μ F,
    (RCLike.imCLM (K := ℂ)).compLpL p μ F⟩
  map_add' F G := by
    apply ofLp_injective 2
    ext <;> simp
  map_smul' c F := by
    apply ofLp_injective 2
    ext
    · simp [Lp.reCLM_compLp_smul]
    · simp [Lp.imCLM_compLp_smul, add_comm]

/-- The map `f + i g ↦ f + i g` is bounded with constant `√2`. -/
private theorem norm_ofComplexificationₗ_le (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    ‖ofComplexificationₗ z‖ ≤ √2 * ‖z‖ := by
  have hre : ‖(RCLike.ofRealCLM (K := ℂ)).compLpL p μ z.ofLp.re‖ = ‖z.ofLp.re‖ := by
    simp
  have him : ‖Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLpL p μ z.ofLp.im‖ = ‖z.ofLp.im‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    simp
  have hsq := complexification_norm_sq_eq z
  refine (norm_add_le _ _).trans ?_
  rw [hre, him]
  -- `(a + b)² ≤ 2 (a² + b²)`.
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two, hsq]
  nlinarith [sq_nonneg (‖z.ofLp.re‖ - ‖z.ofLp.im‖)]

/-- The map `F ↦ Re F + i Im F` is bounded with constant `√2`. -/
private theorem norm_toComplexificationₗ_le (F : Lp ℂ p μ) :
    ‖toComplexificationₗ F‖ ≤ √2 * ‖F‖ := by
  have hsq := complexification_norm_sq_eq (toComplexificationₗ F)
  have hre : ‖(toComplexificationₗ F).ofLp.re‖ ≤ ‖F‖ := Lp.norm_reCLM_compLp_le F
  have him : ‖(toComplexificationₗ F).ofLp.im‖ ≤ ‖F‖ := Lp.norm_imCLM_compLp_le F
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two, hsq]
  nlinarith [norm_nonneg (toComplexificationₗ F).ofLp.re,
    norm_nonneg (toComplexificationₗ F).ofLp.im]

/-- `f + i g ↦ f + i g` is a left inverse of `F ↦ Re F + i Im F`. -/
private theorem ofComplexificationₗ_toComplexificationₗ (F : Lp ℂ p μ) :
    ofComplexificationₗ (toComplexificationₗ F) = F := by
  simp only [ofComplexificationₗ, toComplexificationₗ, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.compLpL_apply]
  exact Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM F

/-- `F ↦ Re F + i Im F` is a left inverse of `f + i g ↦ f + i g`. -/
private theorem toComplexificationₗ_ofComplexificationₗ
    (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    toComplexificationₗ (ofComplexificationₗ z) = z := by
  apply ofLp_injective 2
  ext <;> simp [ofComplexificationₗ, toComplexificationₗ, Lp.reCLM_compLp_smul,
    Lp.imCLM_compLp_smul, RCLike.reCLM_comp_ofRealCLM, RCLike.imCLM_comp_ofRealCLM]

variable (p μ) in
/-- **`Lᵖ(μ; ℂ)` is the complexification of `Lᵖ(μ; ℝ)`**: the continuous complex-linear equivalence
from the `L²` complexification of `Lᵖ(μ; ℝ)` to `Lᵖ(μ; ℂ)` sending `f + i g` to the complex function
`f + i g`. Its inverse takes the real and imaginary parts. -/
def complexificationEquiv : WithLp 2 (Complexification (Lp ℝ p μ)) ≃L[ℂ] Lp ℂ p μ :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { ofComplexificationₗ with
      invFun := toComplexificationₗ
      left_inv := toComplexificationₗ_ofComplexificationₗ
      right_inv := ofComplexificationₗ_toComplexificationₗ }
    (√2) (√2) norm_ofComplexificationₗ_le norm_toComplexificationₗ_le

/-- `MeasureTheory.Lp.complexificationEquiv` sends `f + i g` to `f + i g`. -/
theorem complexificationEquiv_apply (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    complexificationEquiv p μ z = (RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.re +
      Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.im := by
  -- Mathlib has no `apply` lemma for `LinearEquiv.toContinuousLinearEquivOfBounds`: its forward
  -- map is the underlying linear equivalence by definition.
  change ofComplexificationₗ z = _
  simp only [ofComplexificationₗ, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.compLpL_apply]

/-- The inverse of `MeasureTheory.Lp.complexificationEquiv` takes the real and imaginary parts. -/
@[simp]
theorem complexificationEquiv_symm_apply (F : Lp ℂ p μ) :
    (complexificationEquiv p μ).symm F =
      toLp 2 ⟨(RCLike.reCLM (K := ℂ)).compLp F, (RCLike.imCLM (K := ℂ)).compLp F⟩ := by
  -- As above, the inverse is the inverse of the underlying linear equivalence by definition.
  change toComplexificationₗ F = _
  simp only [toComplexificationₗ, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.compLpL_apply]

/-- The image of `f + i g` under `MeasureTheory.Lp.complexificationEquiv` is the function
`x ↦ f x + i g x`. -/
theorem coeFn_complexificationEquiv (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    complexificationEquiv p μ z =ᵐ[μ] fun x ↦ (z.ofLp.re x : ℂ) + Complex.I * z.ofLp.im x := by
  rw [complexificationEquiv_apply]
  filter_upwards [Lp.coeFn_add ((RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.re)
      (Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.im),
    Lp.coeFn_smul Complex.I ((RCLike.ofRealCLM (K := ℂ)).compLp z.ofLp.im),
    (RCLike.ofRealCLM (K := ℂ)).coeFn_compLp z.ofLp.re,
    (RCLike.ofRealCLM (K := ℂ)).coeFn_compLp z.ofLp.im] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul]
  simp

/-- The real part of the image of `f + i g` under `MeasureTheory.Lp.complexificationEquiv`
is `f`. -/
@[simp]
theorem reCLM_compLp_complexificationEquiv (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    (RCLike.reCLM (K := ℂ)).compLp (complexificationEquiv p μ z) = z.ofLp.re := by
  have h := congrArg (fun w ↦ w.ofLp.re) ((complexificationEquiv p μ).symm_apply_apply z)
  simpa only [complexificationEquiv_symm_apply, ofLp_toLp] using h

/-- The imaginary part of the image of `f + i g` under `MeasureTheory.Lp.complexificationEquiv`
is `g`. -/
@[simp]
theorem imCLM_compLp_complexificationEquiv (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    (RCLike.imCLM (K := ℂ)).compLp (complexificationEquiv p μ z) = z.ofLp.im := by
  have h := congrArg (fun w ↦ w.ofLp.im) ((complexificationEquiv p μ).symm_apply_apply z)
  simpa only [complexificationEquiv_symm_apply, ofLp_toLp] using h

/-- `MeasureTheory.Lp.complexificationEquiv` multiplies norms by at most `√2`. -/
theorem norm_complexificationEquiv_le (z : WithLp 2 (Complexification (Lp ℝ p μ))) :
    ‖complexificationEquiv p μ z‖ ≤ √2 * ‖z‖ :=
  norm_ofComplexificationₗ_le z

/-- The inverse of `MeasureTheory.Lp.complexificationEquiv` multiplies norms by at most `√2`. -/
theorem norm_complexificationEquiv_symm_le (F : Lp ℂ p μ) :
    ‖(complexificationEquiv p μ).symm F‖ ≤ √2 * ‖F‖ :=
  norm_toComplexificationₗ_le F

omit [Fact (1 ≤ p)] in
/-- For `p = 2`, `MeasureTheory.Lp.complexificationEquiv` is isometric:
`‖complexificationEquiv 2 μ z‖ = ‖z‖`. -/
@[simp]
theorem norm_complexificationEquiv_two (z : WithLp 2 (Complexification (Lp ℝ 2 μ))) :
    ‖complexificationEquiv 2 μ z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (complexificationEquiv 2 μ z),
    WithLp.complexification_norm_sq_eq,
    ← Lp.integral_norm_sq_eq_norm_sq z.ofLp.re,
    ← Lp.integral_norm_sq_eq_norm_sq z.ofLp.im,
    ← integral_add (Lp.memLp z.ofLp.re).norm.integrable_sq
      (Lp.memLp z.ofLp.im).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexificationEquiv z] with x hx
  rw [hx, ← Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.normSq_add_mul_I,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

omit [Fact (1 ≤ p)] in
/-- For `p = 2`, the inverse of `MeasureTheory.Lp.complexificationEquiv` is isometric:
`‖(complexificationEquiv 2 μ).symm F‖ = ‖F‖`. -/
theorem norm_complexificationEquiv_symm_two (F : Lp ℂ 2 μ) :
    ‖(complexificationEquiv 2 μ).symm F‖ = ‖F‖ := by
  rw [← norm_complexificationEquiv_two, ContinuousLinearEquiv.apply_symm_apply]

end MeasureTheory.Lp
