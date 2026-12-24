/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.Complexify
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

For functions with values in `ℂⁿ` and `p = 2`, the complex-linear isometric equivalence
`MeasureTheory.Lp.complexificationEuclideanEquiv` identifies `L²(μ; ℂⁿ)` with the `L²`
complexification of `L²(μ; ℝⁿ)` in the same way, with real and imaginary parts taken componentwise.
It turns the complexification `ContinuousLinearMap.complexifyL2` of a bounded real operator into
its extension `ContinuousLinearMap.complexifyLp` to `ℂⁿ`-valued functions
(`ContinuousLinearMap.complexifyLp_complexificationEuclideanEquiv`).

## Main declarations

* `MeasureTheory.Lp.complexificationEquiv`: the equivalence
  `WithLp 2 (Complexification (Lᵖ(μ; ℝ))) ≃L[ℂ] Lᵖ(μ; ℂ)`.
* `MeasureTheory.Lp.complexificationEquiv_apply` and `MeasureTheory.Lp.coeFn_complexificationEquiv`:
  it sends `f + i g` to `f + i g`, as an element of `Lᵖ` and almost everywhere.
* `MeasureTheory.Lp.reCLM_compLp_complexificationEquiv` and
  `MeasureTheory.Lp.imCLM_compLp_complexificationEquiv`: the real and imaginary parts of the image
  of `f + i g` are `f` and `g`.
* `MeasureTheory.Lp.complexificationEuclideanEquiv`: the isometric equivalence
  `WithLp 2 (Complexification (L²(μ; ℝⁿ))) ≃ₗᵢ[ℂ] L²(μ; ℂⁿ)`.
* `MeasureTheory.Lp.complexificationEuclideanEquiv_apply` and
  `MeasureTheory.Lp.complexificationEuclideanEquiv_symm_apply`: it sends `f + i g` to `f + i g`, and
  its inverse takes the componentwise real and imaginary parts.
* `MeasureTheory.Lp.coeFn_complexificationEuclideanEquiv`: the image of `f + i g` is the function
  `x ↦ f x + i g x`, almost everywhere.
* `MeasureTheory.Lp.reCLM_compLp_complexificationEuclideanEquiv` and
  `MeasureTheory.Lp.imCLM_compLp_complexificationEuclideanEquiv`: the componentwise real and
  imaginary parts of the image of `f + i g` are `f` and `g`.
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

/-! ### Functions with values in `ℂⁿ` -/

namespace MeasureTheory.Lp

variable {ι α : Type*} [Fintype ι] {_ : MeasurableSpace α} {μ : Measure α}

/-- The real and imaginary parts of a function in `L²(μ; ℂⁿ)`, as a complex-linear isometry into
the `L²` complexification of `L²(μ; ℝⁿ)`. -/
private def reImₗᵢ : Lp (EuclideanSpace ℂ ι) 2 μ →ₗᵢ[ℂ]
    WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ)) where
  toFun F := toLp 2
    ⟨EuclideanSpace.reCLM.compLpL 2 μ F, EuclideanSpace.imCLM.compLpL 2 μ F⟩
  map_add' F G := by
    apply ofLp_injective 2
    apply Complexification.ext <;> simp only [map_add, ofLp_add, Complexification.add_re,
      Complexification.add_im]
  map_smul' c F := by
    apply ofLp_injective 2
    apply Complexification.ext <;> simp only [ContinuousLinearMap.reCLM_compLpL_smul,
      ContinuousLinearMap.imCLM_compLpL_smul, ofLp_smul, Complexification.smul_re,
      Complexification.smul_im, RingHom.id_apply]
  norm_map' F := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq]
    conv_rhs => rw [← ContinuousLinearMap.ofRealCLM_compLpL_reCLM_add_I_smul F]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.compLpL_apply,
      ContinuousLinearMap.norm_ofRealCLM_compLp_add_I_smul_sq]

/-- The real and imaginary parts of `f + i g` are `f` and `g`. -/
private theorem reImₗᵢ_ofRealCLM_compLp_add_I_smul
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    reImₗᵢ (EuclideanSpace.ofRealCLM.compLp z.ofLp.re +
      Complex.I • EuclideanSpace.ofRealCLM.compLp z.ofLp.im) = z := by
  apply ofLp_injective 2
  apply Complexification.ext <;>
  · simp only [reImₗᵢ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      ContinuousLinearMap.reCLM_compLpL_smul, ContinuousLinearMap.imCLM_compLpL_smul]
    simp

private theorem reImₗᵢ_surjective : Function.Surjective (reImₗᵢ (ι := ι) (μ := μ)) :=
  fun z ↦ ⟨_, reImₗᵢ_ofRealCLM_compLp_add_I_smul z⟩

variable (μ) in
/-- **`L²(μ; ℂⁿ)` is the complexification of `L²(μ; ℝⁿ)`**: the complex-linear isometric
equivalence from the `L²` complexification of `L²(μ; ℝⁿ)` to `L²(μ; ℂⁿ)` sending `f + i g` to the
complex function `f + i g`. Its inverse takes the componentwise real and imaginary parts. -/
def complexificationEuclideanEquiv :
    WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ)) ≃ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ ι) 2 μ :=
  (LinearIsometryEquiv.ofSurjective reImₗᵢ reImₗᵢ_surjective).symm

/-- `MeasureTheory.Lp.complexificationEuclideanEquiv` sends `f + i g` to `f + i g`. -/
theorem complexificationEuclideanEquiv_apply
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    complexificationEuclideanEquiv μ z = EuclideanSpace.ofRealCLM.compLp z.ofLp.re +
      Complex.I • EuclideanSpace.ofRealCLM.compLp z.ofLp.im := by
  rw [complexificationEuclideanEquiv, LinearIsometryEquiv.symm_apply_eq,
    LinearIsometryEquiv.coe_ofSurjective, reImₗᵢ_ofRealCLM_compLp_add_I_smul]

/-- The inverse of `MeasureTheory.Lp.complexificationEuclideanEquiv` takes the componentwise real
and imaginary parts. -/
@[simp]
theorem complexificationEuclideanEquiv_symm_apply (F : Lp (EuclideanSpace ℂ ι) 2 μ) :
    (complexificationEuclideanEquiv μ).symm F =
      toLp 2 ⟨EuclideanSpace.reCLM.compLp F, EuclideanSpace.imCLM.compLp F⟩ := by
  rw [complexificationEuclideanEquiv, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.coe_ofSurjective]
  simp only [reImₗᵢ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.compLpL_apply]

/-- The image of `f + i g` under `MeasureTheory.Lp.complexificationEuclideanEquiv` is the function
`x ↦ f x + i g x`. -/
theorem coeFn_complexificationEuclideanEquiv
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    complexificationEuclideanEquiv μ z =ᵐ[μ] fun x ↦ EuclideanSpace.ofRealCLM (z.ofLp.re x) +
      Complex.I • EuclideanSpace.ofRealCLM (z.ofLp.im x) := by
  rw [complexificationEuclideanEquiv_apply]
  filter_upwards [Lp.coeFn_add (EuclideanSpace.ofRealCLM.compLp z.ofLp.re)
    (Complex.I • EuclideanSpace.ofRealCLM.compLp z.ofLp.im),
    Lp.coeFn_smul Complex.I (EuclideanSpace.ofRealCLM.compLp z.ofLp.im),
    EuclideanSpace.ofRealCLM.coeFn_compLp z.ofLp.re,
    EuclideanSpace.ofRealCLM.coeFn_compLp z.ofLp.im] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄]

/-- The componentwise real part of the image of `f + i g` under
`MeasureTheory.Lp.complexificationEuclideanEquiv` is `f`. -/
@[simp]
theorem reCLM_compLp_complexificationEuclideanEquiv
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    EuclideanSpace.reCLM.compLp (complexificationEuclideanEquiv μ z) = z.ofLp.re := by
  simpa only [complexificationEuclideanEquiv_symm_apply] using
    congrArg (fun w ↦ w.ofLp.re) ((complexificationEuclideanEquiv μ).symm_apply_apply z)

/-- The componentwise imaginary part of the image of `f + i g` under
`MeasureTheory.Lp.complexificationEuclideanEquiv` is `g`. -/
@[simp]
theorem imCLM_compLp_complexificationEuclideanEquiv
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    EuclideanSpace.imCLM.compLp (complexificationEuclideanEquiv μ z) = z.ofLp.im := by
  simpa only [complexificationEuclideanEquiv_symm_apply] using
    congrArg (fun w ↦ w.ofLp.im) ((complexificationEuclideanEquiv μ).symm_apply_apply z)

end MeasureTheory.Lp

namespace ContinuousLinearMap

open MeasureTheory

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] {_ : MeasurableSpace α}
  {_ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}

/-- On `L²` the extension `ContinuousLinearMap.complexifyLp` of a bounded real operator is its
complexification `ContinuousLinearMap.complexifyL2`, under the identification
`MeasureTheory.Lp.complexificationEuclideanEquiv` of `L²(μ; ℂⁿ)` with the complexification of
`L²(μ; ℝⁿ)`. -/
@[simp]
theorem complexifyLp_complexificationEuclideanEquiv
    (S : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ κ) 2 ν)
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    S.complexifyLp (Lp.complexificationEuclideanEquiv μ z) =
      Lp.complexificationEuclideanEquiv ν (S.complexifyL2 z) := by
  obtain ⟨F, rfl⟩ := (Lp.complexificationEuclideanEquiv μ).symm.surjective z
  rw [LinearIsometryEquiv.apply_symm_apply, Lp.complexificationEuclideanEquiv_symm_apply,
    Lp.complexificationEuclideanEquiv_apply, complexifyLp_apply]
  simp only [compLpL_apply, ofLp_complexifyL2_apply, complexify_apply]

end ContinuousLinearMap
