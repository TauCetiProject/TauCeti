/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Coefficient maps of wedge products and `𝕜`-bilinear pairings

The paired wedge `φ.wedgeWith μ ψ` of two forms is natural in its coefficient spaces
(`TauCeti.SmoothForm.mapCoeff_wedgeWith`). This file records the two special cases that serve as
simp normal forms: coefficient maps applied to either factor, or to the product, are absorbed
into the pairing `μ`.

It also specialises the semilinearity of the paired wedge
(`TauCeti.SmoothForm.wedgeWith_smul_left_of_map_smul`) to pairings that are bilinear over a normed
`ℝ`-algebra `𝕜`, for instance complex-bilinear pairings of complex coefficient spaces: the paired
wedge of rough or smooth forms for the underlying real pairing `μ.bilinearRestrictScalars ℝ ℝ` is
`𝕜`-linear in each factor, for the action of `𝕜` on forms through their coefficients, and `simp`
moves such scalars out of either factor.

## Main declarations

* `TauCeti.RoughForm.wedgeWith_mapCoeff_left`, `TauCeti.RoughForm.wedgeWith_mapCoeff_right`, and
  their `SmoothForm` versions: a coefficient map of either factor is absorbed into the pairing.
* `TauCeti.RoughForm.mapCoeff_wedgeWith_mapCoeff`, `TauCeti.SmoothForm.mapCoeff_wedgeWith_mapCoeff`:
  coefficient maps of both factors are absorbed into the pairing by `bilinearComp`.
* `TauCeti.RoughForm.mapCoeff_wedgeWith_eq_postcomp`,
  `TauCeti.SmoothForm.mapCoeff_wedgeWith_eq_postcomp`: a coefficient map of the product is
  absorbed into the pairing by postcomposition.
* `TauCeti.SmoothForm.wedgeWith_mapCoeff_smulRight`: pairing with a real form times a fixed vector
  `z` is the real wedge with the component `μ(φ, z)`.
* `TauCeti.RoughForm.mapCoeff_reCLM_wedgeWith_mul`,
  `TauCeti.RoughForm.mapCoeff_imCLM_wedgeWith_mul`, and their `SmoothForm` versions: the real and
  imaginary parts of the wedge of complex-valued forms, `Re (φ ∧ ψ) = Re φ ∧ Re ψ - Im φ ∧ Im ψ` and
  `Im (φ ∧ ψ) = Re φ ∧ Im ψ + Im φ ∧ Re ψ`.
* `TauCeti.RoughForm.wedgeWith_bilinearRestrictScalars_smul_left`,
  `TauCeti.RoughForm.wedgeWith_bilinearRestrictScalars_smul_right`, and their `SmoothForm`
  versions: the paired wedge for a
  `𝕜`-bilinear pairing is `𝕜`-linear in each factor; for `𝕜 = ℂ` this is the complex-linearity
  of the wedge of complex-valued forms.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

variable {E H M F₁ F₂ F₃ G₁ G₂ G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k l : ℕ}

/-! ### Rough forms -/

namespace RoughForm

/-- A coefficient map applied to the first factor of a paired wedge is absorbed into the
pairing. -/
@[simp]
theorem wedgeWith_mapCoeff_left (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (L₁ : G₁ →L[ℝ] F₁)
    (φ : RoughForm I M G₁ k) (ψ : RoughForm I M F₂ l) :
    (mapCoeff L₁ φ).wedgeWith μ ψ = φ.wedgeWith (μ.comp L₁) ψ := by
  ext x v
  simp only [wedgeWith_apply, mapCoeff_apply, ContinuousLinearMap.comp_apply]

/-- A coefficient map applied to the second factor of a paired wedge is absorbed into the
pairing. -/
@[simp]
theorem wedgeWith_mapCoeff_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (L₂ : G₂ →L[ℝ] F₂)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M G₂ l) :
    φ.wedgeWith μ (mapCoeff L₂ ψ) =
      φ.wedgeWith (μ.bilinearComp (ContinuousLinearMap.id ℝ F₁) L₂) ψ := by
  ext x v
  simp only [wedgeWith_apply, mapCoeff_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.id_apply]

/-- Coefficient maps applied to the two factors of a paired wedge are absorbed into the
pairing. This is not a simp lemma: `simp` reaches an equal pairing through
`wedgeWith_mapCoeff_left` and `wedgeWith_mapCoeff_right`. -/
theorem mapCoeff_wedgeWith_mapCoeff (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (L₁ : G₁ →L[ℝ] F₁)
    (L₂ : G₂ →L[ℝ] F₂) (φ : RoughForm I M G₁ k) (ψ : RoughForm I M G₂ l) :
    (mapCoeff L₁ φ).wedgeWith μ (mapCoeff L₂ ψ) = φ.wedgeWith (μ.bilinearComp L₁ L₂) ψ := by
  ext x v
  simp only [wedgeWith_apply, mapCoeff_apply, ContinuousLinearMap.bilinearComp_apply]

/-- A coefficient map applied to a paired wedge is absorbed into the pairing. -/
@[simp]
theorem mapCoeff_wedgeWith_eq_postcomp (L : F₃ →L[ℝ] G) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) :
    mapCoeff L (φ.wedgeWith μ ψ) = φ.wedgeWith ((ContinuousLinearMap.postcomp F₂ L).comp μ) ψ := by
  simpa only [mapCoeff_id] using mapCoeff_wedgeWith μ ((ContinuousLinearMap.postcomp F₂ L).comp μ)
    (.id ℝ F₁) (.id ℝ F₂) L (fun _ _ ↦ by simp) φ ψ

/-- **The real part of a wedge of complex-valued forms**: for the wedge given by complex
multiplication, `Re (φ ∧ ψ) = Re φ ∧ Re ψ - Im φ ∧ Im ψ`. This is not a simp lemma: `simp`
absorbs the real part into the pairing through `mapCoeff_wedgeWith_eq_postcomp`. -/
theorem mapCoeff_reCLM_wedgeWith_mul (φ : RoughForm I M ℂ k) (ψ : RoughForm I M ℂ l) :
    mapCoeff Complex.reCLM (φ.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) ψ) =
      (mapCoeff Complex.reCLM φ).wedge (mapCoeff Complex.reCLM ψ) -
        (mapCoeff Complex.imCLM φ).wedge (mapCoeff Complex.imCLM ψ) := by
  ext x v
  rw [mapCoeff_apply, wedgeWith_apply, Pi.sub_apply, sub_apply,
    wedge_apply, wedge_apply]
  simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  simp [Complex.re_sum, mul_sub]

/-- **The imaginary part of a wedge of complex-valued forms**: for the wedge given by complex
multiplication, `Im (φ ∧ ψ) = Re φ ∧ Im ψ + Im φ ∧ Re ψ`. This is not a simp lemma: `simp`
absorbs the imaginary part into the pairing through `mapCoeff_wedgeWith_eq_postcomp`. -/
theorem mapCoeff_imCLM_wedgeWith_mul (φ : RoughForm I M ℂ k) (ψ : RoughForm I M ℂ l) :
    mapCoeff Complex.imCLM (φ.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) ψ) =
      (mapCoeff Complex.reCLM φ).wedge (mapCoeff Complex.imCLM ψ) +
        (mapCoeff Complex.imCLM φ).wedge (mapCoeff Complex.reCLM ψ) := by
  ext x v
  rw [mapCoeff_apply, wedgeWith_apply, Pi.add_apply, add_apply,
    wedge_apply, wedge_apply]
  simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
  simp [Complex.im_sum, mul_add]

section RestrictScalars

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 F₁] [IsScalarTower ℝ 𝕜 F₁] [NormedSpace 𝕜 F₂] [IsScalarTower ℝ 𝕜 F₂]
  [NormedSpace 𝕜 F₃] [IsScalarTower ℝ 𝕜 F₃]

/-- The paired rough-form wedge for a `𝕜`-bilinear pairing is `𝕜`-linear in its first factor. -/
@[simp]
theorem wedgeWith_bilinearRestrictScalars_smul_left (μ : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (c : 𝕜)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) :
    (c • φ).wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) ψ =
      c • φ.wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) ψ :=
  wedgeWith_smul_left_of_map_smul _ (fun a b ↦ by simp) φ ψ

/-- The paired rough-form wedge for a `𝕜`-bilinear pairing is `𝕜`-linear in its second
factor. -/
@[simp]
theorem wedgeWith_bilinearRestrictScalars_smul_right (μ : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (c : 𝕜)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) :
    φ.wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) (c • ψ) =
      c • φ.wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) ψ :=
  wedgeWith_smul_right_of_map_smul _ (fun a b ↦ by simp) φ ψ

end RestrictScalars

end RoughForm

/-! ### Smooth forms -/

namespace SmoothForm

variable [IsManifold I 1 M]

/-- A coefficient map applied to the first factor of a smooth paired wedge is absorbed into the
pairing. -/
@[simp]
theorem wedgeWith_mapCoeff_left (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (L₁ : G₁ →L[ℝ] F₁)
    (φ : SmoothForm I M G₁ k) (ψ : SmoothForm I M F₂ l) :
    wedgeWith μ (mapCoeff L₁ φ) ψ = wedgeWith (μ.comp L₁) φ ψ :=
  Subtype.ext <| by
    simp only [coe_wedgeWith, coe_mapCoeff, RoughForm.wedgeWith_mapCoeff_left]

/-- A coefficient map applied to the second factor of a smooth paired wedge is absorbed into the
pairing. -/
@[simp]
theorem wedgeWith_mapCoeff_right (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (L₂ : G₂ →L[ℝ] F₂)
    (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M G₂ l) :
    wedgeWith μ φ (mapCoeff L₂ ψ) =
      wedgeWith (μ.bilinearComp (ContinuousLinearMap.id ℝ F₁) L₂) φ ψ :=
  Subtype.ext <| by
    simp only [coe_wedgeWith, coe_mapCoeff, RoughForm.wedgeWith_mapCoeff_right]

/-- Coefficient maps applied to the two factors of a smooth paired wedge are absorbed into the
pairing. This is not a simp lemma: `simp` reaches an equal pairing through
`wedgeWith_mapCoeff_left` and `wedgeWith_mapCoeff_right`. -/
theorem mapCoeff_wedgeWith_mapCoeff (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (L₁ : G₁ →L[ℝ] F₁)
    (L₂ : G₂ →L[ℝ] F₂) (φ : SmoothForm I M G₁ k) (ψ : SmoothForm I M G₂ l) :
    wedgeWith μ (mapCoeff L₁ φ) (mapCoeff L₂ ψ) = wedgeWith (μ.bilinearComp L₁ L₂) φ ψ :=
  Subtype.ext <| by
    simp only [coe_wedgeWith, coe_mapCoeff, RoughForm.mapCoeff_wedgeWith_mapCoeff]

/-- A coefficient map applied to a smooth paired wedge is absorbed into the pairing. -/
@[simp]
theorem mapCoeff_wedgeWith_eq_postcomp (L : F₃ →L[ℝ] G) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₂ l) :
    mapCoeff L (wedgeWith μ φ ψ) = wedgeWith ((ContinuousLinearMap.postcomp F₂ L).comp μ) φ ψ :=
  Subtype.ext <| by
    simp only [coe_wedgeWith, coe_mapCoeff, RoughForm.mapCoeff_wedgeWith_eq_postcomp]

/-- Pairing a smooth form `φ` with a real form `c` times a fixed vector `z` by a real-valued
pairing `μ` is the real wedge of the component `μ(φ, z)` with `c`: `μ(φ ∧ c z) = μ(φ, z) ∧ c`. -/
theorem wedgeWith_mapCoeff_smulRight (μ : F₁ →L[ℝ] F₂ →L[ℝ] ℝ) (z : F₂)
    (φ : SmoothForm I M F₁ k) (c : SmoothForm I M ℝ l) :
    wedgeWith μ φ (mapCoeff ((ContinuousLinearMap.id ℝ ℝ).smulRight z) c) =
      wedge (mapCoeff (μ.flip z) φ) c := by
  have hμ : μ.bilinearComp (ContinuousLinearMap.id ℝ F₁)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight z) =
        (ContinuousLinearMap.mul ℝ ℝ).comp (μ.flip z) := by
    ext a
    simp [mul_comm]
  rw [wedge_def, wedgeWith_mapCoeff_right, wedgeWith_mapCoeff_left, hμ]

/-- **The real part of a smooth wedge of complex-valued forms**: for the wedge given by complex
multiplication, `Re (φ ∧ ψ) = Re φ ∧ Re ψ - Im φ ∧ Im ψ`. This is not a simp lemma: `simp`
absorbs the real part into the pairing through `mapCoeff_wedgeWith_eq_postcomp`. -/
theorem mapCoeff_reCLM_wedgeWith_mul (φ : SmoothForm I M ℂ k) (ψ : SmoothForm I M ℂ l) :
    mapCoeff Complex.reCLM (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ) =
      wedge (mapCoeff Complex.reCLM φ) (mapCoeff Complex.reCLM ψ) -
        wedge (mapCoeff Complex.imCLM φ) (mapCoeff Complex.imCLM ψ) :=
  Subtype.ext <| by
    simp only [coe_mapCoeff, coe_wedgeWith, Submodule.coe_sub, coe_wedge,
      RoughForm.mapCoeff_reCLM_wedgeWith_mul]

/-- **The imaginary part of a smooth wedge of complex-valued forms**: for the wedge given by
complex multiplication, `Im (φ ∧ ψ) = Re φ ∧ Im ψ + Im φ ∧ Re ψ`. This is not a simp lemma:
`simp` absorbs the imaginary part into the pairing through `mapCoeff_wedgeWith_eq_postcomp`. -/
theorem mapCoeff_imCLM_wedgeWith_mul (φ : SmoothForm I M ℂ k) (ψ : SmoothForm I M ℂ l) :
    mapCoeff Complex.imCLM (wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ) =
      wedge (mapCoeff Complex.reCLM φ) (mapCoeff Complex.imCLM ψ) +
        wedge (mapCoeff Complex.imCLM φ) (mapCoeff Complex.reCLM ψ) :=
  Subtype.ext <| by
    simp only [coe_mapCoeff, coe_wedgeWith, Submodule.coe_add, coe_wedge,
      RoughForm.mapCoeff_imCLM_wedgeWith_mul]

section RestrictScalars

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 F₁] [IsScalarTower ℝ 𝕜 F₁] [NormedSpace 𝕜 F₂] [IsScalarTower ℝ 𝕜 F₂]
  [NormedSpace 𝕜 F₃] [IsScalarTower ℝ 𝕜 F₃]

/-- The smooth paired wedge for a `𝕜`-bilinear pairing is `𝕜`-linear in its first factor. For
`𝕜 = ℂ` and complex-bilinear pairings, this is complex-linearity of the wedge of complex-valued
forms. -/
@[simp]
theorem wedgeWith_bilinearRestrictScalars_smul_left (μ : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (c : 𝕜)
    (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₂ l) :
    wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) (c • φ) ψ =
      c • wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) φ ψ :=
  Subtype.ext <| by
    simp only [coe_wedgeWith, smul_toRoughForm,
      RoughForm.wedgeWith_bilinearRestrictScalars_smul_left]

/-- The smooth paired wedge for a `𝕜`-bilinear pairing is `𝕜`-linear in its second factor. For
`𝕜 = ℂ` and complex-bilinear pairings, this is complex-linearity of the wedge of complex-valued
forms. -/
@[simp]
theorem wedgeWith_bilinearRestrictScalars_smul_right (μ : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (c : 𝕜)
    (φ : SmoothForm I M F₁ k) (ψ : SmoothForm I M F₂ l) :
    wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) φ (c • ψ) =
      c • wedgeWith (μ.bilinearRestrictScalars ℝ ℝ) φ ψ :=
  Subtype.ext <| by
    simp only [coe_wedgeWith, smul_toRoughForm,
      RoughForm.wedgeWith_bilinearRestrictScalars_smul_right]

end RestrictScalars

end SmoothForm

end TauCeti
