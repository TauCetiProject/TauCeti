/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.VectorField
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Holomorphic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SphereIndex

/-!
# The Cauchy–Riemann operator of the tangent bundle of the Riemann sphere

The holomorphic tangent bundle `TS²` of the Riemann sphere `OnePoint ℂ` carries its
Cauchy–Riemann operator `∂bar` (`TauCeti.dbarSection`), with realization
`∂bar : W^{1,p}(S², TS²) → Lᵖ(S², Λ^{0,1} ⊗ TS²)`, `1 < p < ∞`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL`). This file computes its kernel and cokernel.

* **Kernel.** The kernel is the space of holomorphic vector fields `(a + b z + c z²) ∂_z`
  (`OnePoint.holomorphicVectorFieldsEquivKerSobolevL`): kernel elements are the Sobolev sections of
  holomorphic sections (`TauCeti.exists_mdifferentiable_of_sobolevL_dbarSection_eq_zero`), and a
  section of `TS²` is a function `OnePoint ℂ → ℂ`, read in the preferred chart at each point.
* **Cokernel.** The cokernel vanishes, since `c₁(TS²)[S²] + χ(S²) = 4 > 0`
  (`TauCeti.IsRealCauchyRiemannOperator.sobolevL_tangentSpace_surjective_of_eulerChar_pos`).
* **Index.** So the index of `∂bar` is the real dimension of the space of holomorphic vector fields
  (`OnePoint.index_sobolevL_dbarSection_eq_finrank_holomorphicVectorFields`).

That dimension is `6` (`OnePoint.finrank_real_holomorphicVectorFields`), computed from Liouville's
theorem without any index theory. The Riemann–Roch formula
`ind ∂bar = n χ(S²) + 2 c₁(TS²)[S²] = 1 · 2 + 2 · 2 = 6`
(`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two`)
gives the same number; the variant `n χ + c₁`, which would predict `4`, does not.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 and Appendix C.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TauCeti
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

open SmoothAlmostComplexStructure

local instance instVectorBundleRealOnePointTangentCauchyRiemann :
    VectorBundle ℝ ℂ (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type) :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

local instance instContMDiffVectorBundleRealOnePointTangentCauchyRiemann :
    ContMDiffVectorBundle ∞ ℂ (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type) 𝓘(ℝ, ℂ) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance :
      ContMDiffVectorBundle ∞ ℂ (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type) 𝓘(ℂ, ℂ))

variable (A : FiniteBundleAtlas ℂ (OnePoint ℂ) ℂ (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type))
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞
    (dbarSection ℂ ℂ (V := (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type))) univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A holomorphic vector field on the Riemann sphere, as a `C¹` section of the underlying real
tangent bundle. -/
private def OnePoint.holomorphicVectorFieldsToContMDiffSection :
    holomorphicVectorFields.restrictScalars ℝ →ₗ[ℝ]
      Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type)⟯ where
  toFun X := ⟨X.val,
    MDifferentiable.contMDiff_section_real (mem_holomorphicVectorFields.1 X.property)⟩
  map_add' _ _ := ContMDiffSection.ext fun _ ↦ rfl
  map_smul' _ _ := ContMDiffSection.ext fun _ ↦ rfl

/-- The holomorphic vector fields map into the kernel of `∂bar` on `W^{1,p}(S², TS²)`, by taking
Sobolev sections. -/
private def OnePoint.holomorphicVectorFieldsToKerSobolevL :
    holomorphicVectorFields.restrictScalars ℝ →ₗ[ℝ]
      (isRealCauchyRiemannOperator_dbarSection.sobolevL A hDs volume p).ker :=
  ((SobolevSection.ofContMDiffSection A volume p 1).comp
    OnePoint.holomorphicVectorFieldsToContMDiffSection).codRestrict _ fun X ↦
      sobolevL_dbarSection_ofContMDiffSection_eq_zero A hDs
        (mem_holomorphicVectorFields.1 X.property)

private theorem OnePoint.bijective_holomorphicVectorFieldsToKerSobolevL (hp : 1 < p) :
    Function.Bijective (OnePoint.holomorphicVectorFieldsToKerSobolevL A hDs (p := p)) := by
  refine ⟨fun X Y h ↦ Subtype.ext ?_, fun w ↦ ?_⟩
  · have h' := SobolevSection.ofContMDiffSection_injective A volume p 1 (congrArg Subtype.val h)
    exact funext fun x ↦ congrArg (fun s : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ,
      (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type)⟯ ↦ s x) h'
  · obtain ⟨σ, hσ, hw⟩ :=
      exists_mdifferentiable_of_sobolevL_dbarSection_eq_zero A hDs hp w.property
    exact ⟨⟨σ, mem_holomorphicVectorFields.2 hσ⟩, Subtype.ext hw.symm⟩

/-- **The kernel of `∂bar` on `TS²` is the space of holomorphic vector fields.** For `1 < p ≤ ∞`,
the holomorphic vector fields `(a + b z + c z²) ∂_z` on the Riemann sphere are, through their
Sobolev sections, exactly the kernel of the realization
`∂bar : W^{1,p}(S², TS²) → Lᵖ(S², Λ^{0,1} ⊗ TS²)`. -/
def OnePoint.holomorphicVectorFieldsEquivKerSobolevL (hp : 1 < p) :
    holomorphicVectorFields.restrictScalars ℝ ≃ₗ[ℝ]
      (isRealCauchyRiemannOperator_dbarSection.sobolevL A hDs volume p).ker :=
  LinearEquiv.ofBijective _ (bijective_holomorphicVectorFieldsToKerSobolevL A hDs hp)

/-- `OnePoint.holomorphicVectorFieldsEquivKerSobolevL` sends a holomorphic vector field to its
Sobolev section. -/
@[simp]
theorem OnePoint.coe_holomorphicVectorFieldsEquivKerSobolevL_apply (hp : 1 < p)
    (X : holomorphicVectorFields.restrictScalars ℝ) :
    (holomorphicVectorFieldsEquivKerSobolevL A hDs hp X : SobolevSection A volume p 1) =
      SobolevSection.ofContMDiffSection A volume p 1
        ⟨X.val, MDifferentiable.contMDiff_section_real
          (mem_holomorphicVectorFields.1 X.property)⟩ :=
  (rfl)

/-- The inverse of `OnePoint.holomorphicVectorFieldsEquivKerSobolevL` sends the Sobolev section of
a `C¹` section `s` in the kernel back to `s`, read as a function `OnePoint ℂ → ℂ`. -/
@[simp]
theorem OnePoint.coe_holomorphicVectorFieldsEquivKerSobolevL_symm_ofContMDiffSection (hp : 1 < p)
    {s : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type)⟯}
    (hs : SobolevSection.ofContMDiffSection A volume p 1 s ∈
      (isRealCauchyRiemannOperator_dbarSection.sobolevL A hDs volume p).ker) :
    ((holomorphicVectorFieldsEquivKerSobolevL A hDs hp).symm ⟨_, hs⟩ : OnePoint ℂ → ℂ) = s := by
  obtain ⟨X, hX⟩ := (holomorphicVectorFieldsEquivKerSobolevL A hDs hp).surjective ⟨_, hs⟩
  have h := congrArg Subtype.val hX
  rw [coe_holomorphicVectorFieldsEquivKerSobolevL_apply] at h
  have h' := SobolevSection.ofContMDiffSection_injective A volume p 1 h
  rw [← hX, LinearEquiv.symm_apply_apply]
  exact funext fun x ↦ congrArg (fun t : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ,
    (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type)⟯ ↦ t x) h'

/-- **The index of `∂bar` on `TS²` is the dimension of the holomorphic vector fields.** For
`1 < p < ∞`, the realization `∂bar : W^{1,p}(S², TS²) → Lᵖ(S², Λ^{0,1} ⊗ TS²)` is onto, so its
index is the real dimension of its kernel, the space of holomorphic vector fields. -/
theorem OnePoint.index_sobolevL_dbarSection_eq_finrank_holomorphicVectorFields (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    (isRealCauchyRiemannOperator_dbarSection.sobolevL A hDs volume p).index =
      finrank ℝ holomorphicVectorFields := by
  have hsurj := IsRealCauchyRiemannOperator.sobolevL_tangentSpace_surjective_of_eulerChar_pos A
    isRealCauchyRiemannOperator_dbarSection hDs (by simp) hp hp_top
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    LinearMap.finrank_quotient_range_eq_zero_of_surjective hsurj,
    ← (holomorphicVectorFieldsEquivKerSobolevL A hDs hp).finrank_eq, Nat.cast_zero, sub_zero]
  rfl
