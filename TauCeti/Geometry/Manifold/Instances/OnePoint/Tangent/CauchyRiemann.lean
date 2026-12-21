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
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `1 < p ≤ ∞`, the holomorphic vector fields on the Riemann sphere are exactly the `C¹`
sections of the underlying real tangent bundle whose Sobolev sections lie in the kernel of `∂bar`
on `W^{1,p}(S², TS²)`. -/
private def OnePoint.holomorphicVectorFieldsEquivComapKerSobolevL (hp : 1 < p) :
    holomorphicVectorFields.restrictScalars ℝ ≃ₗ[ℝ]
      ((isRealCauchyRiemannOperator_dbarSection.sobolevL A
        (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) volume p).ker).comap
        (SobolevSection.ofContMDiffSection A volume p 1) where
  toFun X := ⟨⟨X.val,
      MDifferentiable.contMDiff_section_real (mem_holomorphicVectorFields.1 X.property)⟩,
    sobolevL_dbarSection_ofContMDiffSection_eq_zero A (mem_holomorphicVectorFields.1 X.property)⟩
  invFun t := ⟨t.val, mem_holomorphicVectorFields.2
    ((ofContMDiffSection_mem_ker_sobolevL_dbarSection_iff A hp t.val).1 t.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inverse of `OnePoint.holomorphicVectorFieldsEquivComapKerSobolevL` reads a `C¹` section
as a function `OnePoint ℂ → ℂ`. -/
private theorem OnePoint.coe_holomorphicVectorFieldsEquivComapKerSobolevL_symm (hp : 1 < p)
    (t : ((isRealCauchyRiemannOperator_dbarSection.sobolevL A
        (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) volume p).ker).comap
        (SobolevSection.ofContMDiffSection A volume p 1)) :
    ((holomorphicVectorFieldsEquivComapKerSobolevL A hp).symm t : OnePoint ℂ → ℂ) = t.val :=
  (rfl)

/-- **The kernel of `∂bar` on `TS²` is the space of holomorphic vector fields.** For `1 < p ≤ ∞`,
the holomorphic vector fields `(a + b z + c z²) ∂_z` on the Riemann sphere are, through their
Sobolev sections, exactly the kernel of the realization
`∂bar : W^{1,p}(S², TS²) → Lᵖ(S², Λ^{0,1} ⊗ TS²)`. -/
def OnePoint.holomorphicVectorFieldsEquivKerSobolevL (hp : 1 < p) :
    holomorphicVectorFields.restrictScalars ℝ ≃ₗ[ℝ]
      (isRealCauchyRiemannOperator_dbarSection.sobolevL A
        (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) volume p).ker :=
  (holomorphicVectorFieldsEquivComapKerSobolevL A hp).trans
    (IsRealCauchyRiemannOperator.kerSobolevLEquivComap A _ _ hp)

/-- `OnePoint.holomorphicVectorFieldsEquivKerSobolevL` sends a holomorphic vector field to its
Sobolev section. -/
@[simp]
theorem OnePoint.coe_holomorphicVectorFieldsEquivKerSobolevL_apply (hp : 1 < p)
    (X : holomorphicVectorFields.restrictScalars ℝ) :
    (holomorphicVectorFieldsEquivKerSobolevL A hp X : SobolevSection A volume p 1) =
      SobolevSection.ofContMDiffSection A volume p 1
        ⟨X.val, MDifferentiable.contMDiff_section_real
          (mem_holomorphicVectorFields.1 X.property)⟩ :=
  IsRealCauchyRiemannOperator.coe_kerSobolevLEquivComap_apply A _ _ hp _

/-- The inverse of `OnePoint.holomorphicVectorFieldsEquivKerSobolevL` sends the Sobolev section of
a `C¹` section `s` in the kernel back to `s`, read as a function `OnePoint ℂ → ℂ`. -/
@[simp]
theorem OnePoint.coe_holomorphicVectorFieldsEquivKerSobolevL_symm_ofContMDiffSection (hp : 1 < p)
    {s : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type)⟯}
    (hs : SobolevSection.ofContMDiffSection A volume p 1 s ∈
      (isRealCauchyRiemannOperator_dbarSection.sobolevL A
        (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) volume p).ker) :
    ((holomorphicVectorFieldsEquivKerSobolevL A hp).symm ⟨_, hs⟩ : OnePoint ℂ → ℂ) = s := by
  rw [holomorphicVectorFieldsEquivKerSobolevL, LinearEquiv.symm_trans_apply,
    IsRealCauchyRiemannOperator.kerSobolevLEquivComap_symm_ofContMDiffSection,
    coe_holomorphicVectorFieldsEquivComapKerSobolevL_symm]

/-- **The index of `∂bar` on `TS²` is the dimension of the holomorphic vector fields.** For
`1 < p < ∞`, the realization `∂bar : W^{1,p}(S², TS²) → Lᵖ(S², Λ^{0,1} ⊗ TS²)` is onto, so its
index is the real dimension of its kernel, the space of holomorphic vector fields. -/
theorem OnePoint.index_sobolevL_dbarSection_eq_finrank_holomorphicVectorFields (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    (isRealCauchyRiemannOperator_dbarSection.sobolevL A
      (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) volume p).index =
      finrank ℝ holomorphicVectorFields := by
  rw [ContinuousLinearMap.index_of_surjective
    (isRealCauchyRiemannOperator_dbarSection.sobolevL A
      (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) volume p)
    (IsRealCauchyRiemannOperator.sobolevL_tangentSpace_surjective_of_eulerChar_pos A _ _
      (by simp) hp hp_top),
    ← (holomorphicVectorFieldsEquivKerSobolevL A hp).finrank_eq,
    ((Submodule.restrictScalarsEquiv ℝ ℂ _ holomorphicVectorFields).restrictScalars ℝ).finrank_eq]
