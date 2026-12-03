/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Complex
public import TauCeti.Geometry.Manifold.DifferentialOperator.Restrict.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule

/-!
# Complex derivations as smooth sections of the complexified tangent bundle

Let `M` be a finite-dimensional, Hausdorff, boundaryless real manifold and
`A_ℂ = C^∞(M, ℂ)` its algebra of complex-valued smooth functions. The complex derivations of
`A_ℂ` correspond complex-linearly to `ℂ ⊗[ℝ] Γ(TM)`
(`TauCeti.complexDerivationEquivComplexifiedVectorField`), and `ℂ ⊗[ℝ] Γ(TM)` is identified with
the smooth sections of the complexified tangent bundle `ℂ ⊗[ℝ] TM`
(`ContMDiffSection.complexificationEquiv`). Both sides are modules over `A_ℂ`: a function acts on
a derivation by multiplying its values, and on a section of `ℂ ⊗[ℝ] TM` pointwise
(`ContMDiffSection.instModuleContMDiffMapOfNormedAlgebra`). This file shows that the composite
identification is `A_ℂ`-linear, so that complex derivations are exactly the smooth complex vector
fields, as modules over the complex-valued functions:

`Der_ℂ(C^∞(M, ℂ)) ≃ Γ(ℂ ⊗[ℝ] TM)` as `C^∞(M, ℂ)`-modules
(`TauCeti.complexDerivationEquivSmoothComplexVectorField`).

This is the complex form of the `C^∞(M, ℝ)`-linear dictionary
`TauCeti.derivationEquivSmoothVectorField` between real derivations and smooth vector fields. A
derivation `δ` goes to the section `Z = X + i Y` whose real and imaginary parts `X` and `Y` are the
vector fields of the real and imaginary parts of `δ`, and `δ` differentiates along `Z`:

`δ f x = (df_x)_ℂ (Z x)`,

where `(df_x)_ℂ : ℂ ⊗[ℝ] T_x M → ℂ` is the complex-linear extension of the differential of `f`
(`TauCeti.liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField`). This formula
characterizes `Z` (`TauCeti.complexDerivationEquivSmoothComplexVectorField_eq_iff`). Under the
identification, the commutator of complex derivations is the complex Lie bracket of complex
vector fields `TauCeti.complexMlieBracket`
(`TauCeti.complexDerivationEquivSmoothComplexVectorField_lie`), and restricting a derivation to an
open subset restricts its complex vector field
(`TauCeti.complexDerivationEquivSmoothComplexVectorField_restrictComplexDerivation`).

## Main definitions

* `TauCeti.complexDerivationEquivSmoothComplexVectorField`: the `C^∞(M, ℂ)`-linear equivalence
  between the complex derivations of `C^∞(M, ℂ)` and the smooth sections of `ℂ ⊗[ℝ] TM`.

## Main results

* `TauCeti.liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField`: a complex
  derivation differentiates along its complex vector field, `δ f x = (df_x)_ℂ (Z x)`.
* `TauCeti.complexDerivationEquivSmoothComplexVectorField_eq_iff`: this formula determines the
  complex vector field of a complex derivation.
* `TauCeti.complexDerivationEquivSmoothComplexVectorField_lie`: commutators of complex derivations
  are complex Lie brackets.
* `TauCeti.complexDerivationEquivSmoothComplexVectorField_restrictComplexDerivation`: the
  identification commutes with restriction to open subsets.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, Lemma 3.3, p. 16, for the real dictionary between derivations and vector fields.
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, §1.2 and §2.6, for the
  complexified tangent bundle and complex vector fields.
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff TensorProduct TauCeti.Complexification

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

/-- **Complex derivations are smooth complex vector fields.** On a finite-dimensional, Hausdorff,
boundaryless real manifold, the complex derivations of `C^∞(M, ℂ)` correspond
`C^∞(M, ℂ)`-linearly to the smooth sections of the complexified tangent bundle `ℂ ⊗[ℝ] TM`: a
derivation `δ` goes to the section `X + i Y`, where `X` and `Y` are the vector fields of the real
and imaginary parts of `δ`. No continuity of the derivations is assumed. -/
def complexDerivationEquivSmoothComplexVectorField :
    Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ ≃ₗ[C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯]
      Cₛ^∞⟮I; Complexification E, fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x⟯ where
  __ := complexDerivationEquivComplexifiedVectorField.trans
      (ContMDiffSection.complexificationEquiv I E ∞ (TangentSpace I : M → Type _))
  map_smul' f δ := by
    apply (ContMDiffSection.complexificationEquivProd I E ∞ (TangentSpace I : M → Type _)).injective
    ext x <;> simp <;> abel

/-- The real part of the complex vector field of `δ` is the vector field of the real part of
`δ`. -/
@[simp]
theorem realPartLinearMap_complexDerivationEquivSmoothComplexVectorField
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffSection.realPartLinearMap I E ∞ (TangentSpace I : M → Type _)
        (complexDerivationEquivSmoothComplexVectorField δ) =
      derivationEquivSmoothVectorField δ.re := by
  simp [complexDerivationEquivSmoothComplexVectorField]

/-- The imaginary part of the complex vector field of `δ` is the vector field of the imaginary
part of `δ`. -/
@[simp]
theorem imaginaryPartLinearMap_complexDerivationEquivSmoothComplexVectorField
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffSection.imaginaryPartLinearMap I E ∞ (TangentSpace I : M → Type _)
        (complexDerivationEquivSmoothComplexVectorField δ) =
      derivationEquivSmoothVectorField δ.im := by
  simp [complexDerivationEquivSmoothComplexVectorField]

/-- The complex vector field of `δ` at `x` is `1 ⊗ X x + i ⊗ Y x`, where `X` and `Y` are the
vector fields of the real and imaginary parts of `δ`. -/
@[simp]
theorem complexDerivationEquivSmoothComplexVectorField_apply
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexDerivationEquivSmoothComplexVectorField δ x =
      1 ⊗ₜ δ.re.vectorField x + Complex.I ⊗ₜ δ.im.vectorField x := by
  simp [complexDerivationEquivSmoothComplexVectorField]

/-- The inverse equivalence sends a complex vector field `Z` to the complexified derivative along
its real part plus `i` times the complexified derivative along its imaginary part. -/
@[simp]
theorem complexDerivationEquivSmoothComplexVectorField_symm_apply
    (Z : Cₛ^∞⟮I; Complexification E, fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x⟯) :
    complexDerivationEquivSmoothComplexVectorField.symm Z =
      Derivation.complexify (vectorFieldDerivation
          (ContMDiffSection.realPartLinearMap I E ∞ (TangentSpace I : M → Type _) Z)) +
        Complex.I • Derivation.complexify (vectorFieldDerivation
          (ContMDiffSection.imaginaryPartLinearMap I E ∞ (TangentSpace I : M → Type _) Z)) := by
  simp [complexDerivationEquivSmoothComplexVectorField]

/-- **A complex derivation differentiates along its complex vector field.** If `δ` corresponds to
the complex vector field `Z`, then `δ f x = (df_x)_ℂ (Z x)`, where `(df_x)_ℂ` is the
complex-linear extension of the differential of `f` to `ℂ ⊗[ℝ] T_x M`. -/
theorem liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (mvfderiv I f x : TangentSpace I x →ₗ[ℝ] ℂ).liftBaseChange ℂ
        (complexDerivationEquivSmoothComplexVectorField δ x) = δ f x := by
  conv_rhs => rw [← δ.complexify_re_add_I_smul_complexify_im]
  rw [complexDerivationEquivSmoothComplexVectorField_apply, map_add,
    LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul,
    add_apply, smul_apply, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffMap.complex_smul_apply, ← Derivation.mvfderiv_vectorField_eq_complexify,
    ← Derivation.mvfderiv_vectorField_eq_complexify, ContinuousLinearMap.coe_coe,
    smul_eq_mul]

/-- A complex derivation `δ` corresponds to the complex vector field `Z` exactly when it
differentiates every complex-valued smooth function along `Z`: `δ f x = (df_x)_ℂ (Z x)`. -/
theorem complexDerivationEquivSmoothComplexVectorField_eq_iff
    {δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    {Z : Cₛ^∞⟮I; Complexification E, fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x⟯} :
    complexDerivationEquivSmoothComplexVectorField δ = Z ↔
      ∀ (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M),
        δ f x = (mvfderiv I f x : TangentSpace I x →ₗ[ℝ] ℂ).liftBaseChange ℂ (Z x) := by
  refine ⟨fun h f x ↦ h ▸
    (liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField δ f x).symm,
    fun h ↦ ?_⟩
  rw [← LinearEquiv.eq_symm_apply]
  ext f x
  rw [h, ← liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField,
    LinearEquiv.apply_symm_apply]

/-- **Commutators are complex Lie brackets.** The complex vector field of the commutator of two
complex derivations is the complex Lie bracket of their complex vector fields. -/
theorem complexDerivationEquivSmoothComplexVectorField_lie
    (δ₁ δ₂ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexDerivationEquivSmoothComplexVectorField ⁅δ₁, δ₂⁆ x =
      complexMlieBracket I (complexDerivationEquivSmoothComplexVectorField δ₁)
        (complexDerivationEquivSmoothComplexVectorField δ₂) x := by
  have h (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ⇑(complexDerivationEquivSmoothComplexVectorField δ) =
        fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] δ.re.vectorField y + Complex.I ⊗ₜ[ℝ] δ.im.vectorField y :=
    funext (complexDerivationEquivSmoothComplexVectorField_apply δ)
  rw [h δ₁, h δ₂, complexMlieBracket_one_tmul_add_I_tmul,
    complexDerivationEquivSmoothComplexVectorField_apply, one_tmul_add_I_tmul_inj,
    Derivation.re_lie, Derivation.im_lie]
  simp only [← Derivation.coe_derivationEquivSmoothVectorField, map_sub, map_add,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_add, Pi.sub_apply, Pi.add_apply]
  simp [Derivation.coe_derivationEquivSmoothVectorField, Derivation.vectorField_lie]

/-- **Restriction to an open subset.** The complex vector field of the restriction of `δ` to an
open subset `U` is, at each point of `U`, the complex vector field of `δ`, read in the tangent space
of `U`. -/
theorem complexDerivationEquivSmoothComplexVectorField_restrictComplexDerivation
    (U : TopologicalSpace.Opens M)
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : U) :
    complexDerivationEquivSmoothComplexVectorField (U.restrictComplexDerivation δ) x =
      ((Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toLinearMap.baseChange ℂ)
        (complexDerivationEquivSmoothComplexVectorField δ x) := by
  simp [Derivation.vectorField_restrictDerivation]

end TauCeti
