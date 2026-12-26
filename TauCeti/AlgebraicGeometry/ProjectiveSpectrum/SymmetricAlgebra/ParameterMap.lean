/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import TauCeti.LinearAlgebra.SymmetricAlgebra.ParameterMap

/-!
# Changing the parameter algebra of projective space

A map of coefficient algebras induces a morphism between the corresponding scalar-extended
projective spaces. We identify it with the map of scheme fiber products. Intertwining linear
automorphisms then give a commuting square of projective scheme morphisms. These comparisons
allow algebra-valued linear actions to be used as algebraic families of projective transformations.

The convention is `Proj(Sym M)`, with `M` the module of linear coordinates. No flatness,
freeness or finite-generation hypothesis is imposed.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
-/

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace AlgebraicGeometry.Proj

universe u

section CommSemiring

variable {R S T : Type u} [CommSemiring R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] (M : Type u) [AddCommMonoid M] [Module R M]

/-- The projective morphism induced by changing the parameter algebra. -/
noncomputable def symmetricAlgebraParameterMap (φ : S →ₐ[R] T) :
    Proj (homogeneousSubmodule T (T ⊗[R] M)) ⟶
      Proj (homogeneousSubmodule S (S ⊗[R] M)) :=
  map (parameterGradedMap M φ) (irrelevant_le_map_parameterGradedMap M φ)

/-- Parameter change pulls projective coordinates back by the corresponding graded map. -/
theorem symmetricAlgebraParameterMap_def (φ : S →ₐ[R] T) :
    symmetricAlgebraParameterMap M φ =
      map (parameterGradedMap M φ) (irrelevant_le_map_parameterGradedMap M φ) := (rfl)

/-- The projective parameter map lies over the given map of affine parameter schemes. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraParameterMap_toSpecCoeff (φ : S →ₐ[R] T) :
    symmetricAlgebraParameterMap M φ ≫ toSpecCoeff (homogeneousSubmodule S (S ⊗[R] M)) =
      toSpecCoeff (homogeneousSubmodule T (T ⊗[R] M)) ≫
        Spec.map (CommRingCat.ofHom (φ : S →+* T)) := by
  simp only [symmetricAlgebraParameterMap_def, parameterGradedMap_def]
  exact LinearMap.map_symmetricAlgebraGradedMapₛₗ_toSpecCoeff _ _

/-- Identity parameter change induces the identity projective morphism. -/
@[simp]
theorem symmetricAlgebraParameterMap_id :
    symmetricAlgebraParameterMap M (AlgHom.id R S) = 𝟙 _ := by
  rw [symmetricAlgebraParameterMap_def, map_congr (parameterGradedMap_id M) _ (by simp), map_id]

/-- Projective parameter change reverses composition of maps of parameter algebras. -/
@[reassoc, simp]
theorem symmetricAlgebraParameterMap_comp {U : Type u} [CommRing U] [Algebra R U]
    (φ : S →ₐ[R] T) (ψ : T →ₐ[R] U) :
    symmetricAlgebraParameterMap M (ψ.comp φ) =
      symmetricAlgebraParameterMap M ψ ≫ symmetricAlgebraParameterMap M φ := by
  rw [symmetricAlgebraParameterMap_def, symmetricAlgebraParameterMap_def,
    symmetricAlgebraParameterMap_def, ← map_comp]
  exact map_congr (parameterGradedMap_comp M φ ψ) _ _

/-- Parameter change intertwines projective pullback whenever it intertwines the linear maps.
The equality includes the induced maps on structure sheaves. -/
@[reassoc]
theorem symmetricAlgebraParameterMap_mapIso (φ : S →ₐ[R] T)
    (e : (S ⊗[R] M) ≃ₗ[S] (S ⊗[R] M))
    (d : (T ⊗[R] M) ≃ₗ[T] (T ⊗[R] M))
    (h : ∀ z, LinearMap.rTensor M φ.toLinearMap (e z) =
      d (LinearMap.rTensor M φ.toLinearMap z)) :
    symmetricAlgebraParameterMap M φ ≫ (symmetricAlgebraMapIso S e).hom =
      (symmetricAlgebraMapIso T d).hom ≫ symmetricAlgebraParameterMap M φ := by
  rw [symmetricAlgebraMapIso_hom, symmetricAlgebraMapIso_hom,
    symmetricAlgebraParameterMap_def, ← map_comp, ← map_comp]
  refine map_congr (GradedRingHom.ext fun x ↦ ?_) _ _
  simp only [← LinearMap.symmetricAlgebraGradedMapₛₗ_eq_gradedMap, parameterGradedMap_def,
    GradedRingHom.comp_apply, LinearMap.symmetricAlgebraGradedMapₛₗ_apply]
  refine _root_.SymmetricAlgebra.mapₛₗ_mapₛₗ_eq e.toLinearMap _ _ d.toLinearMap (fun _ ↦ rfl)
    (fun z ↦ ?_) x
  simpa only [LinearEquiv.coe_toLinearMap, LinearMap.coe_baseChangeₛₗ_id] using h z

end CommSemiring

section CommRing

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] (M : Type u) [AddCommMonoid M] [Module R M]

/-- The coefficient projection is unchanged when parameters are changed. -/
@[reassoc]
theorem symmetricAlgebraParameterMap_baseChangeProjection (φ : S →ₐ[R] T) :
    symmetricAlgebraParameterMap M φ ≫ (symmetricAlgebraScalarTensorIso R S M).hom ≫
        baseChangeProjection (homogeneousSubmodule R M) S =
      (symmetricAlgebraScalarTensorIso R T M).hom ≫
        baseChangeProjection (homogeneousSubmodule R M) T := by
  rw [symmetricAlgebraScalarTensorIso_hom_comp_baseChangeProjection,
    symmetricAlgebraScalarTensorIso_hom_comp_baseChangeProjection,
    symmetricAlgebraParameterMap_def, ← map_comp]
  apply map_congr
  apply GradedRingHom.toRingHom_injective
  apply _root_.SymmetricAlgebra.ringHom_ext
  · ext r
    simp [TauCeti.GradedAlgebra.baseChangeMap_apply,
      TensorProduct.scalarTensorGradedAlgHom_apply,
      ← Algebra.TensorProduct.tmul_one_eq_one_tmul,
      _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_one]
  · intro m
    simp [GradedRingHom.comp_apply, TauCeti.GradedAlgebra.baseChangeMap_apply,
      TensorProduct.scalarTensorGradedAlgHom_apply,
      _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι]

/-- In the fiber-product presentation, parameter change is the usual pullback map. -/
@[reassoc]
theorem symmetricAlgebraParameterMap_baseChangeIso (φ : S →ₐ[R] T) :
    symmetricAlgebraParameterMap M φ ≫ (symmetricAlgebraBaseChangeIso R S M).hom =
      (symmetricAlgebraBaseChangeIso R T M).hom ≫
        pullback.mapSnd _ _ _ (Spec.map (CommRingCat.ofHom (φ : S →+* T)))
          (Spec.map_algHom_comp_map_algebraMap φ) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, symmetricAlgebraBaseChangeIso_hom_fst, pullback.mapSnd_fst]
    exact symmetricAlgebraParameterMap_baseChangeProjection M φ
  · simp

end CommRing

end AlgebraicGeometry.Proj
