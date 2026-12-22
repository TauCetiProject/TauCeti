/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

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

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] (M : Type u) [AddCommMonoid M] [Module R M]

/-- The graded coordinate map associated to a map of parameter algebras. -/
noncomputable def symmetricAlgebraParameterGradedMap (φ : S →ₐ[R] T) :
    homogeneousSubmodule S (S ⊗[R] M) →+*ᵍ homogeneousSubmodule T (T ⊗[R] M) :=
  ((LinearMap.id : M →ₗ[R] M).baseChangeₛₗ
    (τ := φ.toRingHom) (fun r ↦ φ.commutes r)).symmetricAlgebraGradedMapₛₗ

/-- Changing the parameter algebra sends a linear coordinate to its scalar-extended image. -/
@[simp]
theorem symmetricAlgebraParameterGradedMap_ι (φ : S →ₐ[R] T) (z : S ⊗[R] M) :
    symmetricAlgebraParameterGradedMap M φ (_root_.SymmetricAlgebra.ι S _ z) =
      _root_.SymmetricAlgebra.ι T _ (LinearMap.rTensor M φ.toLinearMap z) := by
  rw [symmetricAlgebraParameterGradedMap, LinearMap.symmetricAlgebraGradedMapₛₗ_apply,
    _root_.SymmetricAlgebra.mapₛₗ_ι]
  congr 1
  exact congrFun (LinearMap.coe_baseChangeₛₗ φ.toLinearMap (fun _ ↦ rfl)
    LinearMap.id (fun r ↦ φ.commutes r)) z

/-- The parameter coordinate map applies the algebra homomorphism to scalars. -/
@[simp]
theorem symmetricAlgebraParameterGradedMap_algebraMap (φ : S →ₐ[R] T) (s : S) :
    symmetricAlgebraParameterGradedMap M φ (algebraMap S _ s) = algebraMap T _ (φ s) := by
  rw [symmetricAlgebraParameterGradedMap, LinearMap.symmetricAlgebraGradedMapₛₗ_apply,
    _root_.SymmetricAlgebra.mapₛₗ_algebraMap]
  rfl

/-- The parameter coordinate map covers the irrelevant ideal, so it induces a global
projective morphism even when the map of parameter algebras is not surjective. -/
theorem irrelevant_le_map_symmetricAlgebraParameterGradedMap (φ : S →ₐ[R] T) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule T (T ⊗[R] M)) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule S (S ⊗[R] M))).map
        (symmetricAlgebraParameterGradedMap M φ) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [irrelevant_eq_span_ι (fun m : M ↦ (1 : T) ⊗ₜ[R] m)
    (TauCeti.span_one_tmul_eq_top (by simp))]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨m, rfl⟩
  rw [HomogeneousIdeal.toIdeal_map]
  have h := Ideal.mem_map_of_mem (symmetricAlgebraParameterGradedMap M φ).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule S (S ⊗[R] M))
      Nat.one_pos (ι_mem_homogeneousSubmodule S _ ((1 : S) ⊗ₜ[R] m)))
  simpa using h

/-- The projective morphism induced by changing the parameter algebra. -/
noncomputable def symmetricAlgebraParameterMap (φ : S →ₐ[R] T) :
    Proj (homogeneousSubmodule T (T ⊗[R] M)) ⟶
      Proj (homogeneousSubmodule S (S ⊗[R] M)) :=
  map (symmetricAlgebraParameterGradedMap M φ)
    (irrelevant_le_map_symmetricAlgebraParameterGradedMap M φ)

/-- Parameter change pulls projective coordinates back by the corresponding graded map. -/
theorem symmetricAlgebraParameterMap_def (φ : S →ₐ[R] T) :
    symmetricAlgebraParameterMap M φ = map (symmetricAlgebraParameterGradedMap M φ)
      (irrelevant_le_map_symmetricAlgebraParameterGradedMap M φ) := (rfl)

/-- The projective parameter map lies over the given map of affine parameter schemes. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraParameterMap_toSpecCoeff (φ : S →ₐ[R] T) :
    symmetricAlgebraParameterMap M φ ≫ toSpecCoeff (homogeneousSubmodule S (S ⊗[R] M)) =
      toSpecCoeff (homogeneousSubmodule T (T ⊗[R] M)) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  rw [symmetricAlgebraParameterMap_def, toSpecCoeff_def, map_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, symmetricAlgebraParameterGradedMap,
    LinearMap.symmetricAlgebraGradedMapₛₗ_gradedZeroRingHom_comp_algebraMap,
    CommRingCat.ofHom_comp, Spec.map_comp, toSpecCoeff_def, Category.assoc]

/-- Identity parameter change induces the identity projective morphism. -/
@[simp]
theorem symmetricAlgebraParameterMap_id :
    symmetricAlgebraParameterMap M (AlgHom.id R S) = 𝟙 _ := by
  have h : symmetricAlgebraParameterGradedMap M (AlgHom.id R S) = .id _ := by
    apply GradedRingHom.toRingHom_injective
    apply _root_.SymmetricAlgebra.ringHom_ext
    · ext s
      simp
    · intro z
      simp
  rw [symmetricAlgebraParameterMap_def, map_congr h _ (by simp), map_id]

/-- Projective parameter change reverses composition of maps of parameter algebras. -/
@[reassoc, simp]
theorem symmetricAlgebraParameterMap_comp {U : Type u} [CommRing U] [Algebra R U]
    (φ : S →ₐ[R] T) (ψ : T →ₐ[R] U) :
    symmetricAlgebraParameterMap M (ψ.comp φ) =
      symmetricAlgebraParameterMap M ψ ≫ symmetricAlgebraParameterMap M φ := by
  rw [symmetricAlgebraParameterMap_def, symmetricAlgebraParameterMap_def,
    symmetricAlgebraParameterMap_def, ← map_comp]
  apply map_congr
  apply GradedRingHom.toRingHom_injective
  apply _root_.SymmetricAlgebra.ringHom_ext
  · ext s
    simp
  · intro z
    simp [LinearMap.rTensor_comp_apply]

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
        pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _)
          (by simp) (by
            rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
            congr 1
            exact congrArg CommRingCat.ofHom φ.comp_algebraMap.symm) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, symmetricAlgebraBaseChangeIso_hom_fst,
      pullback.map, pullback.lift_fst, Category.comp_id]
    exact symmetricAlgebraParameterMap_baseChangeProjection M φ
  · simp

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
  apply map_congr
  apply GradedRingHom.toRingHom_injective
  apply _root_.SymmetricAlgebra.ringHom_ext
  · ext s
    simp [SymmetricAlgebra.gradedMap_apply]
  · intro z
    simp [SymmetricAlgebra.gradedMap_apply, h]

end AlgebraicGeometry.Proj
