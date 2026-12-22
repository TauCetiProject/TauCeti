/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveAction.Translation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.FamilyNaturality

/-!
# Specialization of universal projective translation

The projective translations attached to a Hopf comodule commute with changes of parameter
algebra. In particular, pulling back the universal translation along `Spec g`, for an
algebra-valued point `g`, gives precisely the projective translation attached to `g`.
These are identities of scheme morphisms, valid over nonreduced parameter algebras.

This compatibility is needed to pass from the group laws on algebra-valued points to the
scheme action diagrams for projective space and its invariant closed subschemes.
The module consists of homogeneous linear coordinates; for lines in a finite projective
representation, use its dual comodule.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace TauCeti.Comodule

universe u

variable (R H M : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]
  {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

/-- Projective translations of algebra-valued points are natural in the parameter algebra,
as scheme morphisms on the fiber products. -/
@[reassoc]
theorem projectivePointsAction_naturality (φ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] S)) :
    pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _)
        (by simp) (by
          rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap.symm) ≫
        (projectivePointsAction R H M S g).asIso.hom =
      (projectivePointsAction R H M T (AlgHom.mapValue φ g)).asIso.hom ≫
        pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _)
          (by simp) (by
            rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
            exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap.symm) := by
  have h := Proj.symmetricAlgebraFamilyAut_naturality M φ
    (pointsAction M g) (pointsAction M (AlgHom.mapValue φ g)) (fun z ↦ by
      have h := LinearMap.congr_fun (rTensor_comp_endOfPoint M φ g.ofConv) z
      simp only [← LinearEquiv.coe_toLinearMap, pointsAction_toLinearMap, AlgHom.mapValue_apply]
      simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] using h)
  simpa only [projectivePointsAction_apply, Proj.symmetricAlgebraFamilyAut_apply] using h

/-- Pulling back universal projective translation along a group point gives its projective
translation, with the parameter projection fixed. -/
@[reassoc]
theorem projectiveUniversalTranslation_naturality (g : WithConv (H →ₐ[R] S)) :
    pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) (𝟙 _)
        (by simp) (by
          rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) g.ofConv.comp_algebraMap.symm) ≫
        (projectiveUniversalTranslation R H M).hom =
      (projectivePointsAction R H M S g).asIso.hom ≫
        pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) (𝟙 _)
          (by simp) (by
            rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
            exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
              g.ofConv.comp_algebraMap.symm) := by
  rw [projectiveUniversalTranslation_def]
  simpa only [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_id,
    WithConv.toConv_ofConv] using
    projectivePointsAction_naturality R H M g.ofConv (toConv (AlgHom.id R H))

/-- The universal family morphism specializes to the projective translation by each
algebra-valued group element. -/
@[reassoc]
theorem projectiveTranslationMap_specialize (g : WithConv (H →ₐ[R] S)) :
    pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom)) (𝟙 _)
        (by simp) (by
          rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) g.ofConv.comp_algebraMap.symm) ≫
        projectiveTranslationMap R H M =
      (projectivePointsAction R H M S g).asIso.hom ≫ pullback.fst _ _ := by
  rw [projectiveTranslationMap_def, projectiveUniversalTranslation_naturality_assoc]
  simp

end TauCeti.Comodule
