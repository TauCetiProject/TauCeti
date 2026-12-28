/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveAction.Naturality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.ConstantFamily

/-!
# Base-valued points in universal projective translation

The projective translation of a base-valued group point is the ordinary projective linear
automorphism given by its action on the coordinate module. More generally, the same point
viewed over any parameter algebra defines the constant family of this automorphism.

The comparison identifies universal scheme translation with the individual projective
transformations used to describe stabilizers of projective models. In particular it keeps
track of inverse pullback: the projective automorphism pulls coordinates back by the inverse
of the linear point action. The coordinate module is arbitrary, and the base ring and
parameter algebras need not be fields or reduced.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §2, second lemma.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace TauCeti.Comodule

universe u

variable (R H M : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- A base-valued point, viewed over any parameter algebra, acts projectively by the constant
family of its ordinary projective linear automorphism. -/
@[reassoc]
theorem projectivePointsAction_mapValue_algebraOfId_hom_fst
    (S : Type u) [CommRing S] [Algebra R S] (g : WithConv (H →ₐ[R] R)) :
    (projectivePointsAction R H M S (AlgHom.mapValue (Algebra.ofId R S) g)).asIso.hom ≫
        pullback.fst _ _ =
      pullback.fst _ _ ≫ (Proj.symmetricAlgebraAut R
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M)
          (Representation.asGroupHom
            (basePointsRepresentation (R := R) (H := H) M) g))).asIso.hom := by
  have he : pointsAction M (AlgHom.mapValue (Algebra.ofId R S) g) =
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M)
        (Representation.asGroupHom
          (basePointsRepresentation (R := R) (H := H) M) g)).baseChange R S := by
    apply LinearEquiv.toLinearMap_injective
    rw [pointsAction_toLinearMap, endOfPoint_mapValue_algebraOfId,
      LinearEquiv.coe_baseChange, LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap,
      Representation.asGroupHom_apply]
  rw [projectivePointsAction_apply, he]
  simpa only [Proj.symmetricAlgebraFamilyAut_apply] using
    Proj.symmetricAlgebraFamilyAut_baseChange_hom_fst R S M
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M)
        (Representation.asGroupHom (basePointsRepresentation (R := R) (H := H) M) g))

/-- Universal projective translation at a base-valued group point is inverse projective
pullback by its linear action, on points valued in every test scheme. -/
@[reassoc (attr := simp)]
theorem lift_basePoint_projectiveTranslationMap {T : Scheme.{u}}
    (g : WithConv (H →ₐ[R] R)) (x : T ⟶ Proj (homogeneousSubmodule R M)) :
    pullback.lift x (x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) ≫
        Spec.map (CommRingCat.ofHom (g.ofConv : H →+* R)))
        (by simp only [Category.assoc, Spec.map_algHom_comp_map_algebraMap_self,
          Category.comp_id]) ≫ projectiveTranslationMap R H M =
      x ≫ (Proj.symmetricAlgebraAut R
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M)
          (Representation.asGroupHom
            (basePointsRepresentation (R := R) (H := H) M) g))).asIso.hom := by
  have h := projectivePointsAction_mapValue_algebraOfId_hom_fst R H M R g
  simp only [AlgHom.mapValue_apply, Algebra.ofId_self, AlgHom.id_comp, toConv_ofConv] at h
  let l : T ⟶ pullback (Proj.toSpecCoeff (homogeneousSubmodule R M))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) :=
    pullback.lift x (x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M)) (by simp)
  have hlift : pullback.lift x
      (x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) ≫
        Spec.map (CommRingCat.ofHom (g.ofConv : H →+* R)))
        (by simp only [Category.assoc, Spec.map_algHom_comp_map_algebraMap_self,
          Category.comp_id]) =
      l ≫ pullback.mapSnd _ _ _ (Spec.map (CommRingCat.ofHom (g.ofConv : H →+* R)))
        (Spec.map_algHom_comp_map_algebraMap g.ofConv) := by
    ext <;> simp [l]
  rw [hlift, Category.assoc, projectiveTranslationMap_specialize, h]
  simp [l]

end TauCeti.Comodule
