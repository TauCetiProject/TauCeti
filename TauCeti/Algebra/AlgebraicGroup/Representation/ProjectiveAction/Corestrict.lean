/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveAction.Naturality

/-!
# Restricting universal projective translation to a subgroup

A morphism of affine group schemes, with coordinate map `f : H →ₐc[R] K`, restricts an
`H`-comodule to a `K`-comodule. Its universal projective translation is the pullback of the
original translation along `Spec K → Spec H`. Both the translation automorphism and the
map to projective space commute with this change of group, as scheme morphisms.

In particular, a closed subgroup acts on projective space by restricting the ambient
family of projective transformations. This comparison applies to the reduced stabilizer
of an embedded curve as well as to nonreduced subgroup schemes. The base ring is arbitrary,
and no finiteness, flatness or projectivity assumption on the comodule is needed.

The comparison uses `TauCeti.Comodule.pointsAction_corestrict` for linear actions and
`TauCeti.Comodule.projectiveUniversalTranslation_naturality` for parameter change.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §2, second lemma, for restriction to the stabilizer of a projective curve.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.Comodule TauCeti.SymmetricAlgebra

namespace BialgHom

universe u

variable {R H K M : Type u} [CommRing R] [CommRing H] [CommRing K]
  [HopfAlgebra R H] [HopfAlgebra R K]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- Projective translation by an algebra-valued point of a restricted representation is
translation by its image point in the original representation. This equality holds on the
entire projective scheme over the parameter algebra. -/
@[simp]
theorem projectivePointsAction_corestrict (f : H →ₐc[R] K)
    {S : Type u} [CommRing S] [Algebra R S] (g : WithConv (K →ₐ[R] S)) :
    (letI : Comodule R K M := Corestrict f.toCoalgHom
     projectivePointsAction R K M S g) =
      projectivePointsAction R H M S (BialgHom.mapDomain f g) := by
  apply Aut.ext
  simp only [projectivePointsAction_apply, pointsAction_corestrict]

/-- Restricting the representation along an affine-group morphism pulls back its universal
projective translation. The square commutes on structure sheaves, also for nonreduced groups. -/
@[reassoc]
theorem projectiveUniversalTranslation_corestrict (f : H →ₐc[R] K) :
    (letI : Comodule R K M := Corestrict f.toCoalgHom
     pullback.mapSnd _ _ _ (Spec.map (CommRingCat.ofHom (f.toAlgHom : H →+* K)))
         (Spec.map_algHom_comp_map_algebraMap f.toAlgHom) ≫
         (projectiveUniversalTranslation R H M).hom =
       (projectiveUniversalTranslation R K M).hom ≫
         pullback.mapSnd _ _ _ (Spec.map (CommRingCat.ofHom (f.toAlgHom : H →+* K)))
           (Spec.map_algHom_comp_map_algebraMap f.toAlgHom)) := by
  let : Comodule R K M := Corestrict f.toCoalgHom
  rw [projectiveUniversalTranslation_def R K M, projectivePointsAction_corestrict]
  simpa only [BialgHom.mapDomain_apply, WithConv.ofConv_toConv, AlgHom.id_comp] using
    projectiveUniversalTranslation_naturality R H M (WithConv.toConv f.toAlgHom)

/-- The inverse universal projective translations also commute with restriction of the
representation along an affine-group morphism. -/
@[reassoc]
theorem projectiveUniversalTranslation_inv_corestrict (f : H →ₐc[R] K) :
    (letI : Comodule R K M := Corestrict f.toCoalgHom
     pullback.mapSnd _ _ _ (Spec.map (CommRingCat.ofHom (f.toAlgHom : H →+* K)))
         (Spec.map_algHom_comp_map_algebraMap f.toAlgHom) ≫
         (projectiveUniversalTranslation R H M).inv =
       (projectiveUniversalTranslation R K M).inv ≫
         pullback.mapSnd _ _ _ (Spec.map (CommRingCat.ofHom (f.toAlgHom : H →+* K)))
           (Spec.map_algHom_comp_map_algebraMap f.toAlgHom)) := by
  let : Comodule R K M := Corestrict f.toCoalgHom
  apply (Iso.eq_inv_comp (projectiveUniversalTranslation R K M)).mpr
  rw [← Category.assoc, ← projectiveUniversalTranslation_corestrict,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The universal projective action map for a restricted representation is the restriction
of the ambient map along the corresponding morphism of affine group schemes. -/
@[reassoc]
theorem projectiveTranslationMap_corestrict (f : H →ₐc[R] K) :
    (letI : Comodule R K M := Corestrict f.toCoalgHom
     pullback.mapSnd _ _ _ (Spec.map (CommRingCat.ofHom (f.toAlgHom : H →+* K)))
         (Spec.map_algHom_comp_map_algebraMap f.toAlgHom) ≫
         projectiveTranslationMap R H M = projectiveTranslationMap R K M) := by
  let : Comodule R K M := Corestrict f.toCoalgHom
  rw [projectiveTranslationMap_def, projectiveUniversalTranslation_corestrict_assoc,
    projectiveTranslationMap_def]
  simp

end BialgHom
