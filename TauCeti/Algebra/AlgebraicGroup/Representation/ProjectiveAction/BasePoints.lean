/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveAction.Action
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Base-valued points in universal projective translation

The projective translation of a base-valued group point is the ordinary projective linear
automorphism given by its action on the coordinate module. It is obtained by specializing the
universal translation and applying the fixed-parameter comparison
`Comodule.projectivePointsAction_mapValue_algebraOfId_hom_fst`: the same point viewed over any
parameter algebra defines the constant family of this automorphism.

The comparison identifies universal scheme translation with the individual projective
transformations used to describe stabilizers of projective models. In particular it keeps
track of inverse pullback: the projective automorphism pulls coordinates back by the inverse
of the linear point action. The coordinate module is arbitrary, and the base ring and
parameter algebras need not be fields or reduced.

For the algebraic action of `Spec H` on `Proj(Sym_R M)` (`TauCeti.Comodule.projectiveModObj`),
translation by a rational point `g = Spec φ`, for a character `φ : H →ₐ[R] R`, is therefore the
projective linear automorphism of the linear action of `φ`
(`TauCeti.Comodule.translation_hom_left_projectiveModObj`), that is, projective pullback by the
linear action of `φ⁻¹`
(`TauCeti.Comodule.translation_hom_left_projectiveModObj_eq_symmetricAlgebraMapIso`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §2, second lemma.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv MonoidalCategory
  CartesianMonoidalCategory
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace TauCeti.Comodule

universe u

variable (R H M : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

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

variable {R H M} in
/-- **Translation by a rational point of an affine group on projective space.** For the algebraic
action of `Spec H` on `Proj(Sym_R M)`, translation by the rational point `Spec φ` of a character
`φ : H →ₐ[R] R` is the projective linear automorphism of the linear action of `φ` on `M`. -/
theorem translation_hom_left_projectiveModObj (φ : WithConv (H →ₐ[R] R))
    (g : 𝟙_ (Over (Spec (.of R))) ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (hg : g.left = Spec.map (CommRingCat.ofHom (φ.ofConv : H →+* R))) :
    letI := projectiveModObj R H M
    (translation (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) g).hom.left =
      (Proj.symmetricAlgebraAut R ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M)
        (Representation.asGroupHom (basePointsRepresentation (H := H) M) φ))).asIso.hom := by
  let := projectiveModObj R H M
  have h := comp_translation_hom (𝟙 (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M)))) g
  rw [Category.id_comp] at h
  rw [h, projectiveModObj_smul_left]
  refine Eq.trans ?_ ((lift_basePoint_projectiveTranslationMap R H M φ (𝟙 _)).trans
    (Category.id_comp _))
  congr 1
  have h₁ : (toUnit (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) ≫ g).left =
      𝟙 _ ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) ≫
        Spec.map (CommRingCat.ofHom (φ.ofConv : H →+* R)) := by
    rw [Over.comp_left, hg, Over.toUnit_left, Category.id_comp]
    -- `(Over.mk f).hom` is `f` by unfolding `Over.mk`.
    rfl
  simp only [h₁, Over.id_left]
  -- The two pullbacks differ only in the structure morphism of `Spec H`: `((Spec H).asOver _).hom`
  -- on the left, the spectrum of the algebra map on the right. These agree by unfolding `asOver`.
  rfl

variable {R H M} in
/-- Translation by the rational point `Spec φ` is projective pullback by any linear equivalence
whose underlying map is the linear action of `φ⁻¹`. -/
theorem translation_hom_left_projectiveModObj_eq_symmetricAlgebraMapIso
    (φ : WithConv (H →ₐ[R] R))
    (g : 𝟙_ (Over (Spec (.of R))) ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (hg : g.left = Spec.map (CommRingCat.ofHom (φ.ofConv : H →+* R))) {e : M ≃ₗ[R] M}
    (he : e.toLinearMap = basePointsRepresentation (R := R) (H := H) M φ⁻¹) :
    letI := projectiveModObj R H M
    (translation (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) g).hom.left =
      (Proj.symmetricAlgebraMapIso R e).hom := by
  rw [translation_hom_left_projectiveModObj φ g hg, Proj.symmetricAlgebraAut_apply,
    LinearEquiv.symm_eq_inv, ← map_inv, ← map_inv]
  congr 2
  apply LinearEquiv.toLinearMap_injective
  rw [LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap,
    Representation.asGroupHom_apply, he]

end TauCeti.Comodule
