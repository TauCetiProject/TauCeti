/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme
public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange.Composition
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Successive base changes of the Picard scheme

Points of a base-changed Picard scheme are classified by adjunction and the relative
Picard comparison. This compares the Picard classes obtained by direct and iterated
base change of the Picard scheme.

See S. L. Kleiman, *The Picard scheme*, Exercise 4.4, for the base-change comparison.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S S' S'' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (h : S'' ⟶ S')

private theorem map_overMapComp_inv_hom_apply (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    (T : Over S'') (x : F.obj (op ((Over.map g).obj ((Over.map h).obj T)))) :
    F.map ((Over.mapComp h g).inv.app T).op
      (F.map ((Over.mapComp h g).hom.app T).op x) = x := by
  simpa only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.op_hom, Iso.op_inv,
    Iso.app_hom, Iso.app_inv] using (F.mapIso ((Over.mapComp h g).app T).op).hom_inv_id_apply x

/-- A point of the twice base-changed Picard scheme classifies the same class through direct
base change, after identifying the underlying families by the canonical pullback isomorphism. -/
theorem relativePicardFppfSheafPullback_hom_app_homEquiv_baseChangeIso_comp [HasPicardScheme f]
    {T : Over S''} (ψ : T ⟶ (Over.pullback h).obj ((Over.pullback g).obj (picardScheme f))) :
    (relativePicardFppfSheafPullback
      (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
        Over.mk (pullback.fst (h ≫ g) f) ⟶
          Over.mk (pullback.fst h (pullback.fst g f)))).hom.app (op T)
      ((picardSchemeRepresentableBy (pullback.fst h (pullback.fst g f))).homEquiv
        ((ψ ≫ (Over.pullback h).map (picardSchemeBaseChangeIso f g).inv) ≫
          (picardSchemeBaseChangeIso (pullback.fst g f) h).inv)) =
      (picardSchemeRepresentableBy (pullback.fst (h ≫ g) f)).homEquiv
        ((ψ ≫ (Over.pullbackComp h g).inv.app (picardScheme f)) ≫
          (picardSchemeBaseChangeIso f (h ≫ g)).inv) := by
  let comparison := (relativePicardFppfSheafBaseChangeIso f (h ≫ g)).hom.hom.app (op T)
  let testMap := ((Over.mapComp h g).inv.app T).op
  apply (ConcreteCategory.bijective_of_isIso comparison).injective
  apply (ConcreteCategory.bijective_of_isIso
    ((relativePicardFppfSheaf f).obj.map testMap)).injective
  -- The underlying presheaf of the restricted sheaf is evaluated at the retagged test scheme.
  dsimp only [comparison, testMap]
  -- Compare the direct restriction with the two successive restrictions.
  rw [relativePicardFppfSheafBaseChangeIso_hom_app_comp]
  -- Evaluate the represented points and transpose them along the slice adjunctions.
  simp only [relativePicardFppfSheafBaseChangeIso_hom_app_homEquiv_comp_baseChangeIso_inv,
    (Over.mapPullbackAdj h).homEquiv_naturality_right_symm, Over.pullbackComp_homEquiv_symm]
  -- Naturality leaves transport along the slice isomorphism and its inverse.
  rw [Functor.RepresentableBy.homEquiv_comp, Functor.comp_map,
    ConcreteCategory.forget_map_eq_ofHom, TypeCat.ofHom_apply]
  exact (map_overMapComp_inv_hom_apply g h (relativePicardFppfSheaf f).obj T _).symm

end

end TauCeti.AlgebraicGeometry
