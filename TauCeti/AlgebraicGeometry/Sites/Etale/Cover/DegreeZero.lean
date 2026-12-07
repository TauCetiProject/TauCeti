/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Map
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Representation
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Morphisms of covers on étale cohomology in degree zero

Let `h ≫ p = p' ≫ g` be a commutative square of schemes, with `p : Y ⟶ X` and `p' : Y' ⟶ X'`,
and `F` an abelian sheaf on the small étale site of `X`. In degree zero the map of covers
`h^♯ : H⁰(Y, p⁻¹ F) → H⁰(Y', p'⁻¹ g⁻¹ F)` of `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap`
is computed on global sections: under `Sheaf.H.equiv₀` at terminal objects, it is the
restriction of sections along `h`, the unit `p⁻¹ F ⟶ h_* h⁻¹ p⁻¹ F` of the adjunction
`h⁻¹ ⊣ h_*` evaluated at the terminal object, followed by the coefficient comparison
`e_h : h⁻¹ p⁻¹ F ≅ p'⁻¹ g⁻¹ F` (`AlgebraicGeometry.Scheme.Hom.equiv₀_smallEtaleCoverMap`). For an
endomorphism `a` of `Y` over `X` the action `a^♮` on `H⁰` is likewise restriction of sections along
`a` followed by `a⁻¹ p⁻¹ F ≅ p⁻¹ F` (`AlgebraicGeometry.Scheme.Hom.equiv₀_smallEtaleCoverAction`).
For a group `G` acting on `Y` over `X` through `ρ`, the element `g` acts on `H⁰(Y, p⁻¹ F)` by
restriction of sections along the inverse of `ρ g`
(`AlgebraicGeometry.Scheme.Hom.equiv₀_smallEtaleCoverRepresentation`); this is the action of a
finite Galois group on the sections of `p⁻¹ F` over a Galois cover.

The input is the compatibility of the coefficient comparison with the identifications of inverse
images of constant sheaves
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_inv_app_constantSheaf`): with it, the
comparison `ℤ ⟶ h⁻¹ ℤ` used by `smallEtaleCoverMap` is the canonical one of
`smallEtalePullbackConstantSheafIso`, and the degree-zero description of the cohomology pullback
along a morphism of sites, `CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback`, applies.

## Main results

* `AlgebraicGeometry.Scheme.Hom.equiv₀_smallEtaleCoverMap`: `h^♯` in degree zero.
* `AlgebraicGeometry.Scheme.Hom.equiv₀_smallEtaleCoverAction`: `a^♮` in degree zero.
* `AlgebraicGeometry.Scheme.Hom.equiv₀_smallEtaleCoverRepresentation`: the action of a group
  acting on the cover, in degree zero.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Hom

section DegreeZero

variable {X Y X' Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (g : X' ⟶ X) (h : Y' ⟶ Y)
  (w : h ≫ p = p' ≫ g)
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]

/-- **Morphisms of covers in degree zero.** Under `Sheaf.H.equiv₀` at terminal objects `T` of the
small étale site of `Y` and `h⁻¹(T)` of that of `Y'`, the map `h^♯` on `H⁰` is the restriction
of global sections along `h`, the unit of `h⁻¹ ⊣ h_*`, followed by the coefficient comparison
`e_h : h⁻¹ p⁻¹ F ≅ p'⁻¹ g⁻¹ F` of `smallEtalePullbackSquareIso`. -/
theorem equiv₀_smallEtaleCoverMap {T : Y.Etale} (hT : IsTerminal T)
    (hT' : IsTerminal (h.smallEtaleBaseChange.obj T))
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) 0) :
    Sheaf.H.equiv₀ _ hT' (smallEtaleCoverMap p p' g h w F 0 x) =
      ((g.smallEtalePullbackSquareIso p h p' AddCommGrpCat.{u} w).hom.app F).hom.app
          (op (h.smallEtaleBaseChange.obj T))
        (((h.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app
          ((p.smallEtalePullback AddCommGrpCat.{u}).obj F)).hom.app (op T)
            (Sheaf.H.equiv₀ _ hT x)) := by
  rw [smallEtaleCoverMap_eq_coverMap, Sheaf.H.coverMap_apply, ← Sheaf.H.equiv₀_naturality]
  simp only [Iso.symm_hom, Iso.symm_inv]
  have hc : (p'.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} _).inv ≫
      (p'.smallEtalePullback AddCommGrpCat.{u}).map
        (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} _).inv ≫
      (g.smallEtalePullbackSquareIso p h p' AddCommGrpCat.{u} w).inv.app _ ≫
      (h.smallEtalePullback AddCommGrpCat.{u}).map
        (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} _).hom =
      (h.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (.of (ULift.{u} ℤ))).inv := by
    rw [← cancel_mono (h.smallEtalePullbackConstantSheafIso _ _).hom, Iso.inv_hom_id]
    simp only [Category.assoc, smallEtalePullbackSquareIso_inv_app_constantSheaf,
      ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hc]
  exact congrArg _ (Sheaf.H.equiv₀_pullback_sheafPullback h.smallEtaleBaseChange hT hT' _ x)

omit [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})] in
/-- **Automorphisms of a cover in degree zero.** For an endomorphism `a` of `Y` over `X`, under
`Sheaf.H.equiv₀` at terminal objects `T` and `a⁻¹(T)` of the small étale site of `Y`, the action
`a^♮` on `H⁰(Y, p⁻¹ F)` is the restriction of global sections along `a`, the unit of
`a⁻¹ ⊣ a_*`, followed by the identification `a⁻¹ p⁻¹ F ≅ p⁻¹ F` of
`smallEtalePullbackOverIso`. -/
theorem equiv₀_smallEtaleCoverAction (a : Y ⟶ Y) (ha : a ≫ p = p) {T : Y.Etale}
    (hT : IsTerminal T) (hT' : IsTerminal (a.smallEtaleBaseChange.obj T))
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) 0) :
    Sheaf.H.equiv₀ _ hT' (p.smallEtaleCoverAction a ha F 0 x) =
      ((p.smallEtalePullbackOverIso a ha AddCommGrpCat.{u}).hom.app F).hom.app
          (op (a.smallEtaleBaseChange.obj T))
        (((a.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app
          ((p.smallEtalePullback AddCommGrpCat.{u}).obj F)).hom.app (op T)
            (Sheaf.H.equiv₀ _ hT x)) := by
  have hw : a ≫ p = p ≫ 𝟙 X := ha.trans (Category.comp_id p).symm
  have key : p.smallEtaleCoverAction a ha F 0 x =
      Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map
        ((smallEtalePullbackId X AddCommGrpCat.{u}).hom.app F)) 0
          (smallEtaleCoverMap p p (𝟙 X) a hw F 0 x) := by
    rw [smallEtaleCoverMap_eq_map_smallEtaleCoverAction p a ha, ← Sheaf.H.map_comp_apply,
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Sheaf.H.map_id_apply]
  have hiso := congrArg (fun i ↦ i.hom.app F)
    (smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId p a ha
      AddCommGrpCat.{u})
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, Functor.leftUnitor_inv_app, Category.comp_id] at hiso
  rw [key, ← Sheaf.H.equiv₀_naturality, equiv₀_smallEtaleCoverMap p p (𝟙 X) a hw hT hT', ← hiso,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  exact (ConcreteCategory.comp_apply _ _ _).symm

omit [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})] in
/-- **A group acting on a cover, in degree zero.** Let a group `G` act on `Y` over `X` through
`ρ : G →* Aut (Over.mk p)`, and let `a : Y ⟶ Y` be the inverse of the automorphism `ρ g`. Under
`Sheaf.H.equiv₀` at terminal objects `T` and `a⁻¹(T)` of the small étale site of `Y`, the
element `g` acts on `H⁰(Y, p⁻¹ F)` by restriction of global sections along `a`, followed by the
identification `a⁻¹ p⁻¹ F ≅ p⁻¹ F` of `smallEtalePullbackOverIso`. -/
theorem equiv₀_smallEtaleCoverRepresentation {G : Type*} [Group G] (ρ : G →* Aut (Over.mk p))
    (g : G) (a : Y ⟶ Y) (ha : a ≫ p = p) (hg : (ρ g).asIso.inv.left = a) {T : Y.Etale}
    (hT : IsTerminal T) (hT' : IsTerminal (a.smallEtaleBaseChange.obj T))
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) 0) :
    Sheaf.H.equiv₀ _ hT' (p.smallEtaleCoverRepresentation F ρ 0 g x) =
      ((p.smallEtalePullbackOverIso a ha AddCommGrpCat.{u}).hom.app F).hom.app
          (op (a.smallEtaleBaseChange.obj T))
        (((a.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app
          ((p.smallEtalePullback AddCommGrpCat.{u}).obj F)).hom.app (op T)
            (Sheaf.H.equiv₀ _ hT x)) := by
  subst hg
  rw [smallEtaleCoverRepresentation_apply]
  exact equiv₀_smallEtaleCoverAction p _ _ hT hT' F x

end DegreeZero

end AlgebraicGeometry.Scheme.Hom
