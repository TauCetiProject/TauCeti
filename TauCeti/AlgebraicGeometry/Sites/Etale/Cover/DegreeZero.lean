/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Map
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

The input is the compatibility of the coefficient comparison with the identifications of inverse
images of constant sheaves
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_hom_app_constantSheaf`): with it, the
comparison `ℤ ⟶ h⁻¹ ℤ` used by `smallEtaleCoverMap` is the canonical one of
`smallEtalePullbackConstantSheafIso`, and the degree-zero description of the cohomology pullback
along a morphism of sites, `CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback`, applies.

## Main results

* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackCongr_hom_app_constantSheaf`: the
  identification `f⁻¹ ≅ f'⁻¹` for `f = f'` is compatible with the constant-sheaf comparisons.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_hom_app_constantSheaf`: so is the
  comparison of a commutative square.
* `AlgebraicGeometry.Scheme.Hom.equiv₀_smallEtaleCoverMap`: `h^♯` in degree zero.
* `AlgebraicGeometry.Scheme.Hom.equiv₀_smallEtaleCoverAction`: `a^♮` in degree zero.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Hom

section ConstantSheaf

variable {X Y : Scheme.{u}} (A : Type*) [Category* A]
  [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallEtaleTopology Y) A]

/-- For equal morphisms `f = f'`, the identification `f⁻¹ ≅ f'⁻¹` of `smallEtalePullbackCongr`
is compatible with the identifications of the inverse images of a constant sheaf. -/
@[reassoc]
theorem smallEtalePullbackCongr_hom_app_constantSheaf {f f' : X ⟶ Y} (e : f = f')
    [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint]
    (M : A) :
    (smallEtalePullbackCongr e A).hom.app ((constantSheaf (smallEtaleTopology Y) A).obj M) ≫
        (f'.smallEtalePullbackConstantSheafIso A M).hom =
      (f.smallEtalePullbackConstantSheafIso A M).hom := by
  subst e
  simp

end ConstantSheaf

section Square

variable {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
  (A : Type*) [Category* A]
  [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallEtaleTopology Y) A]
  [HasWeakSheafify (smallEtaleTopology X') A] [HasWeakSheafify (smallEtaleTopology Y') A]
  [(f.smallEtalePushforward A).IsRightAdjoint] [(f'.smallEtalePushforward A).IsRightAdjoint]
  [(g.smallEtalePushforward A).IsRightAdjoint] [(g'.smallEtalePushforward A).IsRightAdjoint]

/-- **The comparison of a commutative square is compatible with constant sheaves.** For
`f' ≫ g = g' ≫ f`, the comparison `f'⁻¹ g⁻¹ ≅ g'⁻¹ f⁻¹` of `smallEtalePullbackSquareIso`,
evaluated at a constant sheaf `M`, identifies the two identifications of `f'⁻¹ g⁻¹ M` and
`g'⁻¹ f⁻¹ M` with `M`. -/
@[reassoc]
theorem smallEtalePullbackSquareIso_hom_app_constantSheaf (h : f' ≫ g = g' ≫ f) (M : A) :
    (f.smallEtalePullbackSquareIso g f' g' A h).hom.app
        ((constantSheaf (smallEtaleTopology Y) A).obj M) ≫
        (g'.smallEtalePullback A).map (f.smallEtalePullbackConstantSheafIso A M).hom ≫
          (g'.smallEtalePullbackConstantSheafIso A M).hom =
      (f'.smallEtalePullback A).map (g.smallEtalePullbackConstantSheafIso A M).hom ≫
        (f'.smallEtalePullbackConstantSheafIso A M).hom := by
  have := f'.isRightAdjoint_smallEtalePushforward_comp g A
  have := g'.isRightAdjoint_smallEtalePushforward_comp f A
  have h₁ := smallEtalePullbackComp_hom_app_constantSheaf A f' g M
  have h₂ := smallEtalePullbackComp_hom_app_constantSheaf A g' f M
  rw [smallEtalePullbackSquareIso_def, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, h₂,
    smallEtalePullbackCongr_hom_app_constantSheaf, ← h₁, Iso.inv_hom_id_app_assoc]

end Square

section DegreeZero

variable {X Y X' Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (g : X' ⟶ X) (h : Y' ⟶ Y)
  (w : h ≫ p = p' ≫ g)
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]

omit [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})] in
/-- The comparison `M ⟶ h⁻¹ M` with which `smallEtaleCoverMap` pulls back cohomology along `h`
(for `M = ℤ`) is the canonical one, the inverse of `smallEtalePullbackConstantSheafIso`. -/
theorem smallEtaleCoverMap_comparison (M : AddCommGrpCat.{u}) :
    (p'.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).inv ≫
        (p'.smallEtalePullback AddCommGrpCat.{u}).map
          (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).inv ≫
        (g.smallEtalePullbackSquareIso p h p' AddCommGrpCat.{u} w).inv.app
          ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj M) ≫
        (h.smallEtalePullback AddCommGrpCat.{u}).map
          (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).hom =
      (h.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).inv := by
  rw [← cancel_mono (h.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).hom,
    Iso.inv_hom_id, Category.assoc, Category.assoc, Category.assoc,
    ← smallEtalePullbackSquareIso_hom_app_constantSheaf g p h p' AddCommGrpCat.{u} w M,
    Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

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
  rw [smallEtaleCoverMap_comparison]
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
  let P := p.smallEtalePullback AddCommGrpCat.{u}
  let ψ := smallEtalePullbackId X AddCommGrpCat.{u}
  have hw : a ≫ p = p ≫ 𝟙 X := ha.trans (Category.comp_id p).symm
  have key : p.smallEtaleCoverAction a ha F 0 x =
      Sheaf.H.map (P.map (ψ.hom.app F)) 0 (smallEtaleCoverMap p p (𝟙 X) a hw F 0 x) := by
    rw [smallEtaleCoverMap_eq_map_smallEtaleCoverAction p a ha, ← Sheaf.H.map_comp_apply,
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Sheaf.H.map_id_apply]
  have hiso := congrArg (fun i ↦ i.hom.app F)
    (smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId p a ha
      AddCommGrpCat.{u})
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, Functor.leftUnitor_inv_app, Category.comp_id] at hiso
  rw [key, ← Sheaf.H.equiv₀_naturality, equiv₀_smallEtaleCoverMap p p (𝟙 X) a hw hT hT', ← hiso]
  rfl

end DegreeZero

end AlgebraicGeometry.Scheme.Hom
