/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.Square

/-!
# Mates of derived squares of exact functors

Passing to derived categories commutes with taking mates. Here the two vertical functors of a
square have right adjoints, and all functors on the edges and both right adjoints are additive
and preserve finite limits and finite colimits.

## Main results

* `CategoryTheory.TwoSquare.mateEquiv_mapDerivedCategory`: under these hypotheses, the mate of
  the derived square under the derived adjunctions is the derived square of the mate.

## References

* `CategoryTheory.mateEquiv` and `CategoryTheory.unit_mateEquiv` in Mathlib.
* `CategoryTheory.Adjunction.mapDerivedCategory` and
  `CategoryTheory.TwoSquare.mapDerivedCategory` in Tau Ceti.
-/

public section

open CategoryTheory Limits Functor

namespace CategoryTheory.TwoSquare

universe w₁ w₂ w₃ w₄

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  [HasDerivedCategory.{w₃} C] [HasDerivedCategory.{w₄} D]
  {G : A ⥤ C} {L₁ : A ⥤ B} {L₂ : C ⥤ D} {H : B ⥤ D} {R₁ : B ⥤ A} {R₂ : D ⥤ C}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [L₁.Additive] [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [L₂.Additive] [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [R₁.Additive] [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [R₂.Additive] [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]

/-- The path through the first derived unit, compared with the derived functor of
`L₁ ⋙ H ⋙ R₂`. -/
private theorem map_unit_app_comp_mapDerivedCategory_app (a : L₁ ⊣ R₁) (β : TwoSquare R₁ H G R₂)
    (K : DerivedCategory A) :
    G.mapDerivedCategory.map (a.mapDerivedCategory.unit.app K) ≫
        β.mapDerivedCategory.app (L₁.mapDerivedCategory.obj K) ≫
        (mapDerivedCategoryCompIso H R₂).hom.app (L₁.mapDerivedCategory.obj K) ≫
        (mapDerivedCategoryCompIso L₁ (H ⋙ R₂)).hom.app K =
      (NatTrans.mapDerivedCategory ((leftUnitor G).inv ≫ whiskerRight a.unit G ≫
        (associator L₁ R₁ G).hom ≫ whiskerLeft L₁ β)).app K := by
  have hβ := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_naturality_right L₁ β) K
  have hassoc := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_assoc L₁ R₁ G) K
  have ha := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_naturality_left a.unit G) K
  have hunit := NatTrans.congr_app (mapDerivedCategoryCompIso_left_unitality_inv G) K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    associator_hom_app,
    leftUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.id_comp]
    at hβ hassoc ha hunit
  simp only [mapDerivedCategory_def, a.mapDerivedCategory_unit, NatTrans.mapDerivedCategory_comp,
    NatTrans.comp_app, Functor.comp_obj, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [← hβ, ← reassoc_of% hassoc]
  simp only [Iso.inv_hom_id_app_map_assoc]
  rw [← reassoc_of% ha, reassoc_of% hunit]

/-- The path through the second derived unit, compared with the derived functor of
`L₁ ⋙ H ⋙ R₂`. -/
private theorem unit_app_comp_map_mapDerivedCategory_app (b : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H)
    (K : DerivedCategory A) :
    b.mapDerivedCategory.unit.app (G.mapDerivedCategory.obj K) ≫
        R₂.mapDerivedCategory.map (α.mapDerivedCategory.app K) ≫
        (mapDerivedCategoryCompIso H R₂).hom.app (L₁.mapDerivedCategory.obj K) ≫
        (mapDerivedCategoryCompIso L₁ (H ⋙ R₂)).hom.app K =
      (NatTrans.mapDerivedCategory ((rightUnitor G).inv ≫ whiskerLeft G b.unit ≫
        (associator G L₂ R₂).inv ≫ whiskerRight α R₂ ≫ (associator L₁ H R₂).hom)).app K := by
  have hα := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_naturality_left α R₂) K
  have hassoc := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_assoc L₁ H R₂) K
  have hassoc' := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_assoc_inv G L₂ R₂) K
  have hb := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_naturality_right G b.unit) K
  have hunit := NatTrans.congr_app (mapDerivedCategoryCompIso_right_unitality_inv G) K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    associator_hom_app,
    associator_inv_app, rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.id_comp]
    at hα hassoc hassoc' hb hunit
  simp only [mapDerivedCategory_def, b.mapDerivedCategory_unit, NatTrans.mapDerivedCategory_comp,
    NatTrans.comp_app, Functor.comp_obj, Functor.map_comp, Category.assoc]
  rw [← hassoc]
  simp only [Iso.inv_hom_id_app_map_assoc]
  rw [← reassoc_of% hα, ← reassoc_of% hassoc', ← reassoc_of% hb, reassoc_of% hunit]

/-- **Deriving squares commutes with taking mates.** For adjunctions `a : L₁ ⊣ R₁` and
`b : L₂ ⊣ R₂` of additive functors that preserve finite limits and finite colimits, and a square
`α : G ⋙ L₂ ⟶ L₁ ⋙ H` with `G` and `H` of the same kind, the mate of the derived square under
the derived adjunctions is the derived square of the mate of `α`. -/
theorem mateEquiv_mapDerivedCategory (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H) :
    mateEquiv a.mapDerivedCategory b.mapDerivedCategory α.mapDerivedCategory =
      (mateEquiv a b α).mapDerivedCategory := by
  have h : (leftUnitor G).inv ≫ whiskerRight a.unit G ≫ (associator L₁ R₁ G).hom ≫
      whiskerLeft L₁ (mateEquiv a b α) = (rightUnitor G).inv ≫ whiskerLeft G b.unit ≫
        (associator G L₂ R₂).inv ≫ whiskerRight α R₂ ≫ (associator L₁ H R₂).hom := by
    ext X
    simpa using unit_mateEquiv a b α X
  rw [← Equiv.eq_symm_apply]
  ext K
  apply (b.mapDerivedCategory.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine Eq.trans ?_ (unit_mateEquiv_symm a.mapDerivedCategory b.mapDerivedCategory
    (mateEquiv a b α).mapDerivedCategory K)
  rw [← cancel_mono ((mapDerivedCategoryCompIso H R₂).hom.app (L₁.mapDerivedCategory.obj K) ≫
      (mapDerivedCategoryCompIso L₁ (H ⋙ R₂)).hom.app K), Category.assoc, Category.assoc]
  exact (unit_app_comp_map_mapDerivedCategory_app b α K).trans
    ((congrArg (fun τ ↦ (NatTrans.mapDerivedCategory τ).app K) h).symm.trans
      (map_unit_app_comp_mapDerivedCategory_app a (mateEquiv a b α) K).symm)

end CategoryTheory.TwoSquare
