/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.OverMap.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Exact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.Square

/-!
# Derived base change for extension by zero on slice sites

Suppose the four slice sites admit sheafification of abelian groups with the
locally bijective criterion, and their module sheaves admit derived categories.
For a pullback square of site objects and two additive exact left adjoints to
restriction, the classical slice isomorphism induces an isomorphism of derived
functors. Its transpose under the derived adjunctions is the derived square
obtained by taking the mate of the inverse comparison of direct images.
The direct images themselves need not be exact.

The theorem `overMapExtensionByZeroIso_mate` identifies `overMapRestrictionSquare`
for a pullback and the two given adjunctions. Under the exactness assumptions,
`overMapDerivedExtensionByZeroIso_unit` describes the transpose of
`overMapDerivedExtensionByZeroIso` on arbitrary derived objects.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Definition/Proposition 19.1,
  pp. 107–108, for the geometric base change formula.
* `CategoryTheory.Sheaf.overMapExtensionByZeroIso_unit` for the classical slice comparison.
* `CategoryTheory.iterated_mateEquiv_conjugateEquiv_symm` and
  `CategoryTheory.unit_mateEquiv` for the two mate identities.
-/

public noncomputable section

open CategoryTheory Limits Functor SheafOfModules

namespace CategoryTheory.Sheaf

universe u v u₁ v₁ w₁ w₂ w₃ w₄

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] (T : A ⥤ B)
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- The inverse left unitor at the derived object in the unit equation. -/
private theorem leftUnit (K : DerivedCategory A) :
    T.mapDerivedCategory.map ((mapDerivedCategoryIdIso A).inv.app K) ≫
      (mapDerivedCategoryCompIso (𝟭 _) T).hom.app K =
        (NatTrans.mapDerivedCategory (leftUnitor T).inv).app K := by
  have h := NatTrans.congr_app
    (mapDerivedCategoryCompIso_left_unitality (𝟙 _) (leftUnitor T).hom (by ext; simp)) K
  simp only [NatTrans.mapDerivedCategory_id, Category.id_comp, NatTrans.comp_app,
    whiskerRight_app, leftUnitor_hom_app] at h
  -- Give the identity law its morphism before rewriting across the composite functor.
  have hu := h.trans (Category.comp_id
    (T.mapDerivedCategory.map ((mapDerivedCategoryIdIso A).hom.app K)))
  rw [← cancel_mono ((NatIso.mapDerivedCategory (leftUnitor T)).hom.app K),
    Category.assoc, NatIso.mapDerivedCategory_hom, hu]
  rw [← NatIso.mapDerivedCategory_inv, ← NatIso.mapDerivedCategory_hom]
  exact (Iso.inv_hom_id_app_map (mapDerivedCategoryIdIso A) K T.mapDerivedCategory).trans
    (Iso.inv_hom_id_app (NatIso.mapDerivedCategory (leftUnitor T)) K).symm

/-- The inverse right unitor at the same object in the unit equation. -/
private theorem rightUnit (K : DerivedCategory A) :
    (mapDerivedCategoryIdIso B).inv.app (T.mapDerivedCategory.obj K) ≫
      (mapDerivedCategoryCompIso T (𝟭 _)).hom.app K =
        (NatTrans.mapDerivedCategory (rightUnitor T).inv).app K := by
  have h := NatTrans.congr_app
    (mapDerivedCategoryCompIso_right_unitality (𝟙 _) (rightUnitor T).hom (by ext; simp)) K
  simp only [NatTrans.mapDerivedCategory_id, Category.id_comp, NatTrans.comp_app,
    whiskerLeft_app, rightUnitor_hom_app] at h
  have hu := h.trans (Category.comp_id
    ((mapDerivedCategoryIdIso B).hom.app (T.mapDerivedCategory.obj K)))
  rw [← cancel_mono ((NatIso.mapDerivedCategory (rightUnitor T)).hom.app K),
    Category.assoc, NatIso.mapDerivedCategory_hom, hu]
  rw [← NatIso.mapDerivedCategory_inv, ← NatIso.mapDerivedCategory_hom]
  exact (Iso.inv_hom_id_app (mapDerivedCategoryIdIso B) (T.mapDerivedCategory.obj K)).trans
    (Iso.inv_hom_id_app (NatIso.mapDerivedCategory (rightUnitor T)) K).symm

end

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {P X Y Z : C}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {L : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Z)}
  {L' : SheafOfModules.{v} (R.over P) ⥤ SheafOfModules.{v} (R.over Y)}
  (a : L ⊣ overMap R f) (b : L' ⊣ overMap R snd) (sq : IsPullback fst snd f g)

/-- Transpose the inverse comparison of direct images to a square of restrictions. -/
def overMapRestrictionSquare :
    TwoSquare (overMap.{v} R f) (overMap R g) (overMap R fst) (overMap R snd) :=
  (mateEquiv (overMapPushforwardAdj R g) (overMapPushforwardAdj R fst)).symm
    (overMapOverPullbackIso R sq).inv

/-- The restriction square is the mate of classical base change. -/
theorem overMapExtensionByZeroIso_mate :
    mateEquiv a b (overMapExtensionByZeroIso R a b sq).hom =
      overMapRestrictionSquare R sq := by
  apply (mateEquiv a b).eq_symm_apply.mp
  rw [overMapRestrictionSquare, iterated_mateEquiv_conjugateEquiv_symm]
  apply NatTrans.ext
  funext M
  let d := (overMapPushforwardAdj R fst).comp b
  apply (d.homEquiv M ((L ⋙ overMap R g).obj M)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact (overMapExtensionByZeroIso_unit R a b sq M).symm.trans
    (unit_conjugateEquiv_symm (a.comp (overMapPushforwardAdj R g)) d
      (overMapOverPullbackIso R sq).inv M)

variable [HasSheafify (J.over P) AddCommGrpCat.{v}]
  [(J.over P).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over X) AddCommGrpCat.{v}] [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over Y) AddCommGrpCat.{v}] [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over Z) AddCommGrpCat.{v}] [(J.over Z).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasDerivedCategory.{w₁} (SheafOfModules.{v} (R.over P))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{v} (R.over X))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{v} (R.over Y))]
  [HasDerivedCategory.{w₄} (SheafOfModules.{v} (R.over Z))]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L']

/-- Base change for the derived functors of exact extension by zero and restriction. -/
def overMapDerivedExtensionByZeroIso :
    (overMap R fst).mapDerivedCategory ⋙ L'.mapDerivedCategory ≅
      L.mapDerivedCategory ⋙ (overMap R g).mapDerivedCategory :=
  mapDerivedCategoryCompIso (overMap R fst) L' ≪≫
    NatIso.mapDerivedCategory (overMapExtensionByZeroIso R a b sq) ≪≫
    (mapDerivedCategoryCompIso L (overMap R g)).symm

/-- The derived base change map transposes to the derived restriction square
after the unit of the first derived adjunction. -/
theorem overMapDerivedExtensionByZeroIso_unit
    (K : DerivedCategory (SheafOfModules.{v} (R.over X))) :
    (overMap R fst).mapDerivedCategory.map (a.mapDerivedCategory.unit.app K) ≫
      (overMapRestrictionSquare R sq).mapDerivedCategory.app (L.mapDerivedCategory.obj K) =
    b.mapDerivedCategory.unit.app ((overMap R fst).mapDerivedCategory.obj K) ≫
      (overMap R snd).mapDerivedCategory.map
        ((overMapDerivedExtensionByZeroIso R a b sq).hom.app K) := by
  -- The two paths share the same whiskered mate equation and its objectwise normal form.
  let α := (overMapExtensionByZeroIso R a b sq).hom
  let χ : TwoSquare (overMap.{v} R f) (overMap R g) (overMap R fst) (overMap R snd) :=
    overMapRestrictionSquare R sq
  have h : (leftUnitor (overMap.{v} R fst)).inv ≫ whiskerRight a.unit (overMap.{v} R fst) ≫
    (associator L (overMap.{v} R f) (overMap.{v} R fst)).hom ≫
      whiskerLeft L χ = (rightUnitor (overMap.{v} R fst)).inv ≫ whiskerLeft (overMap.{v} R fst)
        b.unit ≫
        (associator (overMap.{v} R fst) L' (overMap.{v} R snd)).inv ≫ whiskerRight α (overMap.{v} R
          snd) ≫ (associator L (overMap.{v} R g) (overMap.{v} R snd)).hom := by
    apply NatTrans.ext
    funext M
    simp only [NatTrans.comp_app, leftUnitor_inv_app, rightUnitor_inv_app, whiskerRight_app,
      whiskerLeft_app, associator_hom_app, associator_inv_app, Category.id_comp, Category.comp_id]
    simpa only [α, χ, overMapExtensionByZeroIso_mate, Functor.id_obj, Functor.comp_obj] using
      unit_mateEquiv a b α M
  have h₄ := NatTrans.congr_app (congrArg (fun τ => NatTrans.mapDerivedCategory τ) h) K
  simp only [NatTrans.mapDerivedCategory_comp] at h₄
  rw [← cancel_mono ((mapDerivedCategoryCompIso (overMap.{v} R g)
    (overMap R snd)).hom.app (L.mapDerivedCategory.obj K) ≫
    (mapDerivedCategoryCompIso L (overMap R g ⋙ overMap R snd)).hom.app K)]
  simp only [overMapDerivedExtensionByZeroIso, Iso.trans_hom, Iso.symm_hom,
    NatIso.mapDerivedCategory_hom,
    TwoSquare.mapDerivedCategory_def, a.mapDerivedCategory_unit, b.mapDerivedCategory_unit,
    NatTrans.comp_app, Functor.comp_obj, Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  have h₇ := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_assoc L (overMap.{v} R g)
    (overMap.{v} R snd)) K
  have h₈ := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_assoc L (overMap.{v} R f)
    (overMap.{v} R fst)) K
  have h₉ := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_assoc_inv (overMap.{v} R fst) L'
    (overMap.{v} R snd)) K
  have h₁₀ := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_naturality_left α (overMap.{v} R
    snd)) K
  have h₁₁ := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_naturality_right L χ) K
  have h₁₂ := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_naturality_left a.unit (overMap.{v}
    R fst)) K
  have h₁₃ := NatTrans.congr_app (mapDerivedCategoryCompIso_hom_naturality_right (overMap.{v} R fst)
    b.unit) K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    associator_inv_app, Functor.comp_obj, Category.id_comp]
    at h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₄
  -- Keep the two paths of the derived mate equation in the same normal form.
  dsimp only [χ] at h₁₁
  dsimp only [α] at h₁₀
  rw [← h₁₁]
  rw [← reassoc_of% h₈]
  rw [← h₇]
  simp only [Iso.inv_hom_id_app_map_assoc]
  rw [← reassoc_of% h₁₀, ← reassoc_of% h₉]
  rw [← reassoc_of% h₁₂, ← reassoc_of% h₁₃,
    reassoc_of% (leftUnit (overMap.{v} R fst) K),
    reassoc_of% (rightUnit (overMap.{v} R fst) K)]
  exact h₄

end CategoryTheory.Sheaf
