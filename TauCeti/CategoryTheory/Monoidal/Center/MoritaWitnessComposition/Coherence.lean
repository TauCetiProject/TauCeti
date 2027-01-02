/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Basic
public import Mathlib.CategoryTheory.Products.Associator
import all TauCeti.CategoryTheory.Monoidal.Center.MoritaWitnessComposition.Basic

/-!
# Associativity of actual binary comparisons

The genuine relative associator and its two original balance compatibilities identify both pastings.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
namespace CategoryTheory.Center.MoritaWitnessComposition.Internal

namespace Associator

variable {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory F]
  {M N O P : Type*} [Category M] [Category N] [Category O] [Category P]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
  [MonoidalLeftAction (D × Eᴹᵒᵖ) N]
  [MonoidalLeftAction (E × Fᴹᵒᵖ) O]
  (z : Center C) (w : Center D) (v : Center E) (t : Center F)

/-- The three original comparison components separated by the two original balances. -/
@[expose]
public def generatorWord (Q : (M × N) × O ⥤ P)
    (bD : ∀ (m : M) (n : N) (o : O), Q.obj (((𝟙_ C, MonoidalOpposite.mop w.1) ⊙ₗ m, n), o) ≅ Q.obj
      ((m, (w.1, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n), o))
    (bE : ∀ (m : M) (n : N) (o : O), Q.obj ((m, (𝟙_ D, MonoidalOpposite.mop v.1) ⊙ₗ n), o) ≅ Q.obj
      ((m, n), (v.1, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o))
    (θ : actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ) ≅
      actionLeft M (𝟙_ C, MonoidalOpposite.mop w.1))
    (η : actionLeft N (w.1, 𝟙_ Eᴹᵒᵖ) ≅
      actionLeft N (𝟙_ D, MonoidalOpposite.mop v.1))
    (κ : actionLeft O (v.1, 𝟙_ Fᴹᵒᵖ) ≅
      actionLeft O (𝟙_ E, MonoidalOpposite.mop t.1)) (m : M) (n : N) (o : O) : Q.obj (((z.1, 𝟙_
        Dᴹᵒᵖ) ⊙ₗ m, n), o) ⟶ Q.obj ((m, n), (𝟙_ E, MonoidalOpposite.mop t.1) ⊙ₗ o) :=
  Q.map (Prod.mkHom (Prod.mkHom (θ.hom.app m) (𝟙 n)) (𝟙 o)) ≫ (bD m n o).hom ≫ Q.map (Prod.mkHom
    (Prod.mkHom (𝟙 m) (η.hom.app n)) (𝟙 o)) ≫
    (bE m n o).hom ≫ Q.map (Prod.mkHom (Prod.mkHom (𝟙 m) (𝟙 n)) (κ.hom.app o))

private theorem generatorWord_associator_map {Y : Type*} [Category Y]
    (QL : (M × N) × O ⥤ P) (QR : (M × N) × O ⥤ Y)
    (L : P ⥤ Y) (a : QL ⋙ L ≅ QR)
    (bDL : ∀ (m : M) (n : N) (o : O), QL.obj (((𝟙_ C, MonoidalOpposite.mop w.1) ⊙ₗ m, n), o) ≅
      QL.obj
      ((m, (w.1, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n), o))
    (bDR : ∀ (m : M) (n : N) (o : O), QR.obj (((𝟙_ C, MonoidalOpposite.mop w.1) ⊙ₗ m, n), o) ≅
      QR.obj
      ((m, (w.1, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n), o))
    (bEL : ∀ (m : M) (n : N) (o : O), QL.obj ((m, (𝟙_ D, MonoidalOpposite.mop v.1) ⊙ₗ n), o) ≅
      QL.obj
      ((m, n), (v.1, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o))
    (bER : ∀ (m : M) (n : N) (o : O), QR.obj ((m, (𝟙_ D, MonoidalOpposite.mop v.1) ⊙ₗ n), o) ≅
      QR.obj
      ((m, n), (v.1, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o))
    (first_balance : ∀ (m : M) (n : N) (o : O),
      L.map (bDL m n o).hom ≫ a.hom.app ((m, (w.1, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n), o) =
        a.hom.app (((𝟙_ C, MonoidalOpposite.mop w.1) ⊙ₗ m, n), o) ≫ (bDR m n o).hom)
    (second_balance : ∀ (m : M) (n : N) (o : O),
      L.map (bEL m n o).hom ≫ a.hom.app ((m, n), (v.1, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o) =
        a.hom.app ((m, (𝟙_ D, MonoidalOpposite.mop v.1) ⊙ₗ n), o) ≫ (bER m n o).hom)
    (θ : actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ) ≅
      actionLeft M (𝟙_ C, MonoidalOpposite.mop w.1))
    (η : actionLeft N (w.1, 𝟙_ Eᴹᵒᵖ) ≅
      actionLeft N (𝟙_ D, MonoidalOpposite.mop v.1))
    (κ : actionLeft O (v.1, 𝟙_ Fᴹᵒᵖ) ≅
      actionLeft O (𝟙_ E, MonoidalOpposite.mop t.1)) (m : M) (n : N) (o : O) :
    L.map (generatorWord z w v t QL bDL bEL θ η κ m n o) ≫ a.hom.app ((m, n), (𝟙_
      E, MonoidalOpposite.mop t.1) ⊙ₗ o) =
      a.hom.app (((z.1, 𝟙_ Dᴹᵒᵖ) ⊙ₗ m, n), o) ≫ generatorWord z w v t QR bDR bER θ η κ m n o := by
  have hθ := a.hom.naturality (Prod.mkHom (Prod.mkHom (θ.hom.app m) (𝟙 n)) (𝟙 o))
  have hη := a.hom.naturality (Prod.mkHom (Prod.mkHom (𝟙 m) (η.hom.app n)) (𝟙 o))
  have hκ := a.hom.naturality (Prod.mkHom (Prod.mkHom (𝟙 m) (𝟙 n)) (κ.hom.app o))
  have hE := (second_balance m n o) =≫ QR.map (Prod.mkHom (Prod.mkHom (𝟙 m) (𝟙 n)) (κ.hom.app o))
  have hη' := hη =≫ ((bER m n o).hom ≫ QR.map (Prod.mkHom (Prod.mkHom (𝟙 m) (𝟙 n)) (κ.hom.app o)))
  have hD := (first_balance m n o) =≫
    (QR.map (Prod.mkHom (Prod.mkHom (𝟙 m) (η.hom.app n)) (𝟙 o)) ≫ (bER m n o).hom ≫ QR.map
      (Prod.mkHom (Prod.mkHom (𝟙 m) (𝟙 n)) (κ.hom.app o)))
  have hθ' := hθ =≫
    ((bDR m n o).hom ≫ QR.map (Prod.mkHom (Prod.mkHom (𝟙 m) (η.hom.app n)) (𝟙 o)) ≫ (bER m n
      o).hom ≫ QR.map (Prod.mkHom (Prod.mkHom (𝟙 m) (𝟙 n)) (κ.hom.app o)))
  simp only [Functor.comp_map, Category.assoc] at hE hη' hD hθ'
  simp only [Functor.comp_map] at hθ hη hκ
  dsimp only [generatorWord]
  repeat' erw [L.map_comp]
  simp only [Category.assoc]
  erw [hκ, hE, hη', hD, hθ']
  rfl

/-- The two representing bifunctors in the left parenthesization. -/
@[expose]
public def nestedLeft {X : Type*} [Category X]
    (qMN : M × N ⥤ X) (qXO : X × O ⥤ P) : (M × N) × O ⥤ P :=
  qMN.prod (𝟭 O) ⋙ qXO

/-- The two representing bifunctors in the right parenthesization. -/
@[expose]
public def nestedRight {Y S : Type*} [Category Y] [Category S]
    (qNO : N × O ⥤ Y) (qMY : M × Y ⥤ S) : (M × N) × O ⥤ S :=
  prod.associator M N O ⋙ (𝟭 M).prod qNO ⋙ qMY

section ActualNestedBalances

variable {X Y S : Type*} [Category X] [Category Y] [Category S]
  [MonoidalLeftAction (C × Eᴹᵒᵖ) X] [MonoidalLeftAction (D × Fᴹᵒᵖ) Y]
  (qMN : M × N ⥤ X) (qNO : N × O ⥤ Y)
  (qXO : X × O ⥤ P) (qMY : M × Y ⥤ S)

/-- The first original balance in the left parenthesization. -/
@[expose]
public def nestedDLeft
    (bMN : ∀ (m : M) (d : D) (n : N),
      qMN.obj ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m, n) ≅
        qMN.obj (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n)) (m : M) (n : N) (o : O) :
    (nestedLeft qMN qXO).obj (((𝟙_ C, MonoidalOpposite.mop w.1) ⊙ₗ m, n), o) ≅
      (nestedLeft qMN qXO).obj ((m, (w.1, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n), o) :=
  qXO.mapIso ((bMN m w.1 n).prod (Iso.refl o))

/-- The second original balance, with the inner right exterior identification. -/
@[expose]
public def nestedELeft
    (bXO : ∀ (x : X) (e : E) (o : O),
      qXO.obj ((𝟙_ C, MonoidalOpposite.mop e) ⊙ₗ x, o) ≅
        qXO.obj (x, (e, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o))
    (qMNR : qMN ⋙ actionLeft X (𝟙_ C, MonoidalOpposite.mop v.1) ≅
      (𝟭 M).prod (actionLeft N (𝟙_ D, MonoidalOpposite.mop v.1)) ⋙ qMN)
    (m : M) (n : N) (o : O) :
    (nestedLeft qMN qXO).obj ((m, (𝟙_ D, MonoidalOpposite.mop v.1) ⊙ₗ n), o) ≅
      (nestedLeft qMN qXO).obj ((m, n), (v.1, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o) :=
  qXO.mapIso ((qMNR.app (m, n)).symm.prod (Iso.refl o)) ≪≫
    bXO (qMN.obj (m, n)) v.1 o

/-- The first original balance, with the inner left exterior identification. -/
@[expose]
public def nestedDRight
    (bMY : ∀ (m : M) (d : D) (y : Y),
      qMY.obj ((𝟙_ C, MonoidalOpposite.mop d) ⊙ₗ m, y) ≅
        qMY.obj (m, (d, 𝟙_ Fᴹᵒᵖ) ⊙ₗ y))
    (qNOL : qNO ⋙ actionLeft Y (w.1, 𝟙_ Fᴹᵒᵖ) ≅
      (actionLeft N (w.1, 𝟙_ Eᴹᵒᵖ)).prod (𝟭 O) ⋙ qNO)
    (m : M) (n : N) (o : O) :
    (nestedRight qNO qMY).obj (((𝟙_ C, MonoidalOpposite.mop w.1) ⊙ₗ m, n), o) ≅
      (nestedRight qNO qMY).obj ((m, (w.1, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n), o) :=
  bMY m w.1 (qNO.obj (n, o)) ≪≫
    qMY.mapIso ((Iso.refl m).prod (qNOL.app (n, o)))

/-- The second original balance in the right parenthesization. -/
@[expose]
public def nestedERight
    (bNO : ∀ (n : N) (e : E) (o : O),
      qNO.obj ((𝟙_ D, MonoidalOpposite.mop e) ⊙ₗ n, o) ≅
        qNO.obj (n, (e, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o)) (m : M) (n : N) (o : O) :
    (nestedRight qNO qMY).obj ((m, (𝟙_ D, MonoidalOpposite.mop v.1) ⊙ₗ n), o) ≅
      (nestedRight qNO qMY).obj ((m, n), (v.1, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o) :=
  qMY.mapIso ((Iso.refl m).prod (bNO n v.1 o))

end ActualNestedBalances

end Associator

namespace Associator.LeftBinary

variable {C D E F M N O X P : Type*}
  [Category C] [Category D] [Category E] [Category F]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory F]
  [Category M] [Category N] [Category O] [Category X] [Category P]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
  [MonoidalLeftAction (D × Eᴹᵒᵖ) N]
  [MonoidalLeftAction (E × Fᴹᵒᵖ) O]
  [MonoidalLeftAction (C × Eᴹᵒᵖ) X]

private theorem left_binary_expansion
    (z : Center C) (w : Center D) (v : Center E) (t : Center F)
    (qMN : M × N ⥤ X) (qXO : X × O ⥤ P)
    (θ : actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ) ≅ actionLeft M (𝟙_ C, mop w.1))
    (η : actionLeft N (w.1, 𝟙_ Eᴹᵒᵖ) ≅ actionLeft N (𝟙_ D, mop v.1))
    (κ : actionLeft O (v.1, 𝟙_ Fᴹᵒᵖ) ≅ actionLeft O (𝟙_ E, mop t.1))
    (θX : actionLeft X (z.1, 𝟙_ Eᴹᵒᵖ) ≅ actionLeft X (𝟙_ C, mop v.1))
    (qMNL : qMN ⋙ actionLeft X (z.1, 𝟙_ Eᴹᵒᵖ) ≅
      (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N) ⋙ qMN)
    (qMNR : qMN ⋙ actionLeft X (𝟙_ C, mop v.1) ≅
      (𝟭 M).prod (actionLeft N (𝟙_ D, mop v.1)) ⋙ qMN)
    (bMN : ∀ (m : M) (d : D) (n : N),
      qMN.obj ((𝟙_ C, mop d) ⊙ₗ m, n) ≅ qMN.obj (m, (d, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n))
    (bXO : ∀ (x : X) (e : E) (o : O),
      qXO.obj ((𝟙_ C, mop e) ⊙ₗ x, o) ≅ qXO.obj (x, (e, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o))
    (m : M) (n : N) (o : O)
    (inner_generator : θX.hom.app (qMN.obj (m, n)) =
      qMNL.hom.app (m, n) ≫ qMN.map (Prod.mkHom (θ.hom.app m) (𝟙 n)) ≫
        (bMN m w.1 n).hom ≫ qMN.map (Prod.mkHom (𝟙 m) (η.hom.app n)) ≫
          qMNR.inv.app (m, n)) :
    qXO.map (Prod.mkHom (θX.hom.app (qMN.obj (m, n))) (𝟙 o)) ≫
      (bXO (qMN.obj (m, n)) v.1 o).hom ≫
        qXO.map (Prod.mkHom (𝟙 (qMN.obj (m, n))) (κ.hom.app o)) =
    qXO.map (Prod.mkHom (qMNL.hom.app (m, n)) (𝟙 o)) ≫
      qXO.map (Prod.mkHom (qMN.map (Prod.mkHom (θ.hom.app m) (𝟙 n))) (𝟙 o)) ≫
      (qXO.mapIso ((bMN m w.1 n).prod (Iso.refl o))).hom ≫
      qXO.map (Prod.mkHom (qMN.map (Prod.mkHom (𝟙 m) (η.hom.app n))) (𝟙 o)) ≫
      (qXO.mapIso ((qMNR.app (m, n)).symm.prod (Iso.refl o)) ≪≫
        bXO (qMN.obj (m, n)) v.1 o).hom ≫
      qXO.map (Prod.mkHom (𝟙 (qMN.obj (m, n))) (κ.hom.app o)) := by
  change qXO.map (Prod.mkHom (θX.hom.app (qMN.obj (m, n))) (𝟙 o)) ≫
      (bXO (qMN.obj (m, n)) v.1 o).hom ≫
        qXO.map (Prod.mkHom (𝟙 (qMN.obj (m, n))) (κ.hom.app o)) =
    qXO.map (Prod.mkHom (qMNL.hom.app (m, n)) (𝟙 o)) ≫
      qXO.map (Prod.mkHom (qMN.map (Prod.mkHom (θ.hom.app m) (𝟙 n))) (𝟙 o)) ≫
      qXO.map (Prod.mkHom (bMN m w.1 n).hom (𝟙 o)) ≫
      qXO.map (Prod.mkHom (qMN.map (Prod.mkHom (𝟙 m) (η.hom.app n))) (𝟙 o)) ≫
      (qXO.map (Prod.mkHom (qMNR.inv.app (m, n)) (𝟙 o)) ≫
        (bXO (qMN.obj (m, n)) v.1 o).hom) ≫
      qXO.map (Prod.mkHom (𝟙 (qMN.obj (m, n))) (κ.hom.app o))
  rw [inner_generator]
  erw [(Prod.sectL X o ⋙ qXO).map_comp (qMNL.hom.app (m, n)) _]
  erw [(Prod.sectL X o ⋙ qXO).map_comp (qMN.map (Prod.mkHom (θ.hom.app m) (𝟙 n))) _]
  erw [(Prod.sectL X o ⋙ qXO).map_comp (bMN m w.1 n).hom _]
  erw [(Prod.sectL X o ⋙ qXO).map_comp (qMN.map (Prod.mkHom (𝟙 m) (η.hom.app n))) _]
  repeat' erw [Category.assoc]
  rfl

end Associator.LeftBinary

namespace Associator.RightBinary

variable {C D E F M N O Y P : Type*}
  [Category C] [Category D] [Category E] [Category F]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory F]
  [Category M] [Category N] [Category O] [Category Y] [Category P]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
  [MonoidalLeftAction (D × Eᴹᵒᵖ) N]
  [MonoidalLeftAction (E × Fᴹᵒᵖ) O]
  [MonoidalLeftAction (D × Fᴹᵒᵖ) Y]

private theorem right_binary_expansion
    (z : Center C) (w : Center D) (v : Center E) (t : Center F)
    (qNO : N × O ⥤ Y) (qMY : M × Y ⥤ P)
    (θ : actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ) ≅ actionLeft M (𝟙_ C, mop w.1))
    (η : actionLeft N (w.1, 𝟙_ Eᴹᵒᵖ) ≅ actionLeft N (𝟙_ D, mop v.1))
    (κ : actionLeft O (v.1, 𝟙_ Fᴹᵒᵖ) ≅ actionLeft O (𝟙_ E, mop t.1))
    (ηY : actionLeft Y (w.1, 𝟙_ Fᴹᵒᵖ) ≅ actionLeft Y (𝟙_ D, mop t.1))
    (qNOL : qNO ⋙ actionLeft Y (w.1, 𝟙_ Fᴹᵒᵖ) ≅
      (actionLeft N (w.1, 𝟙_ Eᴹᵒᵖ)).prod (𝟭 O) ⋙ qNO)
    (qNOR : qNO ⋙ actionLeft Y (𝟙_ D, mop t.1) ≅
      (𝟭 N).prod (actionLeft O (𝟙_ E, mop t.1)) ⋙ qNO)
    (bNO : ∀ (n : N) (e : E) (o : O),
      qNO.obj ((𝟙_ D, mop e) ⊙ₗ n, o) ≅ qNO.obj (n, (e, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o))
    (bMY : ∀ (m : M) (d : D) (y : Y),
      qMY.obj ((𝟙_ C, mop d) ⊙ₗ m, y) ≅ qMY.obj (m, (d, 𝟙_ Fᴹᵒᵖ) ⊙ₗ y))
    (m : M) (n : N) (o : O)
    (inner_generator : ηY.hom.app (qNO.obj (n, o)) =
      qNOL.hom.app (n, o) ≫ qNO.map (Prod.mkHom (η.hom.app n) (𝟙 o)) ≫
        (bNO n v.1 o).hom ≫ qNO.map (Prod.mkHom (𝟙 n) (κ.hom.app o)) ≫
          qNOR.inv.app (n, o)) :
    qMY.map (Prod.mkHom (θ.hom.app m) (𝟙 (qNO.obj (n, o)))) ≫
      (bMY m w.1 (qNO.obj (n, o))).hom ≫
        qMY.map (Prod.mkHom (𝟙 m) (ηY.hom.app (qNO.obj (n, o)))) =
    qMY.map (Prod.mkHom (θ.hom.app m) (𝟙 (qNO.obj (n, o)))) ≫
      (bMY m w.1 (qNO.obj (n, o)) ≪≫
        qMY.mapIso ((Iso.refl m).prod (qNOL.app (n, o)))).hom ≫
      qMY.map (Prod.mkHom (𝟙 m) (qNO.map (Prod.mkHom (η.hom.app n) (𝟙 o)))) ≫
      (qMY.mapIso ((Iso.refl m).prod (bNO n v.1 o))).hom ≫
      qMY.map (Prod.mkHom (𝟙 m) (qNO.map (Prod.mkHom (𝟙 n) (κ.hom.app o)))) ≫
      qMY.map (Prod.mkHom (𝟙 m) (qNOR.inv.app (n, o))) := by
  change qMY.map (Prod.mkHom (θ.hom.app m) (𝟙 (qNO.obj (n, o)))) ≫
      (bMY m w.1 (qNO.obj (n, o))).hom ≫
        qMY.map (Prod.mkHom (𝟙 m) (ηY.hom.app (qNO.obj (n, o)))) =
    qMY.map (Prod.mkHom (θ.hom.app m) (𝟙 (qNO.obj (n, o)))) ≫
      ((bMY m w.1 (qNO.obj (n, o))).hom ≫
        qMY.map (Prod.mkHom (𝟙 m) (qNOL.hom.app (n, o)))) ≫
      qMY.map (Prod.mkHom (𝟙 m) (qNO.map (Prod.mkHom (η.hom.app n) (𝟙 o)))) ≫
      qMY.map (Prod.mkHom (𝟙 m) (bNO n v.1 o).hom) ≫
      qMY.map (Prod.mkHom (𝟙 m) (qNO.map (Prod.mkHom (𝟙 n) (κ.hom.app o)))) ≫
      qMY.map (Prod.mkHom (𝟙 m) (qNOR.inv.app (n, o)))
  rw [inner_generator]
  erw [(Prod.sectR m Y ⋙ qMY).map_comp (qNOL.hom.app (n, o)) _]
  erw [(Prod.sectR m Y ⋙ qMY).map_comp (qNO.map (Prod.mkHom (η.hom.app n) (𝟙 o))) _]
  erw [(Prod.sectR m Y ⋙ qMY).map_comp (bNO n v.1 o).hom _]
  erw [(Prod.sectR m Y ⋙ qMY).map_comp (qNO.map (Prod.mkHom (𝟙 n) (κ.hom.app o))) _]
  repeat' erw [Category.assoc]
  rfl

end Associator.RightBinary

namespace Coherence

variable {K B X Y U T : Type*} [Semiring K]
  [Category B] [MonoidalCategory B] [Category X] [Category Y]
  [Preadditive X] [Preadditive Y] [Linear K X] [Linear K Y]
  [MonoidalLeftAction B X] [MonoidalLeftAction B Y]
  [Category U] [Category T]

/-- The chosen scalar-linear, right-exact bimodule functors between the given products. -/
public abbrev Chosen := (Rex.rexModuleFunctors K B X Y).FullSubcategory

/-- Restrict chosen native bimodule functors along the given generator functor. -/
@[expose]
public def precomposition (q : U ⥤ X) : Chosen (K := K) (B := B) (X := X) (Y := Y) ⥤ (U ⥤ Y) :=
  (Rex.rexModuleFunctors K B X Y).ι ⋙ TauCeti.ModuleFunctor.forget ⋙
    (Functor.whiskeringLeft U X Y).obj q

private theorem reflect_native
    (q : U ⥤ X)
    (restriction : Chosen (K := K) (B := B) (X := X) (Y := Y) ⥤ T)
    (hrestriction : restriction.FullyFaithful)
    (forgetBalance : T ⥤ (U ⥤ Y)) [forgetBalance.Faithful]
    (view : restriction ⋙ forgetBalance ≅ precomposition q)
    {F G : Chosen (K := K) (B := B) (X := X) (Y := Y)}
    (f g : F.obj ⟶ G.obj)
    (h : ∀ u, f.val.app (q.obj u) = g.val.app (q.obj u)) : f = g := by
  have hc : (Rex.rexModuleFunctors K B X Y).homMk f =
      (Rex.rexModuleFunctors K B X Y).homMk g := by
    apply hrestriction.map_injective
    apply forgetBalance.map_injective
    apply (cancel_mono (view.hom.app G)).mp
    change (restriction ⋙ forgetBalance).map
        ((Rex.rexModuleFunctors K B X Y).homMk f) ≫ view.hom.app G =
      (restriction ⋙ forgetBalance).map
        ((Rex.rexModuleFunctors K B X Y).homMk g) ≫ view.hom.app G
    rw [view.hom.naturality, view.hom.naturality]
    congr 1
    apply NatTrans.ext
    funext u
    exact h u
  exact congrArg (fun k => k.hom) hc

end Coherence

namespace Coherence.AssociatorConjugation

variable {K B P S U : Type*} [Semiring K] [Category B] [MonoidalCategory B]
  [Category P] [Category S] [Category U] [Preadditive P] [Preadditive S]
  [Linear K P] [Linear K S] [MonoidalLeftAction B P] [MonoidalLeftAction B S]

variable
    (L : TauCeti.ModuleFunctor K B P S)
    (FP GP : TauCeti.ModuleFunctor K B P P)
    (FS GS : TauCeti.ModuleFunctor K B S S)
    (ΘP : FP ≅ GP) (ΘS : FS ≅ GS)
    (QL : U ⥤ P) (QR : U ⥤ S) (left right : U ⥤ U)
    (a : QL ⋙ L.toFunctor ≅ QR)
    (eL : TauCeti.ModuleFunctor.comp FP L ≅ TauCeti.ModuleFunctor.comp L FS)
    (eR : TauCeti.ModuleFunctor.comp GP L ≅ TauCeti.ModuleFunctor.comp L GS)
    (qLL : QL ⋙ FP.toFunctor ≅ left ⋙ QL)
    (qLR : QL ⋙ GP.toFunctor ≅ right ⋙ QL)
    (qRL : QR ⋙ FS.toFunctor ≅ left ⋙ QR)
    (qRR : QR ⋙ GS.toFunctor ≅ right ⋙ QR)
    (WL : ∀ u, QL.obj (left.obj u) ⟶ QL.obj (right.obj u))
    (WR : ∀ u, QR.obj (left.obj u) ⟶ QR.obj (right.obj u))
    (generatorP : ∀ u, ΘP.hom.val.app (QL.obj u) ≫ qLR.hom.app u =
      qLL.hom.app u ≫ WL u)
    (generatorS : ∀ u, ΘS.hom.val.app (QR.obj u) ≫ qRR.hom.app u =
      qRL.hom.app u ≫ WR u)
    (left_exterior : ∀ u, L.toFunctor.map (qLL.hom.app u) ≫ a.hom.app (left.obj u) =
      eL.hom.val.app (QL.obj u) ≫ FS.toFunctor.map (a.hom.app u) ≫ qRL.hom.app u)
    (right_exterior : ∀ u, L.toFunctor.map (qLR.hom.app u) ≫ a.hom.app (right.obj u) =
      eR.hom.val.app (QL.obj u) ≫ GS.toFunctor.map (a.hom.app u) ≫ qRR.hom.app u)
    (word_transport : ∀ u, L.toFunctor.map (WL u) ≫ a.hom.app (right.obj u) =
      a.hom.app (left.obj u) ≫ WR u)

include L FP GP FS GS ΘP ΘS QL QR left right a eL eR qLL qLR qRL qRR WL WR
  generatorP generatorS left_exterior right_exterior word_transport

private theorem generator_conjugation
    (u : U) :
    eL.inv.val.app (QL.obj u) ≫ L.toFunctor.map (ΘP.hom.val.app (QL.obj u)) ≫
      eR.hom.val.app (QL.obj u) = ΘS.hom.val.app (L.toFunctor.obj (QL.obj u)) := by
  have he := congrArg (fun f => f.val.app (QL.obj u)) eL.inv_hom_id
  change eL.inv.val.app (QL.obj u) ≫ eL.hom.val.app (QL.obj u) = 𝟙 _ at he
  apply (cancel_mono (GS.toFunctor.map (a.hom.app u))).mp
  apply (cancel_mono (qRR.hom.app u)).mp
  calc
    ((eL.inv.val.app (QL.obj u) ≫ L.toFunctor.map (ΘP.hom.val.app (QL.obj u)) ≫
        eR.hom.val.app (QL.obj u)) ≫ GS.toFunctor.map (a.hom.app u)) ≫ qRR.hom.app u =
      eL.inv.val.app (QL.obj u) ≫ L.toFunctor.map (ΘP.hom.val.app (QL.obj u)) ≫
        (eR.hom.val.app (QL.obj u) ≫ GS.toFunctor.map (a.hom.app u) ≫ qRR.hom.app u) := by
          repeat' erw [Category.assoc]
    _ = eL.inv.val.app (QL.obj u) ≫ L.toFunctor.map (ΘP.hom.val.app (QL.obj u)) ≫
        (L.toFunctor.map (qLR.hom.app u) ≫ a.hom.app (right.obj u)) := by
          erw [← right_exterior u]
    _ = eL.inv.val.app (QL.obj u) ≫
        L.toFunctor.map (ΘP.hom.val.app (QL.obj u) ≫ qLR.hom.app u) ≫
        a.hom.app (right.obj u) := by
          erw [Functor.map_comp]
          repeat' erw [Category.assoc]
    _ = eL.inv.val.app (QL.obj u) ≫ L.toFunctor.map (qLL.hom.app u ≫ WL u) ≫
        a.hom.app (right.obj u) := by erw [generatorP u]
    _ = eL.inv.val.app (QL.obj u) ≫
        (L.toFunctor.map (qLL.hom.app u) ≫ a.hom.app (left.obj u)) ≫ WR u := by
          erw [Functor.map_comp]
          repeat' erw [Category.assoc]
          erw [word_transport u]
    _ = FS.toFunctor.map (a.hom.app u) ≫ qRL.hom.app u ≫ WR u := by
          erw [left_exterior u]
          repeat' erw [← Category.assoc]
          erw [he]
          erw [Category.id_comp]
    _ = (ΘS.hom.val.app (L.toFunctor.obj (QL.obj u)) ≫
        GS.toFunctor.map (a.hom.app u)) ≫ qRR.hom.app u := by
          erw [← generatorS u, ← Category.assoc]
          erw [ΘS.hom.val.naturality (a.hom.app u)]
          repeat' erw [Category.assoc]

private theorem reflected_conjugation
    {T : Type*} [Category T]
    [Limits.PreservesFiniteColimits L.toFunctor]
    [Limits.PreservesFiniteColimits FS.toFunctor]
    [Limits.PreservesFiniteColimits GS.toFunctor]
    (restriction : Coherence.Chosen (K := K) (B := B) (X := P) (Y := S) ⥤ T)
    (hrestriction : restriction.FullyFaithful)
    (forgetBalance : T ⥤ (U ⥤ S)) [forgetBalance.Faithful]
    (view : restriction ⋙ forgetBalance ≅ Coherence.precomposition (K := K) (B := B) (Y := S) QL) :
    eL.inv ≫ TauCeti.ModuleFunctor.compWhiskerRight L ΘP.hom ≫ eR.hom =
      TauCeti.ModuleFunctor.compWhiskerLeft L ΘS.hom := by
  let F0 : Coherence.Chosen (K := K) (B := B) (X := P) (Y := S) :=
    ⟨TauCeti.ModuleFunctor.comp L FS, by
      change Limits.PreservesFiniteColimits (L.toFunctor ⋙ FS.toFunctor)
      infer_instance⟩
  let G0 : Coherence.Chosen (K := K) (B := B) (X := P) (Y := S) :=
    ⟨TauCeti.ModuleFunctor.comp L GS, by
      change Limits.PreservesFiniteColimits (L.toFunctor ⋙ GS.toFunctor)
      infer_instance⟩
  apply Coherence.reflect_native QL restriction hrestriction forgetBalance view (F := F0) (G := G0)
  intro u
  simpa only [TauCeti.ModuleFunctor.comp_val, TauCeti.ModuleFunctor.compWhiskerRight_val,
    TauCeti.ModuleFunctor.compWhiskerLeft_val, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app] using
    generator_conjugation L FP GP FS GS ΘP ΘS QL QR left right a eL eR
      qLL qLR qRL qRR WL WR generatorP generatorS left_exterior right_exterior word_transport u

end Coherence.AssociatorConjugation

end CategoryTheory.Center.MoritaWitnessComposition.Internal

public section

open CategoryTheory.Center.MoritaWitnessComposition.Internal
open CategoryTheory.Center.MoritaWitnessComposition

section ActualProducts

variable {K : Type*} [Semiring K]
  {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory F]
  {M N O X Y P S : Type*}
  [Category M] [Category N] [Category O] [Category X] [Category Y] [Category P] [Category S]
  [Preadditive M] [Preadditive N] [Preadditive O] [Preadditive X]
  [Preadditive Y] [Preadditive P] [Preadditive S]
  [Linear K M] [Linear K N] [Linear K O] [Linear K X]
  [Linear K Y] [Linear K P] [Linear K S]
  [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
  [MonoidalLeftAction (D × Eᴹᵒᵖ) N]
  [MonoidalLeftAction (E × Fᴹᵒᵖ) O]
  [MonoidalLeftAction (C × Eᴹᵒᵖ) X]
  [MonoidalLeftAction (D × Fᴹᵒᵖ) Y]
  [MonoidalLeftAction (C × Fᴹᵒᵖ) P]
  [MonoidalLeftAction (C × Fᴹᵒᵖ) S]
  {T₁ T₂ T₃ T₄ : Type*} [Category T₁] [Category T₂] [Category T₃] [Category T₄]
  {A : CentreActions (K := K) (C := C) (D := D) (M := M)}
  {B : CentreActions (K := K) (C := D) (D := E) (M := N)}
  {J : CentreActions (K := K) (C := E) (D := F) (M := O)}
  {HX : CentreActions (K := K) (C := C) (D := E) (M := X)}
  {HY : CentreActions (K := K) (C := D) (D := F) (M := Y)}
  {HP : CentreActions (K := K) (C := C) (D := F) (M := P)}
  {HS : CentreActions (K := K) (C := C) (D := F) (M := S)}

namespace CategoryTheory.Center.MoritaWitnessComposition.AssociativityGenerators

theorem actual_left_nested_generator
    (dMN : GivenProduct (T := T₁) A B HX)
    (dXO : GivenProduct (T := T₃) HX J HP)
    (z : Center C) (w : Center D) (v : Center E) (t : Center F)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj)
    (κ : (J.left.obj v).obj ≅ (J.right.obj t).obj) (m : M) (n : N) (o : O) :
    (dXO.underlying z v t (dMN.comparison z w v θ η) κ).hom.app
        (dXO.q.obj (dMN.q.obj (m, n), o)) =
      (dXO.qL z).hom.app (dMN.q.obj (m, n), o) ≫
      dXO.q.map (Prod.mkHom ((dMN.qL z).hom.app (m, n)) (𝟙 o)) ≫
      Associator.generatorWord z w v t (Associator.nestedLeft dMN.q dXO.q)
        (Associator.nestedDLeft (w := w) dMN.q dXO.q dMN.b)
        (Associator.nestedELeft (v := v) dMN.q dXO.q dXO.b (dMN.qR v))
        (A.underlyingComparison z w θ) (B.underlyingComparison w v η)
        (J.underlyingComparison v t κ) m n o ≫
      (dXO.qR t).inv.app (dMN.q.obj (m, n), o) := by
  have hi := dMN.generator z w v θ η m n
  have he := Associator.LeftBinary.left_binary_expansion z w v t dMN.q dXO.q
    (A.underlyingComparison z w θ) (B.underlyingComparison w v η)
    (J.underlyingComparison v t κ) (dMN.underlying z w v θ η)
    (dMN.qL z) (dMN.qR v) dMN.b dXO.b m n o hi
  rw [dXO.generator z v t (dMN.comparison z w v θ η) κ (dMN.q.obj (m, n)) o]
  have he' := congrArg (fun f => (dXO.qL z).hom.app (dMN.q.obj (m, n), o) ≫ f ≫
    (dXO.qR t).inv.app (dMN.q.obj (m, n), o)) he
  dsimp only [Associator.generatorWord, Associator.nestedLeft,
    Associator.nestedDLeft, Associator.nestedELeft, Functor.comp_map,
    Functor.prod_map, Functor.id_map, Functor.mapIso_hom, Iso.trans_hom,
    Iso.prod_hom, Iso.refl_hom, Iso.symm_hom, Iso.app_inv, Prod.mkHom] at he' ⊢
  repeat' erw [Category.assoc] at he'
  repeat' erw [Category.assoc]
  erw [dMN.q.map_id (m, n)]
  dsimp only [GivenProduct.underlying, Functor.comp_obj, Functor.id_map] at he' ⊢
  exact he'

theorem actual_right_nested_generator
    (dNO : GivenProduct (T := T₂) B J HY)
    (dMY : GivenProduct (T := T₄) A HY HS)
    (z : Center C) (w : Center D) (v : Center E) (t : Center F)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj)
    (κ : (J.left.obj v).obj ≅ (J.right.obj t).obj) (m : M) (n : N) (o : O) :
    (dMY.underlying z w t θ (dNO.comparison w v t η κ)).hom.app
        (dMY.q.obj (m, dNO.q.obj (n, o))) =
      (dMY.qL z).hom.app (m, dNO.q.obj (n, o)) ≫
      Associator.generatorWord z w v t (Associator.nestedRight dNO.q dMY.q)
        (Associator.nestedDRight (w := w) dNO.q dMY.q dMY.b (dNO.qL w))
        (Associator.nestedERight (v := v) dNO.q dMY.q dNO.b)
        (A.underlyingComparison z w θ) (B.underlyingComparison w v η)
        (J.underlyingComparison v t κ) m n o ≫
      dMY.q.map (Prod.mkHom (𝟙 m) ((dNO.qR t).inv.app (n, o))) ≫
      (dMY.qR t).inv.app (m, dNO.q.obj (n, o)) := by
  have hi := dNO.generator w v t η κ n o
  have he := Associator.RightBinary.right_binary_expansion z w v t dNO.q dMY.q
    (A.underlyingComparison z w θ) (B.underlyingComparison w v η)
    (J.underlyingComparison v t κ) (dNO.underlying w v t η κ)
    (dNO.qL w) (dNO.qR t) dNO.b dMY.b m n o hi
  rw [dMY.generator z w t θ (dNO.comparison w v t η κ) m (dNO.q.obj (n, o))]
  have he' := congrArg (fun f => (dMY.qL z).hom.app (m, dNO.q.obj (n, o)) ≫ f ≫
    (dMY.qR t).inv.app (m, dNO.q.obj (n, o))) he
  dsimp only [Associator.generatorWord, Associator.nestedRight,
    prod.associator, Associator.nestedDRight, Associator.nestedERight,
    Functor.comp_map, Functor.prod_map, Functor.prod'_map, Functor.id_map,
    Prod.fst_map, Prod.snd_map, Functor.mapIso_hom, Iso.trans_hom,
    Iso.prod_hom, Iso.refl_hom, Iso.app_inv, Prod.mkHom] at he' ⊢
  repeat' erw [Category.assoc] at he'
  repeat' erw [Category.assoc]
  erw [dNO.q.map_id (n, o)]
  dsimp only [GivenProduct.underlying, Functor.comp_obj, Functor.id_map] at he' ⊢
  exact he'

end CategoryTheory.Center.MoritaWitnessComposition.AssociativityGenerators

open CategoryTheory.Center.MoritaWitnessComposition.Internal

namespace CategoryTheory.Center.MoritaWitnessComposition.AssociativityExteriors

/-- The actual left exterior action on the three generator objects. -/
@[expose]
def leftTriple (z : Center C) : (M × N) × O ⥤ (M × N) × O :=
  ((actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N)).prod (𝟭 O)

/-- The actual right exterior action on the three generator objects. -/
@[expose]
def rightTriple (t : Center F) : (M × N) × O ⥤ (M × N) × O :=
  (𝟭 (M × N)).prod (actionLeft O (𝟙_ E, mop t.1))

/-- The left exterior comparison for the left parenthesization. -/
@[expose]
noncomputable def leftExterior
    (qMN : M × N ⥤ X) (qXO : X × O ⥤ P) (z : Center C)
    (qMNL : qMN ⋙ actionLeft X (z.1, 𝟙_ Eᴹᵒᵖ) ≅
      (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 N) ⋙ qMN)
    (qXOL : qXO ⋙ actionLeft P (z.1, 𝟙_ Fᴹᵒᵖ) ≅
      (actionLeft X (z.1, 𝟙_ Eᴹᵒᵖ)).prod (𝟭 O) ⋙ qXO) :
    Associator.nestedLeft qMN qXO ⋙ actionLeft P (z.1, 𝟙_ Fᴹᵒᵖ) ≅
      leftTriple (D := D) z ⋙ Associator.nestedLeft qMN qXO :=
  Functor.isoWhiskerLeft (qMN.prod (𝟭 O)) qXOL ≪≫
    Functor.isoWhiskerRight (NatIso.prod qMNL (Iso.refl (𝟭 O))) qXO

/-- The right exterior comparison for the left parenthesization. -/
@[expose]
noncomputable def leftRightExterior
    (qMN : M × N ⥤ X) (qXO : X × O ⥤ P) (t : Center F)
    (qXOR : qXO ⋙ actionLeft P (𝟙_ C, mop t.1) ≅
      (𝟭 X).prod (actionLeft O (𝟙_ E, mop t.1)) ⋙ qXO) :
    Associator.nestedLeft qMN qXO ⋙ actionLeft P (𝟙_ C, mop t.1) ≅
      rightTriple (E := E) t ⋙ Associator.nestedLeft qMN qXO :=
  Functor.isoWhiskerLeft (qMN.prod (𝟭 O)) qXOR

/-- The left exterior comparison for the right parenthesization. -/
@[expose]
noncomputable def rightLeftExterior
    (qNO : N × O ⥤ Y) (qMY : M × Y ⥤ S) (z : Center C)
    (qMYL : qMY ⋙ actionLeft S (z.1, 𝟙_ Fᴹᵒᵖ) ≅
      (actionLeft M (z.1, 𝟙_ Dᴹᵒᵖ)).prod (𝟭 Y) ⋙ qMY) :
    Associator.nestedRight qNO qMY ⋙ actionLeft S (z.1, 𝟙_ Fᴹᵒᵖ) ≅
      leftTriple (D := D) z ⋙ Associator.nestedRight qNO qMY :=
  Functor.isoWhiskerLeft (prod.associator M N O)
    (Functor.isoWhiskerLeft ((𝟭 M).prod qNO) qMYL)

/-- The right exterior comparison for the right parenthesization. -/
@[expose]
noncomputable def rightExterior
    (qNO : N × O ⥤ Y) (qMY : M × Y ⥤ S) (t : Center F)
    (qNOR : qNO ⋙ actionLeft Y (𝟙_ D, mop t.1) ≅
      (𝟭 N).prod (actionLeft O (𝟙_ E, mop t.1)) ⋙ qNO)
    (qMYR : qMY ⋙ actionLeft S (𝟙_ C, mop t.1) ≅
      (𝟭 M).prod (actionLeft Y (𝟙_ D, mop t.1)) ⋙ qMY) :
    Associator.nestedRight qNO qMY ⋙ actionLeft S (𝟙_ C, mop t.1) ≅
      rightTriple (E := E) t ⋙ Associator.nestedRight qNO qMY :=
  Functor.isoWhiskerLeft (prod.associator M N O)
    (Functor.isoWhiskerLeft ((𝟭 M).prod qNO) qMYR ≪≫
      Functor.isoWhiskerRight (NatIso.prod (Iso.refl (𝟭 M)) qNOR) qMY)

end CategoryTheory.Center.MoritaWitnessComposition.AssociativityExteriors

namespace CategoryTheory.Center.MoritaWitnessComposition.NativeTransport

variable {K B P U : Type*} [Semiring K] [Category B] [MonoidalCategory B]
  [Category P] [Category U] [Preadditive P] [Linear K P] [MonoidalLeftAction B P]

theorem native_generator
    (FP GP : TauCeti.ModuleFunctor K B P P) (Θ : FP ≅ GP)
    (FL GL : P ⥤ P) (eF : FP.toFunctor ≅ FL) (eG : GP.toFunctor ≅ GL)
    (Q : U ⥤ P) (left right : U ⥤ U)
    (qL : Q ⋙ FL ≅ left ⋙ Q) (qR : Q ⋙ GL ≅ right ⋙ Q)
    (W : ∀ u, Q.obj (left.obj u) ⟶ Q.obj (right.obj u))
    (generator : ∀ u,
      (eF.symm ≪≫ TauCeti.ModuleFunctor.forget.mapIso Θ ≪≫ eG).hom.app (Q.obj u) =
        qL.hom.app u ≫ W u ≫ qR.inv.app u) (u : U) :
    Θ.hom.val.app (Q.obj u) ≫
        (Functor.isoWhiskerLeft Q eG ≪≫ qR).hom.app u =
      (Functor.isoWhiskerLeft Q eF ≪≫ qL).hom.app u ≫ W u := by
  have h := eF.hom.app (Q.obj u) ≫= generator u =≫ qR.hom.app u
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    TauCeti.ModuleFunctor.forget_map, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app] at h ⊢
  repeat' erw [Category.assoc] at h
  erw [← Category.assoc, eF.hom_inv_id_app, Category.id_comp] at h
  erw [qR.inv_hom_id_app, Category.comp_id] at h
  repeat' erw [Category.assoc]
  exact h

end CategoryTheory.Center.MoritaWitnessComposition.NativeTransport

open CategoryTheory.Center.MoritaWitnessComposition.Internal
open CategoryTheory.Center.MoritaWitnessComposition
open CategoryTheory.Center.MoritaWitnessComposition.AssociativityGenerators
open CategoryTheory.Center.MoritaWitnessComposition.AssociativityExteriors
open CategoryTheory.Center.MoritaWitnessComposition.NativeTransport

namespace CategoryTheory.Center.MoritaWitnessComposition.Associativity

/-- The actual left endpoint identification for the left binary pasting. -/
@[expose]
noncomputable def nativeLeftExterior
    (dMN : GivenProduct (T := T₁) A B HX) (dXO : GivenProduct (T := T₃) HX J HP)
    (z : Center C) :
    Associator.nestedLeft dMN.q dXO.q ⋙ (HP.left.obj z).obj.toFunctor ≅
      leftTriple (D := D) z ⋙ Associator.nestedLeft dMN.q dXO.q :=
  Functor.isoWhiskerLeft (Associator.nestedLeft dMN.q dXO.q) (eqToIso (HP.left_toFunctor z)) ≪≫
    leftExterior dMN.q dXO.q z (dMN.qL z) (dXO.qL z)

/-- The actual right endpoint identification for the left binary pasting. -/
@[expose]
noncomputable def nativeLeftRightExterior
    (dMN : GivenProduct (T := T₁) A B HX) (dXO : GivenProduct (T := T₃) HX J HP)
    (t : Center F) :
    Associator.nestedLeft dMN.q dXO.q ⋙ (HP.right.obj t).obj.toFunctor ≅
      rightTriple (E := E) t ⋙ Associator.nestedLeft dMN.q dXO.q :=
  Functor.isoWhiskerLeft (Associator.nestedLeft dMN.q dXO.q) (eqToIso (HP.right_toFunctor t)) ≪≫
    leftRightExterior dMN.q dXO.q t (dXO.qR t)

/-- The actual left endpoint identification for the right binary pasting. -/
@[expose]
noncomputable def nativeRightLeftExterior
    (dNO : GivenProduct (T := T₂) B J HY) (dMY : GivenProduct (T := T₄) A HY HS)
    (z : Center C) :
    Associator.nestedRight dNO.q dMY.q ⋙ (HS.left.obj z).obj.toFunctor ≅
      leftTriple (D := D) z ⋙ Associator.nestedRight dNO.q dMY.q :=
  Functor.isoWhiskerLeft (Associator.nestedRight dNO.q dMY.q) (eqToIso (HS.left_toFunctor z)) ≪≫
    rightLeftExterior dNO.q dMY.q z (dMY.qL z)

/-- The actual right endpoint identification for the right binary pasting. -/
@[expose]
noncomputable def nativeRightExterior
    (dNO : GivenProduct (T := T₂) B J HY) (dMY : GivenProduct (T := T₄) A HY HS)
    (t : Center F) :
    Associator.nestedRight dNO.q dMY.q ⋙ (HS.right.obj t).obj.toFunctor ≅
      rightTriple (E := E) t ⋙ Associator.nestedRight dNO.q dMY.q :=
  Functor.isoWhiskerLeft (Associator.nestedRight dNO.q dMY.q) (eqToIso (HS.right_toFunctor t)) ≪≫
    rightExterior dNO.q dMY.q t (dNO.qR t) (dMY.qR t)

theorem actual_left_native_generator
    (dMN : GivenProduct (T := T₁) A B HX) (dXO : GivenProduct (T := T₃) HX J HP)
    (z : Center C) (w : Center D) (v : Center E) (t : Center F)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj)
    (κ : (J.left.obj v).obj ≅ (J.right.obj t).obj) (u : (M × N) × O) :
    (dXO.comparison z v t (dMN.comparison z w v θ η) κ).hom.val.app
        ((Associator.nestedLeft dMN.q dXO.q).obj u) ≫
      (nativeLeftRightExterior dMN dXO t).hom.app u =
    (nativeLeftExterior dMN dXO z).hom.app u ≫
      Associator.generatorWord z w v t (Associator.nestedLeft dMN.q dXO.q)
        (Associator.nestedDLeft (w := w) dMN.q dXO.q dMN.b)
        (Associator.nestedELeft (v := v) dMN.q dXO.q dXO.b (dMN.qR v))
        (A.underlyingComparison z w θ) (B.underlyingComparison w v η)
        (J.underlyingComparison v t κ) u.1.1 u.1.2 u.2 := by
  apply native_generator (HP.left.obj z).obj (HP.right.obj t).obj
    (dXO.comparison z v t (dMN.comparison z w v θ η) κ)
    _ _ (eqToIso (HP.left_toFunctor z)) (eqToIso (HP.right_toFunctor t))
    (Associator.nestedLeft dMN.q dXO.q) (leftTriple (D := D) z) (rightTriple (E := E) t)
    (leftExterior dMN.q dXO.q z (dMN.qL z) (dXO.qL z))
    (leftRightExterior dMN.q dXO.q t (dXO.qR t))
  rintro ⟨⟨m, n⟩, o⟩
  change (dXO.underlying z v t (dMN.comparison z w v θ η) κ).hom.app
      (dXO.q.obj (dMN.q.obj (m, n), o)) =
    ((dXO.qL z).hom.app (dMN.q.obj (m, n), o) ≫
      dXO.q.map (Prod.mkHom ((dMN.qL z).hom.app (m, n)) (𝟙 o))) ≫ _ ≫
      (dXO.qR t).inv.app (dMN.q.obj (m, n), o)
  have h := actual_left_nested_generator dMN dXO z w v t θ η κ m n o
  dsimp only [Associator.generatorWord, Associator.nestedELeft] at h ⊢
  repeat' erw [Category.assoc] at h
  repeat' erw [Category.assoc]
  exact h

theorem actual_right_native_generator
    (dNO : GivenProduct (T := T₂) B J HY) (dMY : GivenProduct (T := T₄) A HY HS)
    (z : Center C) (w : Center D) (v : Center E) (t : Center F)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj)
    (κ : (J.left.obj v).obj ≅ (J.right.obj t).obj) (u : (M × N) × O) :
    (dMY.comparison z w t θ (dNO.comparison w v t η κ)).hom.val.app
        ((Associator.nestedRight dNO.q dMY.q).obj u) ≫
      (nativeRightExterior dNO dMY t).hom.app u =
    (nativeRightLeftExterior dNO dMY z).hom.app u ≫
      Associator.generatorWord z w v t (Associator.nestedRight dNO.q dMY.q)
        (Associator.nestedDRight (w := w) dNO.q dMY.q dMY.b (dNO.qL w))
        (Associator.nestedERight (v := v) dNO.q dMY.q dNO.b)
        (A.underlyingComparison z w θ) (B.underlyingComparison w v η)
        (J.underlyingComparison v t κ) u.1.1 u.1.2 u.2 := by
  apply native_generator (HS.left.obj z).obj (HS.right.obj t).obj
    (dMY.comparison z w t θ (dNO.comparison w v t η κ))
    _ _ (eqToIso (HS.left_toFunctor z)) (eqToIso (HS.right_toFunctor t))
    (Associator.nestedRight dNO.q dMY.q) (leftTriple (D := D) z) (rightTriple (E := E) t)
    (rightLeftExterior dNO.q dMY.q z (dMY.qL z))
    (rightExterior dNO.q dMY.q t (dNO.qR t) (dMY.qR t))
  rintro ⟨⟨m, n⟩, o⟩
  change (dMY.underlying z w t θ (dNO.comparison w v t η κ)).hom.app
      (dMY.q.obj (m, dNO.q.obj (n, o))) =
    (dMY.qL z).hom.app (m, dNO.q.obj (n, o)) ≫ _ ≫
      (dMY.q.map (Prod.mkHom (𝟙 m) ((dNO.qR t).inv.app (n, o))) ≫
        (dMY.qR t).inv.app (m, dNO.q.obj (n, o)))
  exact actual_right_nested_generator dNO dMY z w v t θ η κ m n o

-- The TWO balances are those of the ORIGINAL chosen relative associator.
-- The exterior equations concern its original lineators, never the proposed
-- composite comparison. The full native equality is reflected on the chosen
-- scalar-linear right-exact class of functors P → S.
theorem actual_composites_associator
    (dMN : GivenProduct (T := T₁) A B HX) (dNO : GivenProduct (T := T₂) B J HY)
    (dXO : GivenProduct (T := T₃) HX J HP) (dMY : GivenProduct (T := T₄) A HY HS)
    (z : Center C) (w : Center D) (v : Center E) (t : Center F)
    (θ : (A.left.obj z).obj ≅ (A.right.obj w).obj)
    (η : (B.left.obj w).obj ≅ (B.right.obj v).obj)
    (κ : (J.left.obj v).obj ≅ (J.right.obj t).obj)
    (L : TauCeti.ModuleFunctor K (C × Fᴹᵒᵖ) P S)
    (relativeAssociator : P ≌ S) (underlying_associator : relativeAssociator.functor = L.toFunctor)
    (a : Associator.nestedLeft dMN.q dXO.q ⋙ L.toFunctor ≅ Associator.nestedRight dNO.q dMY.q)
    (eL : TauCeti.ModuleFunctor.comp (HP.left.obj z).obj L ≅
      TauCeti.ModuleFunctor.comp L (HS.left.obj z).obj)
    (eR : TauCeti.ModuleFunctor.comp (HP.right.obj t).obj L ≅
      TauCeti.ModuleFunctor.comp L (HS.right.obj t).obj)
    (original_left : ∀ u,
      L.toFunctor.map ((nativeLeftExterior dMN dXO z).hom.app u) ≫
        a.hom.app ((leftTriple (D := D) z).obj u) =
      eL.hom.val.app ((Associator.nestedLeft dMN.q dXO.q).obj u) ≫
        (HS.left.obj z).obj.toFunctor.map (a.hom.app u) ≫
          (nativeRightLeftExterior dNO dMY z).hom.app u)
    (original_right : ∀ u,
      L.toFunctor.map ((nativeLeftRightExterior dMN dXO t).hom.app u) ≫
        a.hom.app ((rightTriple (E := E) t).obj u) =
      eR.hom.val.app ((Associator.nestedLeft dMN.q dXO.q).obj u) ≫
        (HS.right.obj t).obj.toFunctor.map (a.hom.app u) ≫
          (nativeRightExterior dNO dMY t).hom.app u)
    (first_balance : ∀ (m : M) (n : N) (o : O),
      L.toFunctor.map ((Associator.nestedDLeft (w := w) dMN.q dXO.q dMN.b) m n o).hom ≫
        a.hom.app ((m, (w.1, 𝟙_ Eᴹᵒᵖ) ⊙ₗ n), o) =
      a.hom.app (((𝟙_ C, mop w.1) ⊙ₗ m, n), o) ≫
        ((Associator.nestedDRight (w := w) dNO.q dMY.q dMY.b (dNO.qL w)) m n o).hom)
    (second_balance : ∀ (m : M) (n : N) (o : O),
      L.toFunctor.map ((Associator.nestedELeft (v := v) dMN.q dXO.q dXO.b (dMN.qR v)) m n o).hom ≫
        a.hom.app ((m, n), (v.1, 𝟙_ Fᴹᵒᵖ) ⊙ₗ o) =
      a.hom.app ((m, (𝟙_ D, mop v.1) ⊙ₗ n), o) ≫
        ((Associator.nestedERight (v := v) dNO.q dMY.q dNO.b) m n o).hom)
    {T : Type*} [Category T]
    (restriction : Coherence.Chosen (K := K) (B := C × Fᴹᵒᵖ) (X := P) (Y := S) ⥤ T)
    (hrestriction : restriction.FullyFaithful)
    (forgetBalance : T ⥤ ((M × N) × O ⥤ S)) [forgetBalance.Faithful]
    (view : restriction ⋙ forgetBalance ≅ Coherence.precomposition
      (K := K) (B := C × Fᴹᵒᵖ) (Y := S) (Associator.nestedLeft dMN.q dXO.q)) :
    eL.inv ≫ TauCeti.ModuleFunctor.compWhiskerRight L
        (dXO.comparison z v t (dMN.comparison z w v θ η) κ).hom ≫ eR.hom =
      TauCeti.ModuleFunctor.compWhiskerLeft L
        (dMY.comparison z w t θ (dNO.comparison w v t η κ)).hom := by
  let : Limits.PreservesFiniteColimits L.toFunctor := by
    rw [← underlying_associator]
    infer_instance
  let : Limits.PreservesFiniteColimits (HS.left.obj z).obj.toFunctor := (HS.left.obj z).property
  let : Limits.PreservesFiniteColimits (HS.right.obj t).obj.toFunctor := (HS.right.obj t).property
  apply Coherence.AssociatorConjugation.reflected_conjugation L
    (HP.left.obj z).obj (HP.right.obj t).obj (HS.left.obj z).obj (HS.right.obj t).obj
    (dXO.comparison z v t (dMN.comparison z w v θ η) κ)
    (dMY.comparison z w t θ (dNO.comparison w v t η κ))
    (Associator.nestedLeft dMN.q dXO.q) (Associator.nestedRight dNO.q dMY.q)
    (leftTriple (D := D) z) (rightTriple (E := E) t) a eL eR
    (nativeLeftExterior dMN dXO z) (nativeLeftRightExterior dMN dXO t)
    (nativeRightLeftExterior dNO dMY z) (nativeRightExterior dNO dMY t)
    (fun u => Associator.generatorWord z w v t (Associator.nestedLeft dMN.q dXO.q)
      (Associator.nestedDLeft (w := w) dMN.q dXO.q dMN.b)
      (Associator.nestedELeft (v := v) dMN.q dXO.q dXO.b (dMN.qR v))
      (A.underlyingComparison z w θ) (B.underlyingComparison w v η)
      (J.underlyingComparison v t κ) u.1.1 u.1.2 u.2)
    (fun u => Associator.generatorWord z w v t (Associator.nestedRight dNO.q dMY.q)
      (Associator.nestedDRight (w := w) dNO.q dMY.q dMY.b (dNO.qL w))
      (Associator.nestedERight (v := v) dNO.q dMY.q dNO.b)
      (A.underlyingComparison z w θ) (B.underlyingComparison w v η)
      (J.underlyingComparison v t κ) u.1.1 u.1.2 u.2)
    (actual_left_native_generator dMN dXO z w v t θ η κ)
    (actual_right_native_generator dNO dMY z w v t θ η κ)
    original_left original_right _ restriction hrestriction forgetBalance view
  rintro ⟨⟨m, n⟩, o⟩
  exact Associator.generatorWord_associator_map z w v t
    (Associator.nestedLeft dMN.q dXO.q) (Associator.nestedRight dNO.q dMY.q) L.toFunctor a
    (Associator.nestedDLeft (w := w) dMN.q dXO.q dMN.b)
    (Associator.nestedDRight (w := w) dNO.q dMY.q dMY.b (dNO.qL w))
    (Associator.nestedELeft (v := v) dMN.q dXO.q dXO.b (dMN.qR v))
    (Associator.nestedERight (v := v) dNO.q dMY.q dNO.b)
    first_balance second_balance (A.underlyingComparison z w θ)
    (B.underlyingComparison w v η) (J.underlyingComparison v t κ) m n o

end CategoryTheory.Center.MoritaWitnessComposition.Associativity

end ActualProducts
