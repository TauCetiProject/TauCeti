/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude -/
public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.Unit.Coherence

/-!
# Native generator transports for the actual outer units

Both prescribed transports are explicit composites of the native action
associators, the supplied coherent exterior lineator and the binary balance.
The action-defined unit and associator comparisons have these transports
independently; the resulting outer comparison is checked against both balances.

Reference: Greenough, arXiv:0911.4979v4, Proposition 4.11 and equation (12),
printed pp. 24–25.
-/

public section
namespace CategoryTheory.RelativeBalancedTensor
open MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

section LeftOuterComposites
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N]
  {P : Type u₄} [Category.{v₄} P] [MonoidalLeftAction C P]
  {CM : Type u₅} [Category.{v₅} CM]
  {QL : Type u₆} [Category.{v₆} QL]
  {QR : Type u₇} [Category.{v₇} QR]
  (U : M × N ⥤ P) (qCM : C × M ⥤ CM)
  (qL : CM × N ⥤ QL) (qR : C × P ⥤ QR)

/-- The actual left outer unit, action-defined units and associator comparisons.
The exterior comparison is the supplied coherent binary left lineator in
uncurried coordinates, rather than a comparison between the sought composites. -/
structure LeftOuterCompositeData where
  /-- The chosen equivalence contracting the regular outer factor in the module product. -/
  moduleUnit : CM ≌ M
  /-- The chosen equivalence contracting the remaining regular outer factor. -/
  outerUnit : QR ≌ P
  /-- The chosen equivalence rebracketing the two relative triple products. -/
  associator : QL ≌ QR
  /-- The actual contraction on the associated triple product. -/
  contract : QL ⥤ P
  /-- The prescribed generator identification of the module unit with its native action. -/
  moduleComparison : qCM ⋙ moduleUnit.functor ≅
    Functor.uncurry.obj (MonoidalLeftAction.curriedAction C M)
  /-- The independent comparison of the actual contraction with the module unit. -/
  contractionComparison : qL ⋙ contract ≅ moduleUnit.functor.prod (𝟭 N) ⋙ U
  /-- The prescribed generator identification of the outer unit with its native action. -/
  outerComparison : qR ⋙ outerUnit.functor ≅
    Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P)
  /-- The prescribed comparison of the two universal trifunctors under the chosen associator. -/
  associatorComparison : (qCM.prod (𝟭 N) ⋙ qL) ⋙ associator.functor ≅
    prod.associator C M N ⋙ (𝟭 C).prod U ⋙ qR
  /-- The supplied natural exterior lineator of the binary product. -/
  exteriorComparison :
    (Functor.uncurry.obj (MonoidalLeftAction.curriedAction C M)).prod (𝟭 N) ⋙ U ≅
      prod.associator C M N ⋙ (𝟭 C).prod U ⋙
        Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P)

  /-- Compatibility with the displayed native tensor associators. -/
  exterior_tensor (a b : C) (m : M) (n : N) :
    exteriorComparison.app ((a ⊗ b, m), n) ≪≫ αₗ a b (U.obj (m, n)) =
      U.mapIso (Iso.prod (αₗ a b m) (Iso.refl n)) ≪≫
        exteriorComparison.app ((a, b ⊙ₗ m), n) ≪≫
          (MonoidalLeftAction.actionLeft P a).mapIso (exteriorComparison.app ((b, m), n))
  /-- Compatibility with the displayed native action unitors. -/
  exterior_unit (m : M) (n : N) :
    exteriorComparison.app ((𝟙_ C, m), n) ≪≫ λₗ (U.obj (m, n)) =
      U.mapIso (Iso.prod (λₗ m) (Iso.refl n))

namespace LeftOuterCompositeData
variable {U qCM qL qR} (c : LeftOuterCompositeData U qCM qL qR)

/-- Contract the actual regular left outer factor before rebracketing. -/
abbrev firstFunctor : QL ⥤ P := c.contract

/-- Rebracket, then use the actual action-defined left unit of the binary product. -/
abbrev secondFunctor : QL ⥤ P := c.associator.functor ⋙ c.outerUnit.functor

/-- The first composite in the common coordinates `c ▷ U(m,n)`. -/
@[expose] def firstComparison : (qCM.prod (𝟭 N) ⋙ qL) ⋙ c.firstFunctor ≅
    prod.associator C M N ⋙ (𝟭 C).prod U ⋙
      Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P) :=
  Functor.associator (qCM.prod (𝟭 N)) qL c.contract ≪≫
    Functor.isoWhiskerLeft (qCM.prod (𝟭 N)) c.contractionComparison ≪≫
      (Functor.associator (qCM.prod (𝟭 N)) (c.moduleUnit.functor.prod (𝟭 N)) U).symm ≪≫
        Functor.isoWhiskerRight (NatIso.prod c.moduleComparison (Iso.refl (𝟭 N))) U ≪≫
          c.exteriorComparison

/-- The second composite in the same coordinates, using the actual associator. -/
@[expose] def secondComparison : (qCM.prod (𝟭 N) ⋙ qL) ⋙ c.secondFunctor ≅
    prod.associator C M N ⋙ (𝟭 C).prod U ⋙
      Functor.uncurry.obj (MonoidalLeftAction.curriedAction C P) :=
  (Functor.associator (qCM.prod (𝟭 N) ⋙ qL) c.associator.functor
    c.outerUnit.functor).symm ≪≫
    Functor.isoWhiskerRight c.associatorComparison c.outerUnit.functor ≪≫
      Functor.associator (prod.associator C M N ⋙ (𝟭 C).prod U) qR
        c.outerUnit.functor ≪≫
        Functor.isoWhiskerLeft (prod.associator C M N ⋙ (𝟭 C).prod U) c.outerComparison


end LeftOuterCompositeData
end LeftOuterComposites


section Left
variable {C D M N P CM QL QR : Type*}
  [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [Category* N] [MonoidalLeftAction D N] [Category* P] [MonoidalLeftAction C P]
  [Category* CM] [Category* QL] [Category* QR]
  {U : M × N ⥤ P} {qCM : C × M ⥤ CM} {qL : CM × N ⥤ QL} {qR : C × P ⥤ QR}
  (c : LeftOuterCompositeData U qCM qL qR)

namespace LeftOuterCompositeData

/-- The first left outer transport is the native associator followed by the inverse exterior lineator. -/
@[expose] def firstBalanceCoordinate (a e : C) (m : M) (n : N) :
    (a ⊗ e) ⊙ₗ U.obj (m, n) ≅ a ⊙ₗ U.obj (e ⊙ₗ m, n) :=
  αₗ a e (U.obj (m, n)) ≪≫
    (MonoidalLeftAction.actionLeft P a).mapIso (c.exteriorComparison.app ((e, m), n)).symm

variable (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U ≅ prod.associator M D N ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)

/-- The second left outer transport is the binary balance acted on by the exterior actor. -/
@[expose] def secondBalanceCoordinate (a : C) (m : M) (d : D) (n : N) :
    a ⊙ₗ U.obj (m ⊙ᵣ d, n) ≅ a ⊙ₗ U.obj (m, d ⊙ₗ n) :=
  (MonoidalLeftAction.actionLeft P a).mapIso (b.app ((m, d), n))

variable
  (β₁ : ∀ (a e : C) (m : M) (n : N),
    (qCM.prod (𝟭 N) ⋙ qL).obj ((a ⊙ᵣ e, m), n) ≅
      (qCM.prod (𝟭 N) ⋙ qL).obj ((a, e ⊙ₗ m), n))
  (β₂ : ∀ (a : C) (m : M) (d : D) (n : N),
    (qCM.prod (𝟭 N) ⋙ qL).obj ((a, m ⊙ᵣ d), n) ≅
      (qCM.prod (𝟭 N) ⋙ qL).obj ((a, m), d ⊙ₗ n))

/-- Prescribed native balanced transports of the actual two left outer composites. -/
structure BalancedComparisonData : Prop where
  /-- The independently prescribed transport for this actual composite and balance. -/
  first_F (a e : C) (m : M) (n : N) :
    c.firstFunctor.mapIso (β₁ a e m n) ≪≫ c.firstComparison.app ((a, e ⊙ₗ m), n) =
      c.firstComparison.app ((a ⊙ᵣ e, m), n) ≪≫ c.firstBalanceCoordinate a e m n
  /-- The independently prescribed transport for this actual composite and balance. -/
  first_G (a e : C) (m : M) (n : N) :
    c.secondFunctor.mapIso (β₁ a e m n) ≪≫ c.secondComparison.app ((a, e ⊙ₗ m), n) =
      c.secondComparison.app ((a ⊙ᵣ e, m), n) ≪≫ c.firstBalanceCoordinate a e m n
  /-- The independently prescribed transport for this actual composite and balance. -/
  second_F (a : C) (m : M) (d : D) (n : N) :
    c.firstFunctor.mapIso (β₂ a m d n) ≪≫ c.firstComparison.app ((a, m), d ⊙ₗ n) =
      c.firstComparison.app ((a, m ⊙ᵣ d), n) ≪≫ LeftOuterCompositeData.secondBalanceCoordinate b a m d n
  /-- The independently prescribed transport for this actual composite and balance. -/
  second_G (a : C) (m : M) (d : D) (n : N) :
    c.secondFunctor.mapIso (β₂ a m d n) ≪≫ c.secondComparison.app ((a, m), d ⊙ₗ n) =
      c.secondComparison.app ((a, m ⊙ᵣ d), n) ≪≫ LeftOuterCompositeData.secondBalanceCoordinate b a m d n

variable (k : Type*) [Semiring k]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [Preadditive QL] [Linear k QL]
  (β : OuterGeneratorBalance (C := C) (D := D) k (qCM.prod (𝟭 N) ⋙ qL))
  (h : c.BalancedComparisonData b β.first β.second)

/-- The underlying prescribed transports give the explicit common-coordinate comparison data. -/
def toOuterComparisonData : OuterComparisonData (qCM.prod (𝟭 N) ⋙ qL) β
    c.firstComparison c.secondComparison where
  first := c.firstBalanceCoordinate
  second := LeftOuterCompositeData.secondBalanceCoordinate b
  first_F := h.first_F
  first_G := h.first_G
  second_F := h.second_F
  second_G := h.second_G


variable [Preadditive P] [Linear k P]
  [c.firstFunctor.Linear k] [PreservesFiniteColimits c.firstFunctor]
  [c.secondFunctor.Linear k] [PreservesFiniteColimits c.secondFunctor]
  (hF : (outerRestriction (P := P) (qCM.prod (𝟭 N) ⋙ qL) β).FullyFaithful)

/-- The left outer comparison between the actual chosen unit composites.
Both balance squares and invertibility are established before lifting. -/
@[expose] noncomputable def leftOuterUnitIso : c.firstFunctor ≅ c.secondFunctor :=
  canonicalOuterIso (qCM.prod (𝟭 N) ⋙ qL) β c.firstComparison c.secondComparison (c.toOuterComparisonData b k β h) hF

/-- The left outer component is the canonical identity in action coordinates. -/
theorem leftOuterUnitIso_app (a : C) (m : M) (n : N) :
    c.firstComparison.inv.app ((a, m), n) ≫
        (c.leftOuterUnitIso b k β h hF).hom.app ((qCM.prod (𝟭 N) ⋙ qL).obj ((a, m), n)) ≫
          c.secondComparison.hom.app ((a, m), n) = 𝟙 (a ⊙ₗ U.obj (m, n)) :=
  canonicalOuterIso_app (qCM.prod (𝟭 N) ⋙ qL) β c.firstComparison c.secondComparison (c.toOuterComparisonData b k β h) hF _

/-- The inverse left outer component has the same identity coordinates. -/
theorem leftOuterUnitIso_inv_app (a : C) (m : M) (n : N) :
    c.secondComparison.inv.app ((a, m), n) ≫
        (c.leftOuterUnitIso b k β h hF).inv.app ((qCM.prod (𝟭 N) ⋙ qL).obj ((a, m), n)) ≫
          c.firstComparison.hom.app ((a, m), n) = 𝟙 (a ⊙ₗ U.obj (m, n)) :=
  canonicalOuterIso_inv_app (qCM.prod (𝟭 N) ⋙ qL) β c.firstComparison c.secondComparison (c.toOuterComparisonData b k β h) hF _

/-- The prescribed comparison determines the actual left outer lift uniquely. -/
theorem leftOuterUnitIso_unique (η : c.firstFunctor ⟶ c.secondFunctor)
    (hη : Functor.whiskerLeft (qCM.prod (𝟭 N) ⋙ qL) η =
      (c.firstComparison ≪≫ c.secondComparison.symm).hom) :
    η = (c.leftOuterUnitIso b k β h hF).hom :=
  canonicalOuterIso_unique (qCM.prod (𝟭 N) ⋙ qL) β c.firstComparison c.secondComparison (c.toOuterComparisonData b k β h) hF η hη

end LeftOuterCompositeData
end Left

section RightOuterComposites
variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {M : Type u₂} [Category.{v₂} M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalRightAction E N]
  {P : Type u₄} [Category.{v₄} P] [MonoidalRightAction E P]
  {NE : Type u₅} [Category.{v₅} NE]
  {QL : Type u₆} [Category.{v₆} QL]
  {QR : Type u₇} [Category.{v₇} QR]
  (U : M × N ⥤ P) (qNE : N × E ⥤ NE)
  (qL : P × E ⥤ QL) (qR : M × NE ⥤ QR)

/-- Actual right outer unit and associator data with the supplied coherent
binary right lineator in uncurried coordinates. -/
structure RightOuterCompositeData where
  /-- The chosen equivalence contracting the regular outer factor in the module product. -/
  moduleUnit : NE ≌ N
  /-- The chosen equivalence contracting the remaining regular outer factor. -/
  outerUnit : QL ≌ P
  /-- The chosen equivalence rebracketing the two relative triple products. -/
  associator : QL ≌ QR
  /-- The actual contraction on the associated triple product. -/
  contract : QR ⥤ P
  /-- The prescribed generator identification of the module unit with its native action. -/
  moduleComparison : qNE ⋙ moduleUnit.functor ≅
    Functor.uncurry.obj (MonoidalRightAction.curriedAction E N).flip
  /-- The independent comparison of the actual contraction with the module unit. -/
  contractionComparison : qR ⋙ contract ≅ (𝟭 M).prod moduleUnit.functor ⋙ U
  /-- The prescribed generator identification of the outer unit with its native action. -/
  outerComparison : qL ⋙ outerUnit.functor ≅
    Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip
  /-- The prescribed comparison of the two universal trifunctors under the chosen associator. -/
  associatorComparison : (U.prod (𝟭 E) ⋙ qL) ⋙ associator.functor ≅
    prod.associator M N E ⋙ (𝟭 M).prod qNE ⋙ qR
  /-- The supplied natural exterior lineator of the binary product. -/
  exteriorComparison : prod.associator M N E ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalRightAction.curriedAction E N).flip) ⋙ U ≅
    U.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip

  /-- Compatibility with the displayed native tensor associators. -/
  exterior_tensor (m : M) (n : N) (a b : E) :
    exteriorComparison.app ((m, n), a ⊗ b) ≪≫ αᵣ (U.obj (m, n)) a b =
      U.mapIso (Iso.prod (Iso.refl m) (αᵣ n a b)) ≪≫
        exteriorComparison.app ((m, n ⊙ᵣ a), b) ≪≫
          (MonoidalRightAction.actionRight P b).mapIso (exteriorComparison.app ((m, n), a))
  /-- Compatibility with the displayed native action unitors. -/
  exterior_unit (m : M) (n : N) :
    exteriorComparison.app ((m, n), 𝟙_ E) ≪≫ ρᵣ (U.obj (m, n)) =
      U.mapIso (Iso.prod (Iso.refl m) (ρᵣ n))

namespace RightOuterCompositeData
variable {U qNE qL qR} (c : RightOuterCompositeData U qNE qL qR)

/-- Use the actual regular right outer unit before rebracketing. -/
abbrev firstFunctor : QL ⥤ P := c.outerUnit.functor

/-- Rebracket, then contract the regular right factor in `N ⊠ E`. -/
abbrev secondFunctor : QL ⥤ P := c.associator.functor ⋙ c.contract

/-- The actual right outer contraction in the coordinates `U(m,n) ◁ e`. -/
@[expose] def firstComparison : (U.prod (𝟭 E) ⋙ qL) ⋙ c.firstFunctor ≅
    U.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip :=
  Functor.associator (U.prod (𝟭 E)) qL c.outerUnit.functor ≪≫
    Functor.isoWhiskerLeft (U.prod (𝟭 E)) c.outerComparison

/-- Rebracketing and the action-defined module unit in the same coordinates. -/
@[expose] def secondComparison : (U.prod (𝟭 E) ⋙ qL) ⋙ c.secondFunctor ≅
    U.prod (𝟭 E) ⋙ Functor.uncurry.obj (MonoidalRightAction.curriedAction E P).flip :=
  (Functor.associator (U.prod (𝟭 E) ⋙ qL) c.associator.functor c.contract).symm ≪≫
    Functor.isoWhiskerRight c.associatorComparison c.contract ≪≫
      Functor.associator (prod.associator M N E ⋙ (𝟭 M).prod qNE) qR c.contract ≪≫
        Functor.isoWhiskerLeft (prod.associator M N E ⋙ (𝟭 M).prod qNE)
          c.contractionComparison ≪≫
          (Functor.associator (prod.associator M N E ⋙ (𝟭 M).prod qNE)
            ((𝟭 M).prod c.moduleUnit.functor) U).symm ≪≫
            Functor.isoWhiskerRight (Functor.isoWhiskerLeft (prod.associator M N E)
              (NatIso.prod (Iso.refl (𝟭 M)) c.moduleComparison)) U ≪≫
                c.exteriorComparison


end RightOuterCompositeData
end RightOuterComposites

section Right
variable {D E M N P NE QL QR : Type*}
  [Category* D] [MonoidalCategory D] [Category* E] [MonoidalCategory E]
  [Category* M] [MonoidalRightAction D M]
  [Category* N] [MonoidalLeftAction D N] [MonoidalRightAction E N]
  [Category* P] [MonoidalRightAction E P]
  [Category* NE] [Category* QL] [Category* QR]
  {U : M × N ⥤ P} {qNE : N × E ⥤ NE} {qL : P × E ⥤ QL} {qR : M × NE ⥤ QR}
  (c : RightOuterCompositeData U qNE qL qR)
  (b : (Functor.uncurry.obj (MonoidalRightAction.curriedAction D M).flip).prod
    (𝟭 N) ⋙ U ≅ prod.associator M D N ⋙ (𝟭 M).prod
      (Functor.uncurry.obj (MonoidalLeftAction.curriedAction D N)) ⋙ U)

namespace RightOuterCompositeData

/-- The first right outer transport is the binary balance acted on by the exterior right actor. -/
@[expose] def firstBalanceCoordinate (m : M) (d : D) (n : N) (e : E) :
    U.obj (m ⊙ᵣ d, n) ⊙ᵣ e ≅ U.obj (m, d ⊙ₗ n) ⊙ᵣ e :=
  (MonoidalRightAction.actionRight P e).mapIso (b.app ((m, d), n))

/-- The second right outer transport uses the exterior lineator and inverse native right associator. -/
@[expose] def secondBalanceCoordinate (m : M) (n : N) (a e : E) :
    U.obj (m, n ⊙ᵣ a) ⊙ᵣ e ≅ U.obj (m, n) ⊙ᵣ (a ⊗ e) :=
  (MonoidalRightAction.actionRight P e).mapIso (c.exteriorComparison.app ((m, n), a)) ≪≫
    (αᵣ (U.obj (m, n)) a e).symm

variable
  (β₁ : ∀ (m : M) (d : D) (n : N) (e : E),
    (U.prod (𝟭 E) ⋙ qL).obj ((m ⊙ᵣ d, n), e) ≅
      (U.prod (𝟭 E) ⋙ qL).obj ((m, d ⊙ₗ n), e))
  (β₂ : ∀ (m : M) (n : N) (a e : E),
    (U.prod (𝟭 E) ⋙ qL).obj ((m, n ⊙ᵣ a), e) ≅
      (U.prod (𝟭 E) ⋙ qL).obj ((m, n), a ⊗ e))

/-- Prescribed native balanced transports of the actual two right outer composites. -/
structure BalancedComparisonData : Prop where
  /-- The independently prescribed transport for this actual composite and balance. -/
  first_F (m : M) (d : D) (n : N) (e : E) :
    c.firstFunctor.mapIso (β₁ m d n e) ≪≫ c.firstComparison.app ((m, d ⊙ₗ n), e) =
      c.firstComparison.app ((m ⊙ᵣ d, n), e) ≪≫ RightOuterCompositeData.firstBalanceCoordinate b m d n e
  /-- The independently prescribed transport for this actual composite and balance. -/
  first_G (m : M) (d : D) (n : N) (e : E) :
    c.secondFunctor.mapIso (β₁ m d n e) ≪≫ c.secondComparison.app ((m, d ⊙ₗ n), e) =
      c.secondComparison.app ((m ⊙ᵣ d, n), e) ≪≫ RightOuterCompositeData.firstBalanceCoordinate b m d n e
  /-- The independently prescribed transport for this actual composite and balance. -/
  second_F (m : M) (n : N) (a e : E) :
    c.firstFunctor.mapIso (β₂ m n a e) ≪≫ c.firstComparison.app ((m, n), a ⊗ e) =
      c.firstComparison.app ((m, n ⊙ᵣ a), e) ≪≫ c.secondBalanceCoordinate m n a e
  /-- The independently prescribed transport for this actual composite and balance. -/
  second_G (m : M) (n : N) (a e : E) :
    c.secondFunctor.mapIso (β₂ m n a e) ≪≫ c.secondComparison.app ((m, n), a ⊗ e) =
      c.secondComparison.app ((m, n ⊙ᵣ a), e) ≪≫ c.secondBalanceCoordinate m n a e

variable (k : Type*) [Semiring k]
  [Preadditive D] [Linear k D] [Preadditive E] [Linear k E]
  [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [Preadditive QL] [Linear k QL]
  (β : OuterGeneratorBalance (C := D) (D := E) k (U.prod (𝟭 E) ⋙ qL))
  (h : c.BalancedComparisonData b β.first β.second)

/-- Explicit native transports give the common-coordinate data for the right outer comparison. -/
def toOuterComparisonData : OuterComparisonData (U.prod (𝟭 E) ⋙ qL) β
    c.firstComparison c.secondComparison where
  first := RightOuterCompositeData.firstBalanceCoordinate b
  second := c.secondBalanceCoordinate
  first_F := h.first_F
  first_G := h.first_G
  second_F := h.second_F
  second_G := h.second_G


variable [Preadditive P] [Linear k P]
  [c.firstFunctor.Linear k] [PreservesFiniteColimits c.firstFunctor]
  [c.secondFunctor.Linear k] [PreservesFiniteColimits c.secondFunctor]
  (hF : (outerRestriction (P := P) (U.prod (𝟭 E) ⋙ qL) β).FullyFaithful)

/-- The right outer comparison between the two actual chosen contractions. -/
@[expose] noncomputable def rightOuterUnitIso : c.firstFunctor ≅ c.secondFunctor :=
  canonicalOuterIso (U.prod (𝟭 E) ⋙ qL) β c.firstComparison c.secondComparison (c.toOuterComparisonData b k β h) hF

/-- Right outer generator components are identity in right action coordinates. -/
theorem rightOuterUnitIso_app (m : M) (n : N) (e : E) :
    c.firstComparison.inv.app ((m, n), e) ≫
        (c.rightOuterUnitIso b k β h hF).hom.app ((U.prod (𝟭 E) ⋙ qL).obj ((m, n), e)) ≫
          c.secondComparison.hom.app ((m, n), e) = 𝟙 (U.obj (m, n) ⊙ᵣ e) :=
  canonicalOuterIso_app (U.prod (𝟭 E) ⋙ qL) β c.firstComparison c.secondComparison (c.toOuterComparisonData b k β h) hF _

/-- Inverse right outer generator components have the same identity coordinates. -/
theorem rightOuterUnitIso_inv_app (m : M) (n : N) (e : E) :
    c.secondComparison.inv.app ((m, n), e) ≫
        (c.rightOuterUnitIso b k β h hF).inv.app ((U.prod (𝟭 E) ⋙ qL).obj ((m, n), e)) ≫
          c.firstComparison.hom.app ((m, n), e) = 𝟙 (U.obj (m, n) ⊙ᵣ e) :=
  canonicalOuterIso_inv_app (U.prod (𝟭 E) ⋙ qL) β c.firstComparison c.secondComparison (c.toOuterComparisonData b k β h) hF _

/-- Uniqueness for the actual right outer unit and associator comparison. -/
theorem rightOuterUnitIso_unique (η : c.firstFunctor ⟶ c.secondFunctor)
    (hη : Functor.whiskerLeft (U.prod (𝟭 E) ⋙ qL) η =
      (c.firstComparison ≪≫ c.secondComparison.symm).hom) :
    η = (c.rightOuterUnitIso b k β h hF).hom :=
  canonicalOuterIso_unique (U.prod (𝟭 E) ⋙ qL) β c.firstComparison c.secondComparison (c.toOuterComparisonData b k β h) hF η hη

end RightOuterCompositeData
end Right
end CategoryTheory.RelativeBalancedTensor
