/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude -/
public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.UnitCoherence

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
  first_F (a e : C) (m : M) (n : N) :
    c.firstFunctor.mapIso (β₁ a e m n) ≪≫ c.firstComparison.app ((a, e ⊙ₗ m), n) =
      c.firstComparison.app ((a ⊙ᵣ e, m), n) ≪≫ c.firstBalanceCoordinate a e m n
  first_G (a e : C) (m : M) (n : N) :
    c.secondFunctor.mapIso (β₁ a e m n) ≪≫ c.secondComparison.app ((a, e ⊙ₗ m), n) =
      c.secondComparison.app ((a ⊙ᵣ e, m), n) ≪≫ c.firstBalanceCoordinate a e m n
  second_F (a : C) (m : M) (d : D) (n : N) :
    c.firstFunctor.mapIso (β₂ a m d n) ≪≫ c.firstComparison.app ((a, m), d ⊙ₗ n) =
      c.firstComparison.app ((a, m ⊙ᵣ d), n) ≪≫ LeftOuterCompositeData.secondBalanceCoordinate b a m d n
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
  first_F (m : M) (d : D) (n : N) (e : E) :
    c.firstFunctor.mapIso (β₁ m d n e) ≪≫ c.firstComparison.app ((m, d ⊙ₗ n), e) =
      c.firstComparison.app ((m ⊙ᵣ d, n), e) ≪≫ RightOuterCompositeData.firstBalanceCoordinate b m d n e
  first_G (m : M) (d : D) (n : N) (e : E) :
    c.secondFunctor.mapIso (β₁ m d n e) ≪≫ c.secondComparison.app ((m, d ⊙ₗ n), e) =
      c.secondComparison.app ((m ⊙ᵣ d, n), e) ≪≫ RightOuterCompositeData.firstBalanceCoordinate b m d n e
  second_F (m : M) (n : N) (a e : E) :
    c.firstFunctor.mapIso (β₂ m n a e) ≪≫ c.firstComparison.app ((m, n), a ⊗ e) =
      c.firstComparison.app ((m, n ⊙ᵣ a), e) ≪≫ c.secondBalanceCoordinate m n a e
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
