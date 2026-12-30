/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import TauCeti.CategoryTheory.Functor.Derived.LeftDerived.Precomp

/-!
# The derived category as a localization of cochain complexes through the homotopy category

For an abelian category `C`, the quotient functor from cochain complexes to the homotopy category
followed by `DerivedCategory.Qh` is a localization functor for the quasi-isomorphisms of cochain
complexes (`DerivedCategory.isLocalization_quotient_comp_Qh`), since it is isomorphic to
`DerivedCategory.Q` by `DerivedCategory.quotientCompQhIso`.

Mathlib states this instance for `HomologicalComplexUpToQuasiIso.Qh`, which instance search does
not find for `DerivedCategory.Qh`.

Consequently a left derived functor on the homotopy category, with respect to `DerivedCategory.Qh`,
is also a left derived functor on cochain complexes, along the quotient functor followed by
`DerivedCategory.Qh` (`CategoryTheory.Functor.isLeftDerivedFunctor_precomp_quotient`).

A natural transformation `𝟭 ⟶ Gᵒᵖ ⋙ G` on the derived category, for a contravariant functor `G`
computed on the homotopy category by a contravariant functor `F`, is obtained from a natural map
`Qh ⟶ Fᵒᵖ ⋙ F ⋙ Qh` by descent along the localization `Qh` (`TauCeti.liftBidual`). Its value on
a class `Qh(K)` is the given map up to the comparisons (`TauCeti.liftBidual_app_Qh`).
-/

public section

open CategoryTheory

namespace DerivedCategory

variable (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The quotient functor to the homotopy category followed by `DerivedCategory.Qh` is a
localization functor for the quasi-isomorphisms of cochain complexes. -/
instance isLocalization_quotient_comp_Qh :
    (HomotopyCategory.quotient C (.up ℤ) ⋙ Qh).IsLocalization
      (HomologicalComplex.quasiIso C (.up ℤ)) :=
  Functor.IsLocalization.of_iso _ (quotientCompQhIso C).symm

end DerivedCategory

namespace CategoryTheory.Functor

variable {C H : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [Category* H]
  {F : HomotopyCategory C (.up ℤ) ⥤ H} {LF : DerivedCategory C ⥤ H}
  (α : DerivedCategory.Qh ⋙ LF ⟶ F)

/-- A left derived functor on the homotopy category, with respect to `DerivedCategory.Qh`, is also
a left derived functor on cochain complexes, along the quotient functor to the homotopy category
followed by `DerivedCategory.Qh`. -/
lemma isLeftDerivedFunctor_precomp_quotient
    [LF.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ))] :
    LF.IsLeftDerivedFunctor
      ((associator _ _ _).hom ≫ whiskerLeft (HomotopyCategory.quotient _ _) α)
      (HomologicalComplex.quasiIso C (.up ℤ)) :=
  (isLeftDerivedFunctor_iff_precomp_of_isLocalization (HomotopyCategory.quotient _ _)
    (HomologicalComplex.homotopyEquivalences _ _) (HomotopyCategory.quasiIso _ _) _ _).1
    inferInstance

end CategoryTheory.Functor

noncomputable section

namespace TauCeti

section Descent

open DerivedCategory Opposite

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {G : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C}
  {F : (HomotopyCategory C (ComplexShape.up ℤ))ᵒᵖ ⥤ HomotopyCategory C (ComplexShape.up ℤ)}

/-- The double comparison `G(G(Qh K)) ≅ Qh(F(F K))` induced by a comparison of `G` with `F`. -/
private def bidualComparison (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅
      F ⋙ Qh) :
    Qh ⋙ (G.rightOp ⋙ G) ≅ F.rightOp ⋙ (F ⋙ Qh) :=
  let e' : Qh ⋙ G.rightOp ≅ F.rightOp ⋙ (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op :=
    Functor.isoWhiskerLeft (opOp _) (NatIso.op e.symm)
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e' G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.rightOp e

private theorem bidualComparison_hom_app
    (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh)
    (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    (bidualComparison e).hom.app K =
      G.map (e.inv.app (op K)).op ≫ e.hom.app (op (F.obj (op K))) := by
  -- The associators have identity components.
  change 𝟙 _ ≫ G.map (e.inv.app (op K)).op ≫ 𝟙 _ ≫ e.hom.app (op (F.obj (op K))) = _
  simp only [Category.id_comp]

private abbrev bidualLifting
    (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh) :
    Localization.Lifting Qh (HomotopyCategory.quasiIso C _) (F.rightOp ⋙ (F ⋙ Qh))
      (G.rightOp ⋙ G) :=
  ⟨bidualComparison e⟩

/-- **Descent of a biduality map.** Let `G` be a contravariant functor on the derived category and
`e` a comparison of `G` on classes `Qh(K)` with a contravariant functor `F` on the homotopy
category. A natural map `β : Qh(K) ⟶ Qh(F(F(K)))` descends to a natural map `X ⟶ G(G(X))` on the
derived category, whose value on `Qh(K)` is `β` up to `e` (`TauCeti.liftBidual_app_Qh`). -/
def liftBidual (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh)
    (β : Qh ⟶ F.rightOp ⋙ (F ⋙ Qh)) : 𝟭 (DerivedCategory C) ⟶ G.rightOp ⋙ G :=
  letI := bidualLifting e
  Localization.liftNatTrans Qh (HomotopyCategory.quasiIso C _) Qh
    (F.rightOp ⋙ (F ⋙ Qh)) (𝟭 _) (G.rightOp ⋙ G) β

/-- On the class `Qh(K)` of a complex, the descended biduality map followed by the comparisons
`G(G(Qh K)) ≅ G(Qh(F K)) ≅ Qh(F(F K))` is the given map `β`. -/
@[reassoc]
theorem liftBidual_app_Qh
    (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh)
    (β : Qh ⟶ F.rightOp ⋙ (F ⋙ Qh)) (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    (liftBidual e β).app (Qh.obj K) ≫ G.map (e.inv.app (op K)).op ≫
        e.hom.app (op (F.obj (op K))) =
      β.app K := by
  let := bidualLifting e
  let e' := (bidualComparison e).app K
  have h (f : Qh.obj K ⟶ (F.rightOp ⋙ (F ⋙ Qh)).obj K) :
      (Qh.rightUnitor.hom.app K ≫ f ≫ e'.inv) ≫ e'.hom = f := by
    simp only [Functor.rightUnitor_hom_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Category.id_comp f
  rw [← bidualComparison_hom_app, liftBidual, Localization.liftNatTrans_app]
  exact h (β.app K)

/-- On the class `Qh(K)` of a complex, the descended biduality map is invertible exactly when the
given map `β` is. -/
theorem isIso_liftBidual_app_Qh_iff
    (e : (Qh : HomotopyCategory C (ComplexShape.up ℤ) ⥤ _).op ⋙ G ≅ F ⋙ Qh)
    (β : Qh ⟶ F.rightOp ⋙ (F ⋙ Qh)) (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    IsIso ((liftBidual e β).app (Qh.obj K)) ↔ IsIso (β.app K) := by
  rw [← liftBidual_app_Qh e β K, isIso_comp_right_iff]

end Descent

end TauCeti

end
