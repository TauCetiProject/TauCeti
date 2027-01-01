/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Descent of biduality maps along a localization

Let `L : H ⥤ D` be a localization functor for a class of morphisms `W`, let `G : Dᵒᵖ ⥤ D` be a
contravariant functor on `D`, and let `e : Lᵒᵖ ⋙ G ≅ F ⋙ L` compare it on objects `L(K)` with a
contravariant functor `F : Hᵒᵖ ⥤ H`. A natural map `β : L ⟶ Fᵒᵖ ⋙ F ⋙ L` then descends to a
natural map `𝟭 D ⟶ Gᵒᵖ ⋙ G` (`TauCeti.liftBidual`). Its value on an object `L(K)` is `β` up to the
comparisons (`TauCeti.liftBidual_app_obj`), so it is invertible there exactly when `β` is
(`TauCeti.isIso_liftBidual_app_obj_iff`).

The main example is the biduality map `K ⟶ RHom(RHom(K, ω), ω)` on a derived category, descended
along the localization of the homotopy category at the quasi-isomorphisms.
-/

public section

noncomputable section

open CategoryTheory Opposite

namespace TauCeti

variable {H D : Type*} [Category* H] [Category* D] {L : H ⥤ D} (W : MorphismProperty H)
  [L.IsLocalization W] {G : Dᵒᵖ ⥤ D} {F : Hᵒᵖ ⥤ H}

/-- The double comparison `G(G(L K)) ≅ L(F(F K))` induced by a comparison of `G` with `F`. -/
private def bidualComparison (e : L.op ⋙ G ≅ F ⋙ L) :
    L ⋙ (G.rightOp ⋙ G) ≅ F.rightOp ⋙ (F ⋙ L) :=
  let e' : L ⋙ G.rightOp ≅ F.rightOp ⋙ L.op :=
    Functor.isoWhiskerLeft (opOp _) (NatIso.op e.symm)
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e' G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.rightOp e

omit [L.IsLocalization W] in
private theorem bidualComparison_hom_app (e : L.op ⋙ G ≅ F ⋙ L) (K : H) :
    (bidualComparison e).hom.app K =
      G.map (e.inv.app (op K)).op ≫ e.hom.app (op (F.obj (op K))) := by
  -- The associators have identity components.
  change 𝟙 _ ≫ G.map (e.inv.app (op K)).op ≫ 𝟙 _ ≫ e.hom.app (op (F.obj (op K))) = _
  simp only [Category.id_comp]

private abbrev bidualLifting (e : L.op ⋙ G ≅ F ⋙ L) :
    Localization.Lifting L W (F.rightOp ⋙ (F ⋙ L)) (G.rightOp ⋙ G) :=
  ⟨bidualComparison e⟩

/-- **Descent of a biduality map.** Let `L` be a localization functor at `W`, `G` a contravariant
functor on its target and `e` a comparison of `G` on objects `L(K)` with a contravariant functor
`F` on its source. A natural map `β : L(K) ⟶ L(F(F(K)))` descends to a natural map `X ⟶ G(G(X))`,
whose value on `L(K)` is `β` up to `e` (`TauCeti.liftBidual_app_obj`). -/
def liftBidual (e : L.op ⋙ G ≅ F ⋙ L) (β : L ⟶ F.rightOp ⋙ (F ⋙ L)) : 𝟭 D ⟶ G.rightOp ⋙ G :=
  letI := bidualLifting W e
  Localization.liftNatTrans L W L (F.rightOp ⋙ (F ⋙ L)) (𝟭 _) (G.rightOp ⋙ G) β

/-- On an object `L(K)`, the descended biduality map followed by the comparisons
`G(G(L K)) ≅ G(L(F K)) ≅ L(F(F K))` is the given map `β`. -/
@[reassoc]
theorem liftBidual_app_obj (e : L.op ⋙ G ≅ F ⋙ L) (β : L ⟶ F.rightOp ⋙ (F ⋙ L)) (K : H) :
    (liftBidual W e β).app (L.obj K) ≫ G.map (e.inv.app (op K)).op ≫
        e.hom.app (op (F.obj (op K))) =
      β.app K := by
  let := bidualLifting W e
  let e' := (bidualComparison e).app K
  have h (f : L.obj K ⟶ (F.rightOp ⋙ (F ⋙ L)).obj K) :
      (L.rightUnitor.hom.app K ≫ f ≫ e'.inv) ≫ e'.hom = f := by
    simp only [Functor.rightUnitor_hom_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Category.id_comp f
  rw [← bidualComparison_hom_app, liftBidual, Localization.liftNatTrans_app]
  -- The lifting isomorphism of `L` along itself is the right unitor, and that of
  -- `F.rightOp ⋙ F ⋙ L` is `bidualComparison e` (`bidualLifting`).
  exact h (β.app K)

/-- On an object `L(K)`, the descended biduality map is invertible exactly when the given map `β`
is. -/
theorem isIso_liftBidual_app_obj_iff (e : L.op ⋙ G ≅ F ⋙ L) (β : L ⟶ F.rightOp ⋙ (F ⋙ L))
    (K : H) : IsIso ((liftBidual W e β).app (L.obj K)) ↔ IsIso (β.app K) := by
  rw [← liftBidual_app_obj W e β K, isIso_comp_right_iff]

end TauCeti
