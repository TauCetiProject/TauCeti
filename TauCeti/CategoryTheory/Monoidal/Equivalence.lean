/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Transport along the inverse of a monoidal equivalence

Let `E : C ≌ D` be a monoidal equivalence, that is, an equivalence whose functor and inverse are
strong monoidal, compatibly with its unit and counit (`CategoryTheory.Equivalence.IsMonoidal`).
This file moves monoidal data across `E`. These results transfer a universal property of `C`, such
as that of a category presented by generators and relations, to the equivalent category `D`.

## Main results

* `CategoryTheory.NatTrans.IsMonoidal.isoInverseComp`: the transpose `H ≅ E.inverse ⋙ F` of a
  monoidal natural isomorphism `E.functor ⋙ H ≅ F` is monoidal.
* `TauCeti.SendsSelfDuality.inverse`: if `E.functor` sends a self-duality of `g` to a self-duality
  of `W`, then `E.inverse` sends the self-duality of `W` to that of `g`.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.NatTrans.IsMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- For a monoidal equivalence `G`, transposing a monoidal natural isomorphism `G.functor ⋙ H ≅ F`
to `H ≅ G.inverse ⋙ F` gives a monoidal natural isomorphism. -/
theorem isoInverseComp {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] (G : C ≌ D)
    [G.functor.Monoidal] [G.inverse.Monoidal] [G.IsMonoidal] {H : D ⥤ E} {F : C ⥤ E}
    [H.LaxMonoidal] [F.LaxMonoidal] (i : G.functor ⋙ H ≅ F) [NatTrans.IsMonoidal i.hom] :
    NatTrans.IsMonoidal i.isoInverseComp.hom := by
  have : NatTrans.IsMonoidal G.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal G.counit)
  have h : i.isoInverseComp.hom = H.leftUnitor.inv ≫ Functor.whiskerRight G.counitIso.inv H ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft G.inverse i.hom := by
    ext
    simp
  rw [h]
  -- Instance search composes these factors only with the intermediate functors made explicit.
  have : NatTrans.IsMonoidal ((Functor.associator G.inverse G.functor H).hom ≫
    Functor.whiskerLeft G.inverse i.hom) := inferInstance
  have : NatTrans.IsMonoidal (Functor.whiskerRight G.counitIso.inv H ≫
    (Functor.associator G.inverse G.functor H).hom ≫ Functor.whiskerLeft G.inverse i.hom) :=
      inferInstance
  infer_instance

end CategoryTheory.NatTrans.IsMonoidal

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- If the functor of a monoidal equivalence `E` sends the self-duality of `g` to that of `W`, then
the inverse of `E` sends the self-duality of `W` to that of `g`. The identification is the image
of the first one under the inverse, followed by the unit of `E`. -/
theorem SendsSelfDuality.inverse {g : D} [ExactPairing g g] {W : C} [ExactPairing W W]
    (E : D ≌ C) [E.functor.Monoidal] [E.inverse.Monoidal] [E.IsMonoidal]
    {e : E.functor.obj g ≅ W} (h : SendsSelfDuality E.functor W e) :
    SendsSelfDuality E.inverse g (E.inverse.mapIso e.symm ≪≫ (E.unitIso.app g).symm) where
  coevaluation := by
    have hδ : ε E.functor ≫ E.functor.map (η_ g g) ≫ δ E.functor g g ≫ (e.hom ⊗ₘ e.hom) =
        η_ W W := by
      rw [reassoc_of% h.coevaluation]
      simp
    have hε : ε E.inverse ≫ E.inverse.map (ε E.functor) = E.unitIso.hom.app (𝟙_ D) :=
      E.toAdjunction.ε_comp_map_ε
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc, μ_natural]
    rw [← E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc,
      ← E.unit_naturality_assoc, ← hδ]
    simp [reassoc_of% hε]
  evaluation := by
    have hδ : δ E.functor g g ≫ (e.hom ⊗ₘ e.hom) ≫ ε_ W W =
        E.functor.map (ε_ g g) ≫ η E.functor := by
      rw [← h.evaluation]
      simp
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc]
    rw [← E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, Category.assoc, hδ, Functor.map_comp_assoc,
      E.unit_naturality_assoc, E.unitIso_hom_app_comp_inverse_map_η_functor_assoc]
    simp

end TauCeti
