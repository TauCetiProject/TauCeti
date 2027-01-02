/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Functor
public import TauCeti.CategoryTheory.Localization.Representatives
import TauCeti.CategoryTheory.Exact.AdmissibleBaseChange

/-!
# Representatives for an exact functor

Let `F : C ⥤ D` be an exact functor between exact categories and `V` an object of `D`. The category
`CategoryTheory.Functor.Representatives F V` consists of the objects `N` of `C` with an isomorphism
`F N ≅ V`. Since `F` preserves the pushouts of inflations, such a pushout of representatives is
again a representative.

## Main results

* `TauCeti.ExactStructure.IsConflationExact.exists_isPushout_representatives`: the category of
  representatives has pushouts of inflations, and they are pushouts in `C`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.ExactStructure.IsConflationExact

variable {C D : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] {E : ExactStructure C}
  {E' : ExactStructure D} {F : C ⥤ D} [F.Additive] {V : D}

/-- **Pushouts of representatives.** Let `p : M ⟶ X` and `i : M ⟶ Y` be morphisms of
representatives of `V`. If `i` is an inflation, then the pushout of `p` and `i` is a representative
of `V`, and it is the pushout in the category of representatives. -/
theorem exists_isPushout_representatives (hF : E.IsConflationExact E' F)
    {M X Y : F.Representatives V} (p : M ⟶ X) (i : M ⟶ Y)
    (hi : E.IsInflation i.hom.left) :
    ∃ (R : F.Representatives V) (a : X ⟶ R) (b : Y ⟶ R), IsPushout p i a b ∧
      IsPushout p.hom.left i.hom.left a.hom.left b.hom.left := by
  have := E.hasPushouts_inflations.hasPushout p.hom.left hi
  have sq := IsPushout.of_hasPushout i.hom.left p.hom.left
  have sq' := hF.map_isPushout hi sq
  have := sq'.isIso_inl_of_isIso (Functor.Representatives.isIso_map_hom_left p)
  let e := (asIso (F.map (pushout.inl i.hom.left p.hom.left))).symm ≪≫ Y.iso
  have hb : F.map (pushout.inl i.hom.left p.hom.left) ≫ e.hom = Y.obj.hom := by simp [e]
  have ha : F.map (pushout.inr i.hom.left p.hom.left) ≫ e.hom = X.obj.hom := by
    rw [← cancel_epi (F.map p.hom.left), ← reassoc_of% sq'.w, hb,
      Functor.Representatives.w, Functor.Representatives.w]
  have he (S : F.Representatives V) (d : pushout i.hom.left p.hom.left ⟶ S.obj.left)
      (hd : F.map (pushout.inl i.hom.left p.hom.left ≫ d) ≫ S.obj.hom = Y.obj.hom) :
      F.map d ≫ S.obj.hom = e.hom := by
    rw [← cancel_epi (F.map (pushout.inl i.hom.left p.hom.left)), ← F.map_comp_assoc, hd, hb]
  -- By definition, the object of `C` underlying `mk N e` is `N`, and composites are formed in `C`.
  -- So the equations between morphisms of representatives below are those of the pushout square
  -- in `C`.
  refine ⟨.mk _ e, Functor.Representatives.homMk _ ha, Functor.Representatives.homMk _ hb,
    ⟨⟨Functor.Representatives.hom_ext sq.w.symm⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ Functor.Representatives.homMk (sq.flip.desc s.inl.hom.left s.inr.hom.left
        congr(($(s.condition)).hom.left)) ?_)
      (fun s ↦ Functor.Representatives.hom_ext (sq.flip.inl_desc _ _ _))
      (fun s ↦ Functor.Representatives.hom_ext (sq.flip.inr_desc _ _ _))
      fun s m h₁ h₂ ↦ Functor.Representatives.hom_ext (sq.flip.hom_ext ?_ ?_)⟩⟩, sq.flip⟩
  · refine he _ _ ?_
    rw [sq.flip.inr_desc]
    exact Functor.Representatives.w s.inr
  · exact congr(($h₁).hom.left).trans (sq.flip.inl_desc _ _ _).symm
  · exact congr(($h₂).hom.left).trans (sq.flip.inr_desc _ _ _).symm

end TauCeti.ExactStructure.IsConflationExact
