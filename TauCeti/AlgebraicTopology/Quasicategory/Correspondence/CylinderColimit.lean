/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Subdivision
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Colimits of subdivision cylinders

The mapping cylinder of a natural transformation to the identity preserves
colimits preserved by the original functor. This supplies the right adjoint
needed to solve lifting problems in a variable domain.
-/

public section

universe u v w

open CategoryTheory Limits Simplicial MonoidalCategory

namespace SSet

variable {J : Type v} [Category.{w} J] {K : J ⥤ SSet.{u}}

private theorem preservesColimit_of_pointwise_pushout {F G H M : SSet.{u} ⥤ SSet.{u}}
    [PreservesColimit K F] [PreservesColimit K G] [PreservesColimit K H]
    (i : F ⟶ G) (j : F ⟶ H) (l : G ⟶ M) (r : H ⟶ M)
    (sq : ∀ X, IsPushout (i.app X) (j.app X) (l.app X) (r.app X)) :
    PreservesColimit K M where
  preserves {c} hc := by
    let a := isColimitOfPreserves F hc
    let b := isColimitOfPreserves G hc
    let d := isColimitOfPreserves H hc
    let L (s : Cocone (K ⋙ M)) := (Cocone.precompose (Functor.whiskerLeft K l)).obj s
    let R (s : Cocone (K ⋙ M)) := (Cocone.precompose (Functor.whiskerLeft K r)).obj s
    have he (s : Cocone (K ⋙ M)) :
        i.app c.pt ≫ b.desc (L s) = j.app c.pt ≫ d.desc (R s) := by
      apply a.hom_ext
      intro k
      change F.map (c.ι.app k) ≫ _ = F.map (c.ι.app k) ≫ _
      erw [i.naturality_assoc, j.naturality_assoc]
      have h₁ := b.fac (L s) k
      have h₂ := d.fac (R s) k
      change G.map (c.ι.app k) ≫ _ = l.app (K.obj k) ≫ s.ι.app k at h₁
      change H.map (c.ι.app k) ≫ _ = r.app (K.obj k) ≫ s.ι.app k at h₂
      erw [h₁, h₂, (sq _).w_assoc]
    refine ⟨⟨fun s ↦ (sq c.pt).desc _ _ (he s), fun s k ↦ ?_, fun s m hm ↦ ?_⟩⟩
    · change M.map (c.ι.app k) ≫ _ = _
      apply (sq _).hom_ext
      · erw [← l.naturality_assoc, (sq c.pt).inl_desc]
        exact b.fac (L s) k
      · erw [← r.naturality_assoc, (sq c.pt).inr_desc]
        exact d.fac (R s) k
    · apply (sq _).hom_ext
      · erw [(sq c.pt).inl_desc]
        refine b.uniq (L s) _ fun k ↦ ?_
        change G.map (c.ι.app k) ≫ _ = _
        erw [l.naturality_assoc, show M.map (c.ι.app k) ≫ m = _ from hm k]
        rfl
      · erw [(sq c.pt).inr_desc]
        refine d.uniq (R s) _ fun k ↦ ?_
        change H.map (c.ι.app k) ≫ _ = _
        erw [r.naturality_assoc, show M.map (c.ι.app k) ≫ m = _ from hm k]
        rfl

variable {F : SSet.{u} ⥤ SSet.{u}} (q : F ⟶ 𝟭 _)

instance [PreservesColimit K F] : PreservesColimit K (subdivisionCylinder q) := by
  let i : F ⟶ F ⋙ tensorRight Δ[1] :=
    { app _ := ι₁
      naturality _ _ f := (ι₁_comp (F.map f)).symm }
  let l : F ⋙ tensorRight Δ[1] ⟶ subdivisionCylinder q :=
    { app X := pushout.inl ι₁ (q.app X)
      naturality _ _ _ := (mappingCylinder.inl_map _ _ _ _).symm }
  let r : 𝟭 _ ⟶ subdivisionCylinder q :=
    { app X := mappingCylinder.target (q.app X)
      naturality _ _ _ := (mappingCylinder.target_map _ _ _ _).symm }
  exact preservesColimit_of_pointwise_pushout i q l r fun _ ↦ .of_hasPushout _ _

instance [PreservesColimitsOfSize.{w, v} F] :
    PreservesColimitsOfSize.{w, v} (subdivisionCylinder q) :=
  ⟨⟨inferInstance⟩⟩

end SSet
