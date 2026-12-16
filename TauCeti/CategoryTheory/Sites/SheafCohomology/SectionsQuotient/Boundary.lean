/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.SectionsQuotient.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-!
# Mayer–Vietoris classes of local lifts

Given a short exact sequence of abelian sheaves, local lifts of a section on a
two-member cover compute its connecting cohomology class from their difference on
the overlap. This comparison follows from naturality of extension classes and
uses the first-minus-second sign of the Mayer–Vietoris sequence.
-/

public section

open CategoryTheory Limits Opposite

noncomputable section

namespace TauCeti.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type v)] [HasSheafify J AddCommGrpCat.{v}]
  [HasExt.{v} (_root_.CategoryTheory.Sheaf J AddCommGrpCat.{v})]

variable (S : J.MayerVietorisSquare)
  (T : ShortComplex (_root_.CategoryTheory.Sheaf J AddCommGrpCat.{v}))

/-- The overlap section, two local lifts and their common image determine a morphism
from the Mayer–Vietoris short complex to the coefficient short complex. -/
private def mayerVietorisLiftsHom (s : T.X₁.obj.obj (op S.X₁))
    (p : T.X₃.obj.obj (op S.X₄))
    (q₂ : T.X₂.obj.obj (op S.X₂)) (q₃ : T.X₂.obj.obj (op S.X₃))
    (h₂ : T.g.hom.app (op S.X₂) q₂ = T.X₃.obj.map S.f₂₄.op p)
    (h₃ : T.g.hom.app (op S.X₃) q₃ = T.X₃.obj.map S.f₃₄.op p)
    (hs : T.f.hom.app (op S.X₁) s =
      T.X₂.obj.map S.f₁₂.op q₂ - T.X₂.obj.map S.f₁₃.op q₃) :
    S.shortComplex ⟶ T where
  τ₁ := (freeYonedaSheafSectionsEquiv J S.X₁ T.X₁).symm s
  τ₂ := biprod.desc (freeYonedaSheafSectionsEquiv J S.X₂ T.X₂ |>.symm q₂)
    (freeYonedaSheafSectionsEquiv J S.X₃ T.X₂ |>.symm q₃)
  τ₃ := (freeYonedaSheafSectionsEquiv J S.X₄ T.X₃).symm p
  comm₁₂ := by
    suffices h : (freeYonedaSheafSectionsEquiv J S.X₁ T.X₁).symm s ≫ T.f =
        biprod.lift ((freeYonedaSheafFunctor J).map S.f₁₂)
          (-(freeYonedaSheafFunctor J).map S.f₁₃) ≫
          biprod.desc ((freeYonedaSheafSectionsEquiv J S.X₂ T.X₂).symm q₂)
            ((freeYonedaSheafSectionsEquiv J S.X₃ T.X₂).symm q₃) from
      h.trans (congrArg (· ≫ _) S.shortComplex_f).symm
    rw [biprod.lift_desc]
    apply (freeYonedaSheafSectionsEquiv J S.X₁ T.X₂).injective
    rw [Preadditive.neg_comp, ← sub_eq_add_neg, map_sub,
      freeYonedaSheafSectionsEquiv_naturality_left,
      freeYonedaSheafSectionsEquiv_naturality_left]
    simpa only [freeYonedaSheafSectionsEquiv_naturality_right, AddEquiv.apply_symm_apply] using hs
  comm₂₃ := by
    suffices h : biprod.desc ((freeYonedaSheafSectionsEquiv J S.X₂ T.X₂).symm q₂)
        ((freeYonedaSheafSectionsEquiv J S.X₃ T.X₂).symm q₃) ≫ T.g =
        biprod.desc ((freeYonedaSheafFunctor J).map S.f₂₄)
          ((freeYonedaSheafFunctor J).map S.f₃₄) ≫
          (freeYonedaSheafSectionsEquiv J S.X₄ T.X₃).symm p from
      h.trans (congrArg (· ≫ _) S.shortComplex_g).symm
    apply biprod.hom_ext'
    · exact (biprod.inl_desc_assoc _ _ _).trans
        ((freeYonedaSheafSectionsEquiv_symm_comp_eq_map_comp J S.f₂₄ T.g q₂ p h₂).trans
          (biprod.inl_desc_assoc _ _ _).symm)
    · exact (biprod.inr_desc_assoc _ _ _).trans
        ((freeYonedaSheafSectionsEquiv_symm_comp_eq_map_comp J S.f₃₄ T.g q₃ p h₃).trans
          (biprod.inr_desc_assoc _ _ _).symm)

/-- The overlap section class from compatible local lifts is the composite of the degree-zero
class of the section over `S.X₄` with the extension class. -/
lemma mayerVietorisSectionClass_eq_comp_extClass
    (hT : T.ShortExact) (s : T.X₁.obj.obj (op S.X₁))
    (p : T.X₃.obj.obj (op S.X₄))
    (q₂ : T.X₂.obj.obj (op S.X₂)) (q₃ : T.X₂.obj.obj (op S.X₃))
    (h₂ : T.g.hom.app (op S.X₂) q₂ = T.X₃.obj.map S.f₂₄.op p)
    (h₃ : T.g.hom.app (op S.X₃) q₃ = T.X₃.obj.map S.f₃₄.op p)
    (hs : T.f.hom.app (op S.X₁) s =
      T.X₂.obj.map S.f₁₂.op q₂ - T.X₂.obj.map S.f₁₃.op q₃) :
    mayerVietorisSectionClass S T.X₁ s =
      ((cohomologyZeroSectionsEquiv T.X₃ S.X₄).symm p).comp hT.extClass rfl := by
  rw [mayerVietorisSectionClass_apply, S.δ_apply, cohomologyZeroSectionsEquiv_symm_apply,
    cohomologyZeroSectionsEquiv_symm_apply]
  exact S.shortComplex_shortExact.extClass_naturality hT
    (mayerVietorisLiftsHom S T s p q₂ q₃ h₂ h₃ hs)

/-- On a cover of a terminal object, the overlap class from local lifts is the
coefficient connecting class of the section they lift. -/
lemma mayerVietorisSectionClass_eq_δ (hT : T.ShortExact) (h₄ : IsTerminal S.X₄)
    (s : T.X₁.obj.obj (op S.X₁)) (p : T.X₃.obj.obj (op S.X₄))
    (q₂ : T.X₂.obj.obj (op S.X₂)) (q₃ : T.X₂.obj.obj (op S.X₃))
    (h₂ : T.g.hom.app (op S.X₂) q₂ = T.X₃.obj.map S.f₂₄.op p)
    (h₃ : T.g.hom.app (op S.X₃) q₃ = T.X₃.obj.map S.f₃₄.op p)
    (hs : T.f.hom.app (op S.X₁) s =
      T.X₂.obj.map S.f₁₂.op q₂ - T.X₂.obj.map S.f₁₃.op q₃) :
    (T.X₁.cohomologyPresheafObjIsoH 1 h₄).hom (mayerVietorisSectionClass S T.X₁ s) =
      _root_.CategoryTheory.Sheaf.H.δ hT 0 1 rfl
        ((_root_.CategoryTheory.Sheaf.H.equiv₀ T.X₃ h₄).symm p) := by
  rw [mayerVietorisSectionClass_eq_comp_extClass S T hT s p q₂ q₃ h₂ h₃ hs]
  rw [_root_.CategoryTheory.Sheaf.H.equiv₀_symm_eq_cohomologyPresheafObjIsoH_hom,
    _root_.CategoryTheory.Sheaf.H.δ_apply]
  let x := (cohomologyZeroSectionsEquiv T.X₃ S.X₄).symm p
  refine (_root_.CategoryTheory.Sheaf.cohomologyPresheafObjIsoH_hom_apply
    T.X₁ 1 h₄ (x.comp hT.extClass rfl)).trans ?_
  exact (Abelian.Ext.comp_assoc _ _ _ rfl rfl rfl).symm.trans
    (congrArg (fun z ↦ z.comp hT.extClass rfl)
      (_root_.CategoryTheory.Sheaf.cohomologyPresheafObjIsoH_hom_apply T.X₃ 0 h₄ x).symm)

end TauCeti.CategoryTheory
