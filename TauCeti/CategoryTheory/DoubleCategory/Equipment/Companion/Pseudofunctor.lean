/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Pseudofunctors for companions and conjoints

This file packages specified and chosen families of companions and conjoints in a
`PseudoDoubleCategory` into pseudofunctors from `LocallyDiscrete D` (respectively
`LocallyDiscrete Dᵒᵖ`) into `LooseBicat D`, using `LocallyDiscrete.mkPseudofunctor` and the
canonical comparison theorems established in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp`.

## Main declarations

* `TauCeti.companionPseudofunctorOf`: the pseudofunctor `LocallyDiscrete D ⥤ᵖ LooseBicat D`
  associated to a specified family of companions.
* `TauCeti.companionPseudofunctor`: the covariant pseudofunctor from `LocallyDiscrete D` to
  `LooseBicat D` sending tight arrows to chosen companions under `[HasCompanions D]`.
* `TauCeti.conjointPseudofunctorOf`: the pseudofunctor `LocallyDiscrete Dᵒᵖ ⥤ᵖ LooseBicat D`
  associated to a specified family of conjoints.
* `TauCeti.conjointPseudofunctor`: the contravariant pseudofunctor from `LocallyDiscrete Dᵒᵖ` to
  `LooseBicat D` sending tight arrows to chosen conjoints under `[HasConjoints D]`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 4.16 (arXiv numbering). The proposition states pseudofunctoriality without proof;
  the coherence laws are verified here. Their precise associator and two unitor equations
  follow `CategoryTheory.LocallyDiscrete.mkPseudofunctor` in Mathlib.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Canonical comparison isomorphisms and pseudofunctor coherence -/

namespace Companion

/-- Transport of a specified companion family is its canonical comparison. -/
@[simp]
theorem eqToHom_loose_eq_uniqueUpToIso_hom (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : D} {f g : a ⟶ b}
    (h : f = g) :
    eqToHom (C := LooseHom a b)
        (congrArg (fun k => ((C k).loose : LooseHom a b)) h) =
      (((C f).cast h).uniqueUpToIso (C g)).hom := by
  subst h
  simp

private theorem uniqueUpToIso_trans_cast_right_hom {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ F₂ : Companion f) (F₃ : Companion g) :
    vcomp (F₁.uniqueUpToIso F₂).hom ((F₂.cast h).uniqueUpToIso F₃).hom
        (Category.id_comp _) (Category.id_comp _) =
      ((F₁.cast h).uniqueUpToIso F₃).hom :=
  (Globular.comp_def _ _).symm.trans
    ((GlobularIso.trans_hom _ _).symm.trans
      (congrArg CellIso.hom (uniqueUpToIso_trans_cast_right h F₁ F₂ F₃)))

private theorem compIso_id_comp_hom {a b : D} {f : a ⟶ b}
    (F₀ : Companion (𝟙 a)) (F : Companion f) (FG : Companion (𝟙 a ≫ f)) :
    (compIso FG F₀ F).hom ≫
        (Globular.whiskerRight (idIso F₀).hom F.loose ≫ leftUnitor F.loose) =
      ((FG.cast (Category.id_comp f)).uniqueUpToIso F).hom := by
  have h1 : (compIso FG F₀ F).hom = (FG.uniqueUpToIso (F₀.comp F)).hom := compIso_hom FG F₀ F
  have h2 : Globular.whiskerRight (idIso F₀).hom F.loose =
      ((F₀.comp F).uniqueUpToIso ((Companion.id a).comp F)).hom := by
    rw [Globular.whiskerRight_def, uniqueUpToIso_comp, CellIso.hcomp_hom, idIso_hom,
      uniqueUpToIso_self, CellIso.refl_hom]
    rfl
  have h3 : leftUnitor F.loose =
      (((Companion.id a).comp F).uniqueUpToIso (F.cast (Category.id_comp f).symm)).hom :=
    (leftUnitorIso_hom F.loose).symm.trans (congrArg CellIso.hom (uniqueUpToIso_id_comp F)).symm
  have h123 : Globular.comp (FG.uniqueUpToIso (F₀.comp F)).hom
      (Globular.comp ((F₀.comp F).uniqueUpToIso ((Companion.id a).comp F)).hom
        (((Companion.id a).comp F).uniqueUpToIso (F.cast (Category.id_comp f).symm)).hom) =
      ((FG.cast (Category.id_comp f)).uniqueUpToIso F).hom := by
    rw [uniqueUpToIso_trans_hom, uniqueUpToIso_trans_hom,
      uniqueUpToIso_cast_right (Category.id_comp f) FG F]
  rw [LooseHom.comp_def, LooseHom.comp_def, h1, h2, h3]
  rw [Globular.comp_def, Globular.comp_def] at h123
  exact h123

private theorem compIso_comp_id_hom {a b : D} {f : a ⟶ b}
    (F : Companion f) (F₀ : Companion (𝟙 b)) (FG : Companion (f ≫ 𝟙 b)) :
    (compIso FG F F₀).hom ≫
        (Globular.whiskerLeft F.loose (idIso F₀).hom ≫ rightUnitor F.loose) =
      ((FG.cast (Category.comp_id f)).uniqueUpToIso F).hom := by
  have h1 : (compIso FG F F₀).hom = (FG.uniqueUpToIso (F.comp F₀)).hom := compIso_hom FG F F₀
  have h2 : Globular.whiskerLeft F.loose (idIso F₀).hom =
      ((F.comp F₀).uniqueUpToIso (F.comp (Companion.id b))).hom := by
    rw [Globular.whiskerLeft_def, uniqueUpToIso_comp, CellIso.hcomp_hom, idIso_hom,
      uniqueUpToIso_self, CellIso.refl_hom]
    rfl
  have h3 : rightUnitor F.loose =
      ((F.comp (Companion.id b)).uniqueUpToIso (F.cast (Category.comp_id f).symm)).hom :=
    (rightUnitorIso_hom F.loose).symm.trans (congrArg CellIso.hom (uniqueUpToIso_comp_id F)).symm
  have h123 : Globular.comp (FG.uniqueUpToIso (F.comp F₀)).hom
      (Globular.comp ((F.comp F₀).uniqueUpToIso (F.comp (Companion.id b))).hom
        ((F.comp (Companion.id b)).uniqueUpToIso (F.cast (Category.comp_id f).symm)).hom) =
      ((FG.cast (Category.comp_id f)).uniqueUpToIso F).hom := by
    rw [uniqueUpToIso_trans_hom, uniqueUpToIso_trans_hom,
      uniqueUpToIso_cast_right (Category.comp_id f) FG F]
  rw [LooseHom.comp_def, LooseHom.comp_def, h1, h2, h3]
  rw [Globular.comp_def, Globular.comp_def] at h123
  exact h123

private theorem compIso_assoc_hom {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁ : Companion f) (F₂ : Companion g) (F₃ : Companion h)
    (F₁₂ : Companion (f ≫ g)) (F₂₃ : Companion (g ≫ h))
    (F₁₂₃ : Companion ((f ≫ g) ≫ h)) (F'₁₂₃ : Companion (f ≫ (g ≫ h))) :
    (compIso F₁₂₃ F₁₂ F₃).hom ≫
        (Globular.whiskerRight (compIso F₁₂ F₁ F₂).hom F₃.loose ≫
          (associator F₁.loose F₂.loose F₃.loose ≫
            (Globular.whiskerLeft F₁.loose (compIso F₂₃ F₂ F₃).inv ≫
              (compIso F'₁₂₃ F₁ F₂₃).inv))) =
      ((F₁₂₃.cast (Category.assoc f g h)).uniqueUpToIso F'₁₂₃).hom := by
  have h1 : (compIso F₁₂₃ F₁₂ F₃).hom = (F₁₂₃.uniqueUpToIso (F₁₂.comp F₃)).hom :=
    compIso_hom F₁₂₃ F₁₂ F₃
  have h2 : Globular.whiskerRight (compIso F₁₂ F₁ F₂).hom F₃.loose =
      ((F₁₂.comp F₃).uniqueUpToIso ((F₁.comp F₂).comp F₃)).hom := by
    rw [Globular.whiskerRight_def, uniqueUpToIso_comp, CellIso.hcomp_hom, compIso_hom,
      uniqueUpToIso_self, CellIso.refl_hom]
    rfl
  have h3 : associator F₁.loose F₂.loose F₃.loose =
      ((((F₁.comp F₂).comp F₃).cast (Category.assoc f g h)).uniqueUpToIso
        (F₁.comp (F₂.comp F₃))).hom := by
    rw [← associatorIso_hom, ← uniqueUpToIso_comp_assoc F₁ F₂ F₃, uniqueUpToIso_cast_right]
  have h4 : Globular.whiskerLeft F₁.loose (compIso F₂₃ F₂ F₃).inv =
      ((F₁.comp (F₂.comp F₃)).uniqueUpToIso (F₁.comp F₂₃)).hom := by
    rw [Globular.whiskerLeft_def, uniqueUpToIso_comp, CellIso.hcomp_hom, compIso_inv,
      uniqueUpToIso_self, CellIso.refl_hom, ← uniqueUpToIso_symm F₂₃ (F₂.comp F₃), CellIso.symm_hom]
    rfl
  have h5 : (compIso F'₁₂₃ F₁ F₂₃).inv = ((F₁.comp F₂₃).uniqueUpToIso F'₁₂₃).hom := by
    rw [compIso_inv, ← uniqueUpToIso_symm F'₁₂₃ (F₁.comp F₂₃), CellIso.symm_hom]
  have h345 : Globular.comp
      ((((F₁.comp F₂).comp F₃).cast (Category.assoc f g h)).uniqueUpToIso
        (F₁.comp (F₂.comp F₃))).hom
      (Globular.comp ((F₁.comp (F₂.comp F₃)).uniqueUpToIso (F₁.comp F₂₃)).hom
        ((F₁.comp F₂₃).uniqueUpToIso F'₁₂₃).hom) =
      ((((F₁.comp F₂).comp F₃).cast (Category.assoc f g h)).uniqueUpToIso F'₁₂₃).hom := by
    rw [uniqueUpToIso_trans_hom, uniqueUpToIso_trans_hom]
  rw [Globular.comp_def, Globular.comp_def] at h345
  have h2345 := uniqueUpToIso_trans_cast_right_hom (Category.assoc f g h)
    (F₁₂.comp F₃) ((F₁.comp F₂).comp F₃) F'₁₂₃
  have h12345 := uniqueUpToIso_trans_cast_right_hom (Category.assoc f g h)
    F₁₂₃ (F₁₂.comp F₃) F'₁₂₃
  have hall :=
    (congrArg (fun α => vcomp _ α (Category.id_comp _) (Category.id_comp _))
      ((congrArg (fun α => vcomp _ α (Category.id_comp _) (Category.id_comp _)) h345).trans
        h2345)).trans h12345
  rw [LooseHom.comp_def, LooseHom.comp_def, LooseHom.comp_def, LooseHom.comp_def,
    h1, h2, h3, h4, h5]
  exact hall

end Companion

namespace Conjoint

/-- Transport of a specified conjoint family is its canonical comparison. -/
@[simp]
theorem eqToHom_loose_eq_uniqueUpToIso_hom (C : ∀ {a b : D} (f : a ⟶ b), Conjoint f)
    {a b : D} {f g : a ⟶ b}
    (h : f = g) :
    eqToHom (C := LooseHom b a)
        (congrArg (fun k => ((C k).loose : LooseHom b a)) h) =
      (((C f).cast h).uniqueUpToIso (C g)).hom := by
  subst h
  simp

private theorem uniqueUpToIso_trans_cast_right_hom {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ F₂ : Conjoint f) (F₃ : Conjoint g) :
    vcomp (F₁.uniqueUpToIso F₂).hom ((F₂.cast h).uniqueUpToIso F₃).hom
        (Category.id_comp _) (Category.id_comp _) =
      ((F₁.cast h).uniqueUpToIso F₃).hom :=
  (Globular.comp_def _ _).symm.trans
    ((GlobularIso.trans_hom _ _).symm.trans
      (congrArg CellIso.hom (uniqueUpToIso_trans_cast_right h F₁ F₂ F₃)))

private theorem compIso_comp_id_hom {a b : D} {f : a ⟶ b}
    (F : Conjoint f) (F₀ : Conjoint (𝟙 b)) (FG : Conjoint (f ≫ 𝟙 b)) :
    (compIso FG F F₀).hom ≫
        (Globular.whiskerRight (idIso F₀).hom F.loose ≫ leftUnitor F.loose) =
      ((FG.cast (Category.comp_id f)).uniqueUpToIso F).hom := by
  have h1 : (compIso FG F F₀).hom = (FG.uniqueUpToIso (F.comp F₀)).hom := compIso_hom FG F F₀
  have h2 : Globular.whiskerRight (idIso F₀).hom F.loose =
      ((F.comp F₀).uniqueUpToIso (F.comp (Conjoint.id b))).hom := by
    rw [Globular.whiskerRight_def, uniqueUpToIso_comp, CellIso.hcomp_hom, idIso_hom,
      uniqueUpToIso_self, CellIso.refl_hom]
    rfl
  have h3 : leftUnitor F.loose =
      ((F.comp (Conjoint.id b)).uniqueUpToIso (F.cast (Category.comp_id f).symm)).hom :=
    (leftUnitorIso_hom F.loose).symm.trans (congrArg CellIso.hom (uniqueUpToIso_comp_id F)).symm
  have h123 : Globular.comp (FG.uniqueUpToIso (F.comp F₀)).hom
      (Globular.comp ((F.comp F₀).uniqueUpToIso (F.comp (Conjoint.id b))).hom
        ((F.comp (Conjoint.id b)).uniqueUpToIso (F.cast (Category.comp_id f).symm)).hom) =
      ((FG.cast (Category.comp_id f)).uniqueUpToIso F).hom := by
    rw [uniqueUpToIso_trans_hom, uniqueUpToIso_trans_hom,
      uniqueUpToIso_cast_right (Category.comp_id f) FG F]
  rw [LooseHom.comp_def, LooseHom.comp_def, h1, h2, h3]
  rw [Globular.comp_def, Globular.comp_def] at h123
  exact h123

private theorem compIso_id_comp_hom {a b : D} {f : a ⟶ b}
    (F₀ : Conjoint (𝟙 a)) (F : Conjoint f) (FG : Conjoint (𝟙 a ≫ f)) :
    (compIso FG F₀ F).hom ≫
        (Globular.whiskerLeft F.loose (idIso F₀).hom ≫ rightUnitor F.loose) =
      ((FG.cast (Category.id_comp f)).uniqueUpToIso F).hom := by
  have h1 : (compIso FG F₀ F).hom = (FG.uniqueUpToIso (F₀.comp F)).hom := compIso_hom FG F₀ F
  have h2 : Globular.whiskerLeft F.loose (idIso F₀).hom =
      ((F₀.comp F).uniqueUpToIso ((Conjoint.id a).comp F)).hom := by
    rw [Globular.whiskerLeft_def, uniqueUpToIso_comp, CellIso.hcomp_hom, idIso_hom,
      uniqueUpToIso_self, CellIso.refl_hom]
    rfl
  have h3 : rightUnitor F.loose =
      (((Conjoint.id a).comp F).uniqueUpToIso (F.cast (Category.id_comp f).symm)).hom :=
    (rightUnitorIso_hom F.loose).symm.trans (congrArg CellIso.hom (uniqueUpToIso_id_comp F)).symm
  have h123 : Globular.comp (FG.uniqueUpToIso (F₀.comp F)).hom
      (Globular.comp ((F₀.comp F).uniqueUpToIso ((Conjoint.id a).comp F)).hom
        (((Conjoint.id a).comp F).uniqueUpToIso (F.cast (Category.id_comp f).symm)).hom) =
      ((FG.cast (Category.id_comp f)).uniqueUpToIso F).hom := by
    rw [uniqueUpToIso_trans_hom, uniqueUpToIso_trans_hom,
      uniqueUpToIso_cast_right (Category.id_comp f) FG F]
  rw [LooseHom.comp_def, LooseHom.comp_def, h1, h2, h3]
  rw [Globular.comp_def, Globular.comp_def] at h123
  exact h123

private theorem compIso_assoc_hom {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁ : Conjoint f) (F₂ : Conjoint g) (F₃ : Conjoint h)
    (F₁₂ : Conjoint (f ≫ g)) (F₂₃ : Conjoint (g ≫ h))
    (F₁₂₃ : Conjoint (f ≫ (g ≫ h))) (F'₁₂₃ : Conjoint ((f ≫ g) ≫ h)) :
    (compIso F₁₂₃ F₁ F₂₃).hom ≫
        (Globular.whiskerRight (compIso F₂₃ F₂ F₃).hom F₁.loose ≫
          (associator F₃.loose F₂.loose F₁.loose ≫
            (Globular.whiskerLeft F₃.loose (compIso F₁₂ F₁ F₂).inv ≫
              (compIso F'₁₂₃ F₁₂ F₃).inv))) =
      ((F₁₂₃.cast ((Category.assoc f g h).symm)).uniqueUpToIso F'₁₂₃).hom := by
  have h1 : (compIso F₁₂₃ F₁ F₂₃).hom = (F₁₂₃.uniqueUpToIso (F₁.comp F₂₃)).hom :=
    compIso_hom F₁₂₃ F₁ F₂₃
  have h2 : Globular.whiskerRight (compIso F₂₃ F₂ F₃).hom F₁.loose =
      ((F₁.comp F₂₃).uniqueUpToIso (F₁.comp (F₂.comp F₃))).hom := by
    rw [Globular.whiskerRight_def, uniqueUpToIso_comp, CellIso.hcomp_hom, compIso_hom,
      uniqueUpToIso_self, CellIso.refl_hom]
    rfl
  have h3 : associator F₃.loose F₂.loose F₁.loose =
      (((F₁.comp (F₂.comp F₃)).cast (Category.assoc f g h).symm).uniqueUpToIso
        ((F₁.comp F₂).comp F₃)).hom := by
    rw [← uniqueUpToIso_symm ((F₁.comp F₂).comp F₃)
        ((F₁.comp (F₂.comp F₃)).cast (Category.assoc f g h).symm),
      CellIso.symm_hom, uniqueUpToIso_comp_assoc, CellIso.symm_inv, associatorIso_hom]
  have h4 : Globular.whiskerLeft F₃.loose (compIso F₁₂ F₁ F₂).inv =
      (((F₁.comp F₂).comp F₃).uniqueUpToIso (F₁₂.comp F₃)).hom := by
    rw [Globular.whiskerLeft_def, uniqueUpToIso_comp, CellIso.hcomp_hom, compIso_inv,
      uniqueUpToIso_self, CellIso.refl_hom, ← uniqueUpToIso_symm F₁₂ (F₁.comp F₂), CellIso.symm_hom]
    rfl
  have h5 : (compIso F'₁₂₃ F₁₂ F₃).inv = ((F₁₂.comp F₃).uniqueUpToIso F'₁₂₃).hom := by
    rw [compIso_inv, ← uniqueUpToIso_symm F'₁₂₃ (F₁₂.comp F₃), CellIso.symm_hom]
  have h345 : Globular.comp
      (((F₁.comp (F₂.comp F₃)).cast (Category.assoc f g h).symm).uniqueUpToIso
        ((F₁.comp F₂).comp F₃)).hom
      (Globular.comp (((F₁.comp F₂).comp F₃).uniqueUpToIso (F₁₂.comp F₃)).hom
        ((F₁₂.comp F₃).uniqueUpToIso F'₁₂₃).hom) =
      (((F₁.comp (F₂.comp F₃)).cast (Category.assoc f g h).symm).uniqueUpToIso F'₁₂₃).hom := by
    rw [uniqueUpToIso_trans_hom, uniqueUpToIso_trans_hom]
  rw [Globular.comp_def, Globular.comp_def] at h345
  have h2345 := uniqueUpToIso_trans_cast_right_hom (Category.assoc f g h).symm
    (F₁.comp F₂₃) (F₁.comp (F₂.comp F₃)) F'₁₂₃
  have h12345 := uniqueUpToIso_trans_cast_right_hom (Category.assoc f g h).symm
    F₁₂₃ (F₁.comp F₂₃) F'₁₂₃
  have hall :=
    (congrArg (fun α => vcomp _ α (Category.id_comp _) (Category.id_comp _))
      ((congrArg (fun α => vcomp _ α (Category.id_comp _) (Category.id_comp _)) h345).trans
        h2345)).trans h12345
  rw [LooseHom.comp_def, LooseHom.comp_def, LooseHom.comp_def, LooseHom.comp_def,
    h1, h2, h3, h4, h5]
  exact hall

end Conjoint

/-! ### Companion and conjoint pseudofunctors -/

/-- The pseudofunctor associated to a specified family of companions. -/
-- Exposed because dependent map and map₂ endpoints must compute before projection rewrites.
@[expose] def companionPseudofunctorOf (C : ∀ {a b : D} (f : a ⟶ b), Companion f) :
    LocallyDiscrete D ⥤ᵖ LooseBicat D :=
  LocallyDiscrete.mkPseudofunctor
    (fun a => ⟨a⟩)
    (fun f => (C f).loose)
    (fun a => Companion.idIso (C (𝟙 a)))
    (fun f g =>
      Companion.compIso (C (f ≫ g)) (C f) (C g))
    (fun f g h => by
      rw [Companion.eqToHom_loose_eq_uniqueUpToIso_hom C (Category.assoc f g h)]
      simp only [LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
        LooseBicat.associator_hom]
      exact Companion.compIso_assoc_hom (C f) (C g)
        (C h) (C (f ≫ g)) (C (g ≫ h))
        (C ((f ≫ g) ≫ h)) (C (f ≫ (g ≫ h))))
    (fun f => by
      rw [Companion.eqToHom_loose_eq_uniqueUpToIso_hom C (Category.id_comp f)]
      simp only [LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom]
      exact Companion.compIso_id_comp_hom (C (𝟙 _)) (C f)
        (C (𝟙 _ ≫ f)))
    (fun f => by
      rw [Companion.eqToHom_loose_eq_uniqueUpToIso_hom C (Category.comp_id f)]
      simp only [LooseBicat.whiskerLeft_def, LooseBicat.rightUnitor_hom]
      exact Companion.compIso_comp_id_hom (C f) (C (𝟙 _))
        (C (f ≫ 𝟙 _)))

/-- The covariant pseudofunctor sending tight arrows to chosen companions. -/
-- Exposed so dependent component lemmas can be stated with the chosen loose endpoints.
@[expose] noncomputable def companionPseudofunctor [HasCompanions D] :
    LocallyDiscrete D ⥤ᵖ LooseBicat D :=
  companionPseudofunctorOf Companion.choose

@[simp]
theorem companionPseudofunctorOf_obj
    (C : ∀ {a b : D} (f : a ⟶ b), Companion f) (a : LocallyDiscrete D) :
    (companionPseudofunctorOf C).obj a = ⟨a.as⟩ := (rfl)

@[simp]
theorem companionPseudofunctorOf_map
    (C : ∀ {a b : D} (f : a ⟶ b), Companion f) {a b : LocallyDiscrete D} (f : a ⟶ b) :
    (companionPseudofunctorOf C).map f = (C f.as).loose := (rfl)

@[simp]
theorem companionPseudofunctorOf_mapId
    (C : ∀ {a b : D} (f : a ⟶ b), Companion f) (a : LocallyDiscrete D) :
    (companionPseudofunctorOf C).mapId a = Companion.idIso (C (𝟙 a.as)) := (rfl)

@[simp]
theorem companionPseudofunctorOf_mapComp
    (C : ∀ {a b : D} (f : a ⟶ b), Companion f) {a b c : LocallyDiscrete D}
    (f : a ⟶ b) (g : b ⟶ c) :
    (companionPseudofunctorOf C).mapComp f g =
      Companion.compIso (C (f.as ≫ g.as)) (C f.as)
        (C g.as) := (rfl)

@[simp]
theorem companionPseudofunctorOf_map₂ (C : ∀ {a b : D} (f : a ⟶ b), Companion f)
    {a b : LocallyDiscrete D} {f g : a ⟶ b} (η : f ⟶ g) :
    (companionPseudofunctorOf C).map₂ η =
      eqToHom (C := LooseHom a.as b.as)
        (congrArg (fun k => (C k.as).loose) (LocallyDiscrete.eq_of_hom η)) := (rfl)

@[simp]
theorem companionPseudofunctor_obj [HasCompanions D] (a : LocallyDiscrete D) :
    companionPseudofunctor.obj a = ⟨a.as⟩ := (rfl)

@[simp]
theorem companionPseudofunctor_map [HasCompanions D] {a b : LocallyDiscrete D} (f : a ⟶ b) :
    companionPseudofunctor.map f = (Companion.choose f.as).loose := (rfl)

@[simp]
theorem companionPseudofunctor_mapId [HasCompanions D] (a : LocallyDiscrete D) :
    companionPseudofunctor.mapId a = Companion.idIso (Companion.choose (𝟙 a.as)) := (rfl)

@[simp]
theorem companionPseudofunctor_mapComp [HasCompanions D] {a b c : LocallyDiscrete D}
    (f : a ⟶ b) (g : b ⟶ c) :
    companionPseudofunctor.mapComp f g =
      Companion.compIso (Companion.choose (f.as ≫ g.as)) (Companion.choose f.as)
        (Companion.choose g.as) := (rfl)

@[simp]
theorem companionPseudofunctor_map₂ [HasCompanions D]
    {a b : LocallyDiscrete D} {f g : a ⟶ b} (η : f ⟶ g) :
    companionPseudofunctor.map₂ η =
      eqToHom (C := LooseHom a.as b.as)
        (congrArg (fun k => (Companion.choose k.as).loose)
          (LocallyDiscrete.eq_of_hom η)) := (rfl)

/-- The pseudofunctor associated to specified conjoints, contravariant in tight arrows of `D`. -/
-- Exposed because dependent map and map₂ endpoints must compute before projection rewrites.
@[expose] def conjointPseudofunctorOf (C : ∀ {a b : D} (f : a ⟶ b), Conjoint f) :
    LocallyDiscrete Dᵒᵖ ⥤ᵖ LooseBicat D :=
  LocallyDiscrete.mkPseudofunctor
    (fun a => ⟨a.unop⟩)
    (fun f => (C f.unop).loose)
    (fun a => Conjoint.idIso (C (𝟙 a.unop)))
    (fun f g =>
      Conjoint.compIso (C (f ≫ g).unop) (C g.unop)
        (C f.unop))
    (fun f g h => by
      rw [Conjoint.eqToHom_loose_eq_uniqueUpToIso_hom C
        (congrArg Quiver.Hom.unop (Category.assoc f g h))]
      simp only [LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
        LooseBicat.associator_hom]
      exact Conjoint.compIso_assoc_hom (C h.unop) (C g.unop)
        (C f.unop) (C (g ≫ h).unop) (C (f ≫ g).unop)
        (C ((f ≫ g) ≫ h).unop) (C (f ≫ (g ≫ h)).unop))
    (fun f => by
      rw [Conjoint.eqToHom_loose_eq_uniqueUpToIso_hom C
        (congrArg Quiver.Hom.unop (Category.id_comp f))]
      simp only [LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom]
      exact Conjoint.compIso_comp_id_hom (C f.unop) (C (𝟙 _))
        (C (𝟙 _ ≫ f).unop))
    (fun f => by
      rw [Conjoint.eqToHom_loose_eq_uniqueUpToIso_hom C
        (congrArg Quiver.Hom.unop (Category.comp_id f))]
      simp only [LooseBicat.whiskerLeft_def, LooseBicat.rightUnitor_hom]
      exact Conjoint.compIso_id_comp_hom (C (𝟙 _)) (C f.unop)
        (C (f ≫ 𝟙 _).unop))

/-- Contravariant in tight arrows of `D`, hence a pseudofunctor from
`LocallyDiscrete Dᵒᵖ` to `LooseBicat D`, sending arrows to chosen conjoints. -/
-- Exposed so dependent component lemmas can be stated with the chosen loose endpoints.
@[expose] noncomputable def conjointPseudofunctor [HasConjoints D] :
    LocallyDiscrete Dᵒᵖ ⥤ᵖ LooseBicat D :=
  conjointPseudofunctorOf Conjoint.choose

@[simp]
theorem conjointPseudofunctorOf_obj
    (C : ∀ {a b : D} (f : a ⟶ b), Conjoint f) (a : LocallyDiscrete Dᵒᵖ) :
    (conjointPseudofunctorOf C).obj a = ⟨a.as.unop⟩ := (rfl)

@[simp]
theorem conjointPseudofunctorOf_map
    (C : ∀ {a b : D} (f : a ⟶ b), Conjoint f) {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b) :
    (conjointPseudofunctorOf C).map f = (C f.as.unop).loose := (rfl)

@[simp]
theorem conjointPseudofunctorOf_mapId
    (C : ∀ {a b : D} (f : a ⟶ b), Conjoint f) (a : LocallyDiscrete Dᵒᵖ) :
    (conjointPseudofunctorOf C).mapId a = Conjoint.idIso (C (𝟙 a.as.unop)) := (rfl)

@[simp]
theorem conjointPseudofunctorOf_mapComp
    (C : ∀ {a b : D} (f : a ⟶ b), Conjoint f) {a b c : LocallyDiscrete Dᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) :
    (conjointPseudofunctorOf C).mapComp f g =
      Conjoint.compIso (C (f.as ≫ g.as).unop) (C g.as.unop)
        (C f.as.unop) := (rfl)
@[simp]
theorem conjointPseudofunctorOf_map₂ (C : ∀ {a b : D} (f : a ⟶ b), Conjoint f)
    {a b : LocallyDiscrete Dᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g) :
    (conjointPseudofunctorOf C).map₂ η =
      eqToHom (C := LooseHom a.as.unop b.as.unop)
        (congrArg (fun k => (C k.as.unop).loose) (LocallyDiscrete.eq_of_hom η)) := (rfl)

@[simp]
theorem conjointPseudofunctor_obj [HasConjoints D] (a : LocallyDiscrete Dᵒᵖ) :
    conjointPseudofunctor.obj a = ⟨a.as.unop⟩ := (rfl)

@[simp]
theorem conjointPseudofunctor_map [HasConjoints D] {a b : LocallyDiscrete Dᵒᵖ} (f : a ⟶ b) :
    conjointPseudofunctor.map f = (Conjoint.choose f.as.unop).loose := (rfl)

@[simp]
theorem conjointPseudofunctor_mapId [HasConjoints D] (a : LocallyDiscrete Dᵒᵖ) :
    conjointPseudofunctor.mapId a = Conjoint.idIso (Conjoint.choose (𝟙 a.as.unop)) := (rfl)

@[simp]
theorem conjointPseudofunctor_mapComp [HasConjoints D] {a b c : LocallyDiscrete Dᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) :
    conjointPseudofunctor.mapComp f g =
      Conjoint.compIso (Conjoint.choose (f.as ≫ g.as).unop) (Conjoint.choose g.as.unop)
        (Conjoint.choose f.as.unop) := (rfl)
@[simp]
theorem conjointPseudofunctor_map₂ [HasConjoints D]
    {a b : LocallyDiscrete Dᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g) :
    conjointPseudofunctor.map₂ η =
      eqToHom (C := LooseHom a.as.unop b.as.unop)
        (congrArg (fun k => (Conjoint.choose k.as.unop).loose)
          (LocallyDiscrete.eq_of_hom η)) := (rfl)

end

end TauCeti
