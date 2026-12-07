/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Functoriality and pseudofunctors for companions and conjoints

This file establishes the compatibility of canonical isomorphisms `uniqueUpToIso` between
companions and conjoints with composition, identities, unitors, and associators, and packages
specified companions and conjoints into pseudofunctors from `LocallyDiscrete D` (respectively
`LocallyDiscrete Dᵒᵖ`) into `LooseBicat D`.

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

private theorem compIso_id_comp_hom {a b : D} {f : a ⟶ b}
    (F₀ : Companion (𝟙 a)) (F : Companion f) (FG : Companion (𝟙 a ≫ f)) :
    vcomp (compIso FG F₀ F).hom
        (vcomp (hcomp (idIso F₀).hom (cellId F.loose)) (leftUnitor F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((FG.cast (Category.id_comp f)).uniqueUpToIso F).hom := by
  -- Insert the canonical identity composite and use its unitor comparison.
  have hc := congrArg (fun φ : GlobularIso FG.loose F.loose => φ.hom)
    (uniqueUpToIso_trans FG (F₀.comp F) (F.cast (Category.id_comp f).symm))
  rw [← uniqueUpToIso_trans (F₀.comp F) ((Companion.id a).comp F)
    (F.cast (Category.id_comp f).symm)] at hc
  rw [uniqueUpToIso_cast_right (Category.id_comp f) FG F] at hc
  -- The identity frame isomorphisms in CellIso.trans/hcomp reduce to Iso.refl;
  -- erw performs this reduction before matching their dependent hom types.
  erw [GlobularIso.trans_hom, GlobularIso.trans_hom] at hc
  erw [uniqueUpToIso_id_comp F, uniqueUpToIso_comp, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.refl_hom, leftUnitorIso_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  erw [Globular.comp_def, Globular.comp_def] at hc
  erw [compIso_hom, idIso_hom]
  exact hc

private theorem compIso_comp_id_hom {a b : D} {f : a ⟶ b}
    (F : Companion f) (F₀ : Companion (𝟙 b)) (FG : Companion (f ≫ 𝟙 b)) :
    vcomp (compIso FG F F₀).hom
        (vcomp (hcomp (cellId F.loose) (idIso F₀).hom) (rightUnitor F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((FG.cast (Category.comp_id f)).uniqueUpToIso F).hom := by
  -- Insert the canonical identity composite and use its unitor comparison.
  have hc := congrArg (fun φ : GlobularIso FG.loose F.loose => φ.hom)
    (uniqueUpToIso_trans FG (F.comp F₀) (F.cast (Category.comp_id f).symm))
  rw [← uniqueUpToIso_trans (F.comp F₀) (F.comp (Companion.id b))
    (F.cast (Category.comp_id f).symm)] at hc
  rw [uniqueUpToIso_cast_right (Category.comp_id f) FG F] at hc
  -- The identity frame isomorphisms in CellIso.trans/hcomp reduce to Iso.refl;
  -- erw performs this reduction before matching their dependent hom types.
  erw [GlobularIso.trans_hom, GlobularIso.trans_hom] at hc
  erw [uniqueUpToIso_comp_id F, uniqueUpToIso_comp, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.refl_hom, rightUnitorIso_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  erw [Globular.comp_def, Globular.comp_def] at hc
  erw [compIso_hom, idIso_hom]
  exact hc

private theorem compIso_assoc_hom {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁ : Companion f) (F₂ : Companion g) (F₃ : Companion h)
    (F₁₂ : Companion (f ≫ g)) (F₂₃ : Companion (g ≫ h))
    (F₁₂₃ : Companion ((f ≫ g) ≫ h)) (F'₁₂₃ : Companion (f ≫ (g ≫ h))) :
    vcomp (compIso F₁₂₃ F₁₂ F₃).hom
          (vcomp (hcomp (compIso F₁₂ F₁ F₂).hom (cellId F₃.loose))
            (vcomp (associator F₁.loose F₂.loose F₃.loose)
              (vcomp (hcomp (cellId F₁.loose) (compIso F₂₃ F₂ F₃).inv)
                (compIso F'₁₂₃ F₁ F₂₃).inv
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) =
      ((F₁₂₃.cast (Category.assoc f g h)).uniqueUpToIso F'₁₂₃).hom := by
  -- Insert both canonical triple composites; their comparison is the associator.
  have hc := congrArg (fun φ : GlobularIso F₁₂₃.loose F'₁₂₃.loose => φ.hom)
    (uniqueUpToIso_trans (F₁₂₃.cast (Category.assoc f g h)) (F₁.comp (F₂.comp F₃)) F'₁₂₃)
  rw [← uniqueUpToIso_trans_cast_right (Category.assoc f g h)
      F₁₂₃ ((F₁.comp F₂).comp F₃) (F₁.comp (F₂.comp F₃)),
    ← uniqueUpToIso_trans F₁₂₃ (F₁₂.comp F₃) ((F₁.comp F₂).comp F₃),
    ← uniqueUpToIso_trans (F₁.comp (F₂.comp F₃)) (F₁.comp F₂₃) F'₁₂₃] at hc
  -- The identity frame isomorphisms in CellIso.trans/hcomp reduce to Iso.refl;
  -- erw performs this reduction before matching their dependent hom types.
  erw [GlobularIso.trans_hom, GlobularIso.trans_hom,
    GlobularIso.trans_hom, GlobularIso.trans_hom] at hc
  erw [← uniqueUpToIso_cast_right, uniqueUpToIso_comp_assoc,
    uniqueUpToIso_comp, uniqueUpToIso_comp, uniqueUpToIso_self, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.hcomp_hom, CellIso.refl_hom, CellIso.refl_hom,
    associatorIso_hom, ← uniqueUpToIso_symm F₂₃ (F₂.comp F₃), CellIso.symm_hom,
    ← uniqueUpToIso_symm F'₁₂₃ (F₁.comp F₂₃), CellIso.symm_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  -- Give all intermediate endpoints explicitly through the comparison isomorphisms;
  -- this lets simp reassociate without unfolding the composite companions.
  have hglob :
      Globular.comp (Globular.comp
        (Globular.comp (compIso F₁₂₃ F₁₂ F₃).hom (hcomp (compIso F₁₂ F₁ F₂).hom (cellId F₃.loose)))
        (associator F₁.loose F₂.loose F₃.loose))
        (Globular.comp (hcomp (cellId F₁.loose) (compIso F₂₃ F₂ F₃).inv)
          (compIso F'₁₂₃ F₁ F₂₃).inv) =
      ((F₁₂₃.cast (Category.assoc f g h)).uniqueUpToIso F'₁₂₃).hom := by
    erw [compIso_hom, compIso_hom, compIso_inv, compIso_inv]
    exact hc
  simp only [Globular.comp_assoc] at hglob
  -- Translate to cell pasting once at the boundary with the pseudofunctor obligation.
  erw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def] at hglob
  exact hglob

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

private theorem compIso_comp_id_hom {a b : D} {f : a ⟶ b}
    (F : Conjoint f) (F₀ : Conjoint (𝟙 b)) (FG : Conjoint (f ≫ 𝟙 b)) :
    vcomp (compIso FG F F₀).hom
        (vcomp (hcomp (idIso F₀).hom (cellId F.loose)) (leftUnitor F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((FG.cast (Category.comp_id f)).uniqueUpToIso F).hom := by
  -- Insert the canonical identity composite and use its unitor comparison.
  have hc := congrArg (fun φ : GlobularIso FG.loose F.loose => φ.hom)
    (uniqueUpToIso_trans FG (F.comp F₀) (F.cast (Category.comp_id f).symm))
  rw [← uniqueUpToIso_trans (F.comp F₀) (F.comp (Conjoint.id b))
    (F.cast (Category.comp_id f).symm)] at hc
  rw [uniqueUpToIso_cast_right (Category.comp_id f) FG F] at hc
  -- The identity frame isomorphisms in CellIso.trans/hcomp reduce to Iso.refl;
  -- erw performs this reduction before matching their dependent hom types.
  erw [GlobularIso.trans_hom, GlobularIso.trans_hom] at hc
  erw [uniqueUpToIso_comp_id F, uniqueUpToIso_comp, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.refl_hom, leftUnitorIso_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  erw [Globular.comp_def, Globular.comp_def] at hc
  erw [compIso_hom, idIso_hom]
  exact hc

private theorem compIso_id_comp_hom {a b : D} {f : a ⟶ b}
    (F₀ : Conjoint (𝟙 a)) (F : Conjoint f) (FG : Conjoint (𝟙 a ≫ f)) :
    vcomp (compIso FG F₀ F).hom
        (vcomp (hcomp (cellId F.loose) (idIso F₀).hom) (rightUnitor F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((FG.cast (Category.id_comp f)).uniqueUpToIso F).hom := by
  -- Insert the canonical identity composite and use its unitor comparison.
  have hc := congrArg (fun φ : GlobularIso FG.loose F.loose => φ.hom)
    (uniqueUpToIso_trans FG (F₀.comp F) (F.cast (Category.id_comp f).symm))
  rw [← uniqueUpToIso_trans (F₀.comp F) ((Conjoint.id a).comp F)
    (F.cast (Category.id_comp f).symm)] at hc
  rw [uniqueUpToIso_cast_right (Category.id_comp f) FG F] at hc
  -- The identity frame isomorphisms in CellIso.trans/hcomp reduce to Iso.refl;
  -- erw performs this reduction before matching their dependent hom types.
  erw [GlobularIso.trans_hom, GlobularIso.trans_hom] at hc
  erw [uniqueUpToIso_id_comp F, uniqueUpToIso_comp, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.refl_hom, rightUnitorIso_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  erw [Globular.comp_def, Globular.comp_def] at hc
  erw [compIso_hom, idIso_hom]
  exact hc

private theorem compIso_assoc_hom {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (F₁ : Conjoint f) (F₂ : Conjoint g) (F₃ : Conjoint h)
    (F₁₂ : Conjoint (f ≫ g)) (F₂₃ : Conjoint (g ≫ h))
    (F₁₂₃ : Conjoint (f ≫ (g ≫ h))) (F'₁₂₃ : Conjoint ((f ≫ g) ≫ h)) :
    vcomp (compIso F₁₂₃ F₁ F₂₃).hom
          (vcomp (hcomp (compIso F₂₃ F₂ F₃).hom (cellId F₁.loose))
            (vcomp (associator F₃.loose F₂.loose F₁.loose)
              (vcomp (hcomp (cellId F₃.loose) (compIso F₁₂ F₁ F₂).inv)
                (compIso F'₁₂₃ F₁₂ F₃).inv
                (Category.id_comp _) (Category.id_comp _))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) =
      ((F₁₂₃.cast ((Category.assoc f g h).symm)).uniqueUpToIso F'₁₂₃).hom := by
  -- The conjoint associator comparison is used in the opposite direction.
  have hc := congrArg (fun φ : GlobularIso F₁₂₃.loose F'₁₂₃.loose => φ.hom)
    (uniqueUpToIso_trans (F₁₂₃.cast (Category.assoc f g h).symm) ((F₁.comp F₂).comp F₃) F'₁₂₃)
  rw [← uniqueUpToIso_trans_cast_right (Category.assoc f g h).symm
      F₁₂₃ (F₁.comp (F₂.comp F₃)) ((F₁.comp F₂).comp F₃),
    ← uniqueUpToIso_trans F₁₂₃ (F₁.comp F₂₃) (F₁.comp (F₂.comp F₃)),
    ← uniqueUpToIso_trans ((F₁.comp F₂).comp F₃) (F₁₂.comp F₃) F'₁₂₃] at hc
  -- The identity frame isomorphisms in CellIso.trans/hcomp reduce to Iso.refl;
  -- erw performs this reduction before matching their dependent hom types.
  erw [GlobularIso.trans_hom, GlobularIso.trans_hom,
    GlobularIso.trans_hom, GlobularIso.trans_hom] at hc
  erw [← uniqueUpToIso_symm ((F₁.comp F₂).comp F₃)
      ((F₁.comp (F₂.comp F₃)).cast (Category.assoc f g h).symm),
    uniqueUpToIso_comp_assoc, CellIso.symm_hom, CellIso.symm_inv,
    uniqueUpToIso_comp, uniqueUpToIso_comp, uniqueUpToIso_self, uniqueUpToIso_self,
    CellIso.hcomp_hom, CellIso.hcomp_hom, CellIso.refl_hom, CellIso.refl_hom,
    associatorIso_hom, ← uniqueUpToIso_symm F₁₂ (F₁.comp F₂), CellIso.symm_hom,
    ← uniqueUpToIso_symm F'₁₂₃ (F₁₂.comp F₃), CellIso.symm_hom] at hc
  -- Compute only the frame transport so dependent loose endpoints agree.
  unfold cast at hc ⊢
  -- Give all intermediate endpoints explicitly through the comparison isomorphisms;
  -- this lets simp reassociate without unfolding the composite companions.
  have hglob :
      Globular.comp (Globular.comp
        (Globular.comp (compIso F₁₂₃ F₁ F₂₃).hom (hcomp (compIso F₂₃ F₂ F₃).hom (cellId F₁.loose)))
        (associator F₃.loose F₂.loose F₁.loose))
        (Globular.comp (hcomp (cellId F₃.loose) (compIso F₁₂ F₁ F₂).inv)
          (compIso F'₁₂₃ F₁₂ F₃).inv) =
      ((F₁₂₃.cast (Category.assoc f g h).symm).uniqueUpToIso F'₁₂₃).hom := by
    erw [compIso_hom, compIso_hom, compIso_inv, compIso_inv]
    exact hc
  simp only [Globular.comp_assoc] at hglob
  -- Translate to cell pasting once at the boundary with the pseudofunctor obligation.
  erw [Globular.comp_def, Globular.comp_def, Globular.comp_def, Globular.comp_def] at hglob
  exact hglob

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
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
        LooseBicat.associator_hom, Globular.comp_def, Globular.whiskerRight_def,
        Globular.whiskerLeft_def]
      exact Companion.compIso_assoc_hom (C f) (C g)
        (C h) (C (f ≫ g)) (C (g ≫ h))
        (C ((f ≫ g) ≫ h)) (C (f ≫ (g ≫ h))))
    (fun f => by
      rw [Companion.eqToHom_loose_eq_uniqueUpToIso_hom C (Category.id_comp f)]
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom,
        Globular.comp_def, Globular.whiskerRight_def]
      exact Companion.compIso_id_comp_hom (C (𝟙 _)) (C f)
        (C (𝟙 _ ≫ f)))
    (fun f => by
      rw [Companion.eqToHom_loose_eq_uniqueUpToIso_hom C (Category.comp_id f)]
      simp only [CategoryStruct.comp, LooseBicat.whiskerLeft_def, LooseBicat.rightUnitor_hom,
        Globular.comp_def, Globular.whiskerLeft_def]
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
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.whiskerLeft_def,
        LooseBicat.associator_hom, Globular.comp_def, Globular.whiskerRight_def,
        Globular.whiskerLeft_def]
      exact Conjoint.compIso_assoc_hom (C h.unop) (C g.unop)
        (C f.unop) (C (g ≫ h).unop) (C (f ≫ g).unop)
        (C ((f ≫ g) ≫ h).unop) (C (f ≫ (g ≫ h)).unop))
    (fun f => by
      rw [Conjoint.eqToHom_loose_eq_uniqueUpToIso_hom C
        (congrArg Quiver.Hom.unop (Category.id_comp f))]
      simp only [CategoryStruct.comp, LooseBicat.whiskerRight_def, LooseBicat.leftUnitor_hom,
        Globular.comp_def, Globular.whiskerRight_def]
      exact Conjoint.compIso_comp_id_hom (C f.unop) (C (𝟙 _))
        (C (𝟙 _ ≫ f).unop))
    (fun f => by
      rw [Conjoint.eqToHom_loose_eq_uniqueUpToIso_hom C
        (congrArg Quiver.Hom.unop (Category.comp_id f))]
      simp only [CategoryStruct.comp, LooseBicat.whiskerLeft_def, LooseBicat.rightUnitor_hom,
        Globular.comp_def, Globular.whiskerLeft_def]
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
