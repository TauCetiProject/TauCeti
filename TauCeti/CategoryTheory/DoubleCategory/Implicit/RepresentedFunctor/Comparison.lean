/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.GeneratorFunctor
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.InducedCategory

/-!
# Naturality of recursive representation

For a representation-preserving implicit double functor, reducing a path and then
mapping its generator agrees naturally with mapping the path and then reducing it.
The comparison components are equality isomorphisms supplied by preservation of
representing generators. The comparison respects identity and composition of double
functors, without assuming strictness of the generator bicategories.

Transposition supplies the same construction for vertical paths.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

namespace ImplicitDoubleFunctor.PreservesHorizontalRepresentation

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {V₃ : Quiver.{v₃} O₃}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {D₃ : ImplicitDoubleCategory.{s₃} O₃ H₃ V₃}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
private theorem repFunctorComparison_naturality {a b : O₁}
    {p q : D₁.HorizontalGlobular a b} (α : p ⟶ q) :
    (F.horizontalGeneratorFunctor a b).map ((R₁.repFunctor a b).map α) ≫
        eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b)) (hF.map_rep q.edge) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b)) (hF.map_rep p.edge) ≫
        (R₂.repFunctor (F.obj a) (F.obj b)).map
          ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α) := by
  rcases p with ⟨p⟩
  rcases q with ⟨q⟩
  have hq_hom := congrArg Iso.hom (hF.map_repIso q)
  simp only [Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom] at hq_hom
  have hp : F.hMap (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep p)) =
      @Quiver.Hom.toPath O₂ H₂ _ _ (R₂.rep (F.hMap p)) :=
    (F.hMap_toPath (R₁.rep p)).trans (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p))
  have hq : F.hMap (@Quiver.Hom.toPath O₁ H₁ _ _ (R₁.rep q)) =
      @Quiver.Hom.toPath O₂ H₂ _ _ (R₂.rep (F.hMap q)) :=
    (F.hMap_toPath (R₁.rep q)).trans (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q))
  have hmap :
      (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map
          ((R₁.repIso p).inv ≫ α ≫ (R₁.repIso q).hom) =
        eqToHom (congrArg HorizontalGlobular.mk hp) ≫
          ((R₂.repFunctor (F.obj a) (F.obj b)).map
            ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α)).hom ≫
          eqToHom (congrArg HorizontalGlobular.mk hq).symm := by
    have hmap₁ :
        (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map
            ((R₁.repIso p).inv ≫ α ≫ (R₁.repIso q).hom) =
          (eqToHom (congrArg HorizontalGlobular.mk hp) ≫ (R₂.repIso (F.hMap p)).inv) ≫
          (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α ≫
          ((R₂.repIso (F.hMap q)).hom ≫ eqToHom (congrArg HorizontalGlobular.mk hq).symm) := by
      rw [Functor.map_comp, Functor.map_comp, hF.map_repIso_inv p, hq_hom]
      -- Both sides agree once `horizontalGlobularFunctor.obj ⟨_⟩` computes to `⟨F.hMap _⟩`.
      rfl
    have hrep :
        ((R₂.repFunctor (F.obj a) (F.obj b)).map
            ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α)).hom =
          (R₂.repIso (F.hMap p)).inv ≫
            (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α ≫
            (R₂.repIso (F.hMap q)).hom :=
      HorizontalRepresentation.repFunctor_map_hom R₂
        ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α)
    refine hmap₁.trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (eqToHom (congrArg HorizontalGlobular.mk hp) ≫ ·) ?_
    refine (congrArg ((R₂.repIso (F.hMap p)).inv ≫ ·) (Category.assoc _ _ _).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hrep.symm)
  have hnat := (F.horizontalGeneratorComparison a b).hom.naturality ((R₁.repFunctor a b).map α)
  simp only [Functor.comp_map, horizontalGeneratorComparison_hom_app,
    inducedFunctor_map, HorizontalRepresentation.repFunctor_map_hom] at hnat
  exact (TauCeti.InducedCategory.comp_eqToHom_eq_eqToHom_comp_iff _ _).mpr
    ((comp_eqToHom_eq_eqToHom_comp_iff _ _ _ _ _ _).mpr (hnat.trans (congrArg _ hmap)))

/-- Mapping representing generators commutes naturally with recursive path reduction.
The components identify the two representing generators by preservation of representation. -/
def repFunctorComparison (a b : O₁) :
    R₁.repFunctor a b ⋙ F.horizontalGeneratorFunctor a b ≅
      F.toStrictDoubleFunctor.horizontalGlobularFunctor a b ⋙
        R₂.repFunctor (F.obj a) (F.obj b) :=
  NatIso.ofComponents (fun p ↦ eqToIso (hF.map_rep p.edge)) (by
    intro p q α
    exact hF.repFunctorComparison_naturality α)

@[simp]
theorem repFunctorComparison_hom_app {a b : O₁} (p : D₁.HorizontalGlobular a b) :
    (hF.repFunctorComparison a b).hom.app p =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b)) (hF.map_rep p.edge) := (rfl)

@[simp]
theorem repFunctorComparison_inv_app {a b : O₁} (p : D₁.HorizontalGlobular a b) :
    (hF.repFunctorComparison a b).inv.app p =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b))
        (hF.map_rep p.edge).symm := (rfl)

/-- At the empty path the natural reduction comparison agrees with preservation of
the chosen identity generator, after mapping the empty path to the empty path. -/
theorem repFunctorComparison_nil (a : O₁) :
    (hF.repFunctorComparison a a).hom.app ⟨@Quiver.Path.nil O₁ H₁ a⟩ ≫
      (R₂.repFunctor (F.obj a) (F.obj a)).map
        (eqToHom (HorizontalGlobular.ext (F.hMap_id a))) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj a)) (hF.map_unit a) := by
  apply eq_of_heq
  let mid : D₂.HorizontalGenerator (F.obj a) (F.obj a) :=
    R₂.rep (F.hMap (@Quiver.Path.nil O₁ H₁ a))
  let tgt : D₂.HorizontalGenerator (F.obj a) (F.obj a) := R₂.unit (F.obj a)
  have h₁ : (hF.repFunctorComparison a a).hom.app ⟨@Quiver.Path.nil O₁ H₁ a⟩ ≍ 𝟙 mid := by
    have ha := hF.repFunctorComparison_hom_app ⟨@Quiver.Path.nil O₁ H₁ a⟩
    have hb := eqToHom_comp_heq (𝟙 mid) (hF.map_rep (@Quiver.Path.nil O₁ H₁ a))
    rw [Category.comp_id] at hb
    exact (heq_of_eq ha).trans (by exact hb)
  have h₂ : (R₂.repFunctor (F.obj a) (F.obj a)).map
        (eqToHom (HorizontalGlobular.ext (F.hMap_id a))) ≍ 𝟙 mid := by
    have hb : eqToHom (congrArg (R₂.repFunctor (F.obj a) (F.obj a)).obj
        (HorizontalGlobular.ext (F.hMap_id a))) ≍ 𝟙 mid := by
      have hc : eqToHom (congrArg (R₂.repFunctor (F.obj a) (F.obj a)).obj
          (HorizontalGlobular.ext (F.hMap_id a))) ≍
          𝟙 ((R₂.repFunctor (F.obj a) (F.obj a)).obj
            ⟨F.hMap (edgeId (pathCategory O₁ H₁) a)⟩) := by
        simpa only [Category.id_comp] using
          comp_eqToHom_heq (𝟙 ((R₂.repFunctor (F.obj a) (F.obj a)).obj
            ⟨F.hMap (edgeId (pathCategory O₁ H₁) a)⟩))
            (congrArg (R₂.repFunctor (F.obj a) (F.obj a)).obj
              (HorizontalGlobular.ext (F.hMap_id a)))
      exact hc.trans (congr_arg_heq (fun x : D₂.HorizontalGenerator (F.obj a) (F.obj a) ↦ 𝟙 x)
        (R₂.repFunctor_obj ⟨F.hMap (edgeId (pathCategory O₁ H₁) a)⟩))
    simpa only [← eqToHom_map (R₂.repFunctor (F.obj a) (F.obj a))
      (HorizontalGlobular.ext (F.hMap_id a))] using hb
  have hmid : mid = tgt := by
    change R₂.rep (F.hMap (edgeId (pathCategory O₁ H₁) a)) = R₂.unit (F.obj a)
    rw [F.hMap_id]
    exact R₂.rep_nil (F.obj a)
  have h₃ : 𝟙 tgt ≍ eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj a)) (hF.map_unit a) := by
    simpa only [Category.comp_id] using (eqToHom_comp_heq (𝟙 tgt) (hF.map_unit a)).symm
  refine ((heq_comp ?_ ?_ ?_ h₁ h₂).trans (heq_of_eq (Category.id_comp (𝟙 mid)))).trans
    ((congr_arg_heq (fun x : D₂.HorizontalGenerator (F.obj a) (F.obj a) ↦ 𝟙 x) hmid).trans h₃)
  · simp only [Functor.comp_obj, HorizontalRepresentation.repFunctor_obj,
      horizontalGeneratorFunctor_obj, hF.map_rep, mid]
  · simp only [Functor.comp_obj, HorizontalRepresentation.repFunctor_obj]
    rfl
  · simp only [HorizontalRepresentation.repFunctor_obj]
    exact (R₂.rep_nil (F.obj a)).trans hmid.symm

/-- For an identity double functor the reduction comparison is the equality
isomorphism between the two identity composites. -/
@[simp]
theorem id_repFunctorComparison (R : D₁.HorizontalRepresentation) (a b : O₁) :
    (PreservesHorizontalRepresentation.id R).repFunctorComparison a b =
      eqToIso (by
        rw [id_horizontalGeneratorFunctor]
        -- Identity functor composition is definitional.
        rfl) :=
  Iso.ext <| natTrans_eq_of_app_eqToHom
    (fun p ↦ ⟨_, repFunctorComparison_hom_app _ p⟩)
    (fun p ↦ eqToIso_hom_app_eqToHom _ p)

/-- The reduction comparison for a composite double functor is the pasted pair
of comparisons. The outer equality isomorphisms identify the composed hom-functors. -/
theorem comp_repFunctorComparison {G : ImplicitDoubleFunctor D₂ D₃}
    {R₃ : D₃.HorizontalRepresentation} (hG : G.PreservesHorizontalRepresentation R₂ R₃)
    (a b : O₁) :
    (hF.comp hG).repFunctorComparison a b =
      eqToIso (by
        rw [comp_horizontalGeneratorFunctor]
        -- Functor composition is definitionally associative.
        rfl) ≪≫
        Functor.isoWhiskerRight (hF.repFunctorComparison a b)
          (G.horizontalGeneratorFunctor (F.obj a) (F.obj b)) ≪≫
        Functor.isoWhiskerLeft (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b)
          (hG.repFunctorComparison (F.obj a) (F.obj b)) ≪≫
        eqToIso (by
          exact congrArg (fun K ↦ K ⋙ R₃.repFunctor (G.obj (F.obj a)) (G.obj (F.obj b)))
            (StrictDoubleFunctor.comp_horizontalGlobularFunctor F.toStrictDoubleFunctor
              G.toStrictDoubleFunctor a b).symm) :=
  Iso.ext <| natTrans_eq_of_app_eqToHom
    (fun p ↦ ⟨_, (hF.comp hG).repFunctorComparison_hom_app p⟩)
    (fun p ↦ natTrans_comp_app_eqToHom (eqToIso_hom_app_eqToHom _ p)
      (natTrans_comp_app_eqToHom
        (whiskerRight_app_eqToHom ⟨_, hF.repFunctorComparison_hom_app p⟩)
        (natTrans_comp_app_eqToHom
          (whiskerLeft_app_eqToHom ⟨_, hG.repFunctorComparison_hom_app _⟩)
          (eqToIso_hom_app_eqToHom _ p))))

end ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace RepresentedImplicitDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {V₃ : Quiver.{v₃} O₃}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {D₃ : ImplicitDoubleCategory.{s₃} O₃ H₃ V₃}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation} {R₃ : D₃.Representation}

/-- Reduction of horizontal paths commutes naturally with a represented double functor. -/
def horizontalRepFunctorComparison (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    (a b : O₁) :
    R₁.horizontal.repFunctor a b ⋙ F.toImplicitDoubleFunctor.horizontalGeneratorFunctor a b ≅
      F.toStrictDoubleFunctor.horizontalGlobularFunctor a b ⋙
        R₂.horizontal.repFunctor (F.obj a) (F.obj b) :=
  F.horizontal.repFunctorComparison a b

@[simp]
theorem horizontalRepFunctorComparison_hom_app (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b : O₁} (p : D₁.HorizontalGlobular a b) :
    (F.horizontalRepFunctorComparison a b).hom.app p =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b))
        (F.hGenerator_rep p.edge) := (rfl)

@[simp]
theorem horizontalRepFunctorComparison_inv_app (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b : O₁} (p : D₁.HorizontalGlobular a b) :
    (F.horizontalRepFunctorComparison a b).inv.app p =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b))
        (F.hGenerator_rep p.edge).symm := (rfl)

/-- For the identity represented double functor, the horizontal reduction comparison is the
equality isomorphism between the two identity composites. -/
@[simp]
theorem id_horizontalRepFunctorComparison (a b : O₁) :
    (id R₁).horizontalRepFunctorComparison a b =
      eqToIso (by
        simp [id_toImplicitDoubleFunctor, ImplicitDoubleFunctor.id_horizontalGeneratorFunctor,
          ImplicitDoubleFunctor.id_toStrictDoubleFunctor,
          StrictDoubleFunctor.id_horizontalGlobularFunctor]
        rfl) :=
  ImplicitDoubleFunctor.PreservesHorizontalRepresentation.id_repFunctorComparison
    R₁.horizontal a b

/-- The horizontal reduction comparison for a composite represented double functor is the
pasted pair of comparisons, flanked by the hom-functor composition equalities. -/
theorem comp_horizontalRepFunctorComparison (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    (G : RepresentedImplicitDoubleFunctor R₂ R₃) (a b : O₁) :
    (F.comp G).horizontalRepFunctorComparison a b =
      eqToIso (by
        simp [ImplicitDoubleFunctor.comp_horizontalGeneratorFunctor]
        rfl) ≪≫
        Functor.isoWhiskerRight (F.horizontalRepFunctorComparison a b)
          (G.toImplicitDoubleFunctor.horizontalGeneratorFunctor (F.obj a) (F.obj b)) ≪≫
        Functor.isoWhiskerLeft (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b)
          (G.horizontalRepFunctorComparison (F.obj a) (F.obj b)) ≪≫
        eqToIso (by
          exact congrArg
            (fun K ↦ K ⋙ R₃.horizontal.repFunctor (G.obj (F.obj a)) (G.obj (F.obj b)))
            (StrictDoubleFunctor.comp_horizontalGlobularFunctor F.toStrictDoubleFunctor
              G.toStrictDoubleFunctor a b).symm) :=
  F.horizontal.comp_repFunctorComparison G.horizontal a b

/-- Reduction of vertical paths commutes naturally with a represented double functor,
constructed by applying the horizontal comparison to the transpose, with vertical globular
cells read left to right. -/
def verticalRepFunctorComparison (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    (a b : O₁) :
    R₁.vertical.repFunctor a b ⋙ F.toImplicitDoubleFunctor.verticalGeneratorFunctor a b ≅
      F.toStrictDoubleFunctor.verticalGlobularFunctor a b ⋙
        R₂.vertical.repFunctor (F.obj a) (F.obj b) :=
  F.vertical.repFunctorComparison a b

@[simp]
theorem verticalRepFunctorComparison_hom_app (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b : O₁} (p : D₁.VerticalGlobular a b) :
    (F.verticalRepFunctorComparison a b).hom.app p =
      eqToHom (C := D₂.transpose.HorizontalGenerator (F.obj a) (F.obj b))
        (F.vGenerator_rep p.edge) := (rfl)

@[simp]
theorem verticalRepFunctorComparison_inv_app (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    {a b : O₁} (p : D₁.VerticalGlobular a b) :
    (F.verticalRepFunctorComparison a b).inv.app p =
      eqToHom (C := D₂.transpose.HorizontalGenerator (F.obj a) (F.obj b))
        (F.vGenerator_rep p.edge).symm := (rfl)

/-- For the identity represented double functor, the vertical reduction comparison is the
equality isomorphism between the two identity composites. -/
@[simp]
theorem id_verticalRepFunctorComparison (a b : O₁) :
    (id R₁).verticalRepFunctorComparison a b =
      eqToIso (by
        simp [id_toImplicitDoubleFunctor, ImplicitDoubleFunctor.id_verticalGeneratorFunctor,
          ImplicitDoubleFunctor.id_toStrictDoubleFunctor,
          StrictDoubleFunctor.id_verticalGlobularFunctor]
        rfl) :=
  ImplicitDoubleFunctor.PreservesHorizontalRepresentation.id_repFunctorComparison
    R₁.vertical a b

/-- The vertical reduction comparison for a composite represented double functor is the
pasted pair of comparisons, flanked by the vertical hom-functor composition equalities. -/
theorem comp_verticalRepFunctorComparison (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    (G : RepresentedImplicitDoubleFunctor R₂ R₃) (a b : O₁) :
    (F.comp G).verticalRepFunctorComparison a b =
      eqToIso (by
        simp [ImplicitDoubleFunctor.comp_verticalGeneratorFunctor]
        rfl) ≪≫
        Functor.isoWhiskerRight (F.verticalRepFunctorComparison a b)
          (G.toImplicitDoubleFunctor.verticalGeneratorFunctor (F.obj a) (F.obj b)) ≪≫
        Functor.isoWhiskerLeft (F.toStrictDoubleFunctor.verticalGlobularFunctor a b)
          (G.verticalRepFunctorComparison (F.obj a) (F.obj b)) ≪≫
        eqToIso (by
          exact congrArg
            (fun K ↦ K ⋙ R₃.vertical.repFunctor (G.obj (F.obj a)) (G.obj (F.obj b)))
            (StrictDoubleFunctor.comp_verticalGlobularFunctor F.toStrictDoubleFunctor
              G.toStrictDoubleFunctor a b).symm) :=
  Iso.ext <| natTrans_eq_of_app_eqToHom
    (fun p ↦ ⟨_, (F.comp G).verticalRepFunctorComparison_hom_app p⟩)
    (fun p ↦ natTrans_comp_app_eqToHom (eqToIso_hom_app_eqToHom _ p)
      (natTrans_comp_app_eqToHom
        (whiskerRight_app_eqToHom ⟨_, F.verticalRepFunctorComparison_hom_app p⟩)
        (natTrans_comp_app_eqToHom
          (whiskerLeft_app_eqToHom ⟨_, G.verticalRepFunctorComparison_hom_app _⟩)
          (eqToIso_hom_app_eqToHom _ p))))

end RepresentedImplicitDoubleFunctor

end TauCeti
