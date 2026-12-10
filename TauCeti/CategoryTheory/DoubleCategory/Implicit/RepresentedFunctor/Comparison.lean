/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.GeneratorFunctor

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

private theorem induced_comp_eqToHom_of_conj {C D : Type*} [Category D] {G : C → D}
    {x₁ x₂ y₁ y₂ : InducedCategory D G} {x₀ y₀ u v : D}
    {f : x₁ ⟶ y₁} {g : x₂ ⟶ y₂}
    {hx : x₁ = x₂} {hy : y₁ = y₂}
    {a : G x₂ ⟶ u} {b : u ⟶ v} {c : v ⟶ G y₂}
    {ep : G x₁ = x₀} {tp : x₀ = G x₂} {eq : G y₁ = y₀} {tq : G y₂ = y₀}
    (hg : g.hom = a ≫ b ≫ c)
    (h : f.hom ≫ eqToHom eq = eqToHom ep ≫ (eqToHom tp ≫ a) ≫ b ≫ (c ≫ eqToHom tq)) :
    f ≫ eqToHom hy = eqToHom hx ≫ g := by
  apply InducedCategory.hom_ext
  simpa only [InducedCategory.comp_hom, InducedCategory.eqToHom_hom, hg,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using
    congrArg (· ≫ eqToHom tq.symm) h

private theorem natIso_eq_eqToIso_of_eqToHom {C D : Type*} [Category C] [Category D]
    {F₁ F₂ : C ⥤ D} {α : F₁ ≅ F₂} {h : F₁ = F₂}
    (hα : ∀ X, ∃ hX, α.hom.app X = eqToHom hX) :
    α = eqToIso h := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  obtain ⟨_, hαX⟩ := hα X
  simp [hαX]

private theorem natIso_eq_whisker_of_eqToHom {C D E G : Type*}
    [Category C] [Category D] [Category E] [Category G]
    {F₁ F₅ : C ⥤ G} {L : C ⥤ D} {R : C ⥤ E} {M : E ⥤ D} {H : D ⥤ G} {K : E ⥤ G}
    {α : F₁ ≅ F₅} {h₁ : F₁ = L ⋙ H} {e₁ : L ≅ R ⋙ M} {e₂ : M ⋙ H ≅ K} {h₂ : R ⋙ K = F₅}
    (hα : ∀ X, ∃ h, α.hom.app X = eqToHom h)
    (he₁ : ∀ X, ∃ h, e₁.hom.app X = eqToHom h)
    (he₂ : ∀ Y, ∃ h, e₂.hom.app Y = eqToHom h) :
    α = eqToIso h₁ ≪≫ Functor.isoWhiskerRight e₁ H ≪≫
      Functor.isoWhiskerLeft R e₂ ≪≫ eqToIso h₂ := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  obtain ⟨_, hαX⟩ := hα X
  obtain ⟨_, he₁X⟩ := he₁ X
  obtain ⟨_, he₂X⟩ := he₂ (R.obj X)
  simp [hαX, he₁X, he₂X, eqToHom_map]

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
  have hmap :
      (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map
          ((R₁.repIso p).inv ≫ α ≫ (R₁.repIso q).hom) =
        (eqToHom (congrArg HorizontalGlobular.mk ((F.hMap_toPath (R₁.rep p)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep p)))) ≫
          (R₂.repIso (F.hMap p)).inv) ≫
        (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α ≫
        ((R₂.repIso (F.hMap q)).hom ≫
          eqToHom (congrArg HorizontalGlobular.mk ((F.hMap_toPath (R₁.rep q)).trans
            (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_rep q)))).symm) := by
    rw [Functor.map_comp, Functor.map_comp, hF.map_repIso_inv p, hq_hom]
    -- Both sides agree once `horizontalGlobularFunctor.obj ⟨_⟩` computes to `⟨F.hMap _⟩`.
    rfl
  have hnat := (F.horizontalGeneratorComparison a b).hom.naturality ((R₁.repFunctor a b).map α)
  simp only [Functor.comp_map, horizontalGeneratorComparison_hom_app,
    inducedFunctor_map, HorizontalRepresentation.repFunctor_map_hom] at hnat
  exact induced_comp_eqToHom_of_conj
    (HorizontalRepresentation.repFunctor_map_hom R₂
      ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α))
    (hnat.trans (congrArg _ hmap))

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

/-- For an identity double functor the reduction comparison is the equality
isomorphism between the two identity composites. -/
@[simp]
theorem repFunctorComparison_id (R : D₁.HorizontalRepresentation) (a b : O₁) :
    (PreservesHorizontalRepresentation.id R).repFunctorComparison a b =
      eqToIso (by
        rw [id_horizontalGeneratorFunctor]
        -- Identity functor composition is definitional.
        rfl) :=
  natIso_eq_eqToIso_of_eqToHom fun p ↦ ⟨_, repFunctorComparison_hom_app _ p⟩

/-- The reduction comparison for a composite double functor is the pasted pair
of comparisons. The outer equality isomorphisms identify the composed hom-functors. -/
theorem repFunctorComparison_comp {G : ImplicitDoubleFunctor D₂ D₃}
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
  natIso_eq_whisker_of_eqToHom
    (fun p ↦ ⟨_, (hF.comp hG).repFunctorComparison_hom_app p⟩)
    (fun p ↦ ⟨_, hF.repFunctorComparison_hom_app p⟩)
    (fun p ↦ ⟨_, hG.repFunctorComparison_hom_app p⟩)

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
  ImplicitDoubleFunctor.PreservesHorizontalRepresentation.repFunctorComparison_id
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
  F.horizontal.repFunctorComparison_comp G.horizontal a b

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
  natIso_eq_eqToIso_of_eqToHom fun p ↦ ⟨_, verticalRepFunctorComparison_hom_app _ p⟩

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
  natIso_eq_whisker_of_eqToHom
    (fun p ↦ ⟨_, (F.comp G).verticalRepFunctorComparison_hom_app p⟩)
    (fun p ↦ ⟨_, F.verticalRepFunctorComparison_hom_app p⟩)
    (fun p ↦ ⟨_, G.verticalRepFunctorComparison_hom_app p⟩)

end RepresentedImplicitDoubleFunctor

end TauCeti
