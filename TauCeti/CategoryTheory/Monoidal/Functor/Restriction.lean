/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Functor
-- The proofs on `Functor.precomposeLaxMonoidal` use that it acts on underlying functors and natural
-- transformations by whiskering. Its file states this only as heterogeneous equalities.
import all TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Retract.Whiskering

/-!
# Restriction of monoidal functors along a full monoidal functor

Let `P : C ⥤ D` be a lax monoidal functor such that every object of `D` is a retract of an object
`P.obj X`. Restriction along `P` is then faithful on lax monoidal functors and monoidal natural
transformations. A natural transformation `τ : F ⟶ G` between lax monoidal functors on `D` is
monoidal exactly when its restriction along `P` is, provided that `G` sends the tensorators of `P`
to monomorphisms. If the tensorators of `P` are split monomorphisms, this holds for every `G`. If in
addition `P` is full, restriction along `P` is fully faithful on lax monoidal functors. A strong
monoidal functor `P` has invertible tensorators, so the results apply to strong monoidal functors.

Two known cases are the monoidal quotient functor
(`CategoryTheory.Quotient.fullyFaithfulMonoidalWhiskeringLeft`), which is full and surjective on
objects, and the embedding into the idempotent completion. No additivity is needed.

## Main declarations

* `CategoryTheory.NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top`: monoidality can be
  checked after restriction along `P`.
* `CategoryTheory.NatTrans.isMonoidal_of_app_eq` and
  `CategoryTheory.NatTrans.isMonoidal_of_app_comp_eq`: comparisons of functors extended along
  such functors with an identity functor or with a composite are monoidal when they are induced by
  monoidal transformations of the original functors, as for the comparisons of derived functors.
* `CategoryTheory.Functor.faithful_precomposeLaxMonoidal_of_retractClosure_eq_top` and
  `CategoryTheory.Functor.full_precomposeLaxMonoidal_of_retractClosure_eq_top`: restriction of lax
  monoidal functors along `P` is faithful, and it is full when `P` is full and its tensorators are
  split monomorphisms.
* `TauCeti.MonoidalFunctor.faithful_whiskeringLeft_of_retractClosure_eq_top` and
  `TauCeti.MonoidalFunctor.full_whiskeringLeft_of_retractClosure_eq_top`: the same two statements
  for restriction of strong monoidal functors along a strong monoidal functor.
-/

public section

open CategoryTheory MonoidalCategory CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E]

/-- Let `P` be a lax monoidal functor such that every object of `D` is a retract of an object
`P.obj X`, and let `F` and `G` be lax monoidal functors on `D`. If `G` sends the tensorators of `P`
to monomorphisms, for instance if `P` is strong monoidal, a natural transformation `τ : F ⟶ G` is
monoidal exactly when its restriction along `P` is monoidal. -/
theorem CategoryTheory.NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top {P : C ⥤ D}
    [P.LaxMonoidal] (hP : P.essImage.retractClosure = ⊤) {F G : D ⥤ E} [F.LaxMonoidal]
    [G.LaxMonoidal] [∀ A B, Mono (G.map (μ P A B))] (τ : F ⟶ G) :
    NatTrans.IsMonoidal (whiskerLeft P τ) ↔ NatTrans.IsMonoidal τ := by
  refine ⟨fun _ ↦ ⟨?_, fun Y Z ↦ ?_⟩, fun _ ↦ inferInstance⟩
  · obtain ⟨X, ⟨r⟩⟩ := P.prop_retractClosure_essImage_iff.1 (hP.ge (𝟙_ D) trivial)
    have := isSplitMono_ε_of_retract P r
    have h := NatTrans.IsMonoidal.unit (τ := whiskerLeft P τ)
    simp only [comp_ε, whiskerLeft_app, Category.assoc] at h
    rw [τ.naturality, ← Category.assoc] at h
    exact (cancel_mono _).mp h
  · obtain ⟨A, ⟨r⟩⟩ := P.prop_retractClosure_essImage_iff.1 (hP.ge Y trivial)
    obtain ⟨B, ⟨s⟩⟩ := P.prop_retractClosure_essImage_iff.1 (hP.ge Z trivial)
    have h' := NatTrans.IsMonoidal.tensor (τ := whiskerLeft P τ) A B
    simp only [comp_μ, whiskerLeft_app, Category.assoc] at h'
    rw [τ.naturality, ← Category.assoc, ← Category.assoc] at h'
    have h : μ F (P.obj A) (P.obj B) ≫ τ.app _ = (τ.app _ ⊗ₘ τ.app _) ≫ μ G _ _ :=
      (cancel_mono _).mp h'
    -- The retractions give a split epimorphism onto the tensor product.
    have : IsSplitEpi (F.map r.r ⊗ₘ F.map s.r) :=
      .mk' ⟨F.map r.i ⊗ₘ F.map s.i, by simp [← F.map_comp]⟩
    rw [← cancel_epi (F.map r.r ⊗ₘ F.map s.r)]
    calc
      _ = (μ F (P.obj A) (P.obj B) ≫ τ.app _) ≫ G.map (r.r ⊗ₘ s.r) := by
        simp only [μ_natural_assoc, τ.naturality, Category.assoc]
      _ = ((τ.app (P.obj A) ⊗ₘ τ.app (P.obj B)) ≫ μ G _ _) ≫ G.map (r.r ⊗ₘ s.r) := by rw [h]
      _ = _ := by
        simp only [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, τ.naturality]

/-- Let `Q` be a strong monoidal functor such that every object of `D` is a retract of an object
`Q.obj X`, and suppose that `L : D ⥤ D` extends `F : A ⥤ A` along `Q`, by a monoidal natural
transformation `h`. If `τ : L ⟶ 𝟭 D` restricts to the transformation induced by a monoidal
`c : F ⟶ 𝟭 A`, then `τ` is monoidal. -/
theorem CategoryTheory.NatTrans.isMonoidal_of_app_eq {A D : Type*} [Category* A] [Category* D]
    [MonoidalCategory A] [MonoidalCategory D] {Q : A ⥤ D} [Q.Monoidal]
    (hQ : Q.essImage.retractClosure = ⊤) {L : D ⥤ D} [L.LaxMonoidal] {F : A ⥤ A} [F.LaxMonoidal]
    (h : Q ⋙ L ⟶ F ⋙ Q) [NatTrans.IsMonoidal h] (c : F ⟶ 𝟭 A) [NatTrans.IsMonoidal c]
    (τ : L ⟶ 𝟭 D) (hτ : ∀ X, τ.app (Q.obj X) = h.app X ≫ Q.map (c.app X)) :
    NatTrans.IsMonoidal τ := by
  refine (NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top hQ τ).1 ?_
  have : whiskerLeft Q τ = h ≫ whiskerRight c Q ≫ Q.leftUnitor.hom ≫ Q.rightUnitor.inv := by
    ext X
    simp [hτ]
  rw [this]
  infer_instance

/-- Suppose that the lax monoidal functors `L₁`, `L₂` and `L` extend `F₁`, `F₂` and `F` along
`Q₁`, `Q₂` and `Q₃`, by monoidal natural transformations `h₁`, `h₂` and `h`, and that `Q₁` is strong
monoidal and every object of `D₁` is a retract of an object `Q₁.obj X`. If `τ : L ⟶ L₁ ⋙ L₂`
restricts to the transformation induced by a monoidal `c : F ⟶ F₁ ⋙ F₂`, then `τ` is monoidal. -/
theorem CategoryTheory.NatTrans.isMonoidal_of_app_comp_eq {A₁ A₂ A₃ D₁ D₂ D₃ : Type*}
    [Category* A₁] [Category* A₂] [Category* A₃] [Category* D₁] [Category* D₂] [Category* D₃]
    [MonoidalCategory A₁] [MonoidalCategory A₂] [MonoidalCategory A₃]
    [MonoidalCategory D₁] [MonoidalCategory D₂] [MonoidalCategory D₃]
    {Q₁ : A₁ ⥤ D₁} {Q₂ : A₂ ⥤ D₂} {Q₃ : A₃ ⥤ D₃} [Q₁.Monoidal] [Q₂.LaxMonoidal] [Q₃.LaxMonoidal]
    (hQ₁ : Q₁.essImage.retractClosure = ⊤)
    {L₁ : D₁ ⥤ D₂} {L₂ : D₂ ⥤ D₃} {L : D₁ ⥤ D₃} [L₁.LaxMonoidal] [L₂.LaxMonoidal] [L.LaxMonoidal]
    {F₁ : A₁ ⥤ A₂} {F₂ : A₂ ⥤ A₃} {F : A₁ ⥤ A₃} [F₁.LaxMonoidal] [F₂.LaxMonoidal] [F.LaxMonoidal]
    (h₁ : Q₁ ⋙ L₁ ≅ F₁ ⋙ Q₂) [NatTrans.IsMonoidal h₁.hom]
    (h₂ : Q₂ ⋙ L₂ ≅ F₂ ⋙ Q₃) [NatTrans.IsMonoidal h₂.hom]
    (h : Q₁ ⋙ L ⟶ F ⋙ Q₃) [NatTrans.IsMonoidal h]
    (c : F ⟶ F₁ ⋙ F₂) [NatTrans.IsMonoidal c] (τ : L ⟶ L₁ ⋙ L₂)
    (hτ : ∀ X, τ.app (Q₁.obj X) ≫ L₂.map (h₁.hom.app X) ≫ h₂.hom.app (F₁.obj X) =
      h.app X ≫ Q₃.map (c.app X)) :
    NatTrans.IsMonoidal τ := by
  refine (NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top hQ₁ τ).1 ?_
  have : whiskerLeft Q₁ τ = h ≫ whiskerRight c Q₃ ≫ (associator F₁ F₂ Q₃).hom ≫
      whiskerLeft F₁ h₂.inv ≫ (associator F₁ Q₂ L₂).inv ≫ whiskerRight h₁.inv L₂ ≫
        (associator Q₁ L₁ L₂).hom := by
    ext X
    simp [← reassoc_of% hτ, ← Functor.map_comp]
  rw [this]
  infer_instance

namespace CategoryTheory.Functor

variable (E) {P : C ⥤ D}

/-- If `P` is lax monoidal and every object of `D` is a retract of an object `P.obj X`, a monoidal
natural transformation between lax monoidal functors on `D` is determined by its restriction along
`P`. -/
theorem faithful_precomposeLaxMonoidal_of_retractClosure_eq_top [P.LaxMonoidal]
    (hP : P.essImage.retractClosure = ⊤) : (P.precomposeLaxMonoidal (E := E)).Faithful where
  map_injective h :=
    have := faithful_whiskeringLeft_obj_of_retractClosure_eq_top E hP
    LaxMonoidalFunctor.hom_ext <| ((whiskeringLeft C D E).obj P).map_injective <|
      congrArg LaxMonoidalFunctor.Hom.hom h

/-- Let `P` be a full lax monoidal functor whose tensorators are split monomorphisms, for instance a
full strong monoidal functor. If every object of `D` is a retract of an object `P.obj X`, every
monoidal natural transformation between restrictions of lax monoidal functors along `P` is the
restriction of a monoidal natural transformation. -/
theorem full_precomposeLaxMonoidal_of_retractClosure_eq_top [P.LaxMonoidal] [P.Full]
    [∀ A B, IsSplitMono (μ P A B)] (hP : P.essImage.retractClosure = ⊤) :
    (P.precomposeLaxMonoidal (E := E)).Full where
  map_surjective {F G} α := by
    have := full_whiskeringLeft_obj_of_retractClosure_eq_top E hP
    obtain ⟨τ, h⟩ := ((whiskeringLeft C D E).obj P).map_surjective
      (X := F.toFunctor) (Y := G.toFunctor) α.hom
    have hα : NatTrans.IsMonoidal (F₁ := P ⋙ F.toFunctor) (F₂ := P ⋙ G.toFunctor) α.hom :=
      α.isMonoidal
    have : NatTrans.IsMonoidal τ :=
      (NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top hP τ).1 (by rwa [← h] at hα)
    exact ⟨⟨τ, this⟩, LaxMonoidalFunctor.hom_ext h⟩

end CategoryTheory.Functor

namespace TauCeti.MonoidalFunctor

/-- Restriction of strong monoidal functors along `P`, followed by the forgetful functor to lax
monoidal functors, is restriction of the underlying lax monoidal functors. -/
@[simp]
theorem whiskeringLeft_comp_forget (P : MonoidalFunctor C D) (E : Type*) [Category* E]
    [MonoidalCategory E] :
    whiskeringLeft P E ⋙ forget C E = forget D E ⋙ P.toFunctor.precomposeLaxMonoidal :=
  (rfl)

variable {P : MonoidalFunctor C D} (E)

/-- If every object of `D` is a retract of an object `P.obj X`, a monoidal natural transformation
between strong monoidal functors on `D` is determined by its restriction along the strong monoidal
functor `P`. -/
theorem faithful_whiskeringLeft_of_retractClosure_eq_top
    (hP : P.toFunctor.essImage.retractClosure = ⊤) : (whiskeringLeft P E).Faithful :=
  have := faithful_precomposeLaxMonoidal_of_retractClosure_eq_top E hP
  .of_comp_eq (whiskeringLeft_comp_forget P E)

/-- If the strong monoidal functor `P` is full and every object of `D` is a retract of an object
`P.obj X`, every monoidal natural transformation between restrictions of strong monoidal functors
along `P` is the restriction of a monoidal natural transformation. -/
theorem full_whiskeringLeft_of_retractClosure_eq_top [P.toFunctor.Full]
    (hP : P.toFunctor.essImage.retractClosure = ⊤) : (whiskeringLeft P E).Full :=
  have := full_precomposeLaxMonoidal_of_retractClosure_eq_top E hP
  .of_comp_faithful_iso (eqToIso (whiskeringLeft_comp_forget P E))

end TauCeti.MonoidalFunctor
