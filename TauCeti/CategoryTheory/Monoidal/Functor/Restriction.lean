/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Functor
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

* `CategoryTheory.Functor.LaxMonoidal.ext_of_retractClosure_eq_top`: a lax monoidal structure on a
  functor is determined by its tensor comparisons at the objects `P.obj X`. Here `P` need not be
  monoidal.
* `CategoryTheory.NatTrans.isMonoidal_whiskerLeft_iff_of_map_tensorHom_map_hom_ext`: monoidality can
  be checked after restriction along `P`, if the morphisms from the objects `P.obj X` detect
  equality of morphisms from the tensor products `F.obj Y ⊗ F.obj Z`, and if `G` sends the unit
  comparison and the tensorators of `P` to monomorphisms. When the objects of `D` are finite direct
  sums of objects `P.obj X`, the condition on `F` holds if `F` is additive and the tensor product of
  its target is additive in each variable.
* `CategoryTheory.NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top`: the case where
  every object of `D` is a retract of an object `P.obj X`. Here `G` only has to send the tensorators
  of `P` to monomorphisms.
* `CategoryTheory.NatTrans.isMonoidal_of_retractClosure_eq_top_of_app_comp_eq`: a transformation
  between functors extended along such functors is monoidal when it is induced by a monoidal
  transformation of the original functors, as for the comparisons of derived functors. The second
  extension has to consist of monomorphisms, and its functor has to send the tensorators to
  monomorphisms.
* `CategoryTheory.NatTrans.exists_isMonoidal_map_app_eq`: if functors `F` and `F'` are restrictions
  of `L` and `L'` along functors `Q₁` of the sources and `Q₂` of the targets, and `Q₂` is fully
  faithful with epimorphic tensorators, then a monoidal transformation `L ⟶ L'` restricts to a
  monoidal transformation `F ⟶ F'`.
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

/-- Two lax monoidal structures on `F` coincide when they have the same tensor comparisons at all
pairs of objects in the image of a functor `P` such that every object of `C` is a retract of an
object `P.obj X`, for instance an essentially surjective functor
(`CategoryTheory.Functor.retractClosure_essImage_eq_top`). The unit comparisons then agree as well,
just as the unit of a monoid is determined by its multiplication. -/
theorem CategoryTheory.Functor.LaxMonoidal.ext_of_retractClosure_eq_top {B : Type*} [Category* B]
    {P : B ⥤ C} (hP : P.essImage.retractClosure = ⊤) {F : C ⥤ D} {L₁ L₂ : F.LaxMonoidal}
    (hμ : ∀ X Y : B, @μ _ _ _ _ _ _ F L₁ (P.obj X) (P.obj Y) =
      @μ _ _ _ _ _ _ F L₂ (P.obj X) (P.obj Y)) :
    L₁ = L₂ := by
  have hμ' (M N : C) : @μ _ _ _ _ _ _ F L₁ M N = @μ _ _ _ _ _ _ F L₂ M N := by
    obtain ⟨X, ⟨r⟩⟩ := P.prop_retractClosure_essImage_iff.1 (hP.ge M trivial)
    obtain ⟨Y, ⟨s⟩⟩ := P.prop_retractClosure_essImage_iff.1 (hP.ge N trivial)
    have : IsSplitEpi (F.map r.r ⊗ₘ F.map s.r) :=
      .mk' ⟨F.map r.i ⊗ₘ F.map s.i, by simp [← F.map_comp]⟩
    rw [← cancel_epi (F.map r.r ⊗ₘ F.map s.r)]
    exact (@μ_natural _ _ _ _ _ _ F L₁ _ _ _ _ r.r s.r).trans
      ((congrArg (· ≫ _) (hμ X Y)).trans (@μ_natural _ _ _ _ _ _ F L₂ _ _ _ _ r.r s.r).symm)
  exact LaxMonoidal.ext (ε_eq_of_μ_eq (hμ' (𝟙_ C) (𝟙_ C))) (funext₂ hμ')

/-- Let `P : C ⥤ D` be a lax monoidal functor, let `F` and `G` be lax monoidal functors on `D`, and
suppose that `G` sends the unit comparison and the tensorators of `P` to monomorphisms, for instance
because `P` is strong monoidal. Suppose that a morphism from `F.obj Y ⊗ F.obj Z` is determined by
its composites with the morphisms `F.map a ⊗ₘ F.map b`, for `a : P.obj A ⟶ Y` and `b : P.obj B ⟶ Z`.
Then a natural transformation `τ : F ⟶ G` is monoidal exactly when its restriction along `P` is
monoidal. -/
theorem CategoryTheory.NatTrans.isMonoidal_whiskerLeft_iff_of_map_tensorHom_map_hom_ext {P : C ⥤ D}
    [P.LaxMonoidal] {F G : D ⥤ E} [F.LaxMonoidal] [G.LaxMonoidal] [Mono (G.map (ε P))]
    [∀ A B, Mono (G.map (μ P A B))]
    (hF : ∀ (Y Z : D) (f g : F.obj Y ⊗ F.obj Z ⟶ G.obj (Y ⊗ Z)),
      (∀ (A B : C) (a : P.obj A ⟶ Y) (b : P.obj B ⟶ Z),
        (F.map a ⊗ₘ F.map b) ≫ f = (F.map a ⊗ₘ F.map b) ≫ g) → f = g) (τ : F ⟶ G) :
    NatTrans.IsMonoidal (whiskerLeft P τ) ↔ NatTrans.IsMonoidal τ := by
  refine ⟨fun _ ↦ ⟨?_, fun Y Z ↦ hF Y Z _ _ fun A B a b ↦ ?_⟩, fun _ ↦ inferInstance⟩
  · have h := NatTrans.IsMonoidal.unit (τ := whiskerLeft P τ)
    simp only [comp_ε, whiskerLeft_app, Category.assoc] at h
    rw [τ.naturality, ← Category.assoc] at h
    exact (cancel_mono _).mp h
  · have h' := NatTrans.IsMonoidal.tensor (τ := whiskerLeft P τ) A B
    simp only [comp_μ, whiskerLeft_app, Category.assoc] at h'
    rw [τ.naturality, ← Category.assoc, ← Category.assoc] at h'
    have h : μ F (P.obj A) (P.obj B) ≫ τ.app _ = (τ.app _ ⊗ₘ τ.app _) ≫ μ G _ _ :=
      (cancel_mono _).mp h'
    calc
      _ = (μ F (P.obj A) (P.obj B) ≫ τ.app _) ≫ G.map (a ⊗ₘ b) := by
        simp only [μ_natural_assoc, τ.naturality, Category.assoc]
      _ = ((τ.app (P.obj A) ⊗ₘ τ.app (P.obj B)) ≫ μ G _ _) ≫ G.map (a ⊗ₘ b) := by rw [h]
      _ = _ := by
        simp only [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, τ.naturality]

/-- Let `P` be a lax monoidal functor such that every object of `D` is a retract of an object
`P.obj X`, and let `F` and `G` be lax monoidal functors on `D`. If `G` sends the tensorators of `P`
to monomorphisms, for instance if `P` is strong monoidal, a natural transformation `τ : F ⟶ G` is
monoidal exactly when its restriction along `P` is monoidal. -/
theorem CategoryTheory.NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top {P : C ⥤ D}
    [P.LaxMonoidal] (hP : P.essImage.retractClosure = ⊤) {F G : D ⥤ E} [F.LaxMonoidal]
    [G.LaxMonoidal] [∀ A B, Mono (G.map (μ P A B))] (τ : F ⟶ G) :
    NatTrans.IsMonoidal (whiskerLeft P τ) ↔ NatTrans.IsMonoidal τ := by
  obtain ⟨X, ⟨r⟩⟩ := P.prop_retractClosure_essImage_iff.1 (hP.ge (𝟙_ D) trivial)
  have := isSplitMono_ε_of_retract P r
  refine isMonoidal_whiskerLeft_iff_of_map_tensorHom_map_hom_ext (fun Y Z f g h ↦ ?_) τ
  obtain ⟨A, ⟨r⟩⟩ := P.prop_retractClosure_essImage_iff.1 (hP.ge Y trivial)
  obtain ⟨B, ⟨s⟩⟩ := P.prop_retractClosure_essImage_iff.1 (hP.ge Z trivial)
  -- The retractions give a split epimorphism onto the tensor product.
  have : IsSplitEpi (F.map r.r ⊗ₘ F.map s.r) :=
    .mk' ⟨F.map r.i ⊗ₘ F.map s.i, by simp [← F.map_comp]⟩
  exact (cancel_epi _).1 (h A B r.r s.r)

/-- Let `Q₁` be a lax monoidal functor such that every object of `D₁` is a retract of an object
`Q₁.obj X`. Suppose that the lax monoidal functors `L` and `L'` on `D₁` extend `F` and `F'` along
`Q₁` and `Q₂`, by monoidal natural transformations `h` and `h'`, where the components of `h'` are
monomorphisms, and that `L'` sends the tensorators of `Q₁` to monomorphisms, for instance because
`Q₁` is strong monoidal. If `τ : L ⟶ L'` restricts to the transformation induced by a monoidal
`c : F ⟶ F'`, then `τ` is monoidal. -/
theorem CategoryTheory.NatTrans.isMonoidal_of_retractClosure_eq_top_of_app_comp_eq
    {A₁ A₂ D₁ D₂ : Type*} [Category* A₁] [Category* A₂] [Category* D₁] [Category* D₂]
    [MonoidalCategory A₁] [MonoidalCategory A₂] [MonoidalCategory D₁] [MonoidalCategory D₂]
    {Q₁ : A₁ ⥤ D₁} {Q₂ : A₂ ⥤ D₂} [Q₁.LaxMonoidal] [Q₂.LaxMonoidal]
    (hQ₁ : Q₁.essImage.retractClosure = ⊤) {L L' : D₁ ⥤ D₂} [L.LaxMonoidal] [L'.LaxMonoidal]
    [∀ A B, Mono (L'.map (μ Q₁ A B))] {F F' : A₁ ⥤ A₂} [F.LaxMonoidal] [F'.LaxMonoidal]
    (h : Q₁ ⋙ L ⟶ F ⋙ Q₂) [NatTrans.IsMonoidal h]
    (h' : Q₁ ⋙ L' ⟶ F' ⋙ Q₂) [NatTrans.IsMonoidal h'] [∀ X, Mono (h'.app X)]
    (c : F ⟶ F') [NatTrans.IsMonoidal c] (τ : L ⟶ L')
    (hτ : ∀ X, τ.app (Q₁.obj X) ≫ h'.app X = h.app X ≫ Q₂.map (c.app X)) :
    NatTrans.IsMonoidal τ := by
  refine (NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top hQ₁ τ).1 ?_
  have e : whiskerLeft Q₁ τ ≫ h' = h ≫ whiskerRight c Q₂ := by
    ext X
    simpa using hτ X
  have : NatTrans.IsMonoidal (whiskerLeft Q₁ τ ≫ h') := e ▸ inferInstance
  refine ⟨?_, fun X Y ↦ ?_⟩
  · rw [← cancel_mono (h'.app _), Category.assoc, ← NatTrans.comp_app, NatTrans.IsMonoidal.unit,
      NatTrans.IsMonoidal.unit]
  · rw [← cancel_mono (h'.app _), Category.assoc, ← NatTrans.comp_app, NatTrans.IsMonoidal.tensor,
      Category.assoc, NatTrans.IsMonoidal.tensor, NatTrans.comp_app, NatTrans.comp_app,
      tensorHom_comp_tensorHom_assoc]

/-- Let `Q₂` be a fully faithful lax monoidal functor, and suppose that the lax monoidal functors
`F` and `F'` are restrictions of `L` and `L'` along `Q₁` and `Q₂`, by monoidal natural
transformations `h` and `h'`. If the tensorators of `Q₂` at the values of `F` are epimorphisms, for
instance because `Q₂` is strong monoidal, then a monoidal `τ : L ⟶ L'` restricts to a monoidal
`c : F ⟶ F'`. -/
theorem CategoryTheory.NatTrans.exists_isMonoidal_map_app_eq
    {A₁ A₂ D₁ D₂ : Type*} [Category* A₁] [Category* A₂] [Category* D₁] [Category* D₂]
    [MonoidalCategory A₁] [MonoidalCategory A₂] [MonoidalCategory D₁] [MonoidalCategory D₂]
    {Q₁ : A₁ ⥤ D₁} {Q₂ : A₂ ⥤ D₂} [Q₁.LaxMonoidal] [Q₂.LaxMonoidal]
    [Q₂.Full] [Q₂.Faithful]
    {L L' : D₁ ⥤ D₂} [L.LaxMonoidal] [L'.LaxMonoidal]
    {F F' : A₁ ⥤ A₂} [F.LaxMonoidal] [F'.LaxMonoidal]
    [∀ X Y, Epi (μ Q₂ (F.obj X) (F.obj Y))]
    (h : F ⋙ Q₂ ⟶ Q₁ ⋙ L) [NatTrans.IsMonoidal h] (h' : Q₁ ⋙ L' ⟶ F' ⋙ Q₂)
    [NatTrans.IsMonoidal h'] (τ : L ⟶ L') [NatTrans.IsMonoidal τ] :
    ∃ c : F ⟶ F', NatTrans.IsMonoidal c ∧
      ∀ X, Q₂.map (c.app X) = h.app X ≫ τ.app (Q₁.obj X) ≫ h'.app X := by
  obtain ⟨c, hc⟩ :=
    ((FullyFaithful.ofFullyFaithful Q₂).whiskeringRight A₁).map_surjective
      (h ≫ whiskerLeft Q₁ τ ≫ h')
  rw [whiskeringRight_obj_map] at hc
  have : NatTrans.IsMonoidal (whiskerRight c Q₂) := by
    rw [hc]
    infer_instance
  exact ⟨c, .of_whiskerRight c Q₂, fun X ↦ by simpa using NatTrans.congr_app hc X⟩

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
