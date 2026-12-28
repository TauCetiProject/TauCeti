/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CatCommSq
public import TauCeti.CategoryTheory.Monoidal.Functor
-- The proofs on `Functor.precomposeLaxMonoidal` use that it acts on underlying functors and natural
-- transformations by whiskering. Its file states this only as heterogeneous equalities.
import all TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Retract.Whiskering
import TauCeti.CategoryTheory.Monoidal.Whiskering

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
* `CategoryTheory.NatTrans.isMonoidal_of_app_comp_eq_of_retractClosure_eq_top`: a transformation
  between functors extended along such functors is monoidal when it is induced by a monoidal
  transformation of the original functors, as for the comparisons of derived functors.
* `CategoryTheory.NatTrans.exists_isMonoidal_map_app_eq`: conversely, a monoidal transformation of
  the extended functors restricts to a monoidal transformation of the original functors.
* `CategoryTheory.CatCommSq.isMonoidal_vComp_iso_hom`: squares of lax monoidal functors which
  commute up to monoidal isomorphisms can be pasted.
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

/-- Let `Q₁` be a strong monoidal functor such that every object of `D₁` is a retract of an object
`Q₁.obj X`. Suppose that the lax monoidal functors `L` and `L'` on `D₁` extend `F` and `F'` along
`Q₁` and `Q₂`, by a monoidal natural transformation `h` and a monoidal isomorphism `h'`. If
`τ : L ⟶ L'` restricts to the transformation induced by a monoidal `c : F ⟶ F'`, then `τ` is
monoidal. -/
theorem CategoryTheory.NatTrans.isMonoidal_of_app_comp_eq_of_retractClosure_eq_top
    {A₁ A₂ D₁ D₂ : Type*} [Category* A₁] [Category* A₂] [Category* D₁] [Category* D₂]
    [MonoidalCategory A₁] [MonoidalCategory A₂] [MonoidalCategory D₁] [MonoidalCategory D₂]
    {Q₁ : A₁ ⥤ D₁} {Q₂ : A₂ ⥤ D₂} [Q₁.Monoidal] [Q₂.LaxMonoidal]
    (hQ₁ : Q₁.essImage.retractClosure = ⊤) {L L' : D₁ ⥤ D₂} [L.LaxMonoidal] [L'.LaxMonoidal]
    {F F' : A₁ ⥤ A₂} [F.LaxMonoidal] [F'.LaxMonoidal]
    (h : Q₁ ⋙ L ⟶ F ⋙ Q₂) [NatTrans.IsMonoidal h]
    (h' : Q₁ ⋙ L' ≅ F' ⋙ Q₂) [NatTrans.IsMonoidal h'.hom]
    (c : F ⟶ F') [NatTrans.IsMonoidal c] (τ : L ⟶ L')
    (hτ : ∀ X, τ.app (Q₁.obj X) ≫ h'.hom.app X = h.app X ≫ Q₂.map (c.app X)) :
    NatTrans.IsMonoidal τ := by
  refine (NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top hQ₁ τ).1 ?_
  have : whiskerLeft Q₁ τ = h ≫ whiskerRight c Q₂ ≫ h'.inv := by
    ext X
    simp [← reassoc_of% hτ]
  rw [this]
  infer_instance

/-- Let `Q₂` be a fully faithful strong monoidal functor, and suppose that the lax monoidal functors
`F` and `F'` are restrictions of `L` and `L'` along `Q₁` and `Q₂`, by monoidal natural
transformations `h` and `h'`. Then a monoidal `τ : L ⟶ L'` restricts to a monoidal `c : F ⟶ F'`. -/
theorem CategoryTheory.NatTrans.exists_isMonoidal_map_app_eq
    {A₁ A₂ D₁ D₂ : Type*} [Category* A₁] [Category* A₂] [Category* D₁] [Category* D₂]
    [MonoidalCategory A₁] [MonoidalCategory A₂] [MonoidalCategory D₁] [MonoidalCategory D₂]
    {Q₁ : A₁ ⥤ D₁} {Q₂ : A₂ ⥤ D₂} [Q₁.LaxMonoidal] [Q₂.Monoidal] [Q₂.Full] [Q₂.Faithful]
    {L L' : D₁ ⥤ D₂} [L.LaxMonoidal] [L'.LaxMonoidal]
    {F F' : A₁ ⥤ A₂} [F.LaxMonoidal] [F'.LaxMonoidal]
    (h : F ⋙ Q₂ ⟶ Q₁ ⋙ L) [NatTrans.IsMonoidal h] (h' : Q₁ ⋙ L' ⟶ F' ⋙ Q₂)
    [NatTrans.IsMonoidal h'] (τ : L ⟶ L') [NatTrans.IsMonoidal τ] :
    ∃ c : F ⟶ F', NatTrans.IsMonoidal c ∧
      ∀ X, Q₂.map (c.app X) = h.app X ≫ τ.app (Q₁.obj X) ≫ h'.app X := by
  obtain ⟨c, hc : whiskerRight c Q₂ = h ≫ whiskerLeft Q₁ τ ≫ h'⟩ :=
    ((FullyFaithful.ofFullyFaithful Q₂).whiskeringRight A₁).map_surjective
      (h ≫ whiskerLeft Q₁ τ ≫ h')
  have : NatTrans.IsMonoidal (whiskerRight c Q₂) := by
    rw [hc]
    infer_instance
  exact ⟨c, .of_whiskerRight c Q₂, NatTrans.congr_app hc⟩

/-- The vertical composite of two squares of lax monoidal functors which commute up to monoidal
isomorphisms commutes up to a monoidal isomorphism. -/
theorem CategoryTheory.CatCommSq.isMonoidal_vComp_iso_hom {A₁ A₂ A₃ D₁ D₂ D₃ : Type*}
    [Category* A₁] [Category* A₂] [Category* A₃] [Category* D₁] [Category* D₂] [Category* D₃]
    [MonoidalCategory A₁] [MonoidalCategory A₂] [MonoidalCategory A₃]
    [MonoidalCategory D₁] [MonoidalCategory D₂] [MonoidalCategory D₃]
    {Q₁ : A₁ ⥤ D₁} {Q₂ : A₂ ⥤ D₂} {Q₃ : A₃ ⥤ D₃}
    [Q₁.LaxMonoidal] [Q₂.LaxMonoidal] [Q₃.LaxMonoidal]
    {F₁ : A₁ ⥤ A₂} {F₂ : A₂ ⥤ A₃} {L₁ : D₁ ⥤ D₂} {L₂ : D₂ ⥤ D₃}
    [F₁.LaxMonoidal] [F₂.LaxMonoidal] [L₁.LaxMonoidal] [L₂.LaxMonoidal]
    (h₁ : Q₁ ⋙ L₁ ≅ F₁ ⋙ Q₂) [NatTrans.IsMonoidal h₁.hom]
    (h₂ : Q₂ ⋙ L₂ ≅ F₂ ⋙ Q₃) [NatTrans.IsMonoidal h₂.hom] :
    NatTrans.IsMonoidal (vComp' ⟨h₁⟩ ⟨h₂⟩).iso.hom :=
  -- This is the definition of the vertical composite of squares.
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight h₁ L₂ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft F₁ h₂ ≪≫ (Functor.associator _ _ _).symm).hom)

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
