/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions

/-!
# Morphisms of localizers: opposites, composites and full subcategories

A morphism of localizers `Φ : LocalizerMorphism W₁ W₂` induces an equivalence on localized
categories if and only if its opposite localizer morphism `Φ.op` does
(`CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_iff_op`). The forward implication is an
instance in Joël Riou's `Mathlib.CategoryTheory.Localization.LocalizerMorphism`; this file supplies
the converse and equivalence. Dualizing Mathlib's
`CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit`, a localizer morphism
admitting an inverse up to natural transformations to the identities with components in `W₁` and
`W₂` induces an equivalence on localized categories
(`CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_counit_of_counit`).

For morphisms of localizers `Φ : LocalizerMorphism W₁ W₂` and `Ψ : LocalizerMorphism W₂ W₃` and
localization functors `L₁`, `L₂`, `L₃` for `W₁`, `W₂`, `W₃`, the composite of the induced functors
`Φ.localizedFunctor L₁ L₂ ⋙ Ψ.localizedFunctor L₂ L₃` lifts `(Φ.functor ⋙ Ψ.functor) ⋙ L₃`
through `L₁`, by pasting the two commutative squares of the induced functors.

Let `P` be a full subcategory of `C`, and `W` a class of morphisms of `C` with a left calculus of
fractions, such that every morphism in `W` that starts in `P` can be prolonged to a morphism in `W`
that also ends in `P`. Then the localization of `P` at the morphisms in `W` is a full subcategory of
the localization of `C`.

## Main definitions

* `CategoryTheory.LocalizerMorphism.liftingCompLocalizedFunctor`: the composite of the induced
  functors lifts the composite of the functors of the morphisms of localizers.
* `CategoryTheory.ObjectProperty.localizerMorphism`: the inclusion of a full subcategory.

## Main results

* `CategoryTheory.ObjectProperty.isLocalizedFullyFaithful_localizerMorphism`: the localization of a
  full subcategory is a full subcategory of the localization.

## References

* M. Kashiwara, P. Schapira, *Categories and Sheaves*, Proposition 7.2.1.
-/

public section

namespace CategoryTheory.LocalizerMorphism

section Op

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  (Φ : LocalizerMorphism W₁ W₂)

/-- A localizer morphism induces an equivalence on localized categories if and only if its opposite
localizer morphism does. -/
lemma isLocalizedEquivalence_iff_op :
    Φ.IsLocalizedEquivalence ↔ Φ.op.IsLocalizedEquivalence := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  let G := Φ.localizedFunctor W₁.Q W₂.Q
  let : CatCommSq Φ.op.functor W₁.Q.op W₂.Q.op G.op :=
    ⟨NatIso.op (CatCommSq.iso Φ.functor W₁.Q W₂.Q G).symm⟩
  have : G.op.IsEquivalence := Φ.op.isEquivalence W₁.Q.op W₂.Q.op G.op
  exact ⟨G.op.asEquivalence.unop.isEquivalence_functor⟩

/-- If a localizer morphism `Φ : LocalizerMorphism W₁ W₂` admits a localizer morphism
`Ψ : LocalizerMorphism W₂ W₁` in the opposite direction together with natural transformations
`η₁ : Φ.functor ⋙ Ψ.functor ⟶ 𝟭 C₁` and `η₂ : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 C₂` whose components lie
in `W₁` and `W₂`, then `Φ` induces an equivalence on the localized categories. This is the dual
of Mathlib's `CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit`. -/
lemma isLocalizedEquivalence_of_counit_of_counit (Ψ : LocalizerMorphism W₂ W₁)
    (η₁ : Φ.functor ⋙ Ψ.functor ⟶ 𝟭 C₁) (η₂ : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 C₂)
    (hη₁ : ∀ X₁, W₁ (η₁.app X₁)) (hη₂ : ∀ X₂, W₂ (η₂.app X₂)) :
    Φ.IsLocalizedEquivalence :=
  Φ.isLocalizedEquivalence_iff_op.2
    (Φ.op.isLocalizedEquivalence_of_unit_of_unit Ψ.op (NatTrans.op η₁) (NatTrans.op η₂)
      (fun X₁ ↦ hη₁ X₁.unop) (fun X₂ ↦ hη₂ X₂.unop))

end Op

section Comp

open Localization

variable {C₁ C₂ C₃ D₁ D₂ D₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* D₁] [Category* D₂] [Category* D₃]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} {W₃ : MorphismProperty C₃}
  (Φ : LocalizerMorphism W₁ W₂) (Ψ : LocalizerMorphism W₂ W₃)
  (L₁ : C₁ ⥤ D₁) [L₁.IsLocalization W₁] (L₂ : C₂ ⥤ D₂) [L₂.IsLocalization W₂]
  (L₃ : C₃ ⥤ D₃) [L₃.IsLocalization W₃]

/-- The composite of the functors induced on localizations by two morphisms of localizers lifts
the composite of their functors, followed by the last localization functor. -/
noncomputable instance liftingCompLocalizedFunctor :
    Lifting L₁ W₁ ((Φ.functor ⋙ Ψ.functor) ⋙ L₃)
      (Φ.localizedFunctor L₁ L₂ ⋙ Ψ.localizedFunctor L₂ L₃) :=
  ⟨(CatCommSq.hComp _ _ L₁ L₂ L₃ _ _).iso.symm⟩

end Comp

end CategoryTheory.LocalizerMorphism

/-! ### Full subcategories -/

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] (P : ObjectProperty C) (W : MorphismProperty C)

/-- The inclusion of a full subcategory, as a localizer morphism from the restriction of `W`. -/
abbrev localizerMorphism : LocalizerMorphism (W.inverseImage P.ι) W where
  functor := P.ι
  map := le_rfl

variable [W.HasLeftCalculusOfFractions] {P W}
  (hP : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → P X → ∃ (Z : C) (g : Y ⟶ Z), P Z ∧ W (f ≫ g))

include hP

omit [W.HasLeftCalculusOfFractions] in
/-- A left fraction in `C` between objects of `P` can be prolonged to a left fraction in `P`. -/
private lemma exists_leftFraction_inverseImage_ι {X Y : P.FullSubcategory}
    (ψ : W.LeftFraction X.obj Y.obj) :
    ∃ (φ : (W.inverseImage P.ι).LeftFraction X Y) (u : ψ.Y' ⟶ φ.Y'.obj),
      φ.f.hom = ψ.f ≫ u ∧ φ.s.hom = ψ.s ≫ u := by
  obtain ⟨Z, u, hZ, hu⟩ := hP _ ψ.hs Y.property
  exact ⟨{
    Y' := ⟨Z, hZ⟩
    f := P.homMk (ψ.f ≫ u)
    s := P.homMk (ψ.s ≫ u)
    hs := (W.inverseImage_iff P.ι _).2 (by simpa using hu) }, u, by simp, by simp⟩

omit [W.HasLeftCalculusOfFractions] in
/-- If a morphism in `W` equalizes two morphisms of `P`, then so does a morphism in `W` that ends in
`P`. -/
private lemma exists_postcomp_eq_inverseImage_ι {X Y : P.FullSubcategory} {f g : X ⟶ Y} {Z : C}
    {s : Y.obj ⟶ Z} (hs : W s) (h : f.hom ≫ s = g.hom ≫ s) :
    ∃ (Z' : P.FullSubcategory) (t : Y ⟶ Z') (_ : W.inverseImage P.ι t), f ≫ t = g ≫ t := by
  obtain ⟨Z', u, hZ', hu⟩ := hP _ hs Y.property
  exact ⟨⟨Z', hZ'⟩, P.homMk (s ≫ u), (W.inverseImage_iff P.ι _).2 (by simpa using hu),
    P.hom_ext (by simpa using h =≫ u)⟩

/-- Let `W` have a left calculus of fractions, and let `P` be a full subcategory such that every
morphism in `W` that starts in `P` can be prolonged to a morphism in `W` that also ends in `P`. Then
the restriction of `W` to `P` has a left calculus of fractions. -/
theorem _root_.CategoryTheory.MorphismProperty.hasLeftCalculusOfFractions_inverseImage_ι :
    (W.inverseImage P.ι).HasLeftCalculusOfFractions where
  exists_leftFraction X Y φ := by
    obtain ⟨ψ, h⟩ := MorphismProperty.RightFraction.exists_leftFraction (W := W)
      ⟨φ.s.hom, by simpa using (W.inverseImage_iff P.ι _).1 φ.hs, φ.f.hom⟩
    obtain ⟨ψ', u, hf, hs⟩ := exists_leftFraction_inverseImage_ι hP ψ
    exact ⟨ψ', P.hom_ext (by simpa [hf, hs] using h =≫ u)⟩
  ext X' X Y f₁ f₂ s hs h := by
    obtain ⟨Y', t, ht, h'⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext f₁.hom f₂.hom s.hom
      (by simpa using (W.inverseImage_iff P.ι _).1 hs) (by simpa using congr($(h).hom))
    exact exists_postcomp_eq_inverseImage_ι hP ht h'

/-- Let `W` have a left calculus of fractions, and let `P` be a full subcategory such that every
morphism in `W` that starts in `P` can be prolonged to a morphism in `W` that also ends in `P`. Then
the localization of `P` is a full subcategory of the localization of `C`. -/
theorem isLocalizedFullyFaithful_localizerMorphism :
    (P.localizerMorphism W).IsLocalizedFullyFaithful := by
  -- The proof follows the case of Verdier quotients in Mathlib, see
  -- `CategoryTheory.ObjectProperty.triangulatedLocalizerMorphism`.
  have := MorphismProperty.hasLeftCalculusOfFractions_inverseImage_ι hP
  let Φ := P.localizerMorphism W
  let G := Φ.localizedFunctor (W.inverseImage P.ι).Q W.Q
  let e : P.ι ⋙ W.Q ≅ (W.inverseImage P.ι).Q ⋙ G := (Φ.catCommSq (W.inverseImage P.ι).Q W.Q).iso
  have := Localization.essSurj (W.inverseImage P.ι).Q (W.inverseImage P.ι)
  have : G.Full := by
    refine G.full_of_comp_essSurj (W.inverseImage P.ι).Q fun X Y φ ↦ ?_
    obtain ⟨ψ, hψ⟩ := Localization.exists_leftFraction W.Q W (e.hom.app X ≫ φ ≫ e.inv.app Y)
    obtain ⟨g, u, hf, hs⟩ := exists_leftFraction_inverseImage_ι hP ψ
    have := Localization.inverts (W.inverseImage P.ι).Q (W.inverseImage P.ι) _ g.hs
    refine ⟨g.map (W.inverseImage P.ι).Q (Localization.inverts _ _), ?_⟩
    rw [← cancel_mono (G.map ((W.inverseImage P.ι).Q.map g.s)), ← Functor.map_comp,
      MorphismProperty.LeftFraction.map_comp_map_s]
    have h₁ := e.hom.naturality g.f
    have h₂ := e.inv.naturality g.s
    have h₃ := (ψ.map_comp_map_s W.Q (Localization.inverts _ _)).symm =≫ W.Q.map u
    rw [← hψ] at h₃
    dsimp at h₁ h₂ h₃
    simp only [Category.assoc, ← W.Q.map_comp, ← hf, ← hs] at h₃
    rw [← cancel_epi (e.hom.app X), ← h₁, ← cancel_mono (e.inv.app g.Y')]
    simpa only [Category.assoc, h₂, dsimp% e.hom_inv_id_app g.Y', Category.comp_id] using h₃
  have : G.Faithful := by
    refine (W.inverseImage P.ι).Q.faithful_of_comp_of_hasLeftCalculusOfFractions
      (W.inverseImage P.ι) G fun X Y f g h ↦ ?_
    have h' : W.Q.map f.hom = W.Q.map g.hom := by
      rw [← dsimp% NatIso.naturality_2 e f, h, dsimp% NatIso.naturality_2 e g]
    obtain ⟨_, s, hs, h⟩ := (MorphismProperty.map_eq_iff_postcomp W.Q W _ _).1 h'
    exact (MorphismProperty.map_eq_iff_postcomp (W.inverseImage P.ι).Q (W.inverseImage P.ι) _ _).2
      (exists_postcomp_eq_inverseImage_ι hP hs h)
  exact ⟨⟨.ofFullyFaithful G⟩⟩

end CategoryTheory.ObjectProperty
