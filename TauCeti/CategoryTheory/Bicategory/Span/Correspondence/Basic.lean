/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Span.Adjunction
public import TauCeti.CategoryTheory.Bicategory.Truncation
public import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# The category of correspondences

Let `Wₗ` and `Wᵣ` be classes of morphisms of a category `C` such that Mathlib's bicategory
`CategoryTheory.Span.SpanBicat C Wₗ Wᵣ` is defined. This file studies its 1-truncation, the category
of correspondences. The objects are those of `C`. A morphism `X ⟶ Y` is a span `X ⟵ M ⟶ Y` with left
leg in `Wₗ` and right leg in `Wᵣ`, up to an isomorphism of `M` over both legs. Spans compose by
pullback. For a class `E` of morphisms, `CorrespondenceCat C ⊤ E` is the homotopy category of the
`∞`-category of correspondences on which a six-functor formalism is defined. Quillen's
`Q`-construction is the case of the deflations and the inflations of an exact category.

## Main definitions

All names are in the namespace `TauCeti.CategoryTheory.Bicategory`.

* `CorrespondenceCat C Wₗ Wᵣ`: the category of correspondences.
* `CorrespondenceCat.homMk`, `CorrespondenceCat.homLift`:
  the class of a span, and the descent of a function on spans.
* `CorrespondenceCat.ofHom`, `CorrespondenceCat.ofHomRev`:
  the correspondence `X = X ⟶ Y` and the reversed correspondence `Y ⟵ X = X` of a morphism `X ⟶ Y`.
* `CorrespondenceCat.ofHomFunctor`,
  `CorrespondenceCat.ofHomRevFunctor`: the covariant and the contravariant
  functor to correspondences.
* `CorrespondenceCat.opEquivalence`: reversing spans exchanges the two classes.
* `CorrespondenceCat.equivalenceOfLEIsomorphisms`: if all right legs are
  isomorphisms, the category of correspondences is `Cᵒᵖ`.

## Main results

* `CorrespondenceCat.homMk_comp_homMk`: a composite is computed by any pullback.
* `CorrespondenceCat.ofHomRev_comp_ofHom`: each correspondence is a reversed
  morphism followed by a morphism.
* `CorrespondenceCat.ofHom_comp_ofHomRev_eq_iff_isPullback`: a square of
  morphisms exchanges the two functors exactly when it is a pullback square.
* `CorrespondenceCat.isIso_homMk_iff`: a correspondence is invertible exactly
  when both its legs are.

## References

* C. Heyer, L. Mann, *6-functor formalisms and smooth representations*,
  [arXiv:2410.13038](https://arxiv.org/abs/2410.13038), Section 2.
* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics 341 (1973), §2.
-/

public section

namespace TauCeti.CategoryTheory.Bicategory

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Bicategory
  _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.Span

universe v u

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- The **category of correspondences**. Its objects are those of `C`, and its morphisms `X ⟶ Y` are
the isomorphism classes of spans `X ⟵ M ⟶ Y` with left leg in `Wₗ` and right leg in `Wᵣ`. -/
-- An abbreviation, so that the category structure of `Truncation` is found.
abbrev CorrespondenceCat (Wₗ Wᵣ : MorphismProperty C) : Type u :=
  Truncation (SpanBicat C Wₗ Wᵣ)

namespace CorrespondenceCat

variable (Wₗ Wᵣ : MorphismProperty C)

/-- The object of the category of correspondences attached to an object of `C`. -/
-- An abbreviation, so that `(mk Wₗ Wᵣ X).obj` and `mk Wₗ Wᵣ Z.obj` reduce to `X` and `Z`.
abbrev mk (X : C) : CorrespondenceCat C Wₗ Wᵣ :=
  ⟨⟨X⟩⟩

variable {Wₗ Wᵣ}

/-- The object of `C` underlying an object of the category of correspondences. -/
-- An abbreviation for the same reason as `mk`.
abbrev obj (Z : CorrespondenceCat C Wₗ Wᵣ) : C :=
  Z.as.of

variable [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] [Wₗ.HasPullbacksAgainst Wᵣ]
  [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ] [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ]
  [Wₗ.IsStableUnderComposition] [Wᵣ.IsStableUnderComposition]

section Hom

variable {X Y Z M M' N P : C}

/-- The correspondence `X ⟶ Y` represented by a span `X ⟵ M ⟶ Y`. -/
noncomputable def homMk (l : M ⟶ X) (hl : Wₗ l) (r : M ⟶ Y) (hr : Wᵣ r) :
    mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y :=
  Truncation.homMk (SpanBicat.mkHom (X := ⟨X⟩) (Y := ⟨Y⟩) l r hl hr)

/-- The class of a span in the truncation of `SpanBicat C Wₗ Wᵣ` is the correspondence of its two
legs. This is not a `simp` lemma: on a composite of spans it would compete with
`Truncation.homMk_comp` and expose the chosen pullback. -/
theorem truncationHomMk_eq_homMk {X Y : SpanBicat C Wₗ Wᵣ} (S : X ⟶ Y) :
    Truncation.homMk S = homMk S.l S.wl S.r S.wr :=
  (rfl)

/-- Every correspondence is represented by a span. -/
theorem homMk_surjective (f : mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y) :
    ∃ (M : C) (l : M ⟶ X) (hl : Wₗ l) (r : M ⟶ Y) (hr : Wᵣ r), homMk l hl r hr = f := by
  obtain ⟨S, rfl⟩ := Truncation.homMk_surjective f
  exact ⟨S.apex, S.l, S.wl, S.r, S.wr, (rfl)⟩

/-- A function on spans `X ⟵ M ⟶ Y` that takes the same value on isomorphic spans descends to the
correspondences `X ⟶ Y`. -/
noncomputable def homLift {α : Sort*}
    (F : ∀ (M : C) (l : M ⟶ X), Wₗ l → ∀ r : M ⟶ Y, Wᵣ r → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃l : M ⟶ X⦄ (hl : Wₗ l) ⦃r : M ⟶ Y⦄ (hr : Wᵣ r)
      ⦃l' : M' ⟶ X⦄ (hl' : Wₗ l') ⦃r' : M' ⟶ Y⦄ (hr' : Wᵣ r'),
      e.hom ≫ l' = l → e.hom ≫ r' = r → F M l hl r hr = F M' l' hl' r' hr') :
    (mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y) → α :=
  Truncation.homLift (a := (⟨X⟩ : SpanBicat C Wₗ Wᵣ)) (b := ⟨Y⟩)
    (fun S ↦ F S.apex S.l S.wl S.r S.wr)
    fun _ _ e ↦ hF (SpanBicat.apexIso e) _ _ _ _ e.hom.hom_l e.hom.hom_r

@[simp]
theorem homLift_homMk {α : Sort*}
    (F : ∀ (M : C) (l : M ⟶ X), Wₗ l → ∀ r : M ⟶ Y, Wᵣ r → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃l : M ⟶ X⦄ (hl : Wₗ l) ⦃r : M ⟶ Y⦄ (hr : Wᵣ r)
      ⦃l' : M' ⟶ X⦄ (hl' : Wₗ l') ⦃r' : M' ⟶ Y⦄ (hr' : Wᵣ r'),
      e.hom ≫ l' = l → e.hom ≫ r' = r → F M l hl r hr = F M' l' hl' r' hr')
    (l : M ⟶ X) (hl : Wₗ l) (r : M ⟶ Y) (hr : Wᵣ r) :
    homLift F hF (homMk l hl r hr) = F M l hl r hr :=
  Truncation.homLift_homMk _ _ _

/-- Two spans represent the same correspondence exactly when there is an isomorphism of their
middle objects over both legs. -/
theorem homMk_eq_homMk_iff {l : M ⟶ X} {hl : Wₗ l} {r : M ⟶ Y} {hr : Wᵣ r} {l' : M' ⟶ X}
    {hl' : Wₗ l'} {r' : M' ⟶ Y} {hr' : Wᵣ r'} :
    homMk l hl r hr = homMk l' hl' r' hr' ↔ ∃ e : M ≅ M', e.hom ≫ l' = l ∧ e.hom ≫ r' = r :=
  Truncation.homMk_eq_homMk_iff.trans
    ⟨fun ⟨e⟩ ↦ ⟨SpanBicat.apexIso e, e.hom.hom_l, e.hom.hom_r⟩,
      fun ⟨e, hl, hr⟩ ↦ ⟨SpanBicat.mkIso₂ e hl hr⟩⟩

/-- The span of two identities represents the identity. -/
theorem homMk_id (X : C) :
    homMk (𝟙 X) (Wₗ.id_mem X) (𝟙 X) (Wᵣ.id_mem X) = 𝟙 (mk Wₗ Wᵣ X) :=
  Truncation.homMk_id (B := SpanBicat C Wₗ Wᵣ) ⟨X⟩

/-- Evaluate a descended function at the identity span. -/
@[simp]
theorem homLift_id (X : C) {α : Sort*}
    (F : ∀ (M : C) (l : M ⟶ X), Wₗ l → ∀ r : M ⟶ X, Wᵣ r → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃l : M ⟶ X⦄ (hl : Wₗ l) ⦃r : M ⟶ X⦄ (hr : Wᵣ r)
      ⦃l' : M' ⟶ X⦄ (hl' : Wₗ l') ⦃r' : M' ⟶ X⦄ (hr' : Wᵣ r'),
      e.hom ≫ l' = l → e.hom ≫ r' = r → F M l hl r hr = F M' l' hl' r' hr') :
    homLift F hF (𝟙 (mk Wₗ Wᵣ X)) = F X (𝟙 X) (Wₗ.id_mem X) (𝟙 X) (Wᵣ.id_mem X) := by
  rw [← homMk_id, homLift_homMk]

/-- **Composition of correspondences.** The composite of `X ⟵ M ⟶ Y` and `Y ⟵ N ⟶ Z` is
represented by the outer span of any pullback `P` of `M ⟶ Y ⟵ N`. -/
@[reassoc]
theorem homMk_comp_homMk {l : M ⟶ X} (hl : Wₗ l) {r : M ⟶ Y} (hr : Wᵣ r) {l' : N ⟶ Y} (hl' : Wₗ l')
    {r' : N ⟶ Z} (hr' : Wᵣ r') {a : P ⟶ M} {b : P ⟶ N} (sq : IsPullback a b r l') :
    homMk l hl r hr ≫ homMk l' hl' r' hr' =
      homMk
        (a ≫ l) (Wₗ.comp_mem _ _ ((isStableUnderBaseChangeAgainst_iff Wₗ Wᵣ).1 ‹_› sq hr hl') hl)
        (b ≫ r') (Wᵣ.comp_mem _ _
          ((isStableUnderBaseChangeAgainst_iff Wᵣ Wₗ).1 ‹_› sq.flip hl' hr) hr') := by
  let S₁ : (⟨X⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨Y⟩ := SpanBicat.mkHom l r hl hr
  let S₂ : (⟨Y⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨Z⟩ := SpanBicat.mkHom l' r' hl' hr'
  have sq' : IsPullback (SpanBicat.πₗ S₁ S₂) (SpanBicat.πᵣ S₁ S₂) r l' :=
    SpanBicat.isPullback_compPullbackCone S₁ S₂
  refine (Truncation.homMk_comp S₁ S₂).symm.trans (Truncation.homMk_eq_of_iso ?_)
  exact SpanBicat.mkIso₂ (sq'.isoIsPullback _ _ sq) (by simp [S₁]) (by simp [S₂])

end Hom

section Graph

variable {X Y Z M N P : C}

/-- The correspondence `X = X ⟶ Y` of a morphism `f : X ⟶ Y` in `Wᵣ`. -/
noncomputable def ofHom (f : X ⟶ Y) (hf : Wᵣ f) : mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y :=
  Truncation.homMk (SpanBicat.ofHom (X := ⟨X⟩) (Y := ⟨Y⟩) f hf)

/-- The reversed correspondence `Y ⟵ X = X` of a morphism `f : X ⟶ Y` in `Wₗ`. -/
noncomputable def ofHomRev (f : X ⟶ Y) (hf : Wₗ f) : mk Wₗ Wᵣ Y ⟶ mk Wₗ Wᵣ X :=
  Truncation.homMk (SpanBicat.ofHomRev (X := ⟨X⟩) (Y := ⟨Y⟩) f hf)

@[simp]
theorem homMk_id_left (hl : Wₗ (𝟙 X)) (r : X ⟶ Y) (hr : Wᵣ r) : homMk (𝟙 X) hl r hr = ofHom r hr :=
  (rfl)

@[simp]
theorem homMk_id_right (l : X ⟶ Y) (hl : Wₗ l) (hr : Wᵣ (𝟙 X)) :
    homMk l hl (𝟙 X) hr = ofHomRev l hl :=
  (rfl)

/-- A function on spans takes on the correspondence of `f` its value on `X = X ⟶ Y`. -/
@[simp]
theorem homLift_ofHom {α : Sort*}
    (F : ∀ (M : C) (l : M ⟶ X), Wₗ l → ∀ r : M ⟶ Y, Wᵣ r → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃l : M ⟶ X⦄ (hl : Wₗ l) ⦃r : M ⟶ Y⦄ (hr : Wᵣ r)
      ⦃l' : M' ⟶ X⦄ (hl' : Wₗ l') ⦃r' : M' ⟶ Y⦄ (hr' : Wᵣ r'),
      e.hom ≫ l' = l → e.hom ≫ r' = r → F M l hl r hr = F M' l' hl' r' hr')
    (f : X ⟶ Y) (hf : Wᵣ f) :
    homLift F hF (ofHom f hf) = F X (𝟙 X) (Wₗ.id_mem X) f hf := by
  rw [← homMk_id_left (Wₗ.id_mem X), homLift_homMk]

/-- A function on spans takes on the reversed correspondence of `f` its value on `X ⟵ Y = Y`. -/
@[simp]
theorem homLift_ofHomRev {α : Sort*}
    (F : ∀ (M : C) (l : M ⟶ X), Wₗ l → ∀ r : M ⟶ Y, Wᵣ r → α)
    (hF : ∀ ⦃M M' : C⦄ (e : M ≅ M') ⦃l : M ⟶ X⦄ (hl : Wₗ l) ⦃r : M ⟶ Y⦄ (hr : Wᵣ r)
      ⦃l' : M' ⟶ X⦄ (hl' : Wₗ l') ⦃r' : M' ⟶ Y⦄ (hr' : Wᵣ r'),
      e.hom ≫ l' = l → e.hom ≫ r' = r → F M l hl r hr = F M' l' hl' r' hr')
    (f : Y ⟶ X) (hf : Wₗ f) :
    homLift F hF (ofHomRev f hf) = F Y f hf (𝟙 Y) (Wᵣ.id_mem Y) := by
  rw [← homMk_id_right _ _ (Wᵣ.id_mem Y), homLift_homMk]

@[simp]
theorem ofHom_id (X : C) : ofHom (𝟙 X) (Wᵣ.id_mem X) = 𝟙 (mk Wₗ Wᵣ X) := by
  rw [← homMk_id_left (Wₗ.id_mem X), homMk_id]

@[simp]
theorem ofHomRev_id (X : C) : ofHomRev (𝟙 X) (Wₗ.id_mem X) = 𝟙 (mk Wₗ Wᵣ X) := by
  rw [← homMk_id_right _ _ (Wᵣ.id_mem X), homMk_id]

/-- A reversed morphism followed by a span has the composite as left leg. -/
@[reassoc (attr := simp)]
theorem ofHomRev_comp_homMk {f : X ⟶ Y} (hf : Wₗ f) {l : M ⟶ X} (hl : Wₗ l) {r : M ⟶ Z}
    (hr : Wᵣ r) : ofHomRev f hf ≫ homMk l hl r hr = homMk (l ≫ f) (Wₗ.comp_mem _ _ hl hf) r hr := by
  rw [← homMk_id_right _ _ (Wᵣ.id_mem X), homMk_comp_homMk _ _ _ _ (IsPullback.id_vert l)]
  simp only [Category.id_comp]

/-- A span followed by a morphism has the composite as right leg. -/
@[reassoc (attr := simp)]
theorem homMk_comp_ofHom {l : M ⟶ X} (hl : Wₗ l) {r : M ⟶ Y} (hr : Wᵣ r) {f : Y ⟶ Z} (hf : Wᵣ f) :
    homMk l hl r hr ≫ ofHom f hf = homMk l hl (r ≫ f) (Wᵣ.comp_mem _ _ hr hf) := by
  rw [← homMk_id_left (Wₗ.id_mem Y), homMk_comp_homMk _ _ _ _ (IsPullback.id_horiz r)]
  simp only [Category.id_comp]

@[simp]
theorem ofHom_comp {f : X ⟶ Y} (hf : Wᵣ f) {g : Y ⟶ Z} (hg : Wᵣ g) :
    (ofHom (f ≫ g) (Wᵣ.comp_mem _ _ hf hg) : mk Wₗ Wᵣ X ⟶ _) = ofHom f hf ≫ ofHom g hg :=
  ((Truncation.homMk_comp _ _).symm.trans
    (Truncation.homMk_eq_of_iso (SpanBicat.ofHomCompIso _ _ hf hg))).symm

@[simp]
theorem ofHomRev_comp {f : X ⟶ Y} (hf : Wₗ f) {g : Y ⟶ Z} (hg : Wₗ g) :
    (ofHomRev (f ≫ g) (Wₗ.comp_mem _ _ hf hg) : mk Wₗ Wᵣ Z ⟶ _) = ofHomRev g hg ≫ ofHomRev f hf :=
  ((Truncation.homMk_comp _ _).symm.trans
    (Truncation.homMk_eq_of_iso (SpanBicat.ofHomRevCompIso _ _ hf hg))).symm

/-- **Normal form.** The correspondence of a span `X ⟵ M ⟶ Y` is the reversed left leg followed by
the right leg. -/
@[reassoc (attr := simp)]
theorem ofHomRev_comp_ofHom {l : M ⟶ X} (hl : Wₗ l) {r : M ⟶ Y} (hr : Wᵣ r) :
    ofHomRev l hl ≫ ofHom r hr = homMk l hl r hr := by
  rw [← homMk_id_left (Wₗ.id_mem M), ofHomRev_comp_homMk]
  simp only [Category.id_comp]

/-- A morphism followed by a reversed morphism is represented by any pullback of the two. -/
@[reassoc]
theorem ofHom_comp_ofHomRev {f : X ⟶ Y} (hf : Wᵣ f) {g : N ⟶ Y} (hg : Wₗ g) {a : P ⟶ X} {b : P ⟶ N}
    (sq : IsPullback a b f g) :
    ofHom f hf ≫ ofHomRev g hg =
      homMk a ((isStableUnderBaseChangeAgainst_iff Wₗ Wᵣ).1 ‹_› sq hf hg)
        b ((isStableUnderBaseChangeAgainst_iff Wᵣ Wₗ).1 ‹_› sq.flip hg hf) := by
  rw [← homMk_id_left (Wₗ.id_mem X), ← homMk_id_right _ _ (Wᵣ.id_mem N),
    homMk_comp_homMk _ _ _ _ sq]
  simp only [Category.comp_id]

/-- **Exchange characterizes pullback squares.** For `f : X ⟶ Y` in `Wᵣ` and `g : N ⟶ Y` in `Wₗ`,
the correspondence `X ⟶ Y ⟵ N` is represented by the span `X ⟵ P ⟶ N` exactly when `P` is a pullback
of `f` and `g`. -/
theorem ofHom_comp_ofHomRev_eq_iff_isPullback {f : X ⟶ Y} {hf : Wᵣ f} {g : N ⟶ Y} {hg : Wₗ g}
    {a : P ⟶ X} {ha : Wₗ a} {b : P ⟶ N} {hb : Wᵣ b} :
    ofHom f hf ≫ ofHomRev g hg = homMk a ha b hb ↔ IsPullback a b f g := by
  refine ⟨fun h ↦ ?_, fun sq ↦ ofHom_comp_ofHomRev hf hg sq⟩
  have : HasPullback g f := hasPullback_ofHasPullbacksAgainst hg hf
  have sq := (IsPullback.of_hasPullback g f).flip
  rw [ofHom_comp_ofHomRev hf hg sq, homMk_eq_homMk_iff] at h
  obtain ⟨e, ha', hb'⟩ := h
  exact .of_iso sq e (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [ha']) (by simp [hb'])
    (by simp) (by simp)

@[simp]
theorem ofHom_inj {f g : X ⟶ Y} {hf : Wᵣ f} {hg : Wᵣ g} :
    (ofHom f hf : mk Wₗ Wᵣ X ⟶ _) = ofHom g hg ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  exact eq_of_ofHom_hom (Truncation.homMk_eq_homMk_iff.1 h).some.hom

@[simp]
theorem ofHomRev_inj {f g : X ⟶ Y} {hf : Wₗ f} {hg : Wₗ g} :
    (ofHomRev f hf : mk Wₗ Wᵣ Y ⟶ _) = ofHomRev g hg ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  exact eq_of_ofHomRev_hom (Truncation.homMk_eq_homMk_iff.1 h).some.hom

end Graph

section Functor

variable {D : Type*} [Category* D]

/-- The covariant functor to correspondences: a functor `F` to `C` whose values are in `Wᵣ` gives
the functor that sends `f` to the correspondence `X = X ⟶ Y` of `F.map f`. For the inclusion of the
wide subcategory of `Wᵣ` this is the functor `C_E ⥤ Corr(C, E)`. -/
-- Exposed: the statements of the lemmas on `map` need the values on objects.
@[expose, simps]
noncomputable def ofHomFunctor (F : D ⥤ C) (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Wᵣ (F.map f)) :
    D ⥤ CorrespondenceCat C Wₗ Wᵣ where
  obj X := mk Wₗ Wᵣ (F.obj X)
  map f := ofHom (F.map f) (hF f)
  map_id X := by simp only [F.map_id, ofHom_id]
  map_comp f g := by simp only [F.map_comp, ofHom_comp (hF f) (hF g)]

/-- The contravariant functor to correspondences: a functor `F` to `C` whose values are in `Wₗ`
gives the functor that sends `f : X ⟶ Y` to the correspondence `Y ⟵ X = X` of `F.map f`. For the
identity functor and `Wₗ = ⊤` this is the functor `Cᵒᵖ ⥤ Corr(C, E)`. -/
-- Exposed: the statements of the lemmas on `map` need the values on objects.
@[expose, simps]
noncomputable def ofHomRevFunctor (F : D ⥤ C) (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Wₗ (F.map f)) :
    Dᵒᵖ ⥤ CorrespondenceCat C Wₗ Wᵣ where
  obj X := mk Wₗ Wᵣ (F.obj X.unop)
  map f := ofHomRev (F.map f.unop) (hF f.unop)
  map_id X := by simp only [unop_id, F.map_id, ofHomRev_id]
  map_comp f g := by simp only [unop_comp, F.map_comp, ofHomRev_comp (hF g.unop) (hF f.unop)]

instance (F : D ⥤ C) [F.Faithful] (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Wᵣ (F.map f)) :
    (ofHomFunctor (Wₗ := Wₗ) F hF).Faithful where
  map_injective h := F.map_injective (ofHom_inj.1 h)

instance (F : D ⥤ C) [F.Faithful] (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Wₗ (F.map f)) :
    (ofHomRevFunctor (Wᵣ := Wᵣ) F hF).Faithful where
  map_injective h := Quiver.Hom.unop_inj (F.map_injective (ofHomRev_inj.1 h))

end Functor

section Opposite

variable [Wᵣ.HasPullbacksAgainst Wₗ]

variable (Wₗ Wᵣ) in
/-- Reversing spans, as a functor. -/
-- Exposed: the statements of the lemmas on `map` need the values on objects.
@[expose, simps obj]
noncomputable def opFunctor : (CorrespondenceCat C Wₗ Wᵣ)ᵒᵖ ⥤ CorrespondenceCat C Wᵣ Wₗ where
  obj X := mk Wᵣ Wₗ X.unop.obj
  map {X Y} f := homLift (X := Y.unop.obj) (Y := X.unop.obj) (fun _ l hl r hr ↦ homMk r hr l hl)
    (fun _ _ e _ _ _ _ _ _ _ _ hl hr ↦ homMk_eq_homMk_iff.2 ⟨e, hr, hl⟩) f.unop
  map_id X := by
    rw [unop_id, ← homMk_id X.unop.obj]
    exact (homLift_homMk _ _ _ _ _ _).trans (homMk_id _)
  map_comp {X Y Z} f g := by
    obtain ⟨M, l, hl, r, hr, hf⟩ := homMk_surjective (X := Y.unop.obj) (Y := X.unop.obj) f.unop
    obtain ⟨N, l', hl', r', hr', hg⟩ := homMk_surjective (X := Z.unop.obj) (Y := Y.unop.obj) g.unop
    have := hasPullback_ofHasPullbacksAgainst hl hr'
    have sq := IsPullback.of_hasPullback l r'
    have h : g.unop ≫ f.unop = _ := (congrArg₂ (· ≫ ·) hg hf).symm.trans
      (homMk_comp_homMk hl' hr' hl hr sq.flip)
    rw [unop_comp, h, ← hf, ← hg]
    simp only [homLift_homMk]
    exact (homMk_comp_homMk hr hl hr' hl' sq).symm

/-- Reversing spans sends the class of `X ⟵ M ⟶ Y` to the class of `Y ⟵ M ⟶ X`. -/
@[simp]
theorem opFunctor_map_op_homMk {X Y M : C} (l : M ⟶ X) (hl : Wₗ l) (r : M ⟶ Y) (hr : Wᵣ r) :
    (opFunctor Wₗ Wᵣ).map (homMk l hl r hr).op = homMk r hr l hl := by
  simp only [opFunctor, Quiver.Hom.unop_op, homLift_homMk]

/-- Reversing spans sends the correspondence of a morphism to its reversed correspondence. -/
@[simp]
theorem opFunctor_map_op_ofHom {X Y : C} (f : X ⟶ Y) (hf : Wᵣ f) :
    (opFunctor Wₗ Wᵣ).map (ofHom f hf).op = ofHomRev f hf := by
  rw [← homMk_id_left (Wₗ.id_mem X), opFunctor_map_op_homMk, homMk_id_right]

/-- Reversing spans sends the reversed correspondence of a morphism to its correspondence. -/
@[simp]
theorem opFunctor_map_op_ofHomRev {X Y : C} (f : X ⟶ Y) (hf : Wₗ f) :
    (opFunctor Wₗ Wᵣ).map (ofHomRev f hf).op = ofHom f hf := by
  rw [← homMk_id_right _ _ (Wᵣ.id_mem X), opFunctor_map_op_homMk, homMk_id_left]

/-- Reversing a correspondence twice gives the same correspondence. -/
@[simp]
theorem opFunctor_map_op_opFunctor_map_op {X Y : CorrespondenceCat C Wₗ Wᵣ} (f : X ⟶ Y) :
    (opFunctor Wᵣ Wₗ).map ((opFunctor Wₗ Wᵣ).map f.op).op = f := by
  obtain ⟨M, l, hl, r, hr, rfl⟩ := homMk_surjective (X := X.obj) (Y := Y.obj) f
  rw [opFunctor_map_op_homMk l hl r hr]
  exact opFunctor_map_op_homMk r hr l hl

variable (Wₗ Wᵣ) in
/-- **Duality.** Reversing spans is an equivalence, the identity on objects, between the opposite of
the category of correspondences for `(Wₗ, Wᵣ)` and the category of correspondences for
`(Wᵣ, Wₗ)`. -/
noncomputable def opEquivalence :
    (CorrespondenceCat C Wₗ Wᵣ)ᵒᵖ ≌ CorrespondenceCat C Wᵣ Wₗ where
  functor := opFunctor Wₗ Wᵣ
  inverse := (opFunctor Wᵣ Wₗ).rightOp
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun f ↦ by
    -- The components are identities, and the two functors reverse the span twice.
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg Quiver.Hom.op (opFunctor_map_op_opFunctor_map_op f.unop)).symm
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun f ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact opFunctor_map_op_opFunctor_map_op f
  functor_unitIso_comp X :=
    (Category.comp_id _).trans ((opFunctor Wₗ Wᵣ).map_id X)

@[simp]
theorem opEquivalence_functor : (opEquivalence Wₗ Wᵣ).functor = opFunctor Wₗ Wᵣ :=
  (rfl)

@[simp]
theorem opEquivalence_inverse : (opEquivalence Wₗ Wᵣ).inverse = (opFunctor Wᵣ Wₗ).rightOp :=
  (rfl)

/-- The unitIso hom component of span reversal is the identity. -/
@[simp] theorem opEquivalence_unitIso_hom_app (X : (CorrespondenceCat C Wₗ Wᵣ)ᵒᵖ) :
    (opEquivalence Wₗ Wᵣ).unitIso.hom.app X = eqToHom (by rfl) :=
  (rfl)

/-- The unitIso inv component of span reversal is the identity. -/
@[simp] theorem opEquivalence_unitIso_inv_app (X : (CorrespondenceCat C Wₗ Wᵣ)ᵒᵖ) :
    (opEquivalence Wₗ Wᵣ).unitIso.inv.app X = eqToHom (by rfl) :=
  (rfl)

/-- The counitIso hom component of span reversal is the identity. -/
@[simp] theorem opEquivalence_counitIso_hom_app (X : CorrespondenceCat C Wᵣ Wₗ) :
    (opEquivalence Wₗ Wᵣ).counitIso.hom.app X = eqToHom (by rfl) :=
  (rfl)

/-- The counitIso inv component of span reversal is the identity. -/
@[simp] theorem opEquivalence_counitIso_inv_app (X : CorrespondenceCat C Wᵣ Wₗ) :
    (opEquivalence Wₗ Wᵣ).counitIso.inv.app X = eqToHom (by rfl) :=
  (rfl)

end Opposite

section General

variable {X Y Z M : C}

/-- A property of correspondences holds if it holds for the class of every span. -/
@[elab_as_elim]
theorem hom_induction {motive : (mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y) → Prop}
    (h : ∀ (M : C) (l : M ⟶ X) (hl : Wₗ l) (r : M ⟶ Y) (hr : Wᵣ r), motive (homMk l hl r hr))
    (f : mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y) : motive f := by
  obtain ⟨M, l, hl, r, hr, rfl⟩ := homMk_surjective f
  exact h M l hl r hr

/-- A span whose two legs are the same isomorphism represents the identity. -/
@[simp]
theorem homMk_self (e : M ⟶ X) [IsIso e] {hl : Wₗ e} {hr : Wᵣ e} :
    homMk e hl e hr = 𝟙 (mk Wₗ Wᵣ X) := by
  rw [← homMk_id, homMk_eq_homMk_iff]
  exact ⟨asIso e, by simp, by simp⟩

/-- A span represents the identity exactly when its two legs are the same isomorphism. -/
theorem homMk_eq_id_iff {l r : M ⟶ X} {hl : Wₗ l} {hr : Wᵣ r} :
    homMk l hl r hr = 𝟙 (mk Wₗ Wᵣ X) ↔ IsIso l ∧ l = r := by
  constructor
  · rw [← homMk_id, homMk_eq_homMk_iff]
    rintro ⟨e, hl, hr⟩
    simp only [Category.comp_id] at hl hr
    subst hl hr
    exact ⟨inferInstance, rfl⟩
  · rintro ⟨_, rfl⟩
    exact homMk_self l

/-- The isomorphism of correspondences attached to an isomorphism `e` of `C`. -/
noncomputable def ofIso (e : X ≅ Y) : mk Wₗ Wᵣ X ≅ mk Wₗ Wᵣ Y where
  hom := ofHom e.hom (IsStableUnderBaseChangeAgainst.of_isIso Wᵣ Wₗ e.hom)
  inv := ofHom e.inv (IsStableUnderBaseChangeAgainst.of_isIso Wᵣ Wₗ e.inv)
  hom_inv_id := by simp [← ofHom_comp]
  inv_hom_id := by simp [← ofHom_comp]

@[simp]
theorem ofIso_hom (e : X ≅ Y) :
    (ofIso e : mk Wₗ Wᵣ X ≅ mk Wₗ Wᵣ Y).hom =
      ofHom e.hom (IsStableUnderBaseChangeAgainst.of_isIso Wᵣ Wₗ e.hom) :=
  (rfl)

@[simp]
theorem ofIso_inv (e : X ≅ Y) :
    (ofIso e : mk Wₗ Wᵣ X ≅ mk Wₗ Wᵣ Y).inv =
      ofHom e.inv (IsStableUnderBaseChangeAgainst.of_isIso Wᵣ Wₗ e.inv) :=
  (rfl)

@[simp]
theorem ofIso_refl (X : C) : ofIso (Iso.refl X) = Iso.refl (mk Wₗ Wᵣ X) := by
  ext
  exact ofHom_id X

@[simp]
theorem ofIso_trans (e : X ≅ Y) (f : Y ≅ Z) :
    ofIso (e ≪≫ f) = (ofIso e ≪≫ ofIso f : mk Wₗ Wᵣ X ≅ mk Wₗ Wᵣ Z) := by
  ext
  exact ofHom_comp _ _

@[simp]
theorem ofIso_symm (e : X ≅ Y) :
    ofIso e.symm = (ofIso e : mk Wₗ Wᵣ X ≅ mk Wₗ Wᵣ Y).symm := by
  ext
  simp

/-- For an isomorphism `e` of `C`, the reversed morphism `e.hom` is the inverse of `ofIso e`. -/
@[simp]
theorem ofHomRev_hom (e : X ≅ Y) :
    ofHomRev e.hom (IsStableUnderBaseChangeAgainst.of_isIso Wₗ Wᵣ e.hom) =
      (ofIso e : mk Wₗ Wᵣ X ≅ mk Wₗ Wᵣ Y).inv := by
  rw [ofIso_inv, ← homMk_id_right _ _ (Wᵣ.id_mem _), ← homMk_id_left (Wₗ.id_mem _),
    homMk_eq_homMk_iff]
  exact ⟨e, by simp, by simp⟩

/-- For an isomorphism `e` of `C`, the reversed morphism `e.inv` is `ofIso e`. -/
@[simp]
theorem ofHomRev_inv (e : X ≅ Y) :
    ofHomRev e.inv (IsStableUnderBaseChangeAgainst.of_isIso Wₗ Wᵣ e.inv) =
      (ofIso e : mk Wₗ Wᵣ X ≅ mk Wₗ Wᵣ Y).hom := by
  rw [ofIso_hom, ← homMk_id_right _ _ (Wᵣ.id_mem _), ← homMk_id_left (Wₗ.id_mem _),
    homMk_eq_homMk_iff]
  exact ⟨e.symm, by simp, by simp⟩

/-- An isomorphism of apices over isomorphisms of the end objects gives a commutative square of
correspondences. -/
theorem homMk_comp_ofIso_hom {X' Y' N : C} {l : M ⟶ X} {hl : Wₗ l} {r : M ⟶ Y} {hr : Wᵣ r}
    {a : N ⟶ X'} {ha : Wₗ a} {b : N ⟶ Y'} {hb : Wᵣ b} {i : X ≅ X'} {j : Y ≅ Y'} (e : M ≅ N)
    (h : l ≫ i.hom = e.hom ≫ a) (h' : r ≫ j.hom = e.hom ≫ b) :
    homMk l hl r hr ≫ (ofIso j).hom = (ofIso i).hom ≫ homMk a ha b hb := by
  rw [← ofHomRev_inv i, ofIso_hom, homMk_comp_ofHom, ofHomRev_comp_homMk]
  refine homMk_eq_homMk_iff.mpr ⟨e, ?_, h'.symm⟩
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end General

section Iso

variable {X Y M : C}

/-- The legs of an invertible correspondence are isomorphisms. -/
private theorem isIso_legs {l : M ⟶ X} {hl : Wₗ l} {r : M ⟶ Y} {hr : Wᵣ r}
    [IsIso (homMk l hl r hr)] : IsIso l ∧ IsIso r := by
  -- An invertible class is an equivalence in the span bicategory, and the legs of an adjoint
  -- span are isomorphisms.
  let S : (⟨X⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨Y⟩ := SpanBicat.mkHom l r hl hr
  obtain ⟨T, hT⟩ : ∃ T : (⟨Y⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨X⟩,
      Truncation.homMk T = inv (homMk l hl r hr) :=
    Truncation.homMk_surjective (inv (homMk l hl r hr))
  obtain ⟨η⟩ : Nonempty (S ≫ T ≅ 𝟙 (⟨X⟩ : SpanBicat C Wₗ Wᵣ)) :=
    Truncation.homMk_eq_homMk_iff.1 (by
      rw [Truncation.homMk_comp, hT, Truncation.homMk_id]
      exact IsIso.hom_inv_id (homMk l hl r hr))
  obtain ⟨ε⟩ : Nonempty (T ≫ S ≅ 𝟙 (⟨Y⟩ : SpanBicat C Wₗ Wᵣ)) :=
    Truncation.homMk_eq_homMk_iff.1 (by
      rw [Truncation.homMk_comp, hT, Truncation.homMk_id]
      exact IsIso.inv_hom_id (homMk l hl r hr))
  exact ⟨SpanBicat.isIso_left_l (Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε).adj,
    SpanBicat.isIso_right_r (Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η).adj⟩

/-- **Invertible correspondences.** A correspondence is an isomorphism exactly when both its legs
are isomorphisms. -/
@[simp]
theorem isIso_homMk_iff {l : M ⟶ X} {hl : Wₗ l} {r : M ⟶ Y}
    {hr : Wᵣ r} : IsIso (homMk l hl r hr) ↔ IsIso l ∧ IsIso r := by
  constructor
  · intro h
    exact isIso_legs (hl := hl) (hr := hr)
  · rintro ⟨_, _⟩
    have h : homMk l hl r hr =
        (ofIso (asIso l) : mk Wₗ Wᵣ M ≅ mk Wₗ Wᵣ X).inv ≫ (ofIso (asIso r)).hom := by
      rw [← ofHomRev_hom, ofIso_hom, ofHomRev_comp_ofHom]
      simp only [asIso_hom]
    rw [h]
    infer_instance

@[simp]
theorem isIso_ofHom_iff {f : X ⟶ Y} {hf : Wᵣ f} :
    IsIso (ofHom f hf : mk Wₗ Wᵣ X ⟶ _) ↔ IsIso f := by
  rw [← homMk_id_left (Wₗ.id_mem X), isIso_homMk_iff]
  exact and_iff_right inferInstance

@[simp]
theorem isIso_ofHomRev_iff {f : X ⟶ Y} {hf : Wₗ f} :
    IsIso (ofHomRev f hf : mk Wₗ Wᵣ Y ⟶ _) ↔ IsIso f := by
  rw [← homMk_id_right _ _ (Wᵣ.id_mem X), isIso_homMk_iff]
  exact and_iff_left inferInstance

/-- **Isomorphisms of correspondences.** A correspondence `X ⟶ Y` is an isomorphism exactly when it
is `ofIso e` for an isomorphism `e` of `C`. -/
theorem isIso_iff_exists_iso (f : mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y) :
    IsIso f ↔ ∃ e : X ≅ Y, f = (ofIso e).hom := by
  refine ⟨fun hf => ?_, fun ⟨e, he⟩ => he ▸ inferInstance⟩
  obtain ⟨M, l, hl, r, hr, rfl⟩ := homMk_surjective f
  obtain ⟨_, _⟩ := isIso_homMk_iff.1 hf
  refine ⟨asIso (inv l ≫ r), ?_⟩
  rw [ofIso_hom, ← homMk_id_left (Wₗ.id_mem _), homMk_eq_homMk_iff]
  exact ⟨asIso l, by simp, by simp⟩

end Iso

section Isomorphisms

variable {E : MorphismProperty C} [E.ContainsIdentities] [E.IsStableUnderComposition]
  [(⊤ : MorphismProperty C).HasPullbacksAgainst E] [E.IsStableUnderBaseChangeAgainst ⊤]

/-- If every morphism of `E` is an isomorphism, the functor
`Cᵒᵖ ⥤ CorrespondenceCat C ⊤ E` that reverses morphisms is an equivalence. -/
theorem isEquivalence_ofHomRevFunctor (hE : E ≤ isomorphisms C) :
    (ofHomRevFunctor (Wₗ := ⊤) (Wᵣ := E) (𝟭 C) fun _ _ _ ↦ trivial).IsEquivalence where
  full := ⟨fun {X Y} f ↦ by
    obtain ⟨M, l, hl, r, hr, rfl⟩ := homMk_surjective (X := X.unop) (Y := Y.unop) f
    have : IsIso r := hE _ hr
    refine ⟨(inv r ≫ l).op, ?_⟩
    simp only [ofHomRevFunctor_map, Functor.id_map, Quiver.Hom.unop_op]
    rw [← homMk_id_right _ _ (E.id_mem _)]
    -- Unfold the identity functor on the source of the reversed map.
    erw [homMk_eq_homMk_iff]
    exact ⟨(asIso r).symm, by simp, by simp⟩⟩
  essSurj := ⟨fun X ↦ ⟨.op X.obj, ⟨Iso.refl X⟩⟩⟩

/-- If all right legs are isomorphisms, the category of correspondences is `Cᵒᵖ`. -/
noncomputable def equivalenceOfLEIsomorphisms (hE : E ≤ isomorphisms C) :
    Cᵒᵖ ≌ CorrespondenceCat C ⊤ E :=
  have := isEquivalence_ofHomRevFunctor hE
  (ofHomRevFunctor (𝟭 C) fun _ _ _ ↦ trivial).asEquivalence

@[simp]
theorem equivalenceOfLEIsomorphisms_functor (hE : E ≤ isomorphisms C) :
    (equivalenceOfLEIsomorphisms hE).functor =
      ofHomRevFunctor (Wₗ := ⊤) (Wᵣ := E) (𝟭 C) fun _ _ _ ↦ trivial :=
  (rfl)

end Isomorphisms

end CorrespondenceCat

end TauCeti.CategoryTheory.Bicategory
