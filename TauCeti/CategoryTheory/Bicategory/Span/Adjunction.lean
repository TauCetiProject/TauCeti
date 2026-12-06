/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Span.Framed
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Companion and conjoint spans, adjunctions, and Beck–Chevalley squares

This file develops companion spans `ofHom f` (`a ← a → b`), conjoint spans `ofHomRev f`
(`b ← a → a`), their framed unit/counit identities, the bicategorical adjunction
`ofHom f ⊣ ofHomRev f` in `SpanBicat C Wₗ Wᵣ`, and the complete classification of all adjunctions
in `SpanBicat C Wₗ Wᵣ`: every adjunction `L ⊣ R` is isomorphic to `ofHom f ⊣ ofHomRev f` for a
unique morphism `f` (under `RespectsIso`). It also proves that the Beck–Chevalley comparison cell
for a commutative square is an isomorphism iff the square is a pullback, and gives concrete `Type u`
non-flatness and rigidity examples.

## Main declarations

* `CategoryTheory.Span.ofHom`, `CategoryTheory.Span.ofHomRev`: companion and conjoint spans of a
  morphism `f : a ⟶ b`.
* `CategoryTheory.Span.SpanBicat.ofHomCompIso`,
  `CategoryTheory.Span.SpanBicat.ofHomRevCompIso`: composition laws for companion and conjoint
  spans.
* `CategoryTheory.Span.SpanBicat.ofHomAdjunction`: the bicategorical adjunction
  `ofHom f ⊣ ofHomRev f`.
* `CategoryTheory.Span.SpanBicat.nonempty_adjunction_iff`,
  `CategoryTheory.Span.SpanBicat.nonempty_adjunction_top_iff`: every adjunction in `SpanBicat` is
  isomorphic to `ofHom f ⊣ ofHomRev f`.
* `CategoryTheory.Span.SpanBicat.commSqComparison`,
  `CategoryTheory.Span.SpanBicat.isIso_commSqComparison_iff_isPullback`,
  `CategoryTheory.Span.SpanBicat.mateEquiv_commSqCompIso`: the Beck–Chevalley comparison cell of a
  commutative square is the mate of the square isomorphism and is invertible iff the square is a
  pullback.
* `CategoryTheory.Span.boolSpanEndEquiv`, `CategoryTheory.Span.uniqueEndProdSpan`: concrete
  `Type u` non-flatness and rigidity examples.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories 20 (2008), no. 18, 650–738, [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2),
  Examples 2.4, 4.15, 5.6(ii), 6.4, 6.20 (Example 2.3 in the published version).
-/

public section

namespace CategoryTheory.Span

open Limits Bicategory

variable {C : Type*} [Category* C] {Wₗ Wᵣ : MorphismProperty C}

section OfHom

/-- The companion span `a ← a → b` of a morphism `f : a ⟶ b`, with legs `𝟙 a` and `f`. -/
@[expose, implicit_reducible, simps (attr := grind =)]
def ofHom [Wₗ.ContainsIdentities] {a b : C} (f : a ⟶ b) (hf : Wᵣ f := by trivial) :
    Span Wₗ Wᵣ a b where
  apex := a
  l := 𝟙 a
  r := f
  wl := MorphismProperty.ContainsIdentities.id_mem _
  wr := hf

/-- The conjoint span `b ← a → a` of a morphism `f : a ⟶ b`, with legs `f` and `𝟙 a`. -/
@[expose, implicit_reducible, simps (attr := grind =)]
def ofHomRev [Wᵣ.ContainsIdentities] {a b : C} (f : a ⟶ b) (hf : Wₗ f := by trivial) :
    Span Wₗ Wᵣ b a where
  apex := a
  l := f
  r := 𝟙 a
  wl := hf
  wr := MorphismProperty.ContainsIdentities.id_mem _

@[simp]
lemma ofHom_id [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] (a : C) :
    ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) (𝟙 a) (MorphismProperty.ContainsIdentities.id_mem (W := Wᵣ) a) =
      Span.id a :=
  (rfl)

@[simp]
lemma ofHomRev_id [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] (a : C) :
    ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) (𝟙 a)
        (MorphismProperty.ContainsIdentities.id_mem (W := Wₗ) a) =
      Span.id a :=
  (rfl)

lemma eq_of_ofHom_iso [Wₗ.ContainsIdentities] {a b : C} {f g : a ⟶ b}
    {hf : Wᵣ f} {hg : Wᵣ g}
    (e : ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≅ ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) : f = g := by
  have hl : e.hom.hom = 𝟙 a := by simpa using e.hom.hom_l
  have hr : e.hom.hom ≫ g = f := by simpa using e.hom.hom_r
  simpa [hl] using hr.symm

lemma eq_of_ofHomRev_iso [Wᵣ.ContainsIdentities] {a b : C} {f g : a ⟶ b}
    {hf : Wₗ f} {hg : Wₗ g}
    (e : ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≅ ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) :
    f = g := by
  have hr : e.hom.hom = 𝟙 a := by simpa using e.hom.hom_r
  have hl : e.hom.hom ≫ g = f := by simpa using e.hom.hom_l
  simpa [hr] using hl.symm

end OfHom

namespace FramedHom

section CompanionConjoint

variable [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities]

/-- The companion unit framed cell `Span.id a ⟶ ofHom f` with frames `(𝟙 a, f)`. -/
@[expose, simps]
def ofHomUnit {a b : C} (f : a ⟶ b) (hf : Wᵣ f := by trivial) :
    FramedHom (Span.id (Wₗ := Wₗ) (Wᵣ := Wᵣ) a) (ofHom f hf) (𝟙 a) f where
  hom := 𝟙 a

/-- The companion counit framed cell `ofHom f ⟶ Span.id b` with frames `(f, 𝟙 b)`. -/
@[expose, simps]
def ofHomCounit {a b : C} (f : a ⟶ b) (hf : Wᵣ f := by trivial) :
    FramedHom (ofHom (Wₗ := Wₗ) f hf) (Span.id (Wₗ := Wₗ) (Wᵣ := Wᵣ) b) f (𝟙 b) where
  hom := f

lemma ofHomUnit_vcomp_ofHomCounit {a b : C} (f : a ⟶ b) (hf : Wᵣ f := by trivial) :
    vcomp (ofHomUnit (Wₗ := Wₗ) f hf) (ofHomCounit f hf) (Category.id_comp f) (Category.comp_id f) =
      unitCell f := by
  ext; simp

/-- The conjoint unit framed cell `Span.id a ⟶ ofHomRev f` with frames `(f, 𝟙 a)`. -/
@[expose, simps]
def ofHomRevUnit {a b : C} (f : a ⟶ b) (hf : Wₗ f := by trivial) :
    FramedHom (Span.id (Wₗ := Wₗ) (Wᵣ := Wᵣ) a) (ofHomRev f hf) f (𝟙 a) where
  hom := 𝟙 a

/-- The conjoint counit framed cell `ofHomRev f ⟶ Span.id b` with frames `(𝟙 b, f)`. -/
@[expose, simps]
def ofHomRevCounit {a b : C} (f : a ⟶ b) (hf : Wₗ f := by trivial) :
    FramedHom (ofHomRev (Wᵣ := Wᵣ) f hf) (Span.id (Wₗ := Wₗ) (Wᵣ := Wᵣ) b) (𝟙 b) f where
  hom := f

lemma ofHomRevUnit_vcomp_ofHomRevCounit {a b : C} (f : a ⟶ b) (hf : Wₗ f := by trivial) :
    vcomp (ofHomRevUnit (Wᵣ := Wᵣ) f hf) (ofHomRevCounit f hf)
        (Category.comp_id f) (Category.id_comp f) =
      unitCell f := by
  ext; simp

section HCompLaws

variable [Wₗ.HasPullbacksAgainst Wᵣ]
  [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ] [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ]
  [Wₗ.IsStableUnderComposition] [Wᵣ.IsStableUnderComposition]

lemma ofHomUnit_hcomp_ofHomCounit {a b : C} (f : a ⟶ b) (hf : Wᵣ f := by trivial) :
    vcomp
        (vcomp
          (SpanBicat.toFramedHom (X := ⟨a⟩) (Y := ⟨b⟩)
            (S₁ := ofHom (Wₗ := Wₗ) f hf)
            (S₂ := (𝟙 (⟨a⟩ : SpanBicat C Wₗ Wᵣ)) ≫ ofHom (Wₗ := Wₗ) f hf)
            (@Bicategory.leftUnitor (SpanBicat C Wₗ Wᵣ) _ ⟨a⟩ ⟨b⟩ (ofHom (Wₗ := Wₗ) f hf)).inv)
          (hcomp (ofHomUnit (Wₗ := Wₗ) f hf) (ofHomCounit f hf))
          (Category.id_comp _) (Category.id_comp _))
        (SpanBicat.toFramedHom (X := ⟨a⟩) (Y := ⟨b⟩)
          (S₁ := ofHom (Wₗ := Wₗ) f hf ≫ (𝟙 (⟨b⟩ : SpanBicat C Wₗ Wᵣ)))
          (S₂ := ofHom (Wₗ := Wₗ) f hf)
          (@Bicategory.rightUnitor (SpanBicat C Wₗ Wᵣ) _ ⟨a⟩ ⟨b⟩ (ofHom (Wₗ := Wₗ) f hf)).hom)
        (Category.id_comp _) (Category.id_comp _) =
      id (ofHom f hf) := by
  ext
  simp only [vcomp_hom, SpanBicat.toFramedHom_hom, SpanBicat.rightUnitor_hom_hom, Category.assoc]
  have h1 : (hcomp (ofHomUnit (Wₗ := Wₗ) f hf) (ofHomCounit f hf)).hom ≫
        SpanBicat.πₗ (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨b⟩)
          (ofHom (Wₗ := Wₗ) f hf) (𝟙 (⟨b⟩ : SpanBicat C Wₗ Wᵣ)) =
      SpanBicat.πₗ (X := ⟨a⟩) (Y := ⟨a⟩) (Z := ⟨b⟩)
          (𝟙 (⟨a⟩ : SpanBicat C Wₗ Wᵣ)) (ofHom (Wₗ := Wₗ) f hf) ≫
        (ofHomUnit (Wₗ := Wₗ) f hf).hom :=
    hcomp_hom_πₗ _ _
  rw [h1, ofHomUnit_hom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf]
  simp

lemma ofHomRevCounit_hcomp_ofHomRevUnit {a b : C} (f : a ⟶ b) (hf : Wₗ f := by trivial) :
    vcomp
        (vcomp
          (SpanBicat.toFramedHom (X := ⟨b⟩) (Y := ⟨a⟩)
            (S₁ := ofHomRev (Wᵣ := Wᵣ) f hf)
            (S₂ := ofHomRev (Wᵣ := Wᵣ) f hf ≫ (𝟙 (⟨a⟩ : SpanBicat C Wₗ Wᵣ)))
            (@Bicategory.rightUnitor (SpanBicat C Wₗ Wᵣ) _ ⟨b⟩ ⟨a⟩
              (ofHomRev (Wᵣ := Wᵣ) f hf)).inv)
          (hcomp (ofHomRevCounit (Wᵣ := Wᵣ) f hf) (ofHomRevUnit f hf))
          (Category.id_comp _) (Category.id_comp _))
        (SpanBicat.toFramedHom (X := ⟨b⟩) (Y := ⟨a⟩)
          (S₁ := (𝟙 (⟨b⟩ : SpanBicat C Wₗ Wᵣ)) ≫ ofHomRev (Wᵣ := Wᵣ) f hf)
          (S₂ := ofHomRev (Wᵣ := Wᵣ) f hf)
          (@Bicategory.leftUnitor (SpanBicat C Wₗ Wᵣ) _ ⟨b⟩ ⟨a⟩
            (ofHomRev (Wᵣ := Wᵣ) f hf)).hom)
        (Category.id_comp _) (Category.id_comp _) =
      id (ofHomRev f hf) := by
  ext
  simp only [vcomp_hom, SpanBicat.toFramedHom_hom, SpanBicat.leftUnitor_hom_hom, Category.assoc]
  have h1 : (hcomp (ofHomRevCounit (Wᵣ := Wᵣ) f hf) (ofHomRevUnit f hf)).hom ≫
        SpanBicat.πᵣ (X := ⟨b⟩) (Y := ⟨b⟩) (Z := ⟨a⟩)
          (𝟙 (⟨b⟩ : SpanBicat C Wₗ Wᵣ)) (ofHomRev (Wᵣ := Wᵣ) f hf) =
      SpanBicat.πᵣ (X := ⟨b⟩) (Y := ⟨a⟩) (Z := ⟨a⟩)
          (ofHomRev (Wᵣ := Wᵣ) f hf) (𝟙 (⟨a⟩ : SpanBicat C Wₗ Wᵣ)) ≫
        (ofHomRevUnit (Wᵣ := Wᵣ) f hf).hom :=
    hcomp_hom_πᵣ _ _
  rw [h1, ofHomRevUnit_hom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf]
  simp

end HCompLaws

end CompanionConjoint

end FramedHom

namespace SpanBicat

section

variable [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] [Wₗ.HasPullbacksAgainst Wᵣ]
  [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ] [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ]
  [Wₗ.IsStableUnderComposition] [Wᵣ.IsStableUnderComposition]

/-- Companion span of a morphism `f : X.of ⟶ Y.of` viewed as a 1-morphism in `SpanBicat`. -/
abbrev ofHom {X Y : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of) (hf : Wᵣ f := by trivial) :
    X ⟶ Y :=
  Span.ofHom f hf

/-- Conjoint span of a morphism `f : X.of ⟶ Y.of` viewed as a 1-morphism in `SpanBicat`. -/
abbrev ofHomRev {X Y : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of) (hf : Wₗ f := by trivial) :
    Y ⟶ X :=
  Span.ofHomRev f hf

/-- Composition of companion spans: `ofHom f ≫ ofHom g ≅ ofHom (f ≫ g)`. -/
noncomputable def ofHomCompIso {X Y Z : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of) (g : Y.of ⟶ Z.of)
    (hf : Wᵣ f := by trivial) (hg : Wᵣ g := by trivial) :
    ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg ≅
      ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) (f ≫ g) (Wᵣ.comp_mem _ _ hf hg) where
  hom := mkHom₂ (πₗ _ _)
    (by simp)
    (by
      have hc : πₗ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) ≫ f =
          πᵣ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) := by
        simpa using comp_comm (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
      simp [comp_r, ← Category.assoc, hc])
  inv := compLift (𝟙 X.of) f (by simp) (by simp) (by simp)
  hom_inv_id := by
    have hc : πₗ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) ≫ f =
        πᵣ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) := by
      simpa using comp_comm (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
    ext <;> simp [hc]
  inv_hom_id := by ext; simp

@[simp]
lemma ofHomCompIso_hom_hom {X Y Z : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of) (g : Y.of ⟶ Z.of)
    (hf : Wᵣ f := by trivial) (hg : Wᵣ g := by trivial) :
    (ofHomCompIso (Wₗ := Wₗ) (Wᵣ := Wᵣ) f g hf hg).hom.hom =
      πₗ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) :=
  (rfl)

@[simp]
lemma ofHomCompIso_inv_hom {X Y Z : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of) (g : Y.of ⟶ Z.of)
    (hf : Wᵣ f := by trivial) (hg : Wᵣ g := by trivial) :
    (ofHomCompIso (Wₗ := Wₗ) (Wᵣ := Wᵣ) f g hf hg).inv.hom =
      compLiftApex (S₁ := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf)
        (S₂ := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) (𝟙 X.of) f (by simp) :=
  (rfl)

/-- Composition of conjoint spans: `ofHomRev g ≫ ofHomRev f ≅ ofHomRev (f ≫ g)`. -/
noncomputable def ofHomRevCompIso {X Y Z : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of) (g : Y.of ⟶ Z.of)
    (hf : Wₗ f := by trivial) (hg : Wₗ g := by trivial) :
    ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg ≫ ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≅
      ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) (f ≫ g) (Wₗ.comp_mem _ _ hf hg) where
  hom := mkHom₂ (πᵣ _ _)
    (by
      have hc : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
            (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) =
          πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
            (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) ≫ f := by
        simpa using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
          (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf)
      simp [comp_l, ← Category.assoc, ← hc])
    (by simp)
  inv := compLift f (𝟙 X.of) (by simp) (by simp) (by simp)
  hom_inv_id := by
    have hc : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
          (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) =
        πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
          (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) ≫ f := by
      simpa using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
        (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf)
    ext <;> simp [hc]
  inv_hom_id := by ext; simp

@[simp]
lemma ofHomRevCompIso_hom_hom {X Y Z : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of) (g : Y.of ⟶ Z.of)
    (hf : Wₗ f := by trivial) (hg : Wₗ g := by trivial) :
    (ofHomRevCompIso (Wₗ := Wₗ) (Wᵣ := Wᵣ) f g hf hg).hom.hom =
      πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) :=
  (rfl)

@[simp]
lemma ofHomRevCompIso_inv_hom {X Y Z : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of) (g : Y.of ⟶ Z.of)
    (hf : Wₗ f := by trivial) (hg : Wₗ g := by trivial) :
    (ofHomRevCompIso (Wₗ := Wₗ) (Wᵣ := Wᵣ) f g hf hg).inv.hom =
      compLiftApex (S₁ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
        (S₂ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) f (𝟙 X.of) (by simp) :=
  (rfl)

/-- Extending a span `S` by postcomposing its legs agrees up to isomorphism with composing with
`ofHomRev f` on the left and `ofHom g` on the right. -/
noncomputable def postcompIso {X Y Z W : SpanBicat C Wₗ Wᵣ}
    (f : X.of ⟶ Z.of) (S : X ⟶ Y) (g : Y.of ⟶ W.of)
    (hf : Wₗ f := by trivial) (hg : Wᵣ g := by trivial) :
    (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ S) ≫ ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg ≅
      (S.postcomp f g hf hg : Z ⟶ W) where
  hom := mkHom₂ (πₗ _ _ ≫ πᵣ _ _)
    (by
      have hc : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) S =
          πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) S ≫ S.l := by
        simpa using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) S
      simp [postcomp, comp_l, ← reassoc_of% hc])
    (by
      have hc : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ S) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) ≫
            πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) S ≫ S.r =
          πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ S) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) := by
        simpa [comp_r] using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ S)
          (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
      simp [postcomp, comp_r, reassoc_of% hc])
  inv := compLift (compLiftApex (S₁ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (S₂ := S)
      S.l (𝟙 S.apex) (by simp)) S.r
    (by simp) (by simp) (by simp)
  hom_inv_id := by
    have hc₁ : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) S =
        πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) S ≫ S.l := by
      simpa using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) S
    have hc₂ : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ S) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) ≫
          πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) S ≫ S.r =
        πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ S) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) := by
      simpa [comp_r] using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ S)
        (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
    apply hom₂_ext
    apply comp_hom_ext_apex
    · apply comp_hom_ext_apex
      · simp [← hc₁]
      · simp
    · simpa [Category.assoc] using hc₂
  inv_hom_id := by
    ext; simp

@[simp]
lemma postcompIso_hom_hom {X Y Z W : SpanBicat C Wₗ Wᵣ}
    (f : X.of ⟶ Z.of) (S : X ⟶ Y) (g : Y.of ⟶ W.of)
    (hf : Wₗ f := by trivial) (hg : Wᵣ g := by trivial) :
    (postcompIso (Wₗ := Wₗ) (Wᵣ := Wᵣ) f S g hf hg).hom.hom =
      πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ S) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg) ≫
        πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) S :=
  (rfl)

@[simp]
lemma postcompIso_inv_hom {X Y Z W : SpanBicat C Wₗ Wᵣ}
    (f : X.of ⟶ Z.of) (S : X ⟶ Y) (g : Y.of ⟶ W.of)
    (hf : Wₗ f := by trivial) (hg : Wᵣ g := by trivial) :
    (postcompIso (Wₗ := Wₗ) (Wᵣ := Wᵣ) f S g hf hg).inv.hom =
      compLiftApex (S₁ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ S)
        (S₂ := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) g hg)
        (compLiftApex (S₁ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (S₂ := S)
          S.l (𝟙 S.apex) (by simp)) S.r (by simp) :=
  (rfl)

/-- Every companion span `ofHom f` is left adjoint to the conjoint span `ofHomRev f` in
`SpanBicat`. -/
noncomputable def ofHomAdjunction {X Y : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of)
    (hᵣ : Wᵣ f := by trivial) (hₗ : Wₗ f := by trivial) :
    Bicategory.Adjunction (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ)
      (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) where
  unit := compLift (𝟙 X.of) (𝟙 X.of) (by simp) (by simp) (by simp)
  counit := mkHom₂ (πₗ _ _ ≫ f)
    (by simp)
    (by
      have hc : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) =
          πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) := by
        simpa using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ)
          (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ)
      simp [hc])
  left_triangle := by
    have hc : πₗ (𝟙 X) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) =
        πᵣ (𝟙 X) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) := by
      simpa using comp_comm (𝟙 X) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ)
    have hc' : πₗ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) (𝟙 Y) ≫ f =
        πᵣ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) (𝟙 Y) := by
      simpa using comp_comm (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) (𝟙 Y)
    have hr : (ρ_ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ)).inv.hom ≫
          πᵣ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) (𝟙 Y) = f := by
      have h' := congrArg ((ρ_ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ)).inv.hom ≫ ·) hc'
      simp only [← Category.assoc, rightUnitor_inv_hom_πₗ, Category.id_comp] at h'
      exact h'.symm
    ext
    · simpa [Bicategory.leftZigzag, bicategoricalComp] using hc
    · simp [Bicategory.leftZigzag, bicategoricalComp, hc, hr]
  right_triangle := by
    have hc : πₗ (𝟙 Y) (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) =
        πᵣ (𝟙 Y) (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) ≫ f := by
      simpa using comp_comm (𝟙 Y) (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ)
    have hc' : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) (𝟙 X) =
        πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) (𝟙 X) := by
      simpa using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) (𝟙 X)
    have hl : (λ_ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ)).inv.hom ≫
          πₗ (𝟙 Y) (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) = f := by
      have h' := congrArg ((λ_ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ)).inv.hom ≫ ·) hc
      simp only [← Category.assoc, leftUnitor_inv_hom_πᵣ, Category.id_comp] at h'
      exact h'
    ext
    · simp [Bicategory.rightZigzag, bicategoricalComp, hl]
    · simpa [Bicategory.rightZigzag, bicategoricalComp] using hc'.symm

@[reassoc (attr := simp)]
lemma ofHomAdjunction_unit_hom_πₗ {X Y : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of)
    (hᵣ : Wᵣ f) (hₗ : Wₗ f) :
    (ofHomAdjunction (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ hₗ).unit.hom ≫
      πₗ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) = 𝟙 X.of :=
  compLiftApex_πₗ _ _ _

@[reassoc (attr := simp)]
lemma ofHomAdjunction_unit_hom_πᵣ {X Y : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of)
    (hᵣ : Wᵣ f) (hₗ : Wₗ f) :
    (ofHomAdjunction (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ hₗ).unit.hom ≫
      πᵣ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) = 𝟙 X.of :=
  compLiftApex_πᵣ _ _ _

@[simp]
lemma ofHomAdjunction_counit_hom {X Y : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of)
    (hᵣ : Wᵣ f) (hₗ : Wₗ f) :
    (ofHomAdjunction (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ hₗ).counit.hom =
      πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) ≫ f :=
  (rfl)

section AdjunctionClassification

variable {X Y : SpanBicat C Wₗ Wᵣ} {L : X ⟶ Y} {R : Y ⟶ X}

/-- For any adjunction `L ⊣ R` in `SpanBicat`, the left leg of `L` has right inverse
`adj.unit.hom ≫ πₗ L R`. -/
@[reassoc]
lemma left_l_comp_unit_πₗ (adj : Bicategory.Adjunction L R) :
    L.l ≫ adj.unit.hom ≫ πₗ L R = 𝟙 L.apex := by
  have h := congrArg (fun φ : (𝟙 X ≫ L : X ⟶ Y) ⟶ L ≫ 𝟙 Y ↦
    (λ_ L).inv.hom ≫ φ.hom ≫ (ρ_ L).hom.hom) adj.left_triangle
  simp only [Bicategory.leftZigzag, bicategoricalComp] at h
  simp at h
  simpa [← Category.assoc] using h

/-- For any adjunction `L ⊣ R` in `SpanBicat`, `adj.unit.hom ≫ πₗ L R` is a left inverse to
`L.l`. -/
lemma unit_πₗ_comp_left_l (adj : Bicategory.Adjunction L R) :
    (adj.unit.hom ≫ πₗ L R) ≫ L.l = 𝟙 X.of := by
  simpa using adj.unit.hom_l

lemma isIso_left_l (adj : Bicategory.Adjunction L R) : IsIso L.l :=
  ⟨adj.unit.hom ≫ πₗ L R, left_l_comp_unit_πₗ adj, unit_πₗ_comp_left_l adj⟩

/-- For any adjunction `L ⊣ R` in `SpanBicat`, the right leg of `R` has right inverse
`adj.unit.hom ≫ πᵣ L R`. -/
@[reassoc]
lemma right_r_comp_unit_πᵣ (adj : Bicategory.Adjunction L R) :
    R.r ≫ adj.unit.hom ≫ πᵣ L R = 𝟙 R.apex := by
  have h := congrArg (fun φ : (R ≫ 𝟙 X : Y ⟶ X) ⟶ 𝟙 Y ≫ R ↦
    (ρ_ R).inv.hom ≫ φ.hom ≫ (λ_ R).hom.hom) adj.right_triangle
  simp only [Bicategory.rightZigzag, bicategoricalComp] at h
  simp at h
  simpa [← Category.assoc] using h

/-- For any adjunction `L ⊣ R` in `SpanBicat`, `adj.unit.hom ≫ πᵣ L R` is a left inverse to
`R.r`. -/
lemma unit_πᵣ_comp_right_r (adj : Bicategory.Adjunction L R) :
    (adj.unit.hom ≫ πᵣ L R) ≫ R.r = 𝟙 X.of := by
  simpa using adj.unit.hom_r

lemma isIso_right_r (adj : Bicategory.Adjunction L R) : IsIso R.r :=
  ⟨adj.unit.hom ≫ πᵣ L R, right_r_comp_unit_πᵣ adj, unit_πᵣ_comp_right_r adj⟩

/-- The underlying morphism `X.of ⟶ Y.of` extracted from an adjunction `L ⊣ R` in `SpanBicat`. -/
noncomputable def adjToHom (adj : Bicategory.Adjunction L R) : X.of ⟶ Y.of :=
  adj.unit.hom ≫ πₗ L R ≫ L.r

lemma adjToHom_eq_right (adj : Bicategory.Adjunction L R) :
    adjToHom adj = adj.unit.hom ≫ πᵣ L R ≫ R.l := by
  rw [adjToHom, comp_comm]

lemma left_l_comp_adjToHom (adj : Bicategory.Adjunction L R) :
    L.l ≫ adjToHom adj = L.r := by
  rw [adjToHom, left_l_comp_unit_πₗ_assoc adj]

lemma right_r_comp_adjToHom (adj : Bicategory.Adjunction L R) :
    R.r ≫ adjToHom adj = R.l := by
  rw [adjToHom_eq_right, right_r_comp_unit_πᵣ_assoc adj]

section RespectsIso

variable [Wₗ.RespectsIso] [Wᵣ.RespectsIso]

omit [Wₗ.RespectsIso] in
lemma adjToHom_mem_right (adj : Bicategory.Adjunction L R) : Wᵣ (adjToHom adj) := by
  have : IsIso L.l := isIso_left_l adj
  rw [← Wᵣ.cancel_left_of_respectsIso L.l (adjToHom adj), left_l_comp_adjToHom adj]
  exact L.wr

omit [Wᵣ.RespectsIso] in
lemma adjToHom_mem_left (adj : Bicategory.Adjunction L R) : Wₗ (adjToHom adj) := by
  have : IsIso R.r := isIso_right_r adj
  rw [← Wₗ.cancel_left_of_respectsIso R.r (adjToHom adj), right_r_comp_adjToHom adj]
  exact R.wl

/-- The canonical isomorphism `L ≅ ofHom (adjToHom adj)`. -/
noncomputable def leftIsoOfHom (adj : Bicategory.Adjunction L R) :
    L ≅ ofHom (Wₗ := Wₗ) (adjToHom adj) (adjToHom_mem_right adj) :=
  mkIso₂
    { hom := L.l
      inv := adj.unit.hom ≫ πₗ L R
      hom_inv_id := left_l_comp_unit_πₗ adj
      inv_hom_id := unit_πₗ_comp_left_l adj }
    (by simp) (by simp [left_l_comp_adjToHom adj])

/-- The canonical isomorphism `R ≅ ofHomRev (adjToHom adj)`. -/
noncomputable def rightIsoOfHomRev (adj : Bicategory.Adjunction L R) :
    R ≅ ofHomRev (Wᵣ := Wᵣ) (adjToHom adj) (adjToHom_mem_left adj) :=
  mkIso₂
    { hom := R.r
      inv := adj.unit.hom ≫ πᵣ L R
      hom_inv_id := right_r_comp_unit_πᵣ adj
      inv_hom_id := unit_πᵣ_comp_right_r adj }
    (by simp [right_r_comp_adjToHom adj]) (by simp)

lemma unit_comp_iso (adj : Bicategory.Adjunction L R) :
    adj.unit ≫ ((leftIsoOfHom adj).hom ▷ R) ≫
        (ofHom (Wₗ := Wₗ) (adjToHom adj) (adjToHom_mem_right adj) ◁
          (rightIsoOfHomRev adj).hom) =
      (ofHomAdjunction (Wₗ := Wₗ) (Wᵣ := Wᵣ) (adjToHom adj)
        (adjToHom_mem_right adj) (adjToHom_mem_left adj)).unit := by
  ext
  · simp only [hom₂_comp_hom, Category.assoc, whiskerLeft_hom_πₗ, ofHomAdjunction_unit_hom_πₗ]
    have hl : (leftIsoOfHom adj).hom.hom = L.l := (rfl)
    rw [whiskerRight_hom_πₗ, hl, ← Category.assoc, unit_πₗ_comp_left_l adj]
  · simp only [hom₂_comp_hom, Category.assoc, whiskerLeft_hom_πᵣ, ofHomAdjunction_unit_hom_πᵣ]
    have hr : (rightIsoOfHomRev adj).hom.hom = R.r := (rfl)
    rw [hr, whiskerRight_hom_πᵣ_assoc, ← Category.assoc, unit_πᵣ_comp_right_r adj]

lemma iso_comp_counit (adj : Bicategory.Adjunction L R) :
    ((rightIsoOfHomRev adj).hom ▷ L) ≫
        (ofHomRev (Wᵣ := Wᵣ) (adjToHom adj) (adjToHom_mem_left adj) ◁
          (leftIsoOfHom adj).hom) ≫
        (ofHomAdjunction (Wₗ := Wₗ) (Wᵣ := Wᵣ) (adjToHom adj)
          (adjToHom_mem_right adj) (adjToHom_mem_left adj)).counit =
      adj.counit := by
  ext
  have hc : adj.counit.hom = πₗ R L ≫ R.l := by
    simpa using adj.counit.hom_l
  simp [rightIsoOfHomRev, right_r_comp_adjToHom adj, hc]

end RespectsIso

end AdjunctionClassification

/-- Construct a bicategorical adjunction `L ⊣ R` from isomorphisms `L ≅ ofHom f` and
`R ≅ ofHomRev f`. -/
noncomputable def adjunctionOfIso {X Y : SpanBicat C Wₗ Wᵣ} {L : X ⟶ Y} {R : Y ⟶ X}
    {f : X.of ⟶ Y.of} {hᵣ : Wᵣ f} {hₗ : Wₗ f}
    (eL : L ≅ ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ)
    (eR : R ≅ ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) :
    Bicategory.Adjunction L R :=
  have hLl : L.l = eL.hom.hom := by simpa using eL.hom.hom_l.symm
  have hRr : R.r = eR.hom.hom := by simpa using eR.hom.hom_r.symm
  have hl : L.l ≫ f = L.r := by rw [hLl]; simpa using eL.hom.hom_r
  have hr : R.r ≫ f = R.l := by rw [hRr]; simpa using eR.hom.hom_l
  { unit := compLift eL.inv.hom eR.inv.hom
      (by simp)
      (by
        have h₁ : eL.inv.hom ≫ L.r = f := by simp
        have h₂ : eR.inv.hom ≫ R.l = f := by simp
        rw [h₁, h₂])
      (by simp)
    counit := mkHom₂ (πₗ R L ≫ R.l)
      (by simp)
      (by
        simp only [Category.assoc, comp_r, id_r]
        have hc : πₗ R L ≫ R.l ≫ 𝟙 Y.of = πᵣ R L ≫ L.r := by
          have hc' : πₗ R L ≫ R.r = πᵣ R L ≫ L.l := comp_comm R L
          simp only [Category.comp_id, ← hr]
          rw [← Category.assoc (πₗ R L) R.r f, hc', Category.assoc, hl]
        exact hc)
    left_triangle := by
      have hcomm : πₗ (𝟙 X) L = πᵣ (𝟙 X) L ≫ L.l := by
        simpa using comp_comm (𝟙 X) L
      have hrL : (ρ_ L).inv.hom ≫ πᵣ L (𝟙 Y) = L.r := by
        have hc : πₗ L (𝟙 Y) ≫ L.r = πᵣ L (𝟙 Y) := by
          simp [comp_comm L (𝟙 Y)]
        have h' := congrArg ((ρ_ L).inv.hom ≫ ·) hc
        simp only [← Category.assoc, rightUnitor_inv_hom_πₗ, Category.id_comp] at h'
        exact h'.symm
      ext
      · simp only [Bicategory.leftZigzag, bicategoricalComp, hom₂_comp_hom, whiskerLeft_hom_πₗ,
          Category.assoc]
        simp [hcomm, hLl]
      · simp [Bicategory.leftZigzag, bicategoricalComp, hrL, hcomm, hl]
    right_triangle := by
      have hlR : (λ_ R).inv.hom ≫ πₗ (𝟙 Y) R = R.l := by
        have hc : πₗ (𝟙 Y) R = πᵣ (𝟙 Y) R ≫ R.l := by
          simpa using comp_comm (𝟙 Y) R
        have h' := congrArg ((λ_ R).inv.hom ≫ ·) hc
        simp only [← Category.assoc, leftUnitor_inv_hom_πᵣ, Category.id_comp] at h'
        exact h'
      have hcomm : πᵣ R (𝟙 X) = πₗ R (𝟙 X) ≫ R.r := by
        simp
      ext
      · simp [Bicategory.rightZigzag, bicategoricalComp, hlR]
      · simp only [Bicategory.rightZigzag, bicategoricalComp, hom₂_comp_hom, Category.assoc]
        simp [hcomm, hRr] }

/-- An adjunction `L ⊣ R` exists in `SpanBicat C Wₗ Wᵣ` iff `L` is isomorphic to a companion
`ofHom f` and `R` is isomorphic to the conjoint `ofHomRev f` for some morphism `f`. -/
theorem nonempty_adjunction_iff [Wₗ.RespectsIso] [Wᵣ.RespectsIso]
    {X Y : SpanBicat C Wₗ Wᵣ} (L : X ⟶ Y) (R : Y ⟶ X) :
    Nonempty (Bicategory.Adjunction L R) ↔
      ∃ (f : X.of ⟶ Y.of) (hᵣ : Wᵣ f) (hₗ : Wₗ f),
        Nonempty (L ≅ ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hᵣ) ∧
          Nonempty (R ≅ ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hₗ) := by
  constructor
  · rintro ⟨adj⟩
    exact ⟨adjToHom adj, adjToHom_mem_right adj, adjToHom_mem_left adj,
      ⟨leftIsoOfHom adj⟩, ⟨rightIsoOfHomRev adj⟩⟩
  · rintro ⟨f, hᵣ, hₗ, ⟨eL⟩, ⟨eR⟩⟩
    exact ⟨adjunctionOfIso eL eR⟩

/-- In the unrestricted span bicategory `SpanBicat C ⊤ ⊤` (in particular for `Type u`),
adjunctions are precisely the pairs isomorphic to `ofHom f ⊣ ofHomRev f`. -/
theorem nonempty_adjunction_top_iff [HasPullbacks C]
    {X Y : SpanBicat C ⊤ ⊤} (L : X ⟶ Y) (R : Y ⟶ X) :
    Nonempty (Bicategory.Adjunction L R) ↔
      ∃ f : X.of ⟶ Y.of,
        Nonempty (L ≅ ofHom (Wₗ := ⊤) (Wᵣ := ⊤) f) ∧
          Nonempty (R ≅ ofHomRev (Wₗ := ⊤) (Wᵣ := ⊤) f) := by
  rw [nonempty_adjunction_iff]
  simp

section BeckChevalley

variable {X' X A' A : SpanBicat C Wₗ Wᵣ}
  {f : A'.of ⟶ X'.of} {h : A'.of ⟶ A.of} {u : X'.of ⟶ X.of} {p : A.of ⟶ X.of}

/-- The canonical Beck–Chevalley comparison 2-cell `ofHomRev f ≫ ofHom h ⟶ ofHom u ≫ ofHomRev p`
associated to a commutative square `f ≫ u = h ≫ p`. -/
noncomputable def commSqComparison (hf : Wₗ f) (hh : Wᵣ h) (hu : Wᵣ u) (hp : Wₗ p)
    (w : f ≫ u = h ≫ p) :
    ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh ⟶
      ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu ≫ ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp :=
  compLift (πₗ _ _ ≫ f) (πᵣ _ _ ≫ h)
    (by simp)
    (by
      rw [Category.assoc, Category.assoc, Span.ofHom_r u hu, Span.ofHomRev_l p hp, w,
        ← Category.assoc, ← Category.assoc]
      have hc : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh) =
          πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh) := by
        simpa using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf)
          (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh)
      rw [hc])
    (by simp)

@[reassoc (attr := simp)]
lemma commSqComparison_hom_πₗ (hf : Wₗ f) (hh : Wᵣ h) (hu : Wᵣ u) (hp : Wₗ p)
    (w : f ≫ u = h ≫ p) :
    (commSqComparison (Wₗ := Wₗ) (Wᵣ := Wᵣ) hf hh hu hp w).hom ≫
        πₗ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu) (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp) =
      πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh) ≫ f :=
  compLiftApex_πₗ _ _ _

@[reassoc (attr := simp)]
lemma commSqComparison_hom_πᵣ (hf : Wₗ f) (hh : Wᵣ h) (hu : Wᵣ u) (hp : Wₗ p)
    (w : f ≫ u = h ≫ p) :
    (commSqComparison (Wₗ := Wₗ) (Wᵣ := Wᵣ) hf hh hu hp w).hom ≫
        πᵣ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu) (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp) =
      πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh) ≫ h :=
  compLiftApex_πᵣ _ _ _

/-- The Beck–Chevalley comparison cell `ofHomRev f ≫ ofHom h ⟶ ofHom u ≫ ofHomRev p` is an
isomorphism iff the commutative square `f ≫ u = h ≫ p` is a pullback. -/
theorem isIso_commSqComparison_iff_isPullback (hf : Wₗ f) (hh : Wᵣ h) (hu : Wᵣ u) (hp : Wₗ p)
    (w : f ≫ u = h ≫ p) :
    IsIso (commSqComparison (Wₗ := Wₗ) (Wᵣ := Wᵣ) hf hh hu hp w) ↔ IsPullback f h u p := by
  have hw : f ≫ (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu).r =
      h ≫ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp).l := by
    simpa using w
  have hfac : (commSqComparison (Wₗ := Wₗ) (Wᵣ := Wᵣ) hf hh hu hp w).hom =
      πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh) ≫
        compLiftApex
          (S₁ := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu)
          (S₂ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp)
          f h hw := by
    apply comp_hom_ext_apex
    · simp
    · simp only [commSqComparison_hom_πᵣ, Category.assoc, compLiftApex_πᵣ]
      have hcomm :
          πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh) =
            πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh) := by
        simpa using comp_comm
          (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf)
          (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh)
      rw [hcomm]
  have hhl : IsIso (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh).l := by
    dsimp [ofHom, Span.ofHom]; exact IsIso.id _
  have hπ : IsIso (πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf)
      (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh)) :=
    (isPullback_compPullbackCone _ _).isIso_fst_of_isIso
  rw [isIso_iff_isIso_hom, hfac]
  constructor
  · intro _
    have : IsIso (compLiftApex
        (S₁ := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu)
        (S₂ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp) f h hw) :=
      IsIso.of_isIso_comp_left
        (πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh)) _
    simpa using (isIso_compLiftApex_iff_isPullback
      (S₁ := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu)
      (S₂ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp) f h hw).mp inferInstance
  · intro hpb
    have : IsIso (compLiftApex
        (S₁ := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu)
        (S₂ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp) f h hw) :=
      (isIso_compLiftApex_iff_isPullback
        (S₁ := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu)
        (S₂ := ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp) f h hw).mpr (by simpa using hpb)
    infer_instance

/-- The composite isomorphism `ofHom h ≫ ofHom p ≅ ofHom f ≫ ofHom u` induced by a commutative
square `f ≫ u = h ≫ p`. -/
noncomputable def commSqCompIso (hh : Wᵣ h) (hp : Wᵣ p) (hf : Wᵣ f) (hu : Wᵣ u)
    (w : f ≫ u = h ≫ p) :
    ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh ≫ ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hp ≅
      ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hf ≫ ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) u hu :=
  ofHomCompIso h p hh hp ≪≫
    mkIso₂ (S := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) (h ≫ p) (Wᵣ.comp_mem _ _ hh hp))
      (S' := ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) (f ≫ u) (Wᵣ.comp_mem _ _ hf hu))
      (Iso.refl _) (by simp) (by simp [w]) ≪≫
    (ofHomCompIso f u hf hu).symm

/-- The Beck–Chevalley comparison cell `commSqComparison` is the mate of `commSqCompIso` under the
companion–conjoint adjunctions `ofHom f ⊣ ofHomRev f` and `ofHom p ⊣ ofHomRev p`. -/
theorem mateEquiv_commSqCompIso (hfᵣ : Wᵣ f) (hfₗ : Wₗ f) (hh : Wᵣ h) (hu : Wᵣ u)
    (hpᵣ : Wᵣ p) (hpₗ : Wₗ p) (w : f ≫ u = h ≫ p) :
    Bicategory.mateEquiv (ofHomAdjunction (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hfᵣ hfₗ)
        (ofHomAdjunction (Wₗ := Wₗ) (Wᵣ := Wᵣ) p hpᵣ hpₗ)
        (commSqCompIso (Wₗ := Wₗ) (Wᵣ := Wᵣ) hh hpᵣ hfᵣ hu w).hom =
      commSqComparison (Wₗ := Wₗ) (Wᵣ := Wᵣ) hfₗ hh hu hpₗ w := by
  have hc : πₗ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hfₗ) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh) =
      πᵣ (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hfₗ) (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh) := by
    simpa using comp_comm (ofHomRev (Wₗ := Wₗ) (Wᵣ := Wᵣ) f hfₗ)
      (ofHom (Wₗ := Wₗ) (Wᵣ := Wᵣ) h hh)
  apply hom₂_ext
  apply comp_hom_ext_apex
  · simp [Bicategory.mateEquiv_apply, Bicategory.Adjunction.homEquiv₁_apply,
      Bicategory.Adjunction.homEquiv₂_apply, commSqCompIso, hc]
  · simp [Bicategory.mateEquiv_apply, Bicategory.Adjunction.homEquiv₁_apply,
      Bicategory.Adjunction.homEquiv₂_apply, commSqCompIso]

end BeckChevalley

end

end SpanBicat

section Examples

/-- The span `PUnit ← ULift Bool → PUnit` in `Type u`. -/
@[expose, implicit_reducible]
def boolSpan : Span (⊤ : MorphismProperty (Type u)) ⊤ PUnit.{u + 1} PUnit.{u + 1} where
  apex := ULift.{u} Bool
  l := ↾fun _ ↦ PUnit.unit
  r := ↾fun _ ↦ PUnit.unit
  wl := trivial
  wr := trivial

/-- Globular endomorphisms of `boolSpan` in `Type u` are in bijection with `Bool → Bool`. -/
@[expose, simps!]
def boolSpanEndEquiv : (boolSpan.{u} ⟶ boolSpan.{u}) ≃ (Bool → Bool) where
  toFun φ b := (φ.hom ⟨b⟩).down
  invFun f := { hom := ↾fun x ↦ ⟨f x.down⟩ }
  left_inv φ := by ext ⟨b⟩; rfl
  right_inv f := rfl

lemma not_subsingleton_boolSpan_end : ¬ Subsingleton (boolSpan.{u} ⟶ boolSpan.{u}) := by
  intro h
  have h1 : (boolSpanEndEquiv.{u}.symm (fun _ ↦ true)) =
      (boolSpanEndEquiv.{u}.symm (fun _ ↦ false)) := Subsingleton.elim _ _
  have h2 := congrFun (congrArg boolSpanEndEquiv.{u} h1) true
  simp at h2

/-- The category of spans from `PUnit` to `PUnit` in `Type u` is not thin. -/
theorem not_isThin_span_type :
    ¬ Quiver.IsThin (Span (⊤ : MorphismProperty (Type u)) ⊤ PUnit.{u + 1} PUnit.{u + 1}) :=
  fun _ ↦ not_subsingleton_boolSpan_end.{u} inferInstance

/-- The product span `X ← X × Y → Y` in `Type u`. -/
@[expose, implicit_reducible]
def prodSpan (X Y : Type u) : Span (⊤ : MorphismProperty (Type u)) ⊤ X Y where
  apex := X × Y
  l := ↾_root_.Prod.fst
  r := ↾_root_.Prod.snd
  wl := trivial
  wr := trivial

/-- Any span `X ← S → Y` in `Type u` has at most one morphism to `prodSpan X Y`. -/
lemma subsingleton_hom_prodSpan {X Y : Type u}
    (S : Span (⊤ : MorphismProperty (Type u)) ⊤ X Y) :
    Subsingleton (S ⟶ prodSpan X Y) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  ext s
  have hl : (φ.hom s).1 = (ψ.hom s).1 := by
    have h1 := congrArg (fun k : S.apex ⟶ X ↦ k s) φ.hom_l
    have h2 := congrArg (fun k : S.apex ⟶ X ↦ k s) ψ.hom_l
    simpa [prodSpan] using h1.trans h2.symm
  have hr : (φ.hom s).2 = (ψ.hom s).2 := by
    have h1 := congrArg (fun k : S.apex ⟶ Y ↦ k s) φ.hom_r
    have h2 := congrArg (fun k : S.apex ⟶ Y ↦ k s) ψ.hom_r
    simpa [prodSpan] using h1.trans h2.symm
  exact Prod.ext hl hr

/-- The product span `X ← X × Y → Y` has a unique globular endomorphism (the identity). -/
@[instance_reducible]
noncomputable def uniqueEndProdSpan (X Y : Type u) :
    Unique (prodSpan X Y ⟶ prodSpan X Y) :=
  @Unique.mk _ ⟨𝟙 (prodSpan X Y)⟩ (fun φ ↦ (subsingleton_hom_prodSpan (prodSpan X Y)).elim φ _)

end Examples

end CategoryTheory.Span
