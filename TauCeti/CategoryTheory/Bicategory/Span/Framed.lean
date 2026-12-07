/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Span.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Framed span morphisms and pullback characterizations

This file develops framed morphisms between spans over arbitrary tight frames in a category `C`
with respect to leg morphism properties `Wₗ` and `Wᵣ`, building on Mathlib's
`CategoryTheory.Span` and `CategoryTheory.Span.SpanBicat` (Robin Carlier,
`Mathlib.CategoryTheory.Bicategory.Span.Basic`). It provides the framed cell calculus needed for
the pseudo double category of spans: isomorphism criteria for span morphisms, pullback
characterization of `SpanBicat.compLiftApex`, vertical and horizontal composition of framed span
morphisms, interchange, all-cell coherence naturality, and leg-postcomposition extensions.

## Main declarations

* `CategoryTheory.Span.isIso_iff_isIso_hom`: a morphism of spans is an isomorphism iff its
  underlying morphism of apexes is an isomorphism.
* `CategoryTheory.Span.SpanBicat.isIso_compLiftApex_iff_isPullback`: `compLiftApex` is an
  isomorphism iff the lifted cone is a pullback square.
* `CategoryTheory.Span.FramedHom`: a framed morphism `S₁ ⟶ S₂` over tight arrows `(f, g)`.
* `CategoryTheory.Span.FramedHom.vcomp`, `CategoryTheory.Span.FramedHom.hcomp`,
  `CategoryTheory.Span.FramedHom.interchange`: vertical and horizontal composition of framed span
  morphisms and the interchange law.
* `CategoryTheory.Span.postcomp`, `CategoryTheory.Span.FramedHom.postcompCell`,
  `CategoryTheory.Span.FramedHom.postcompEquiv`: extension of a span by postcomposing its legs
  and its opcartesian universal property.

* `TauCeti.Span.boolSpanEndEquiv`, `TauCeti.Span.uniqueEndProdSpan`: concrete `Type u`
  non-flatness and rigidity examples.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories 20 (2008), no. 18, 650–738, [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2),
  Examples 2.4, 4.15, 5.6(ii), 6.4, 6.20 (Example 2.3 in the published version).
-/

public section

namespace CategoryTheory.Span

open Limits

variable {C : Type*} [Category* C] {Wₗ Wᵣ : MorphismProperty C}

section IsIso

/-- A morphism of spans whose underlying morphism of apexes is an isomorphism is an isomorphism
of spans. -/
lemma isIso_of_isIso_hom {a b : C} {S₁ S₂ : Span Wₗ Wᵣ a b} (φ : S₁ ⟶ S₂) [IsIso φ.hom] :
    IsIso φ := by
  refine ⟨⟨⟨inv φ.hom, ?_, ?_⟩, ?_, ?_⟩⟩
  · simp [IsIso.inv_comp_eq]
  · simp [IsIso.inv_comp_eq]
  · ext; simp
  · ext; simp

/-- A morphism of spans is an isomorphism iff its underlying morphism of apexes is an
isomorphism. -/
lemma isIso_iff_isIso_hom {a b : C} {S₁ S₂ : Span Wₗ Wᵣ a b} (φ : S₁ ⟶ S₂) :
    IsIso φ ↔ IsIso φ.hom :=
  ⟨fun _ ↦ ⟨⟨(inv φ).hom, by simp [← comp_hom], by simp [← comp_hom]⟩⟩,
    fun _ ↦ isIso_of_isIso_hom φ⟩

end IsIso

namespace SpanBicat

variable [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] [Wₗ.HasPullbacksAgainst Wᵣ]
  [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ] [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ]
  [Wₗ.IsStableUnderComposition] [Wᵣ.IsStableUnderComposition]

/-- The defining square of a composite span in `SpanBicat` is a pullback square. -/
lemma isPullback_compPullbackCone {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    IsPullback (πₗ S₁ S₂) (πᵣ S₁ S₂) S₁.r S₂.l :=
  IsPullback.of_isLimit (isLimitCompPullbackCone S₁ S₂)

/-- A lift `compLiftApex fₗ fᵣ hₘ` into the apex of a composite span is an isomorphism iff the
square `(fₗ, fᵣ, S₁.r, S₂.l)` is a pullback. -/
lemma isIso_compLiftApex_iff_isPullback {X Y Z : SpanBicat C Wₗ Wᵣ} {S₁ : X ⟶ Y} {S₂ : Y ⟶ Z}
    {c : C} (fₗ : c ⟶ S₁.apex) (fᵣ : c ⟶ S₂.apex) (hₘ : fₗ ≫ S₁.r = fᵣ ≫ S₂.l) :
    IsIso (compLiftApex fₗ fᵣ hₘ) ↔ IsPullback fₗ fᵣ S₁.r S₂.l := by
  constructor
  · intro _
    exact (isPullback_compPullbackCone S₁ S₂).of_iso' (asIso (compLiftApex fₗ fᵣ hₘ))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  · intro h
    refine ⟨⟨h.lift (πₗ S₁ S₂) (πᵣ S₁ S₂) (comp_comm S₁ S₂), ?_, ?_⟩⟩
    · apply h.hom_ext
      · simp
      · simp
    · apply comp_hom_ext_apex <;> simp

end SpanBicat

/-- A framed span morphism from `S₁` to `S₂` with tight frames `f : a ⟶ c` and `g : b ⟶ d`:
a morphism of apexes making both leg squares commute. -/
structure FramedHom {a b c d : C} (S₁ : Span Wₗ Wᵣ a b) (S₂ : Span Wₗ Wᵣ c d)
    (f : a ⟶ c) (g : b ⟶ d) where
  /-- The morphism between apexes. -/
  hom : S₁.apex ⟶ S₂.apex
  /-- Compatibility with the left legs and left frame. -/
  hom_l : hom ≫ S₂.l = S₁.l ≫ f := by cat_disch
  /-- Compatibility with the right legs and right frame. -/
  hom_r : hom ≫ S₂.r = S₁.r ≫ g := by cat_disch

namespace FramedHom

attribute [reassoc (attr := simp)] hom_l hom_r
attribute [grind =] hom_l hom_r

/-- Two framed span morphisms with the same boundary are equal iff their apex morphisms agree. -/
@[ext, grind ext]
lemma ext {a b c d : C} {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ c d} {f : a ⟶ c} {g : b ⟶ d}
    {α β : FramedHom S₁ S₂ f g} (h : α.hom = β.hom) : α = β := by
  cases α
  cases β
  grind

/-- Globular framed span morphisms (`f = 𝟙 a`, `g = 𝟙 b`) are equivalent to span morphisms
`S₁ ⟶ S₂`. -/
@[expose, simps]
def globularEquiv {a b : C} (S₁ S₂ : Span Wₗ Wᵣ a b) :
    FramedHom S₁ S₂ (𝟙 a) (𝟙 b) ≃ (S₁ ⟶ S₂) where
  toFun α := ⟨α.hom, by simp, by simp⟩
  invFun φ := ⟨φ.hom, by simp, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tight identity framed span morphism on a span `S`. -/
@[expose, simps]
def id {a b : C} (S : Span Wₗ Wᵣ a b) : FramedHom S S (𝟙 a) (𝟙 b) where
  hom := 𝟙 S.apex

/-- Tight composition of framed span morphisms with supplied composite frames. -/
@[expose, simps]
def vcomp {a b c d e e' : C} {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ c d}
    {S₃ : Span Wₗ Wᵣ e e'} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : FramedHom S₁ S₂ f g) (β : FramedHom S₂ S₃ f' g')
    (hf : f ≫ f' = f'' := by cat_disch) (hg : g ≫ g' = g'' := by cat_disch) :
    FramedHom S₁ S₃ f'' g'' where
  hom := α.hom ≫ β.hom
  hom_l := by rw [Category.assoc, β.hom_l, α.hom_l_assoc, hf]
  hom_r := by rw [Category.assoc, β.hom_r, α.hom_r_assoc, hg]

@[simp]
lemma id_vcomp {a b c d : C} {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : FramedHom S₁ S₂ f g) :
    vcomp (id S₁) α (Category.id_comp f) (Category.id_comp g) = α := by
  ext; simp

@[simp]
lemma vcomp_id {a b c d : C} {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : FramedHom S₁ S₂ f g) :
    vcomp α (id S₂) (Category.comp_id f) (Category.comp_id g) = α := by
  ext; simp

lemma vcomp_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : C}
    {S₀ : Span Wₗ Wᵣ a₀ b₀} {S₁ : Span Wₗ Wᵣ a₁ b₁} {S₂ : Span Wₗ Wᵣ a₂ b₂}
    {S₃ : Span Wₗ Wᵣ a₃ b₃}
    {f₁ : a₀ ⟶ a₁} {g₁ : b₀ ⟶ b₁} {f₂ : a₁ ⟶ a₂} {g₂ : b₁ ⟶ b₂} {f₃ : a₂ ⟶ a₃} {g₃ : b₂ ⟶ b₃}
    {f₁₂ : a₀ ⟶ a₂} {g₁₂ : b₀ ⟶ b₂} {f₂₃ : a₁ ⟶ a₃} {g₂₃ : b₁ ⟶ b₃}
    {f₁₂₃ : a₀ ⟶ a₃} {g₁₂₃ : b₀ ⟶ b₃}
    (α : FramedHom S₀ S₁ f₁ g₁) (β : FramedHom S₁ S₂ f₂ g₂) (γ : FramedHom S₂ S₃ f₃ g₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hg₁₂ : g₁ ≫ g₂ = g₁₂) (hf₂₃ : f₂ ≫ f₃ = f₂₃) (hg₂₃ : g₂ ≫ g₃ = g₂₃)
    (hf : f₁₂ ≫ f₃ = f₁₂₃) (hg : g₁₂ ≫ g₃ = g₁₂₃) (hf' : f₁ ≫ f₂₃ = f₁₂₃) (hg' : g₁ ≫ g₂₃ = g₁₂₃) :
    vcomp (vcomp α β hf₁₂ hg₁₂) γ hf hg = vcomp α (vcomp β γ hf₂₃ hg₂₃) hf' hg' := by
  ext; simp

@[simp]
lemma globularEquiv_id {a b : C} (S : Span Wₗ Wᵣ a b) :
    globularEquiv S S (id S) = 𝟙 S :=
  (rfl)

@[simp]
lemma globularEquiv_vcomp {a b : C} {S₁ S₂ S₃ : Span Wₗ Wᵣ a b}
    (α : FramedHom S₁ S₂ (𝟙 a) (𝟙 b)) (β : FramedHom S₂ S₃ (𝟙 a) (𝟙 b)) :
    globularEquiv S₁ S₃ (vcomp α β (Category.id_comp _) (Category.id_comp _)) =
      globularEquiv S₁ S₂ α ≫ globularEquiv S₂ S₃ β :=
  (rfl)

section UnitCell

variable [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities]

/-- The unit framed span morphism `Span.id a ⟶ Span.id c` associated to a tight arrow `f`. -/
@[expose, simps]
def unitCell {a c : C} (f : a ⟶ c) :
    FramedHom (Span.id (Wₗ := Wₗ) (Wᵣ := Wᵣ) a) (Span.id (Wₗ := Wₗ) (Wᵣ := Wᵣ) c) f f where
  hom := f

@[simp]
lemma unitCell_id (a : C) :
    unitCell (Wₗ := Wₗ) (Wᵣ := Wᵣ) (𝟙 a) = id (Span.id a) :=
  (rfl)

lemma unitCell_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg) :
    vcomp (unitCell (Wₗ := Wₗ) (Wᵣ := Wᵣ) f) (unitCell g) h h = unitCell fg := by
  ext; simpa using h

end UnitCell

section HComp

variable [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] [Wₗ.HasPullbacksAgainst Wᵣ]
  [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ] [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ]
  [Wₗ.IsStableUnderComposition] [Wᵣ.IsStableUnderComposition]

/-- Horizontal composite of framed cells sharing a middle frame `g`, with outer frames
`(f, h)` and top and bottom spans given by composition. -/
noncomputable def hcomp {a b c a' b' c' : C}
    {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ b c} {T₁ : Span Wₗ Wᵣ a' b'} {T₂ : Span Wₗ Wᵣ b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : FramedHom S₁ T₁ f g) (β : FramedHom S₂ T₂ g h) :
    FramedHom (S₁.comp S₂) (T₁.comp T₂) f h where
  hom := SpanBicat.compLiftApex (X := ⟨a'⟩) (Y := ⟨b'⟩) (Z := ⟨c'⟩) (S₁ := T₁) (S₂ := T₂)
    (SpanBicat.πₗ (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) S₁ S₂ ≫ α.hom)
    (SpanBicat.πᵣ (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) S₁ S₂ ≫ β.hom)
    (by
      rw [Category.assoc, α.hom_r, Category.assoc, β.hom_l]
      exact SpanBicat.comp_comm_assoc (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) S₁ S₂ g)
  hom_l := by
    have hT : (T₁.comp T₂).l =
        SpanBicat.πₗ (X := ⟨a'⟩) (Y := ⟨b'⟩) (Z := ⟨c'⟩) T₁ T₂ ≫ T₁.l :=
      SpanBicat.comp_l (X := ⟨a'⟩) (Y := ⟨b'⟩) (Z := ⟨c'⟩) T₁ T₂
    have hS : (S₁.comp S₂).l =
        SpanBicat.πₗ (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) S₁ S₂ ≫ S₁.l :=
      SpanBicat.comp_l (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) S₁ S₂
    rw [hT, hS]
    simp
  hom_r := by
    have hT : (T₁.comp T₂).r =
        SpanBicat.πᵣ (X := ⟨a'⟩) (Y := ⟨b'⟩) (Z := ⟨c'⟩) T₁ T₂ ≫ T₂.r :=
      SpanBicat.comp_r (X := ⟨a'⟩) (Y := ⟨b'⟩) (Z := ⟨c'⟩) T₁ T₂
    have hS : (S₁.comp S₂).r =
        SpanBicat.πᵣ (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) S₁ S₂ ≫ S₂.r :=
      SpanBicat.comp_r (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) S₁ S₂
    rw [hT, hS]
    simp

@[reassoc (attr := simp), grind =]
lemma hcomp_hom_πₗ {a b c a' b' c' : C}
    {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ b c} {T₁ : Span Wₗ Wᵣ a' b'} {T₂ : Span Wₗ Wᵣ b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : FramedHom S₁ T₁ f g) (β : FramedHom S₂ T₂ g h) :
    (hcomp α β).hom ≫ SpanBicat.πₗ (X := ⟨a'⟩) (Y := ⟨b'⟩) (Z := ⟨c'⟩) T₁ T₂ =
      SpanBicat.πₗ (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) S₁ S₂ ≫ α.hom :=
  SpanBicat.compLiftApex_πₗ _ _ _

@[reassoc (attr := simp), grind =]
lemma hcomp_hom_πᵣ {a b c a' b' c' : C}
    {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ b c} {T₁ : Span Wₗ Wᵣ a' b'} {T₂ : Span Wₗ Wᵣ b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : FramedHom S₁ T₁ f g) (β : FramedHom S₂ T₂ g h) :
    (hcomp α β).hom ≫ SpanBicat.πᵣ (X := ⟨a'⟩) (Y := ⟨b'⟩) (Z := ⟨c'⟩) T₁ T₂ =
      SpanBicat.πᵣ (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) S₁ S₂ ≫ β.hom :=
  SpanBicat.compLiftApex_πᵣ _ _ _

@[simp]
lemma id_hcomp_id {a b c : C} (S₁ : Span Wₗ Wᵣ a b) (S₂ : Span Wₗ Wᵣ b c) :
    hcomp (id S₁) (id S₂) = id (S₁.comp S₂) := by
  ext
  apply SpanBicat.comp_hom_ext_apex (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) <;> simp

/-- Interchange law for tight and horizontal composition of framed span morphisms. -/
lemma interchange {a b c a' b' c' a'' b'' c'' : C}
    {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ b c}
    {T₁ : Span Wₗ Wᵣ a' b'} {T₂ : Span Wₗ Wᵣ b' c'}
    {U₁ : Span Wₗ Wᵣ a'' b''} {U₂ : Span Wₗ Wᵣ b'' c''}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {f' : a' ⟶ a''} {g' : b' ⟶ b''} {h' : c' ⟶ c''}
    {f'' : a ⟶ a''} {g'' : b ⟶ b''} {h'' : c ⟶ c''}
    (α : FramedHom S₁ T₁ f g) (α' : FramedHom T₁ U₁ f' g')
    (β : FramedHom S₂ T₂ g h) (β' : FramedHom T₂ U₂ g' h')
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') (hh : h ≫ h' = h'') :
    hcomp (vcomp α α' hf hg) (vcomp β β' hg hh) = vcomp (hcomp α β) (hcomp α' β') hf hh := by
  ext
  apply SpanBicat.comp_hom_ext_apex (X := ⟨a''⟩) (Y := ⟨b''⟩) (Z := ⟨c''⟩) <;> simp

open CategoryTheory.Bicategory

/-- Lift a 2-morphism in `SpanBicat` to a globular `FramedHom`. -/
def _root_.CategoryTheory.Span.SpanBicat.toFramedHom
    {X Y : SpanBicat C Wₗ Wᵣ} {S₁ S₂ : X ⟶ Y} (φ : S₁ ⟶ S₂) :
    FramedHom S₁ S₂ (𝟙 X.of) (𝟙 Y.of) where
  hom := φ.hom

@[simp]
lemma _root_.CategoryTheory.Span.SpanBicat.toFramedHom_eq_globularEquiv_symm
    {X Y : SpanBicat C Wₗ Wᵣ} {S₁ S₂ : X ⟶ Y} (φ : S₁ ⟶ S₂) :
    SpanBicat.toFramedHom φ = (globularEquiv S₁ S₂).symm φ :=
  (rfl)

/-- Naturality of the left unitor of `SpanBicat` against an arbitrary framed span morphism. -/
lemma leftUnitor_naturality {a b c d : C}
    {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : FramedHom S₁ S₂ f g) :
    vcomp (hcomp (unitCell (Wₗ := Wₗ) (Wᵣ := Wᵣ) f) α)
        (SpanBicat.toFramedHom (X := ⟨c⟩) (Y := ⟨d⟩)
          (S₁ := (𝟙 (⟨c⟩ : SpanBicat C Wₗ Wᵣ)) ≫ S₂) (S₂ := S₂)
          (@Bicategory.leftUnitor (SpanBicat C Wₗ Wᵣ) _ ⟨c⟩ ⟨d⟩ S₂).hom)
        (Category.comp_id f) (Category.comp_id g) =
      vcomp
        (SpanBicat.toFramedHom (X := ⟨a⟩) (Y := ⟨b⟩)
          (S₁ := (𝟙 (⟨a⟩ : SpanBicat C Wₗ Wᵣ)) ≫ S₁) (S₂ := S₁)
          (@Bicategory.leftUnitor (SpanBicat C Wₗ Wᵣ) _ ⟨a⟩ ⟨b⟩ S₁).hom)
        α (Category.id_comp f) (Category.id_comp g) := by
  apply FramedHom.ext
  simp only [vcomp_hom, SpanBicat.toFramedHom_eq_globularEquiv_symm,
    FramedHom.globularEquiv_symm_apply_hom, SpanBicat.leftUnitor_hom_hom]
  exact hcomp_hom_πᵣ (unitCell (Wₗ := Wₗ) (Wᵣ := Wᵣ) f) α

/-- Naturality of the right unitor of `SpanBicat` against an arbitrary framed span morphism. -/
lemma rightUnitor_naturality {a b c d : C}
    {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : FramedHom S₁ S₂ f g) :
    vcomp (hcomp α (unitCell (Wₗ := Wₗ) (Wᵣ := Wᵣ) g))
        (SpanBicat.toFramedHom (X := ⟨c⟩) (Y := ⟨d⟩)
          (S₁ := S₂ ≫ (𝟙 (⟨d⟩ : SpanBicat C Wₗ Wᵣ))) (S₂ := S₂)
          (@Bicategory.rightUnitor (SpanBicat C Wₗ Wᵣ) _ ⟨c⟩ ⟨d⟩ S₂).hom)
        (Category.comp_id f) (Category.comp_id g) =
      vcomp
        (SpanBicat.toFramedHom (X := ⟨a⟩) (Y := ⟨b⟩)
          (S₁ := S₁ ≫ (𝟙 (⟨b⟩ : SpanBicat C Wₗ Wᵣ))) (S₂ := S₁)
          (@Bicategory.rightUnitor (SpanBicat C Wₗ Wᵣ) _ ⟨a⟩ ⟨b⟩ S₁).hom)
        α (Category.id_comp f) (Category.id_comp g) := by
  apply FramedHom.ext
  simp only [vcomp_hom, SpanBicat.toFramedHom_eq_globularEquiv_symm,
    FramedHom.globularEquiv_symm_apply_hom, SpanBicat.rightUnitor_hom_hom]
  exact hcomp_hom_πₗ α (unitCell (Wₗ := Wₗ) (Wᵣ := Wᵣ) g)

/-- Naturality of the associator of `SpanBicat` against arbitrary framed span morphisms. -/
lemma associator_naturality {a b c d a' b' c' d' : C}
    {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ b c} {S₃ : Span Wₗ Wᵣ c d}
    {T₁ : Span Wₗ Wᵣ a' b'} {T₂ : Span Wₗ Wᵣ b' c'} {T₃ : Span Wₗ Wᵣ c' d'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
    (α : FramedHom S₁ T₁ f g) (β : FramedHom S₂ T₂ g h) (γ : FramedHom S₃ T₃ h k) :
    vcomp (hcomp (hcomp α β) γ)
        (SpanBicat.toFramedHom (X := ⟨a'⟩) (Y := ⟨d'⟩)
          (S₁ := ((T₁ : (⟨a'⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨b'⟩) ≫ T₂) ≫ T₃)
          (S₂ := (T₁ : (⟨a'⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨b'⟩) ≫
            ((T₂ : (⟨b'⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨c'⟩) ≫ T₃))
          (@Bicategory.associator (SpanBicat C Wₗ Wᵣ) _ ⟨a'⟩ ⟨b'⟩ ⟨c'⟩ ⟨d'⟩ T₁ T₂ T₃).hom)
        (Category.comp_id f) (Category.comp_id k) =
      vcomp
        (SpanBicat.toFramedHom (X := ⟨a⟩) (Y := ⟨d⟩)
          (S₁ := ((S₁ : (⟨a⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨b⟩) ≫ S₂) ≫ S₃)
          (S₂ := (S₁ : (⟨a⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨b⟩) ≫
            ((S₂ : (⟨b⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨c⟩) ≫ S₃))
          (@Bicategory.associator (SpanBicat C Wₗ Wᵣ) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ S₁ S₂ S₃).hom)
        (hcomp α (hcomp β γ)) (Category.id_comp f) (Category.id_comp k) := by
  -- The hcomp projections use Span.comp, whereas the associator uses bicategory composition.
  -- Unfold only CategoryStruct.comp below so rw sees the same span expressions in both APIs.
  apply FramedHom.ext
  apply SpanBicat.comp_hom_ext_apex (X := ⟨a'⟩) (Y := ⟨b'⟩) (Z := ⟨d'⟩)
    (S₁ := T₁) (S₂ := (T₂ : (⟨b'⟩ : SpanBicat C Wₗ Wᵣ) ⟶ ⟨c'⟩) ≫ T₃)
  · simp only [vcomp_hom, SpanBicat.toFramedHom_eq_globularEquiv_symm,
    FramedHom.globularEquiv_symm_apply_hom, Category.assoc]
    rw [SpanBicat.associator_hom_hom_πₗ]
    have hL := hcomp_hom_πₗ (S₁ := S₁.comp S₂) (S₂ := S₃) (T₁ := T₁.comp T₂) (T₂ := T₃)
      (hcomp α β) γ
    have hR := hcomp_hom_πₗ (S₁ := S₁) (S₂ := S₂.comp S₃) (T₁ := T₁) (T₂ := T₂.comp T₃)
      α (hcomp β γ)
    have aS := SpanBicat.associator_hom_hom_πₗ (W := ⟨a⟩) (X := ⟨b⟩) (Y := ⟨c⟩) (Z := ⟨d⟩)
      S₁ S₂ S₃
    dsimp only [CategoryStruct.comp] at hL hR aS ⊢
    rw [← Category.assoc, hL, Category.assoc, hcomp_hom_πₗ α β, ← Category.assoc, ← aS,
      Category.assoc, hR]
  · apply SpanBicat.comp_hom_ext_apex (X := ⟨b'⟩) (Y := ⟨c'⟩) (Z := ⟨d'⟩) (S₁ := T₂) (S₂ := T₃)
    · simp only [vcomp_hom, SpanBicat.toFramedHom_eq_globularEquiv_symm,
    FramedHom.globularEquiv_symm_apply_hom, Category.assoc]
      rw [SpanBicat.associator_hom_hom_πᵣ_πₗ]
      have hL := hcomp_hom_πₗ (S₁ := S₁.comp S₂) (S₂ := S₃) (T₁ := T₁.comp T₂) (T₂ := T₃)
        (hcomp α β) γ
      have hR := hcomp_hom_πᵣ (S₁ := S₁) (S₂ := S₂.comp S₃) (T₁ := T₁) (T₂ := T₂.comp T₃)
        α (hcomp β γ)
      have aS := SpanBicat.associator_hom_hom_πᵣ_πₗ (W := ⟨a⟩) (X := ⟨b⟩) (Y := ⟨c⟩) (Z := ⟨d⟩)
        S₁ S₂ S₃
      dsimp only [CategoryStruct.comp] at hL hR aS ⊢
      rw [← Category.assoc, hL, Category.assoc, hcomp_hom_πᵣ α β, ← Category.assoc, ← aS,
        Category.assoc, reassoc_of% hR, hcomp_hom_πₗ β γ, Category.assoc]
    · simp only [vcomp_hom, SpanBicat.toFramedHom_eq_globularEquiv_symm,
    FramedHom.globularEquiv_symm_apply_hom, Category.assoc]
      rw [SpanBicat.associator_hom_hom_πᵣ_πᵣ]
      have hL := hcomp_hom_πᵣ (S₁ := S₁.comp S₂) (S₂ := S₃) (T₁ := T₁.comp T₂) (T₂ := T₃)
        (hcomp α β) γ
      have hR := hcomp_hom_πᵣ (S₁ := S₁) (S₂ := S₂.comp S₃) (T₁ := T₁) (T₂ := T₂.comp T₃)
        α (hcomp β γ)
      have aS := SpanBicat.associator_hom_hom_πᵣ_πᵣ (W := ⟨a⟩) (X := ⟨b⟩) (Y := ⟨c⟩) (Z := ⟨d⟩)
        S₁ S₂ S₃
      dsimp only [CategoryStruct.comp] at hL hR aS ⊢
      rw [hL, ← Category.assoc, ← aS]
      simp only [Category.assoc, reassoc_of% hR, hcomp_hom_πᵣ]

end HComp

end FramedHom

section Postcomp

variable [Wₗ.IsStableUnderComposition] [Wᵣ.IsStableUnderComposition]

/-- Extend a span `S : a ← s → b` along `(f : a ⟶ c, g : b ⟶ d)` by postcomposing its legs. -/
@[expose, implicit_reducible, simps]
def postcomp {a b c d : C} (S : Span Wₗ Wᵣ a b) (f : a ⟶ c) (g : b ⟶ d)
    (hf : Wₗ f := by trivial) (hg : Wᵣ g := by trivial) : Span Wₗ Wᵣ c d where
  apex := S.apex
  l := S.l ≫ f
  r := S.r ≫ g
  wl := Wₗ.comp_mem _ _ S.wl hf
  wr := Wᵣ.comp_mem _ _ S.wr hg

namespace FramedHom

/-- The canonical framed span morphism from `S` to `S.postcomp f g`. -/
@[expose, simps]
def postcompCell {a b c d : C} (S : Span Wₗ Wᵣ a b) (f : a ⟶ c) (g : b ⟶ d)
    (hf : Wₗ f := by trivial) (hg : Wᵣ g := by trivial) :
    FramedHom S (S.postcomp f g hf hg) f g where
  hom := 𝟙 S.apex

/-- The opcartesian factorization property of `postcompCell`: framed morphisms out of
`S.postcomp f g` correspond bijectively to framed morphisms out of `S` over the composite
frames. -/
@[expose, simps!]
def postcompEquiv {a b c d c' d' : C} (S : Span Wₗ Wᵣ a b) (T : Span Wₗ Wᵣ c' d')
    {f : a ⟶ c} {g : b ⟶ d} {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : Wₗ f) (hg : Wᵣ g) (hf' : f ≫ h = f') (hg' : g ≫ k = g') :
    FramedHom (S.postcomp f g hf hg) T h k ≃ FramedHom S T f' g' where
  toFun φ := (postcompCell S f g hf hg).vcomp φ hf' hg'
  invFun ψ :=
    { hom := ψ.hom
      hom_l := by dsimp [postcomp]; rw [ψ.hom_l, ← hf', Category.assoc]
      hom_r := by dsimp [postcomp]; rw [ψ.hom_r, ← hg', Category.assoc] }
  left_inv φ := by ext; simp
  right_inv ψ := by ext; simp

end FramedHom

end Postcomp

end CategoryTheory.Span

namespace TauCeti.Span

open CategoryTheory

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

end TauCeti.Span
