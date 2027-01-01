/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Span.Correspondence
public import TauCeti.CategoryTheory.Monoidal.Cartesian.MorphismProperty
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# The symmetric tensor product of correspondences

Let `C` be a cartesian monoidal category, and let `Wₗ` and `Wᵣ` be classes of morphisms of `C` such
that the category of correspondences `CorrespondenceCat C Wₗ Wᵣ` is defined. If both classes are
monoidal, this category has a monoidal structure. It takes the products in `C` of objects and of
spans, and its unit is the terminal object `𝟙_ C`. The associator and the unitors are the
correspondences of the ones of `C`. If `C` is braided, the structure is symmetric.

A multiplicative class that is stable under base change is monoidal. So for a category with
pullbacks and such a class `E` the structure exists on `CorrespondenceCat C ⊤ E`.

## Main definitions

All names are in the namespace `TauCeti.CategoryTheory.Bicategory.CorrespondenceCat`.

* `instMonoidalCategory`: the monoidal structure on correspondences.
* `instSymmetricCategory`: its symmetry, if `C` is braided.

## Main results

* `homMk_tensorHom_homMk`: the tensor product of two spans is the span of the products.
* `ofHom_tensorHom_ofHom`, `ofHomRev_tensorHom_ofHomRev`: the correspondence and the reversed
  correspondence of a morphism are compatible with tensor products.
* `associator_eq_ofIso`, `leftUnitor_eq_ofIso`, `rightUnitor_eq_ofIso`, `braiding_eq_ofIso`:
  the coherence isomorphisms are the correspondences of the ones of `C`.

## References

* C. Heyer and L. Mann, *6-Functor Formalisms and Smooth Representations*,
  [arXiv:2410.13038](https://arxiv.org/abs/2410.13038), Proposition 2.3.3, at the level of the
  ordinary homotopy category.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Span

namespace TauCeti.CategoryTheory.Bicategory.CorrespondenceCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {Wₗ Wᵣ : MorphismProperty C} [Wₗ.IsMonoidal] [Wᵣ.IsMonoidal] [Wₗ.HasPullbacksAgainst Wᵣ]
  [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ] [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ]

variable {X Y Z X' Y' Z' M N : C}

/-- The tensor product of two correspondences, on objects of the form `mk Wₗ Wᵣ X`. This is the
implementation of `⊗ₘ`, which is the simp normal form. -/
def tensorSpanHom : (mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y) → (mk Wₗ Wᵣ X' ⟶ mk Wₗ Wᵣ Y') →
    (mk Wₗ Wᵣ (X ⊗ X') ⟶ mk Wₗ Wᵣ (Y ⊗ Y')) :=
  Truncation.homMap₂
    (fun S T ↦ SpanBicat.mkHom (S.l ⊗ₘ T.l) (S.r ⊗ₘ T.r)
      (Wₗ.tensorHom_mem _ _ S.wl T.wl) (Wᵣ.tensorHom_mem _ _ S.wr T.wr))
    fun _ _ e _ _ e' ↦ ⟨SpanBicat.mkIso₂ (SpanBicat.apexIso e ⊗ᵢ SpanBicat.apexIso e')
      ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ _ e.hom.hom_l e'.hom.hom_l))
      ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ _ e.hom.hom_r e'.hom.hom_r))⟩

/-- The tensor product of objects, morphisms and coherence isomorphisms of correspondences. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (CorrespondenceCat C Wₗ Wᵣ) where
  tensorObj X Y := mk Wₗ Wᵣ (X.obj ⊗ Y.obj)
  tensorUnit := mk Wₗ Wᵣ (𝟙_ C)
  tensorHom f g := tensorSpanHom f g
  whiskerLeft X _ _ g := tensorSpanHom (𝟙 X) g
  whiskerRight f Y := tensorSpanHom f (𝟙 Y)
  associator X Y Z := ofIso (α_ X.obj Y.obj Z.obj)
  leftUnitor X := ofIso (λ_ X.obj)
  rightUnitor X := ofIso (ρ_ X.obj)

/-- The implementation `tensorSpanHom` is the tensor product `⊗ₘ` of morphisms. -/
@[simp]
theorem tensorSpanHom_eq_tensorHom (f : mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y) (g : mk Wₗ Wᵣ X' ⟶ mk Wₗ Wᵣ Y') :
    tensorSpanHom f g = f ⊗ₘ g :=
  rfl

/-- The object of `C` underlying a tensor product is the product of the underlying objects. -/
@[simp]
theorem tensorObj_obj (A B : CorrespondenceCat C Wₗ Wᵣ) : (A ⊗ B).obj = A.obj ⊗ B.obj :=
  rfl

/-- The object of `C` underlying the tensor unit is the terminal object. -/
@[simp]
theorem tensorUnit_obj : (𝟙_ (CorrespondenceCat C Wₗ Wᵣ)).obj = 𝟙_ C :=
  rfl

/-- The associator is the correspondence of the associator of `C`. -/
@[simp]
theorem associator_eq_ofIso (A B D : CorrespondenceCat C Wₗ Wᵣ) :
    α_ A B D = ofIso (α_ A.obj B.obj D.obj) :=
  rfl

/-- The left unitor is the correspondence of the left unitor of `C`. -/
@[simp]
theorem leftUnitor_eq_ofIso (A : CorrespondenceCat C Wₗ Wᵣ) : λ_ A = ofIso (λ_ A.obj) :=
  rfl

/-- The right unitor is the correspondence of the right unitor of `C`. -/
@[simp]
theorem rightUnitor_eq_ofIso (A : CorrespondenceCat C Wₗ Wᵣ) : ρ_ A = ofIso (ρ_ A.obj) :=
  rfl

/-- **The tensor product of two spans** is the span of the products of the legs. -/
@[simp]
theorem homMk_tensorHom_homMk (l : M ⟶ X) (hl : Wₗ l) (r : M ⟶ Y) (hr : Wᵣ r)
    (a : N ⟶ X') (ha : Wₗ a) (b : N ⟶ Y') (hb : Wᵣ b) :
    homMk l hl r hr ⊗ₘ homMk a ha b hb =
      homMk (l ⊗ₘ a) (Wₗ.tensorHom_mem _ _ hl ha) (r ⊗ₘ b) (Wᵣ.tensorHom_mem _ _ hr hb) := by
  have h {U V P : C} (p : P ⟶ U) (hp : Wₗ p) (q : P ⟶ V) (hq : Wᵣ q) :
      homMk p hp q hq =
        Truncation.homMk (SpanBicat.mkHom (X := ⟨U⟩) (Y := ⟨V⟩) p q hp hq) :=
    (truncationHomMk_eq_homMk (X := ⟨U⟩) (Y := ⟨V⟩) (SpanBicat.mkHom p q hp hq)).symm
  rw [← tensorSpanHom_eq_tensorHom, h l, h a, h]
  exact Truncation.homMap₂_homMk _ _ _ _

/-- Whiskering a span on the left whiskers both legs. -/
@[simp]
theorem whiskerLeft_homMk (A : CorrespondenceCat C Wₗ Wᵣ) (l : M ⟶ X) (hl : Wₗ l) (r : M ⟶ Y)
    (hr : Wᵣ r) :
    A ◁ homMk l hl r hr =
      homMk (A.obj ◁ l) (Wₗ.whiskerLeft_mem _ _ hl) (A.obj ◁ r) (Wᵣ.whiskerLeft_mem _ _ hr) := by
  have h : A ◁ homMk l hl r hr = 𝟙 (mk Wₗ Wᵣ A.obj) ⊗ₘ homMk l hl r hr := rfl
  rw [h, ← homMk_id, homMk_tensorHom_homMk]
  simp only [id_tensorHom]

/-- Whiskering a span on the right whiskers both legs. -/
@[simp]
theorem homMk_whiskerRight (l : M ⟶ X) (hl : Wₗ l) (r : M ⟶ Y) (hr : Wᵣ r)
    (A : CorrespondenceCat C Wₗ Wᵣ) :
    homMk l hl r hr ▷ A =
      homMk (l ▷ A.obj) (Wₗ.whiskerRight_mem _ hl _) (r ▷ A.obj) (Wᵣ.whiskerRight_mem _ hr _) := by
  have h : homMk l hl r hr ▷ A = homMk l hl r hr ⊗ₘ 𝟙 (mk Wₗ Wᵣ A.obj) := rfl
  rw [h, ← homMk_id, homMk_tensorHom_homMk]
  simp only [tensorHom_id]

/-- The correspondence of a morphism is compatible with tensor products. -/
@[simp]
theorem ofHom_tensorHom_ofHom (f : X ⟶ Y) (hf : Wᵣ f) (g : X' ⟶ Y') (hg : Wᵣ g) :
    (ofHom f hf : mk Wₗ Wᵣ X ⟶ _) ⊗ₘ (ofHom g hg : mk Wₗ Wᵣ X' ⟶ _) =
      ofHom (f ⊗ₘ g) (Wᵣ.tensorHom_mem _ _ hf hg) := by
  rw [← homMk_id_left (Wₗ.id_mem X), ← homMk_id_left (Wₗ.id_mem X'), homMk_tensorHom_homMk]
  simp only [id_tensorHom_id, homMk_id_left]

/-- The reversed correspondence of a morphism is compatible with tensor products. -/
@[simp]
theorem ofHomRev_tensorHom_ofHomRev (f : X ⟶ Y) (hf : Wₗ f) (g : X' ⟶ Y') (hg : Wₗ g) :
    (ofHomRev f hf : mk Wₗ Wᵣ Y ⟶ _) ⊗ₘ (ofHomRev g hg : mk Wₗ Wᵣ Y' ⟶ _) =
      ofHomRev (f ⊗ₘ g) (Wₗ.tensorHom_mem _ _ hf hg) := by
  rw [← homMk_id_right _ _ (Wᵣ.id_mem X), ← homMk_id_right _ _ (Wᵣ.id_mem X'),
    homMk_tensorHom_homMk]
  simp only [id_tensorHom_id, homMk_id_right]

/-- Whiskering the correspondence of a morphism on the left whiskers the morphism. -/
@[simp]
theorem whiskerLeft_ofHom (A : CorrespondenceCat C Wₗ Wᵣ) (f : X ⟶ Y) (hf : Wᵣ f) :
    A ◁ (ofHom f hf : mk Wₗ Wᵣ X ⟶ _) = ofHom (A.obj ◁ f) (Wᵣ.whiskerLeft_mem _ _ hf) := by
  rw [← homMk_id_left (Wₗ.id_mem X), whiskerLeft_homMk]
  simp only [whiskerLeft_id, homMk_id_left]

/-- Whiskering the correspondence of a morphism on the right whiskers the morphism. -/
@[simp]
theorem ofHom_whiskerRight (f : X ⟶ Y) (hf : Wᵣ f) (A : CorrespondenceCat C Wₗ Wᵣ) :
    (ofHom f hf : mk Wₗ Wᵣ X ⟶ _) ▷ A = ofHom (f ▷ A.obj) (Wᵣ.whiskerRight_mem _ hf _) := by
  rw [← homMk_id_left (Wₗ.id_mem X), homMk_whiskerRight]
  simp only [id_whiskerRight, homMk_id_left]

/-- Whiskering the reversed correspondence of a morphism on the left whiskers the morphism. -/
@[simp]
theorem whiskerLeft_ofHomRev (A : CorrespondenceCat C Wₗ Wᵣ) (f : X ⟶ Y) (hf : Wₗ f) :
    A ◁ (ofHomRev f hf : mk Wₗ Wᵣ Y ⟶ _) = ofHomRev (A.obj ◁ f) (Wₗ.whiskerLeft_mem _ _ hf) := by
  rw [← homMk_id_right _ _ (Wᵣ.id_mem X), whiskerLeft_homMk]
  simp only [whiskerLeft_id, homMk_id_right]

/-- Whiskering the reversed correspondence of a morphism on the right whiskers the morphism. -/
@[simp]
theorem ofHomRev_whiskerRight (f : X ⟶ Y) (hf : Wₗ f) (A : CorrespondenceCat C Wₗ Wᵣ) :
    (ofHomRev f hf : mk Wₗ Wᵣ Y ⟶ _) ▷ A = ofHomRev (f ▷ A.obj) (Wₗ.whiskerRight_mem _ hf _) := by
  rw [← homMk_id_right _ _ (Wᵣ.id_mem X), homMk_whiskerRight]
  simp only [id_whiskerRight, homMk_id_right]

/-- An isomorphism of apices over isomorphisms of the end objects gives a commutative square of
correspondences. -/
private theorem homMk_comp_ofIso_hom {l : M ⟶ X} {hl : Wₗ l} {r : M ⟶ Y} {hr : Wᵣ r}
    {a : N ⟶ X'} {ha : Wₗ a} {b : N ⟶ Y'} {hb : Wᵣ b} {i : X ≅ X'} {j : Y ≅ Y'} (e : M ≅ N)
    (h : l ≫ i.hom = e.hom ≫ a) (h' : r ≫ j.hom = e.hom ≫ b) :
    homMk l hl r hr ≫ (ofIso j).hom = (ofIso i).hom ≫ homMk a ha b hb := by
  rw [← ofHomRev_inv i, ofIso_hom, homMk_comp_ofHom, ofHomRev_comp_homMk]
  refine homMk_eq_homMk_iff.mpr ⟨e, ?_, h'.symm⟩
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The interchange law, by the pullback square that is the product of the two pullbacks. -/
private theorem tensorHom_comp_tensorHom_aux (f : mk Wₗ Wᵣ X ⟶ mk Wₗ Wᵣ Y)
    (g : mk Wₗ Wᵣ X' ⟶ mk Wₗ Wᵣ Y') (i : mk Wₗ Wᵣ Y ⟶ mk Wₗ Wᵣ Z)
    (j : mk Wₗ Wᵣ Y' ⟶ mk Wₗ Wᵣ Z') : (f ⊗ₘ g) ≫ (i ⊗ₘ j) = (f ≫ i) ⊗ₘ (g ≫ j) := by
  obtain ⟨_, l, hl, r, hr, rfl⟩ := homMk_surjective f
  obtain ⟨_, a, ha, b, hb, rfl⟩ := homMk_surjective g
  obtain ⟨_, c, hc, d, hd, rfl⟩ := homMk_surjective i
  obtain ⟨_, p, hp, q, hq, rfl⟩ := homMk_surjective j
  have := hasPullback_ofHasPullbacksAgainst hc hr
  have := hasPullback_ofHasPullbacksAgainst hp hb
  have s := (IsPullback.of_hasPullback c r).flip
  have t := (IsPullback.of_hasPullback p b).flip
  simp only [homMk_tensorHom_homMk]
  rw [homMk_comp_homMk hl hr hc hd s, homMk_comp_homMk ha hb hp hq t, homMk_tensorHom_homMk]
  refine (homMk_comp_homMk _ _ _ _ (s.tensorHom t)).trans ?_
  simp only [tensorHom_comp_tensorHom]

/-- The monoidal structure on correspondences given by the products of `C`. -/
instance instMonoidalCategory : MonoidalCategory (CorrespondenceCat C Wₗ Wᵣ) where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    have h := tensorHom_comp_tensorHom_aux f (𝟙 (mk Wₗ Wᵣ X₂.obj)) (𝟙 (mk Wₗ Wᵣ Y₁.obj)) g
    rw [Category.comp_id, Category.id_comp] at h
    exact h.symm
  id_tensorHom_id := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩
    refine Eq.trans ?_ (ofHom_id (X ⊗ Y))
    rw [← ofHom_id X, ← ofHom_id Y, ofHom_tensorHom_ofHom]
    simp only [id_tensorHom_id]
  tensorHom_comp_tensorHom f g i j := by exact tensorHom_comp_tensorHom_aux f g i j
  whiskerLeft_id := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩
    refine Eq.trans ?_ (ofHom_id (X ⊗ Y))
    rw [← ofHom_id Y, whiskerLeft_ofHom]
    simp only [whiskerLeft_id]
  id_whiskerRight := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩
    refine Eq.trans ?_ (ofHom_id (X ⊗ Y))
    rw [← ofHom_id X, ofHom_whiskerRight]
    simp only [id_whiskerRight]
  associator_naturality := by
    rintro ⟨⟨X₁⟩⟩ ⟨⟨X₂⟩⟩ ⟨⟨X₃⟩⟩ ⟨⟨Y₁⟩⟩ ⟨⟨Y₂⟩⟩ ⟨⟨Y₃⟩⟩ f g h
    obtain ⟨A, l, hl, r, hr, rfl⟩ := homMk_surjective f
    obtain ⟨B, a, ha, b, hb, rfl⟩ := homMk_surjective g
    obtain ⟨D, c, hc, d, hd, rfl⟩ := homMk_surjective h
    simp only [homMk_tensorHom_homMk]
    exact homMk_comp_ofIso_hom (α_ A B D) (associator_naturality l a c)
      (associator_naturality r b d)
  leftUnitor_naturality := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ f
    obtain ⟨A, l, hl, r, hr, rfl⟩ := homMk_surjective f
    rw [whiskerLeft_homMk]
    exact homMk_comp_ofIso_hom (λ_ A) (leftUnitor_naturality l) (leftUnitor_naturality r)
  rightUnitor_naturality := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ f
    obtain ⟨A, l, hl, r, hr, rfl⟩ := homMk_surjective f
    rw [homMk_whiskerRight]
    exact homMk_comp_ofIso_hom (ρ_ A) (rightUnitor_naturality l) (rightUnitor_naturality r)
  pentagon := by
    rintro ⟨⟨W⟩⟩ ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ ⟨⟨Z⟩⟩
    simp only [associator_eq_ofIso, ofIso_hom, ofHom_whiskerRight, whiskerLeft_ofHom,
      ← ofHom_comp]
    exact ofHom_inj.2 (pentagon W X Y Z)
  triangle := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩
    simp only [associator_eq_ofIso, leftUnitor_eq_ofIso, rightUnitor_eq_ofIso, ofIso_hom,
      ofHom_whiskerRight, whiskerLeft_ofHom, ← ofHom_comp]
    exact ofHom_inj.2 (triangle X Y)

variable [BraidedCategory C]

/-- The braiding of correspondences is the correspondence of the exchange of factors in `C`. -/
instance instBraidedCategory : BraidedCategory (CorrespondenceCat C Wₗ Wᵣ) where
  braiding A B := ofIso (β_ A.obj B.obj)
  braiding_naturality_right := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ ⟨⟨Z⟩⟩ f
    obtain ⟨A, l, hl, r, hr, rfl⟩ := homMk_surjective f
    rw [whiskerLeft_homMk, homMk_whiskerRight]
    exact homMk_comp_ofIso_hom (β_ X A) (BraidedCategory.braiding_naturality_right X l)
      (BraidedCategory.braiding_naturality_right X r)
  braiding_naturality_left := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ f ⟨⟨Z⟩⟩
    obtain ⟨A, l, hl, r, hr, rfl⟩ := homMk_surjective f
    rw [whiskerLeft_homMk, homMk_whiskerRight]
    exact homMk_comp_ofIso_hom (β_ A Z) (BraidedCategory.braiding_naturality_left l Z)
      (BraidedCategory.braiding_naturality_left r Z)
  hexagon_forward := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ ⟨⟨Z⟩⟩
    simp only [associator_eq_ofIso, ofIso_hom, ofHom_whiskerRight, whiskerLeft_ofHom,
      ← ofHom_comp]
    exact ofHom_inj.2 (BraidedCategory.hexagon_forward X Y Z)
  hexagon_reverse := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ ⟨⟨Z⟩⟩
    simp only [associator_eq_ofIso, ofIso_hom, ofIso_inv, ofHom_whiskerRight, whiskerLeft_ofHom,
      ← ofHom_comp]
    exact ofHom_inj.2 (BraidedCategory.hexagon_reverse X Y Z)

/-- The braiding is the correspondence of the braiding of `C`. -/
@[simp]
theorem braiding_eq_ofIso (A B : CorrespondenceCat C Wₗ Wᵣ) : β_ A B = ofIso (β_ A.obj B.obj) :=
  rfl

/-- The braiding of correspondences is symmetric, since `C` is cartesian monoidal. -/
instance instSymmetricCategory : SymmetricCategory (CorrespondenceCat C Wₗ Wᵣ) where
  symmetry := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩
    simp only [braiding_eq_ofIso, ofIso_hom, ← ofHom_comp]
    exact (ofHom_inj.2 (SymmetricCategory.symmetry X Y)).trans (ofHom_id _)

end TauCeti.CategoryTheory.Bicategory.CorrespondenceCat
