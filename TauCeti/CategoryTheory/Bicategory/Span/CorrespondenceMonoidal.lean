/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Span.Correspondence
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Symmetric tensor on isomorphism classes of spans

For unrestricted correspondences in a category with finite limits, the tensor takes
products of objects, apices and legs. The tensor unit is the terminal object of the
base category. The coherence isomorphisms are the graphs of the cartesian ones.

## References

* C. Heyer and L. Mann, *6-Functor Formalisms and Smooth Representations*,
  Proposition 2.3.3, at the level of the ordinary homotopy category.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory CategoryTheory.CartesianMonoidalCategory

namespace TauCeti.CategoryTheory.Bicategory.CorrespondenceCat

universe v u

variable {C : Type u} [Category.{v} C]

section

variable [CartesianMonoidalCategory C]

private theorem tensorSquare {A B D P A' B' D' P' : C}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ D} {g : B ⟶ D}
    {a' : P' ⟶ A'} {b' : P' ⟶ B'} {f' : A' ⟶ D'} {g' : B' ⟶ D'}
    (s : IsPullback a b f g) (t : IsPullback a' b' f' g') :
    IsPullback (a ⊗ₘ a') (b ⊗ₘ b') (f ⊗ₘ f') (g ⊗ₘ g') := by
  have w : (a ⊗ₘ a') ≫ (f ⊗ₘ f') = (b ⊗ₘ b') ≫ (g ⊗ₘ g') := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, s.w, t.w]
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w (fun c ↦
    lift (s.lift (c.fst ≫ fst _ _) (c.snd ≫ fst _ _) (by
      simpa only [Category.assoc, tensorHom_fst] using
        congrArg (fun k ↦ k ≫ fst D D') c.condition))
      (t.lift (c.fst ≫ snd _ _) (c.snd ≫ snd _ _) (by
        simpa only [Category.assoc, tensorHom_snd] using
          congrArg (fun k ↦ k ≫ snd D D') c.condition))) ?_ ?_ ?_)
  · intro c
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · intro c
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · intro c m hm hn
    apply CartesianMonoidalCategory.hom_ext
    · apply s.hom_ext
      · simpa only [Category.assoc, tensorHom_fst, lift_fst_assoc, IsPullback.lift_fst] using
          congrArg (fun k ↦ k ≫ fst A A') hm
      · simpa only [Category.assoc, tensorHom_fst, lift_fst_assoc, IsPullback.lift_snd] using
          congrArg (fun k ↦ k ≫ fst B B') hn
    · apply t.hom_ext
      · simpa only [Category.assoc, tensorHom_snd, lift_snd_assoc, IsPullback.lift_fst] using
          congrArg (fun k ↦ k ≫ snd A A') hm
      · simpa only [Category.assoc, tensorHom_snd, lift_snd_assoc, IsPullback.lift_snd] using
          congrArg (fun k ↦ k ≫ snd B B') hn

end

variable [HasFiniteLimits C]

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

-- The next four abbreviations only shorten the private calculations of this file.
private abbrev point (X : C) := mk (⊤ : MorphismProperty C) ⊤ X

private abbrev spanHom {X Y M : C} (l : M ⟶ X) (r : M ⟶ Y) : point X ⟶ point Y :=
  homMk (Wₗ := ⊤) (Wᵣ := ⊤) l trivial r trivial

private abbrev graph {X Y : C} (f : X ⟶ Y) : point X ⟶ point Y :=
  ofHom (Wₗ := ⊤) (Wᵣ := ⊤) f trivial

private abbrev graphIso {X Y : C} (e : X ≅ Y) : point X ≅ point Y :=
  ofIso (Wₗ := ⊤) (Wᵣ := ⊤) e

variable {X Y Z X' Y' Z' M N : C}

private def pairRight (l : M ⟶ X) (r : M ⟶ Y) :
    (point X' ⟶ point Y') → (point (X ⊗ X') ⟶ point (Y ⊗ Y')) :=
  homLift (Wₗ := ⊤) (Wᵣ := ⊤)
    (fun _ a _ b _ ↦ spanHom (l ⊗ₘ a) (r ⊗ₘ b)) (by
      intro A B e a _ b _ a' _ b' _ ha hb
      refine homMk_eq_homMk_iff.mpr ⟨Iso.refl M ⊗ᵢ e, ?_, ?_⟩
      · change (𝟙 M ⊗ₘ e.hom) ≫ _ = _
        rw [tensorHom_comp_tensorHom, Category.id_comp, ha]
      · change (𝟙 M ⊗ₘ e.hom) ≫ _ = _
        rw [tensorHom_comp_tensorHom, Category.id_comp, hb])

private theorem pairRight_mk (l : M ⟶ X) (r : M ⟶ Y) (a : N ⟶ X') (b : N ⟶ Y') :
    pairRight l r (spanHom a b) = spanHom (l ⊗ₘ a) (r ⊗ₘ b) := by
  simp only [pairRight, spanHom, homLift_homMk]

/-- The tensor product of two correspondences: the product of the apices and of the legs. -/
def tensorSpanHom :
    (mk (⊤ : MorphismProperty C) ⊤ X ⟶ mk ⊤ ⊤ Y) → (mk ⊤ ⊤ X' ⟶ mk ⊤ ⊤ Y') →
      (mk ⊤ ⊤ (X ⊗ X') ⟶ mk ⊤ ⊤ (Y ⊗ Y')) :=
  homLift (Wₗ := ⊤) (Wᵣ := ⊤) (fun _ l _ r _ ↦ pairRight l r) (by
    intro A B e l _ r _ l' _ r' _ hl hr
    funext g
    obtain ⟨P, a, _, b, _, rfl⟩ := homMk_surjective g
    change pairRight l r (spanHom a b) = pairRight l' r' (spanHom a b)
    rw [pairRight_mk, pairRight_mk]
    refine homMk_eq_homMk_iff.mpr ⟨e ⊗ᵢ Iso.refl P, ?_, ?_⟩
    · change (e.hom ⊗ₘ 𝟙 P) ≫ _ = _
      rw [tensorHom_comp_tensorHom, Category.id_comp, hl]
    · change (e.hom ⊗ₘ 𝟙 P) ≫ _ = _
      rw [tensorHom_comp_tensorHom, Category.id_comp, hr])

/-- The tensor of two correspondences given by spans is the span of the products. -/
@[simp]
theorem tensorSpanHom_homMk (l : M ⟶ X) (r : M ⟶ Y) (a : N ⟶ X') (b : N ⟶ Y') :
    tensorSpanHom (homMk (Wₗ := ⊤) (Wᵣ := ⊤) l trivial r trivial)
      (homMk (Wₗ := ⊤) (Wᵣ := ⊤) a trivial b trivial) =
      homMk (Wₗ := ⊤) (Wᵣ := ⊤) (l ⊗ₘ a) trivial (r ⊗ₘ b) trivial := by
  unfold tensorSpanHom
  exact (congrFun (homLift_homMk _ _ _ _ _ _) _).trans (pairRight_mk l r a b)

-- In the proofs below, `change` states the goal for representatives: the abbreviations and the
-- instance fields are equal to these terms by definition, so a rewrite does not find them.
private theorem tensorSpanHom_comp (f : point X ⟶ point Y) (g : point X' ⟶ point Y')
    (i : point Y ⟶ point Z) (j : point Y' ⟶ point Z') :
    tensorSpanHom f g ≫ tensorSpanHom i j = tensorSpanHom (f ≫ i) (g ≫ j) := by
  obtain ⟨_, l, _, r, _, rfl⟩ := homMk_surjective f
  obtain ⟨_, a, _, b, _, rfl⟩ := homMk_surjective g
  obtain ⟨_, c, _, d, _, rfl⟩ := homMk_surjective i
  obtain ⟨_, e, _, k, _, rfl⟩ := homMk_surjective j
  have s := IsPullback.of_hasPullback r c
  have t := IsPullback.of_hasPullback b e
  change tensorSpanHom (spanHom l r) (spanHom a b) ≫ tensorSpanHom (spanHom c d) (spanHom e k) =
    tensorSpanHom (spanHom l r ≫ spanHom c d) (spanHom a b ≫ spanHom e k)
  rw [tensorSpanHom_homMk, tensorSpanHom_homMk]
  unfold spanHom
  rw [homMk_comp_homMk _ _ _ _ (tensorSquare s t), homMk_comp_homMk _ _ _ _ s,
    homMk_comp_homMk _ _ _ _ t, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  exact (tensorSpanHom_homMk _ _ _ _).symm

private theorem graph_eq_spanHom (f : X ⟶ Y) : graph f = spanHom (𝟙 X) f :=
  (homMk_id_left _ _ _).symm

private theorem tensorSpanHom_graph (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorSpanHom (graph f) (graph g) = graph (f ⊗ₘ g) := by
  rw [graph_eq_spanHom f, graph_eq_spanHom g, tensorSpanHom_homMk, id_tensorHom_id,
    graph_eq_spanHom]

private theorem graph_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    graph f ≫ graph g = graph (f ≫ g) :=
  (ofHom_comp (Wₗ := ⊤) (Wᵣ := ⊤) (f := f) trivial (g := g) trivial).symm

private theorem graph_id (X : C) : graph (𝟙 X) = 𝟙 (point X) :=
  ofHom_id (Wₗ := ⊤) (Wᵣ := ⊤) X

private theorem tensorSpanHom_ids (X Y : C) :
    tensorSpanHom (𝟙 (point X)) (𝟙 (point Y)) = 𝟙 (point (X ⊗ Y)) := by
  rw [← graph_id X, ← graph_id Y, tensorSpanHom_graph, id_tensorHom_id, graph_id]

private theorem naturality {l : M ⟶ X} {r : M ⟶ Y}
    {a : N ⟶ X'} {b : N ⟶ Y'} {i : X ≅ X'} {j : Y ≅ Y'} (e : M ≅ N)
    (hl : l ≫ i.hom = e.hom ≫ a) (hr : r ≫ j.hom = e.hom ≫ b) :
    spanHom l r ≫ (graphIso j).hom = (graphIso i).hom ≫ spanHom a b := by
  unfold spanHom graphIso
  rw [← ofHomRev_inv i, ofIso_hom, homMk_comp_ofHom, ofHomRev_comp_homMk]
  refine homMk_eq_homMk_iff.mpr ⟨e, ?_, hr.symm⟩
  rw [← Category.assoc, ← hl, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem tensorSpanHom_assoc {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (f : point X₁ ⟶ point Y₁) (g : point X₂ ⟶ point Y₂) (h : point X₃ ⟶ point Y₃) :
    tensorSpanHom (tensorSpanHom f g) h ≫ (graphIso (α_ Y₁ Y₂ Y₃)).hom =
      (graphIso (α_ X₁ X₂ X₃)).hom ≫ tensorSpanHom f (tensorSpanHom g h) := by
  obtain ⟨A, l, _, r, _, rfl⟩ := homMk_surjective f
  obtain ⟨B, a, _, b, _, rfl⟩ := homMk_surjective g
  obtain ⟨D, c, _, d, _, rfl⟩ := homMk_surjective h
  change tensorSpanHom (tensorSpanHom (spanHom l r) (spanHom a b)) (spanHom c d) ≫ _ =
    _ ≫ tensorSpanHom (spanHom l r) (tensorSpanHom (spanHom a b) (spanHom c d))
  rw [tensorSpanHom_homMk, tensorSpanHom_homMk, tensorSpanHom_homMk, tensorSpanHom_homMk]
  exact naturality (α_ A B D) (associator_naturality l a c) (associator_naturality r b d)

private theorem tensorSpanHom_swap (f : point X ⟶ point Y) (g : point X' ⟶ point Y') :
    tensorSpanHom f g ≫ (graphIso (β_ Y Y')).hom = (graphIso (β_ X X')).hom ≫
      tensorSpanHom g f := by
  obtain ⟨A, l, _, r, _, rfl⟩ := homMk_surjective f
  obtain ⟨B, a, _, b, _, rfl⟩ := homMk_surjective g
  change tensorSpanHom (spanHom l r) (spanHom a b) ≫ _ = _ ≫
    tensorSpanHom (spanHom a b) (spanHom l r)
  rw [tensorSpanHom_homMk, tensorSpanHom_homMk]
  exact naturality (β_ A B) (braiding_naturality l a) (braiding_naturality r b)

private theorem tensorSpanHom_left (f : point X ⟶ point Y) :
    tensorSpanHom (𝟙 (point (𝟙_ C))) f ≫ (graphIso (λ_ Y)).hom = (graphIso (λ_ X)).hom ≫ f := by
  obtain ⟨A, l, _, r, _, rfl⟩ := homMk_surjective f
  rw [← graph_id]
  rw [graph_eq_spanHom]
  rw [tensorSpanHom_homMk, id_tensorHom, id_tensorHom]
  exact naturality (λ_ A) (leftUnitor_naturality l) (leftUnitor_naturality r)

private theorem tensorSpanHom_right (f : point X ⟶ point Y) :
    tensorSpanHom f (𝟙 (point (𝟙_ C))) ≫ (graphIso (ρ_ Y)).hom = (graphIso (ρ_ X)).hom ≫ f := by
  obtain ⟨A, l, _, r, _, rfl⟩ := homMk_surjective f
  rw [← graph_id]
  rw [graph_eq_spanHom]
  rw [tensorSpanHom_homMk, tensorHom_id, tensorHom_id]
  exact naturality (ρ_ A) (rightUnitor_naturality l) (rightUnitor_naturality r)

private theorem tensorSpanHom_graph_left (X : C) (f : Y ⟶ Z) :
    tensorSpanHom (𝟙 (point X)) (graph f) = graph (X ◁ f) := by
  rw [← graph_id X, tensorSpanHom_graph, id_tensorHom]

private theorem tensorSpanHom_graph_right (f : X ⟶ Y) (Z : C) :
    tensorSpanHom (graph f) (𝟙 (point Z)) = graph (f ▷ Z) := by
  rw [← graph_id Z, tensorSpanHom_graph, tensorHom_id]

private theorem graphIso_hom (e : X ≅ Y) : (graphIso e).hom = graph e.hom := by
  simp [graphIso, graph]
private theorem graphIso_inv (e : X ≅ Y) : (graphIso e).inv = graph e.inv := by
  simp [graphIso, graph]

/-- The product of spans descends to a tensor on the ordinary correspondence category. -/
instance instMonoidalCategory : MonoidalCategory (CorrespondenceCat C ⊤ ⊤) where
  tensorObj X Y := mk ⊤ ⊤ (X.obj ⊗ Y.obj)
  tensorUnit := mk ⊤ ⊤ (𝟙_ C)
  tensorHom f g := tensorSpanHom f g
  whiskerLeft X _ _ g := tensorSpanHom (𝟙 X) g
  whiskerRight f Y := tensorSpanHom f (𝟙 Y)
  associator X Y Z := ofIso (α_ X.obj Y.obj Z.obj)
  leftUnitor X := ofIso (λ_ X.obj)
  rightUnitor X := ofIso (ρ_ X.obj)
  tensorHom_def := by
    intro X Y U V f g
    change tensorSpanHom f g = tensorSpanHom f (𝟙 U) ≫ tensorSpanHom (𝟙 Y) g
    rw [tensorSpanHom_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id X Y := by exact tensorSpanHom_ids X.obj Y.obj
  tensorHom_comp_tensorHom f g i j := by exact tensorSpanHom_comp f g i j
  whiskerLeft_id X Y := by exact tensorSpanHom_ids X.obj Y.obj
  id_whiskerRight X Y := by exact tensorSpanHom_ids X.obj Y.obj
  associator_naturality f g h := by exact tensorSpanHom_assoc f g h
  leftUnitor_naturality f := by exact tensorSpanHom_left f
  rightUnitor_naturality f := by exact tensorSpanHom_right f
  pentagon := by
    intro W X Y Z
    change tensorSpanHom (graphIso (α_ W.obj X.obj Y.obj)).hom (𝟙 (point Z.obj)) ≫
        (graphIso (α_ W.obj (X.obj ⊗ Y.obj) Z.obj)).hom ≫
        tensorSpanHom (𝟙 (point W.obj)) (graphIso (α_ X.obj Y.obj Z.obj)).hom =
      (graphIso (α_ (W.obj ⊗ X.obj) Y.obj Z.obj)).hom ≫
        (graphIso (α_ W.obj X.obj (Y.obj ⊗ Z.obj))).hom
    simp only [graphIso_hom, tensorSpanHom_graph_left, tensorSpanHom_graph_right, graph_comp]
    exact congrArg graph (pentagon W.obj X.obj Y.obj Z.obj)
  triangle := by
    intro X Y
    change (graphIso (α_ X.obj (𝟙_ C) Y.obj)).hom ≫
        tensorSpanHom (𝟙 (point X.obj)) (graphIso (λ_ Y.obj)).hom =
      tensorSpanHom (graphIso (ρ_ X.obj)).hom (𝟙 (point Y.obj))
    simp only [graphIso_hom, tensorSpanHom_graph_left, tensorSpanHom_graph_right, graph_comp]
    exact congrArg graph (triangle X.obj Y.obj)

/-- The symmetry is the graph of the exchange of factors in the base. -/
instance instSymmetricCategory : SymmetricCategory (CorrespondenceCat C ⊤ ⊤) where
  braiding X Y := ofIso (β_ X.obj Y.obj)
  braiding_naturality_right X _ _ f := by exact tensorSpanHom_swap (𝟙 (point X.obj)) f
  braiding_naturality_left f Z := by exact tensorSpanHom_swap f (𝟙 (point Z.obj))
  hexagon_forward := by
    intro X Y Z
    change (graphIso (α_ X.obj Y.obj Z.obj)).hom ≫
        (graphIso (β_ X.obj (Y.obj ⊗ Z.obj))).hom ≫
        (graphIso (α_ Y.obj Z.obj X.obj)).hom =
      tensorSpanHom (graphIso (β_ X.obj Y.obj)).hom (𝟙 (point Z.obj)) ≫
        (graphIso (α_ Y.obj X.obj Z.obj)).hom ≫
        tensorSpanHom (𝟙 (point Y.obj)) (graphIso (β_ X.obj Z.obj)).hom
    simp only [graphIso_hom, tensorSpanHom_graph_left, tensorSpanHom_graph_right, graph_comp]
    exact congrArg graph (hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse := by
    intro X Y Z
    change (graphIso (α_ X.obj Y.obj Z.obj)).inv ≫
        (graphIso (β_ (X.obj ⊗ Y.obj) Z.obj)).hom ≫
        (graphIso (α_ Z.obj X.obj Y.obj)).inv =
      tensorSpanHom (𝟙 (point X.obj)) (graphIso (β_ Y.obj Z.obj)).hom ≫
        (graphIso (α_ X.obj Z.obj Y.obj)).inv ≫
        tensorSpanHom (graphIso (β_ X.obj Z.obj)).hom (𝟙 (point Y.obj))
    simp only [graphIso_hom, graphIso_inv, tensorSpanHom_graph_left, tensorSpanHom_graph_right,
      graph_comp]
    exact congrArg graph (hexagon_reverse X.obj Y.obj Z.obj)
  symmetry := by
    intro X Y
    change (graphIso (β_ X.obj Y.obj)).hom ≫ (graphIso (β_ Y.obj X.obj)).hom =
      𝟙 (point (X.obj ⊗ Y.obj))
    rw [graphIso_hom, graphIso_hom, graph_comp, SymmetricCategory.symmetry, graph_id]

/-- On representatives, tensor takes the binary product of both legs. -/
theorem homMk_tensorHom_homMk (l : M ⟶ X) (r : M ⟶ Y) (a : N ⟶ X') (b : N ⟶ Y') :
    (homMk (Wₗ := ⊤) (Wᵣ := ⊤) l trivial r trivial ⊗ₘ
      homMk (Wₗ := ⊤) (Wᵣ := ⊤) a trivial b trivial) =
      homMk (Wₗ := ⊤) (Wᵣ := ⊤) (l ⊗ₘ a) trivial (r ⊗ₘ b) trivial :=
  by exact tensorSpanHom_homMk l r a b

end TauCeti.CategoryTheory.Bicategory.CorrespondenceCat

