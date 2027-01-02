/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Pointwise
public import TauCeti.CategoryTheory.Cartesianization.Shape
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Cartesianizations of diagrams over posets

For a diagram on the nonempty upper sets of a poset, being a cartesianization
means being a pointwise right Kan extension of its restriction to the principal
upper sets. We state the universal property at an upper set directly in terms
of the points it contains.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Remark 5.12, Definition 5.21.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace CategoryTheory.Cartesianization

open Shape

variable {P : Type u} [PartialOrder P] [OrderTop P] {C : Type v} [Category.{w} C]

/-- The generating points as a full subcategory of the shape. -/
abbrev inclusion (P : Type u) [PartialOrder P] [OrderTop P] : P ⥤ Shape P :=
  (principal P).monotone.functor

instance : (inclusion P).Full where
  map_surjective f :=
    ⟨homOfLE ((principal P).le_iff_le.mp (leOfHom f)), Subsingleton.elim _ _⟩

/-- The canonical cone on the principal upper sets contained in `U` is limiting. -/
def IsLimitAt (G : Shape P ⥤ C) (U : Shape P) : Prop :=
  Nonempty ((Functor.RightExtension.mk G (𝟙 (inclusion P ⋙ G))).IsPointwiseRightKanExtensionAt U)

/-- A diagram on the shape is a cartesianization if it is a pointwise right Kan
extension of its values at principal upper sets. -/
def IsCartesianization (G : Shape P ⥤ C) : Prop := ∀ U, IsLimitAt G U

/-- The exact squares of the lattice are carried to pullbacks. -/
def IsExact (G : Shape P ⥤ C) : Prop :=
  ∀ U V : Shape P, IsPullback (G.map (homOfLE (inf_le_left (a := U) (b := V))))
    (G.map (homOfLE inf_le_right)) (G.map (homOfLE le_sup_left)) (G.map (homOfLE le_sup_right))

variable {G : Shape P ⥤ C} {U : Shape P}

lemma isLimitAt_iff :
    IsLimitAt G U ↔ ∀ (T : C) (a : ∀ x : P, U ≤ principal P x → (T ⟶ G.obj (principal P x))),
      (∀ x y (hx : U ≤ principal P x) (hy : U ≤ principal P y) (h : x ≤ y),
        a x hx ≫ G.map (homOfLE ((principal P).monotone h)) = a y hy) →
      ∃! l : T ⟶ G.obj U, ∀ x hx, l ≫ G.map (homOfLE hx) = a x hx := by
  rw [IsLimitAt, Functor.RightExtension.nonempty_isPointwiseRightKanExtensionAt_iff_preorder]
  simp only [NatTrans.id_app, Functor.comp_obj, Category.comp_id]
  rfl

lemma IsLimitAt.hom_ext (h : IsLimitAt G U) {T : C} {a b : T ⟶ G.obj U}
    (e : ∀ x (hx : U ≤ principal P x), a ≫ G.map (homOfLE hx) = b ≫ G.map (homOfLE hx)) :
    a = b := by
  have hd : ∀ x y (hx : U ≤ principal P x) (hy : U ≤ principal P y) (h : x ≤ y),
      (b ≫ G.map (homOfLE hx)) ≫ G.map (homOfLE ((principal P).monotone h)) =
        b ≫ G.map (homOfLE hy) := by
    intros
    rw [Category.assoc, ← G.map_comp, homOfLE_comp]
  exact (isLimitAt_iff.mp h T (fun _ hx ↦ b ≫ G.map (homOfLE hx)) hd).unique e (fun _ _ ↦ rfl)

lemma isLimitAt_principal (G : Shape P ⥤ C) (x : P) : IsLimitAt G (principal P x) := by
  refine isLimitAt_iff.mpr fun T a ha ↦ ⟨a x le_rfl, fun y hy ↦ ?_, ?_⟩
  · exact ha x y le_rfl hy ((principal P).le_iff_le.mp hy)
  · intro l hl
    simpa using hl x le_rfl

lemma IsCartesianization.isPointwise (h : IsCartesianization G) :
    Nonempty ((Functor.RightExtension.mk G
      (𝟙 (inclusion P ⋙ G))).IsPointwiseRightKanExtension) :=
  ⟨fun U ↦ Classical.choice (h U)⟩

end CategoryTheory.Cartesianization
