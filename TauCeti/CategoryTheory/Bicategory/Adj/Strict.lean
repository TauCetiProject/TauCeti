/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adj.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Strictness of the bicategory of specified adjunctions

When a bicategory is strict, composition of its specified adjunctions is strictly
associative and unital, including the units and counits. Consequently its bicategory
of adjunctions is strict as well. This permits specified adjunctions to serve as
vertical arrows in strict double categories.

The equalities `Adj.id_comp`, `Adj.comp_id` and `Adj.assoc` of adjunction arrows are also
stated without heterogeneous equality, as equalities of specified adjunctions transported by
`Adjunction.ofEq` along the corresponding equalities of the adjoints (`Adj.assoc_adj` and its
companions), so that their units and counits can be compared directly.

`TauCeti.Bicategory.adjunctionCategory` supplies this category explicitly on the
original object type, independently of its category of ambient arrows.

The bicategory of adjunctions and its coherence maps are Mathlib's `Bicategory.Adj`.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adj

open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Equal specified adjunction arrows have equal specified adjunctions once the first is
transported along the equalities of the adjoints: their units and counits agree up to the
induced equality 2-cells. -/
theorem Hom.ofEq_adj_of_eq {a b : B} {F G : Hom a b} (e : F = G) (hl : F.l = G.l)
    (hr : F.r = G.r) : F.adj.ofEq hl hr = G.adj := by
  subst e
  ext <;> simp

variable [Bicategory.Strict B] {a b c d : Adj B}

/-- Composing a specified adjunction with the identity on its source recovers all its data. -/
theorem id_comp (f : a ⟶ b) : 𝟙 a ≫ f = f := by
  apply Hom.ext (Bicategory.Strict.id_comp f.l) (Bicategory.Strict.comp_id f.r)
  · simp only [comp_adj, Adjunction.comp, Adjunction.compUnit_eq, id_adj, id_l, id_r, Adjunction.id]
    simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      Bicategory.Strict.associator_eqToIso, id_whiskerLeft, whiskerRight_id]
  · simp only [comp_adj, Adjunction.comp, Adjunction.compCounit_eq, id_adj, id_l, id_r,
      Adjunction.id]
    simp [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso]

/-- Composing a specified adjunction with the identity on its target recovers all its data. -/
theorem comp_id (f : a ⟶ b) : f ≫ 𝟙 b = f := by
  apply Hom.ext (Bicategory.Strict.comp_id f.l) (Bicategory.Strict.id_comp f.r)
  · simp only [comp_adj, Adjunction.comp, Adjunction.compUnit_eq, id_adj, id_l, id_r,
      Adjunction.id]
    simp [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso]
  · simp only [comp_adj, Adjunction.comp, Adjunction.compCounit_eq, id_adj, id_l, id_r,
      Adjunction.id]
    simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      Bicategory.Strict.associator_eqToIso, id_whiskerLeft, whiskerRight_id]

/-- Reassociation of specified adjunctions preserves their units and counits as well as
both adjoints. The right adjoints compose in reverse order. -/
theorem assoc (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (f ≫ g) ≫ h = f ≫ g ≫ h := by
  apply Hom.ext (Bicategory.Strict.assoc f.l g.l h.l)
    (Bicategory.Strict.assoc h.r g.r f.r).symm
  · simp only [comp_adj, Adjunction.comp, Adjunction.compUnit_eq, comp_l, comp_r]
    simp only [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
      comp_whiskerLeft, whiskerRight_comp, whisker_assoc, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, whiskerLeft_eqToHom,
      eqToHom_trans, eqToHom_trans_assoc]
    -- Match the nonstructural factors; the remaining boundary transports are identities.
    repeat' apply heq_comp
    all_goals try rfl
    all_goals first
      | exact (eqToHom_heq_id_dom _ _ _).trans (eqToHom_heq_id_dom _ _ _).symm
      | simp only [Bicategory.Strict.assoc]
  · simp only [comp_adj, Adjunction.comp, Adjunction.compCounit_eq, comp_l, comp_r]
    simp [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
      comp_whiskerLeft, whiskerRight_comp, whisker_assoc, whiskerLeft_comp, Category.assoc]

/-- Composing with an identity on the source, then transporting along the unit laws of the
adjoints, recovers the specified adjunction, including its unit and counit. -/
theorem id_comp_adj (f : a ⟶ b) :
    (𝟙 a ≫ f).adj.ofEq (Bicategory.Strict.id_comp f.l) (Bicategory.Strict.comp_id f.r) =
      f.adj :=
  Hom.ofEq_adj_of_eq (id_comp f) _ _

/-- Composing with an identity on the target, then transporting along the unit laws of the
adjoints, recovers the specified adjunction, including its unit and counit. -/
theorem comp_id_adj (f : a ⟶ b) :
    (f ≫ 𝟙 b).adj.ofEq (Bicategory.Strict.comp_id f.l) (Bicategory.Strict.id_comp f.r) =
      f.adj :=
  Hom.ofEq_adj_of_eq (comp_id f) _ _

/-- The two parenthesized composites of three specified adjunctions have the same specified
adjunction, transported along the reassociations of the left adjoints and of the right
adjoints, which compose in reverse order. -/
theorem assoc_adj (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((f ≫ g) ≫ h).adj.ofEq (Bicategory.Strict.assoc f.l g.l h.l)
        (Bicategory.Strict.assoc h.r g.r f.r).symm = (f ≫ g ≫ h).adj :=
  Hom.ofEq_adj_of_eq (assoc f g h) _ _

/-- For three specified adjunctions, the two parenthesized composites have equal units and
counits, up to the equality 2-cells reassociating their left and right adjoints. -/
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((f ≫ g) ≫ h).adj.unit ≫ eqToHom (congrArg₂ (· ≫ ·) (Bicategory.Strict.assoc f.l g.l h.l)
        (Bicategory.Strict.assoc h.r g.r f.r).symm) = (f ≫ g ≫ h).adj.unit ∧
      eqToHom (congrArg₂ (· ≫ ·) (Bicategory.Strict.assoc h.r g.r f.r).symm
          (Bicategory.Strict.assoc f.l g.l h.l)).symm ≫ ((f ≫ g) ≫ h).adj.counit =
        (f ≫ g ≫ h).adj.counit :=
  ⟨(Adjunction.ofEq_unit _ _ _).symm.trans (congrArg Adjunction.unit (assoc_adj f g h)),
    (Adjunction.ofEq_counit _ _ _).symm.trans (congrArg Adjunction.counit (assoc_adj f g h))⟩

/-- The bicategory of specified adjunctions in a strict bicategory is strict. In particular,
its coherence maps are equality isomorphisms on the full adjunction structures. -/
instance instStrict : Bicategory.Strict (Adj B) where
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply hom₂_ext
    simp only [leftUnitor_hom_τl, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom]
    exact (forget₁.map₂_eqToHom _ _ (id_comp f)).symm
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply hom₂_ext
    simp only [rightUnitor_hom_τl, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom]
    exact (forget₁.map₂_eqToHom _ _ (comp_id f)).symm
  associator_eqToIso f g h := by
    apply Iso.ext
    apply hom₂_ext
    simp only [associator_hom_τl, Bicategory.Strict.associator_eqToIso, eqToIso.hom]
    exact (forget₁.map₂_eqToHom _ _ (assoc f g h)).symm

end CategoryTheory.Bicategory.Adj

namespace TauCeti.Bicategory

open CategoryTheory

/-- The category of specified adjunctions on the original objects of a strict bicategory.
It is supplied explicitly, so it can serve as a separate direction of edges without
installing a competing category instance on the object type. -/
@[expose, instance_reducible]
def adjunctionCategory (B : Type u) [CategoryTheory.Bicategory.{w, v} B]
    [CategoryTheory.Bicategory.Strict B] : Category.{max w v} B where
  Hom a b := CategoryTheory.Bicategory.Adj.Hom a b
  id a := 𝟙 (⟨a⟩ : CategoryTheory.Bicategory.Adj B)
  comp {a _ c} f g := (f ≫ g : (⟨a⟩ : CategoryTheory.Bicategory.Adj B) ⟶ ⟨c⟩)
  id_comp := CategoryTheory.Bicategory.Adj.id_comp
  comp_id := CategoryTheory.Bicategory.Adj.comp_id
  assoc := CategoryTheory.Bicategory.Adj.assoc

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
  [CategoryTheory.Bicategory.Strict B]

/-- The identity edge is the full specified identity adjunction. -/
@[simp]
theorem adjunctionCategory_id (a : B) :
    @CategoryStruct.id B (adjunctionCategory B).toCategoryStruct a =
      CategoryTheory.Bicategory.Adj.Hom.mk (CategoryTheory.Bicategory.Adjunction.id a) := (rfl)

/-- Composition retains the specified composite unit and counit, as well as both adjoints. -/
@[simp]
theorem adjunctionCategory_comp {a b c : B}
    (f : CategoryTheory.Bicategory.Adj.Hom a b) (g : CategoryTheory.Bicategory.Adj.Hom b c) :
    @CategoryStruct.comp B (adjunctionCategory B).toCategoryStruct a b c f g =
      CategoryTheory.Bicategory.Adj.Hom.mk (f.adj.comp g.adj) := (rfl)

end TauCeti.Bicategory
