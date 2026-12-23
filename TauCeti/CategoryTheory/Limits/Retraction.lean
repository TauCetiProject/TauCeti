/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Limits and colimits from a retraction of one leg

Let `c` be a cone over a diagram `F`, and let `g : F.obj i ⟶ c.pt` be a retraction of the leg at
`i` that inverts every leg up to transition maps: for each `j` there are `a : k ⟶ i` and
`b : k ⟶ j` with `F.map a ≫ g ≫ c.π.app j = F.map b`. Then `c` is an *absolute* limit cone:
every functor `G` sends it to a limit cone (`CategoryTheory.Limits.IsLimit.mapConeOfRetraction`),
and in particular `c` itself is a limit cone (`CategoryTheory.Limits.IsLimit.ofRetraction`). The
lift of a cone `s` over `F ⋙ G` is `s.π.app i ≫ G.map g`.

Dually, `Quiver.Hom.isColimitOfSequenceOfIsSplitEpi` presents the target of a split
epimorphism as the colimit of the sequence formed by iterating its associated idempotent.
-/

public section

namespace CategoryTheory.Limits.IsLimit

universe v' v u' u w w'

variable {I : Type w} [Category.{w'} I] {C : Type u} [Category.{v} C] {F : I ⥤ C}
  {D : Type u'} [Category.{v'} D]

/-- A cone `c` whose leg at a stage `i` has a retraction `g` inverting all legs up to transition
maps stays a limit cone under every functor `G`: the lift of a cone `s` is `s.π.app i ≫ G.map g`.
-/
def mapConeOfRetraction (G : C ⥤ D) (c : Cone F) {i : I} (g : F.obj i ⟶ c.pt)
    (hg : c.π.app i ≫ g = 𝟙 c.pt)
    (h : ∀ j, ∃ (k : I) (a : k ⟶ i) (b : k ⟶ j), F.map a ≫ g ≫ c.π.app j = F.map b) :
    IsLimit (G.mapCone c) where
  lift s := s.π.app i ≫ G.map g
  fac s j := by
    obtain ⟨k, a, b, hab⟩ := h j
    -- Both sides are `s.π.app k` followed by the image of `F.map b`.
    rw [← s.w b, Functor.comp_map, ← hab]
    simp [← s.w a]
  uniq s m hm := by
    simp [← hm i, ← G.map_comp, hg]

/-- A cone `c` whose leg at a stage `i` has a retraction `g` inverting all legs up to transition
maps is a limit cone. -/
noncomputable def ofRetraction (c : Cone F) {i : I} (g : F.obj i ⟶ c.pt)
    (hg : c.π.app i ≫ g = 𝟙 c.pt)
    (h : ∀ j, ∃ (k : I) (a : k ⟶ i) (b : k ⟶ j), F.map a ≫ g ≫ c.π.app j = F.map b) :
    IsLimit c :=
  isLimitOfReflects (𝟭 C) (mapConeOfRetraction (𝟭 C) c g hg h)

end CategoryTheory.Limits.IsLimit

open CategoryTheory Limits

/-- For a split epimorphism `p : X ⟶ Y`, the sequence on `X` with every successor map
`p ≫ section_ p` has colimit `Y`, with every leg equal to `p`. -/
noncomputable def Quiver.Hom.isColimitOfSequenceOfIsSplitEpi {C : Type*} [Category* C]
    {X Y : C} (p : X ⟶ Y) [IsSplitEpi p] :
    IsColimit (Cocone.mk (F := Functor.ofSequence (X := fun _ ↦ X) (fun _ ↦ p ≫ section_ p))
      Y (NatTrans.ofSequence (fun _ ↦ p) (fun _ ↦ by simp))) :=
  isColimitOfOp <| IsLimit.ofRetraction _ (i := Opposite.op 0) (section_ p).op
    (by simp [← op_comp]) (by
      intro j
      refine ⟨Opposite.op (j.unop + 1), (homOfLE (Nat.zero_le _)).op,
        (homOfLE (Nat.le_add_right j.unop 1)).op, ?_⟩
      apply Quiver.Hom.unop_inj
      -- The section is fixed by every transition from zero to the chosen successor.
      let D := Functor.ofSequence (X := fun _ ↦ X) (fun _ ↦ p ≫ section_ p)
      let s : Cone D := ⟨Y, NatTrans.ofSequence (fun _ ↦ section_ p) (fun _ ↦ by simp [D])⟩
      have h := s.w (homOfLE (Nat.zero_le (j.unop + 1)))
      simp only [s, NatTrans.ofSequence_app] at h
      simp [h, D])
