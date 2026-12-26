/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
public import TauCeti.CategoryTheory.EpiMono

/-!
# Transfinite compositions of split monomorphisms

In a category with a terminal object, the split monomorphisms are the morphisms with the left
lifting property against all morphisms to terminal objects. Hence they are stable under transfinite
composition. Dually, in a category with an initial object, a transfinite tower of split
epimorphisms is a split epimorphism.

## Main results

* `CategoryTheory.MorphismProperty.splitMonomorphisms_eq_llp_isTerminal`
* `CategoryTheory.MorphismProperty.isSplitEpi_of_transfiniteCompositions_op`
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty

open Limits

variable (C : Type u) [Category.{v} C]

/-- In a category with a terminal object, the split monomorphisms are the morphisms with the left
lifting property against all morphisms to terminal objects. -/
theorem splitMonomorphisms_eq_llp_isTerminal [HasTerminal C] :
    splitMonomorphisms C =
      llp (fun _ Y _ => Nonempty (IsTerminal Y) : MorphismProperty C) := by
  ext X Y f
  constructor
  · intro (hf : IsSplitMono f) Z T p ⟨hT⟩
    exact ⟨fun {a b} _ => CommSq.HasLift.mk'
      ⟨retraction f ≫ a, IsSplitMono.id_assoc f a, hT.hom_ext _ _⟩⟩
  · intro hf
    have := hf (terminal.from X) ⟨terminalIsTerminal⟩
    have sq : CommSq (𝟙 X) f (terminal.from X) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
    exact IsSplitMono.mk' ⟨sq.lift, sq.fac_left⟩

/-- Split monomorphisms are stable under transfinite composition if there is a terminal object. -/
instance [HasTerminal C] : (splitMonomorphisms C).IsStableUnderTransfiniteComposition.{w} := by
  rw [splitMonomorphisms_eq_llp_isTerminal]
  exact ⟨fun J _ _ _ _ => isStableUnderTransfiniteCompositionOfShape_llp _ J⟩

variable {C}

/-- In a category with an initial object, a transfinite tower of split epimorphisms is a split
epimorphism: if the steps `W` are split epimorphisms and `f.op` is a transfinite composition of
morphisms in `W.op`, then `f` has a section. -/
theorem isSplitEpi_of_transfiniteCompositions_op [HasInitial C] {W : MorphismProperty C}
    (hW : W ≤ splitEpimorphisms C) {X Y : C} {f : X ⟶ Y}
    (hf : transfiniteCompositions.{w} W.op f.op) : IsSplitEpi f := by
  have hop : W.op ≤ splitMonomorphisms Cᵒᵖ := fun A B g hg => by
    have : IsSplitEpi g.unop := hW _ hg
    exact inferInstanceAs (IsSplitMono g.unop.op)
  have : IsSplitMono f.op :=
    (splitMonomorphisms Cᵒᵖ).transfiniteCompositions_le _
      (transfiniteCompositions_monotone hop _ hf)
  exact isSplitEpi_of_isSplitMono_op f

end CategoryTheory.MorphismProperty
