/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.SingleObj
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.TNilpotent.Basic
public import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# T-nilpotence over a one-object category

The correspondence between left ideals of a ring `A` and left morphism ideals of
`SingleObj Aᵐᵒᵖ` identifies their T-nilpotence conditions. For the ring convention see
F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., §28, p. 314.
-/

public section

open CategoryTheory

namespace TauCeti.LeftMorphismIdeal

variable {A : Type*} [Ring A]

/-- An ideal of `A` is left T-nilpotent exactly when its corresponding left morphism ideal
of `SingleObj Aᵐᵒᵖ` is T-nilpotent. -/
@[simp]
theorem isTNilpotent_singleObjOrderIso_iff (I : Ideal A) :
    (singleObjOrderIso A I).IsTNilpotent ↔ IsLeftTNilpotent (I : Set A) := by
  rw [isTNilpotent_iff, isLeftTNilpotent_iff]
  constructor
  · intro h a ha
    let c : ℕ → SingleObj Aᵐᵒᵖ := fun _ ↦ SingleObj.star _
    let f : ∀ i, c i ⟶ c (i + 1) := fun i ↦ MulOpposite.op (a i)
    obtain ⟨n, hn⟩ := h c f fun i ↦ by simpa [f] using ha i
    refine ⟨n, ?_⟩
    simpa [f, hn] using (SingleObj.unop_ofSequence_map_homOfLE_zero f n).symm
  · intro h c f hf
    obtain ⟨n, hn⟩ := h (fun i ↦ MulOpposite.unop (f i)) fun i ↦ by simpa using hf i
    exact ⟨n, MulOpposite.unop_injective <| by
      simpa [SingleObj.unop_ofSequence_map_homOfLE_zero] using hn⟩

end TauCeti.LeftMorphismIdeal
