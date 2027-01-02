/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Mates and shifts

Taking the mate of a shift-compatible square preserves shift compatibility when
both adjunctions commute with shifts. This allows the isomorphism locus of an
exchange map between triangulated functors to be tested on generators.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- If both adjunctions commute with shifts, the mate of a shift-compatible square
commutes with shifts. -/
instance commShift_mateEquiv (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : G ⋙ L₂ ⟶ L₁ ⋙ H) (A : Type*) [AddMonoid A]
    [HasShift C A] [HasShift D A] [HasShift E A] [HasShift F A]
    [L₁.CommShift A] [R₁.CommShift A] [L₂.CommShift A] [R₂.CommShift A]
    [G.CommShift A] [H.CommShift A] [adj₁.CommShift A] [adj₂.CommShift A]
    [NatTrans.CommShift α A] :
    NatTrans.CommShift (mateEquiv adj₁ adj₂ α) A := by
  dsimp only [mateEquiv, Equiv.coe_fn_mk]
  infer_instance

end CategoryTheory.Adjunction
