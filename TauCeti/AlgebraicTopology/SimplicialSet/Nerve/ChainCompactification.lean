/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Compactification
public import TauCeti.CategoryTheory.MorphismProperty.ChainFactorization
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import TauCeti.CategoryTheory.MorphismProperty.DiscreteFactorization

/-!
# Compactifications of maps between finite chains

A simultaneous compactification of a natural transformation `η : F ⟶ G` is a
factorization through a chain `H`, with the maps `F ⟶ H` and `H ⟶ G` in `E₂`
and `E₁` objectwise. Such compactifications form a cofiltered category and hence
have weakly contractible nerve.
-/

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.MorphismProperty.MapFactorizationData

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {E₁ E₂ : MorphismProperty C}
  [E₁.ContainsIdentities] [E₁.IsStableUnderBaseChange]
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)
  {n : ℕ} {F G : ComposableArrows C n} (η : F ⟶ G)

include h₁ hfac

/-- Simultaneous compactifications of a map between finite chains form a cofiltered
category. -/
public theorem isCofiltered_composableArrows :
    IsCofiltered (MapFactorizationData (E₂.functorCategory (Fin (n + 1)))
      (E₁.functorCategory (Fin (n + 1))) η) := by
  have : (E₁.functorCategory (Fin (n + 1))).ContainsIdentities :=
    ⟨fun X j ↦ E₁.id_mem (X.obj j)⟩
  exact isCofiltered (fun _ _ _ ↦ functorCategory_cancel _ h₁)
    (fun _ _ f ↦ exists_factorization_composableArrows h₁ hfac f) η

/-- The nerve of the category of simultaneous compactifications of a map between
finite chains is weakly contractible. -/
public theorem isWeaklyContractible_nerve_composableArrows :
    SSet.IsWeaklyContractible (nerve (MapFactorizationData (E₂.functorCategory (Fin (n + 1)))
      (E₁.functorCategory (Fin (n + 1))) η)) := by
  have := isCofiltered_composableArrows h₁ hfac η
  exact SSet.isWeaklyContractible_nerve_of_isCofiltered _

end CategoryTheory.MorphismProperty.MapFactorizationData
