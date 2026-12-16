/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PreservesFinite

/-!
# Exact functors between stable quasicategories

A functor `F : C ⟶ D` between stable quasicategories preserves finite limits if and only if it
preserves finite colimits (Lurie, *Higher Algebra*, Proposition 1.1.4.1).

For a functor between pointed quasicategories, preservation of finite limits reduces
to preservation of zero vertices and pullback squares when the source has finite limits.
The dual criterion uses pushout squares. In stable quasicategories the two kinds of
squares coincide, giving `SSet.IsStable.preservesFiniteLimits_iff_preservesFiniteColimits`.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.1.4.1.
* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.7.
-/

public section

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

universe u

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- A functor between pointed quasicategories whose source has finite limits preserves them
if and only if it preserves zero vertices and pullback squares. -/
theorem preservesFiniteLimits_iff_of_hasZeroVertex (hC : C.HasZeroVertex) (hD : D.HasZeroVertex)
    (F : C ⟶ D) (hlim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
      ∃ c, slice.IsLimit p c) :
    PreservesFiniteLimits F ↔
      (∀ x : C _⦋0⦌, C.IsZeroVertex x → D.IsZeroVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F)) := by
  rw [preservesFiniteLimits_iff_of_exists_isLimit F hlim]
  simp only [isTerminalVertex_iff_isZeroVertex_of_hasZeroVertex hC,
    isTerminalVertex_iff_isZeroVertex_of_hasZeroVertex hD]

/-- A functor between pointed quasicategories whose source has finite colimits preserves them
if and only if it preserves zero vertices and pushout squares. -/
theorem preservesFiniteColimits_iff_of_hasZeroVertex (hC : C.HasZeroVertex) (hD : D.HasZeroVertex)
    (F : C ⟶ D) (hcolim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
      ∃ c, coslice.IsColimit p c) :
    PreservesFiniteColimits F ↔
      (∀ x : C _⦋0⦌, C.IsZeroVertex x → D.IsZeroVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F)) := by
  rw [preservesFiniteColimits_iff_of_exists_isColimit F hcolim]
  simp only [isInitialVertex_iff_isZeroVertex_of_hasZeroVertex hC,
    isInitialVertex_iff_isZeroVertex_of_hasZeroVertex hD]

/-- **Higher Algebra, Proposition 1.1.4.1 (`stable_exact_iff`):** a functor between stable
quasicategories preserves finite limits if and only if it preserves finite colimits. -/
theorem IsStable.preservesFiniteLimits_iff_preservesFiniteColimits [C.IsStable] [D.IsStable]
    (F : C ⟶ D) :
    PreservesFiniteLimits F ↔ PreservesFiniteColimits F := by
  rw [preservesFiniteLimits_iff_of_hasZeroVertex IsStable.hasZeroVertex IsStable.hasZeroVertex F
      (fun _ _ p ↦ IsStable.exists_isLimit p),
    preservesFiniteColimits_iff_of_hasZeroVertex IsStable.hasZeroVertex IsStable.hasZeroVertex F
      (fun _ _ p ↦ IsStable.exists_isColimit p)]
  simp only [IsStable.isPullbackSquare_iff_isPushoutSquare]

end SSet
