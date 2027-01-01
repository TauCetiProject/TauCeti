/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
import TauCeti.RingTheory.KrullSchmidt.Cancellation

/-!
# Projective classes over an Artinian ring are isomorphism classes

Over a left Artinian ring `R`, two finitely generated projective modules with the same class in
`K₀(proj R)` are isomorphic: they become isomorphic after adding a free module `Rⁿ`, and `Rⁿ` has
finite length, so it cancels.

## Main results

* `TauCeti.ExactK0.of_eq_of_iff_nonempty_linearEquiv`: `[P] = [Q]` in `K₀(proj R)` if and only if
  `P ≃ Q`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {R : Type u} [Ring R] [IsArtinianRing R]

/-- **Classes in `K₀(proj R)` are isomorphism classes** for a left Artinian ring `R`: two finitely
generated projective modules have the same class if and only if they are isomorphic. -/
theorem ExactK0.of_eq_of_iff_nonempty_linearEquiv
    {P Q : (finiteProjectiveModules R).FullSubcategory} :
    (ExactK0.of.{u} P : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) =
        ExactK0.of.{u} Q ↔
      Nonempty (P.obj ≃ₗ[R] Q.obj) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ ExactK0.of_congr
    ((finiteProjectiveModules R).fullyFaithfulι.preimageIso e.toModuleIso)⟩
  have h' : SplitK0.of.{u} P = SplitK0.of.{u} Q :=
    fromSplit_finiteProjectiveModules_injective R (by simpa only [ExactK0.fromSplit_of] using h)
  obtain ⟨n, h⟩ := stableEquivalent_iff.mp (SplitK0.of_eq_of_iff_stableEquivalent.mp h')
  exact nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) h

end TauCeti
