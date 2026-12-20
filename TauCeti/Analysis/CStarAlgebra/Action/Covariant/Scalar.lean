/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Basic

/-!
# Unitary group representations as covariant pairs

Pair a strongly continuous unitary representation with scalar multiplication to integrate it
on the full group C⋆-algebra, the full crossed product for the trivial action on `ℂ`.
Unlike `TauCeti.CStarAction.CovariantRepresentation.trivial`, this keeps the given group action.
-/

public section

open TauCeti.CStarAction

namespace ContRepresentation.IsUnitary

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : ∀ v, Continuous fun g => π g v)

/-- The covariant pair `(z ↦ z • 1, π)` for the trivial action of `G` on `ℂ`. -/
noncomputable def toCovariantRepresentation :
    CovariantRepresentation (TauCeti.CStarAction.trivial : TauCeti.CStarAction G ℂ) H where
  coefficient := (StarAlgHom.ofId ℂ (H →L[ℂ] H)).toNonUnitalStarAlgHom
  group := π
  isUnitary := hπ
  continuous_orbit := hc
  covariance _ _ _ := by simp

@[simp]
theorem toCovariantRepresentation_group : (hπ.toCovariantRepresentation hc).group = π :=
  (rfl)

@[simp]
theorem toCovariantRepresentation_coefficient :
    (hπ.toCovariantRepresentation hc).coefficient =
      (StarAlgHom.ofId ℂ (H →L[ℂ] H)).toNonUnitalStarAlgHom :=
  (rfl)

end ContRepresentation.IsUnitary
