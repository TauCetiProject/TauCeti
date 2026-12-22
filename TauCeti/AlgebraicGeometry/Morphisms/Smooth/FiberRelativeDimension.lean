/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# The relative dimension of a smooth morphism is computed on fibres

A smooth morphism is smooth of relative dimension `n` exactly when each of its fibres is smooth of
relative dimension `n` over the residue field. Unlike
`TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq`, the
fibres need not be irreducible, and may be empty: smoothness of relative dimension `n` over a field
is a condition at every point, not on the dimension of the whole scheme.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- A smooth morphism is smooth of relative dimension `n` exactly when all its fibres are smooth of
relative dimension `n` over the residue fields. -/
theorem smoothOfRelativeDimension_iff_forall_fiberToSpecResidueField {X S : Scheme.{u}}
    (f : X ⟶ S) [Smooth f] {n : ℕ} :
    SmoothOfRelativeDimension n f ↔
      ∀ s, SmoothOfRelativeDimension n (f.fiberToSpecResidueField s) := by
  refine ⟨fun _ s ↦ inferInstance, fun h ↦ ?_⟩
  refine (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension f).mpr ⟨‹Smooth f›, ?_⟩
  have hP (s : S) := (pureRelativeDimension_iff_of_field (f.fiberToSpecResidueField s)).mp
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp (h s)).2
  rw [pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber]
  exact ⟨⟨fun s ↦ (relativeDimensionLE_iff_of_field _).mp (hP s).1⟩, fun s ↦ (hP s).2⟩

end TauCeti.AlgebraicGeometry
