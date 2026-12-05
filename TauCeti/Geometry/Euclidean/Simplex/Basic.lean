/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Inner-product facts about simplices

For a simplex spanning a real inner product affine space, each barycentric coordinate vanishing at
a point `y` is given around `y` by the inner product with a nonzero inward normal vector
(`Affine.Simplex.exists_inward_normal_coord`).

## Main results

* `Affine.Simplex.exists_inward_normal_coord`: inner-product representation of a barycentric
  coordinate around a facet point.
-/

public section

namespace Affine.Simplex

open Set
open scoped InnerProductSpace

/-- Represent the `r`-th barycentric coordinate around a facet point `y` as `z ↦ ⟪ν, z -ᵥ y⟫`
for a nonzero inward normal vector `ν`. -/
theorem exists_inward_normal_coord {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddTorsor V P] {n : ℕ} (s : Simplex ℝ P n)
    (hs : affineSpan ℝ (range s.points) = ⊤) {r : Fin (n + 1)} {y : P}
    (hyr : (s.affineBasis hs).coord r y = 0) :
    ∃ ν : V, ν ≠ 0 ∧ ∀ z, (s.affineBasis hs).coord r z = ⟪ν, z -ᵥ y⟫_ℝ := by
  have : FiniteDimensional ℝ V := (s.affineBasis hs).finiteDimensional
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let b := s.affineBasis hs
  let L : StrongDual ℝ V := (b.coord r).linear.toContinuousLinearMap
  let ν : V := (InnerProductSpace.toDual ℝ V).symm L
  have hcoord_eq (z : P) : b.coord r z = ⟪ν, z -ᵥ y⟫_ℝ := by
    have hL : ⟪ν, z -ᵥ y⟫_ℝ = L (z -ᵥ y) := InnerProductSpace.toDual_symm_apply
    have haff : (b.coord r).linear (z -ᵥ y) = b.coord r z - b.coord r y :=
      (b.coord r).linear_apply_vsub z y
    rw [hyr, sub_zero] at haff
    rw [hL]
    exact haff.symm
  have hν : ν ≠ 0 := by
    intro h0
    have h1 := hcoord_eq (s.points r)
    rw [h0, inner_zero_left, s.coord_affineBasis_points_self hs r] at h1
    exact one_ne_zero h1
  exact ⟨ν, hν, hcoord_eq⟩

end Affine.Simplex
