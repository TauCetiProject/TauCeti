/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.Basic

/-!
# Homogeneous logarithms of directed walls

A wall with a pure birth logarithm has a nonzero homogeneous logarithm on its
supported ray. Its first active order is the degree of that logarithm.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedWall/PureBirth.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
-/

public section

open TauCeti.CompletedGroup

namespace TauCeti.DirectedWall

universe u

variable {Γ : Type} {Λ R V : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

/-- The wall label is the exponential of a nonzero homogeneous element on its ray
of degree `k`. -/
def HasPureBirthLog (W : DirectedWall (d := d) h H) (k : ℕ) : Prop :=
  ∃ n ∈ W.ray.rayDegrees, d.degree n = k ∧ ∃ x ∈ ℒ n, x ≠ 0 ∧
    W.label = d.expToCompletion (fun n => (ℒ n).restrictScalars ℚ) x

/-- A pure birth logarithm is witnessed by a nonzero homogeneous element of the
specified degree. -/
theorem hasPureBirthLog_iff (W : DirectedWall (d := d) h H) (k : ℕ) :
    W.HasPureBirthLog k ↔
      ∃ n ∈ W.ray.rayDegrees, d.degree n = k ∧ ∃ x ∈ ℒ n, x ≠ 0 ∧
        W.label = d.expToCompletion (fun n => (ℒ n).restrictScalars ℚ) x := (Iff.rfl)

/-- A pure birth label is invisible exactly at cutoffs below its birth order. -/
theorem HasPureBirthLog.projection_eq_one_iff {W : DirectedWall (d := d) h H} {k a : ℕ}
    (hW : W.HasPureBirthLog k) : projection a W.label = 1 ↔ a < k := by
  obtain ⟨n, -, hn, x, hx, hx₀, hlabel⟩ := (W.hasPureBirthLog_iff k).mp hW
  rw [hlabel, d.projection_expToCompletion_eq_one_iff (fun n => (ℒ n).restrictScalars ℚ)
    (n := n) hx hx₀, hn, Int.ofNat_lt]

end TauCeti.DirectedWall
