/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyWithCentralizers.Marked
public import TauCeti.NumberTheory.Height.FamilyWithCentralizers.Integral

/-!
# Lower bound for the norm of an integer vector at a marked time

A flag of rational subspaces with controlled heights gives a lower bound for
the norm of the image of each nonzero integer vector under a linear map.

The integer bound follows from `FamilyWithCentralizers.le_norm_of_isMarked_centralizer`
with `C = 1`.

See Kleinbock and Margulis, *Flows on homogeneous spaces and Diophantine
approximation on manifolds* (1998), Theorem 5.2.
-/

public section

namespace TauCeti

open FamilyWithCentralizers

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {δ ρ : ℝ}

/-- Suppose `F` agrees with the height under `T` on the nonzero rational subspaces
at a marked time `t` with thresholds `δ ≤ ρ ≤ 1`. Then every nonzero integer vector
`x` satisfies `δ / (Fintype.card ι + 1) ≤ ‖T x‖`. -/
theorem le_norm_of_isMarked (hδρ : δ ≤ ρ) (hρ : ρ ≤ 1)
    {X : Type*} {F : Submodule ℝ (ι → ℝ) → X → ℝ} {t : X}
    (h : TauCeti.IsMarked (rationalSubspaces ι) F δ ρ t)
    (he : ∀ W ∈ rationalSubspaces ι, F W t = rationalSubspaceHeight T W)
    {x : ι → ℝ} (hx : IsIntegralVector x) (hne : x ≠ 0) :
    δ / (Fintype.card ι + 1 : ℝ) ≤ ‖T x‖ := by
  rw [← one_mul (Fintype.card ι + 1 : ℝ)]
  refine le_norm_of_isMarked_centralizer (A := integral ι) (T := T) (F := F) (t := t)
    (H := fun W S ↦ rationalSubspaceHeight S W) (C := 1) hδρ hρ ?_ ?_ ?_ hne ?_
  · rw [integral_subspaces, integral_vectors]
    exact fun _ hW _ ↦ isHeight_rationalSubspaceHeight hW
  · rw [integral_subspaces]
    exact fun W hW _ ↦ he W hW
  · rw [integral_vectors]
    exact hx
  rw [integral_subspaces, integral_centralizer,
    show {W ∈ rationalSubspaces ι | W ≤ ⊤} = rationalSubspaces ι from
      Set.ext fun _ ↦ and_iff_left le_top]
  exact h

end TauCeti
