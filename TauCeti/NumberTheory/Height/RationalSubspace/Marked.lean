/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.RationalSubspace.Basic
public import TauCeti.NumberTheory.Height.CommutingFamily.Marked

/-!
# Lower bound for the norm of an integer vector at a marked time

A flag of rational subspaces with controlled heights gives a lower bound for
the norm of the image of each nonzero integer vector under a linear map.

Integer vectors with full centralizers form the family `CommutingFamily.integral`.
The members of `(CommutingFamily.integral ι).subspaces` are exactly the rational
subspaces of positive dimension. The integer
bound follows from `CommutingFamily.le_norm_of_isMarked_centralizer` with `C = 1`.

See Kleinbock and Margulis, *Flows on homogeneous spaces and Diophantine
approximation on manifolds* (1998), Theorem 5.2.
-/

public section

namespace TauCeti

namespace CommutingFamily

/-- Integer vectors form a family in which all vectors commute. -/
noncomputable def integral (ι : Type*) : CommutingFamily ι where
  vectors := {x | IsIntegralVector x}
  centralizer _ := ⊤
  refl _ := Submodule.mem_top
  symm _ _ _ := Submodule.mem_top
  group W _ := by
    let L := Submodule.integralVectors ℤ
      (fun i : ι ↦ (LinearMap.proj i : (ι → ℝ) →ₗ[ℤ] ℝ))
    refine ⟨L ⊓ W.restrictScalars ℤ, ?_⟩
    ext x
    simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
      Submodule.restrictScalars_mem, Set.mem_ofPred_eq, isIntegralVector_def, L]

@[simp] theorem integral_vectors (ι : Type*) :
    (integral ι).vectors = {x | IsIntegralVector x} := (rfl)

@[simp] theorem integral_centralizer {ι : Type*} (x : ι → ℝ) :
    (integral ι).centralizer x = ⊤ := (rfl)

/-- The members of `(integral ι).subspaces` are exactly the rational subspaces of
positive dimension. -/
@[simp] theorem integral_subspaces (ι : Type*) :
    (integral ι).subspaces = rationalSubspaces ι := by
  ext W
  simp only [mem_subspaces_iff, integral_centralizer, le_top, implies_true, integral_vectors,
    true_and, mem_rationalSubspaces_iff]

end CommutingFamily

open CommutingFamily

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {δ ρ : ℝ}

/-- Suppose `F` agrees with the height under `T` on the nonzero rational subspaces
at a marked time `t` with thresholds `δ ≤ ρ ≤ 1`. Then every nonzero integer vector
`x` satisfies `δ / (Fintype.card ι + 1) ≤ ‖T x‖`. -/
theorem le_norm_of_isMarked (hδρ : δ ≤ ρ) (hρ : ρ ≤ 1)
    {F : Submodule ℝ (ι → ℝ) → ℝ → ℝ} {t : ℝ}
    (h : TauCeti.IsMarked (rationalSubspaces ι) F δ ρ t)
    (he : ∀ W ∈ rationalSubspaces ι, F W t = rationalSubspaceHeight T W)
    {x : ι → ℝ} (hx : IsIntegralVector x) (hne : x ≠ 0) :
    δ / (Fintype.card ι + 1 : ℝ) ≤ ‖T x‖ := by
  rw [← one_mul (Fintype.card ι + 1 : ℝ)]
  refine le_norm_of_isMarked_centralizer (A := integral ι) (T := T) (F := F) (t := t)
    (H := fun W S ↦ rationalSubspaceHeight S W) zero_lt_one hδρ hρ ?_ ?_ ?_ hne ?_
  · rw [integral_subspaces, integral_vectors]
    exact fun _ hW ↦ isHeight_rationalSubspaceHeight hW
  · rwa [integral_subspaces]
  · rw [integral_vectors]
    exact hx
  rw [integral_subspaces, integral_centralizer,
    show {W ∈ rationalSubspaces ι | W ≤ ⊤} = rationalSubspaces ι from
      Set.ext fun _ ↦ and_iff_left le_top]
  exact h

end TauCeti
