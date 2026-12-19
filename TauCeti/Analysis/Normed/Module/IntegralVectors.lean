/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.IntegralVectors
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Integer coordinates in a real vector space

The coordinate projections specialize `Submodule.integralVectors` to real vectors.
For a finite coordinate set, the maximum norm of such a vector is a natural number.
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- A real vector whose coordinates are integers. -/
def IsIntegralVector (v : ι → ℝ) : Prop :=
  v ∈ Submodule.integralVectors ℤ (fun i : ι ↦ (LinearMap.proj i : (ι → ℝ) →ₗ[ℤ] ℝ))

/-- Test integrality one coordinate at a time. -/
@[simp] theorem isIntegralVector_iff {v : ι → ℝ} :
    IsIntegralVector v ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = v i :=
  Submodule.mem_integralVectors_iff ℤ (fun i : ι ↦ (LinearMap.proj i : (ι → ℝ) →ₗ[ℤ] ℝ))
    (v := v)

/-- The maximum norm of a nonzero vector is the norm of one coordinate. -/
theorem exists_norm_apply_eq_pi_norm [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    {v : ι → E} (hv : v ≠ 0) : ∃ i, ‖v i‖ = ‖v‖ := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hv
  have : Nonempty ι := ⟨j⟩
  exact (IsGreatest.pi_norm v).1

/-- The maximum norm of an integral vector is a natural number. -/
theorem IsIntegralVector.exists_nat_norm [Fintype ι] {v : ι → ℝ} (h : IsIntegralVector v) :
    ∃ n : ℕ, ‖v‖ = n := by
  by_cases hz : v = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨i, hi⟩ := exists_norm_apply_eq_pi_norm hz
  obtain ⟨z, he⟩ := isIntegralVector_iff.mp h i
  refine ⟨z.natAbs, ?_⟩
  rw [← hi, ← he]
  simp

end TauCeti
