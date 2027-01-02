/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.IntegralVectors
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Integer coordinates in a real vector space

The coordinate projections specialize `Submodule.integralVectors` to real vectors.
For a finite coordinate set, the maximum norm of such a vector is a natural number.
Integral linear combinations of vectors in a ℤ-submodule belong to the submodule.
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- A real vector whose coordinates are integers. -/
def IsIntegralVector (v : ι → ℝ) : Prop :=
  v ∈ Submodule.integralVectors ℤ (fun i : ι ↦ (LinearMap.proj i : (ι → ℝ) →ₗ[ℤ] ℝ))

/-- Integrality is membership in the submodule of integral vectors for the projections. -/
theorem isIntegralVector_def {v : ι → ℝ} :
    IsIntegralVector v ↔
      v ∈ Submodule.integralVectors ℤ (fun i : ι ↦ (LinearMap.proj i : (ι → ℝ) →ₗ[ℤ] ℝ)) :=
  Iff.rfl

/-- Test integrality one coordinate at a time. -/
theorem isIntegralVector_iff {v : ι → ℝ} :
    IsIntegralVector v ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = v i := by
  simp [isIntegralVector_def, Submodule.mem_integralVectors_iff]

/-- The zero vector has integer coordinates. -/
@[simp] theorem isIntegralVector_zero : IsIntegralVector (0 : ι → ℝ) :=
  isIntegralVector_iff.mpr fun _ ↦ ⟨0, by simp⟩

/-- The constant vector of ones has integer coordinates. -/
@[simp] theorem isIntegralVector_one : IsIntegralVector (1 : ι → ℝ) :=
  isIntegralVector_iff.mpr fun _ ↦ ⟨1, by simp⟩

/-- The maximum norm of an integral vector is a natural number. -/
theorem IsIntegralVector.exists_nat_norm [Fintype ι] {v : ι → ℝ} (h : IsIntegralVector v) :
    ∃ n : ℕ, ‖v‖ = n := by
  by_cases hz : v = 0
  · exact ⟨0, by simp [hz]⟩
  have : Nonempty ι := ⟨(Function.ne_iff.mp hz).choose⟩
  obtain ⟨i, hi⟩ := Pi.exists_norm_apply_eq_norm v
  obtain ⟨z, he⟩ := isIntegralVector_iff.mp h i
  refine ⟨z.natAbs, ?_⟩
  rw [← hi, ← he]
  simp

/-- Every integer vector gives a real vector with integer coordinates. -/
@[simp] theorem isIntegralVector_intCast (z : ι → ℤ) : IsIntegralVector (fun i ↦ (z i : ℝ)) :=
  isIntegralVector_iff.mpr fun i ↦ ⟨z i, rfl⟩

/-- An integral linear combination of vectors in a ℤ-submodule `L` belongs to `L`. -/
theorem IsIntegralVector.fintypeLinearCombination_mem {M κ : Type*} [Fintype κ]
    [AddCommGroup M] [Module ℝ M] {v : κ → M} {L : Submodule ℤ M}
    {x : κ → ℝ} (hx : IsIntegralVector x) (hv : ∀ i, v i ∈ L) :
    Fintype.linearCombination ℝ v x ∈ L := by
  rw [Fintype.linearCombination_apply]
  apply L.sum_mem
  intro i _
  rw [isIntegralVector_iff] at hx
  obtain ⟨z, hz⟩ := hx i
  rw [← hz, Int.cast_smul_eq_zsmul]
  exact L.smul_mem _ (hv i)

end TauCeti
