/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.Algebra.Algebra.CyclicQuotient
import TauCeti.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.BoundedOperator
import TauCeti.LinearAlgebra.Matrix.Trace.CyclicQuotient
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Commutators and algebraic traces on bounded operators

On an infinite-dimensional Hilbert space every bounded operator is a sum of two
commutators. The countable amplification of
`TauCeti.exists_starAlgHom_continuousLinearMap_eq_add` lets us choose the first
factor in each commutator independently of the operator.

Thus every tracial linear functional vanishes in infinite dimension, even without
positivity or continuity. In finite dimension these functionals are the scalar
multiples of the matrix trace. Mathlib's `LinearMap.trace` is zero in infinite
dimension, so its kernel describes the commutator span in both cases.
-/

public section

open TauCeti

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- On a zero or infinite-dimensional Hilbert space there are two fixed operators
such that every operator is a sum of a commutator with each of them. -/
theorem TauCeti.exists_forall_exists_eq_sum_two_commutators
    (hH : Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H) :
    ∃ a b : H →L[𝕜] H, ∀ x : H →L[𝕜] H, ∃ y z : H →L[𝕜] H,
      x = (a * y - y * a) + (b * z - z * b) := by
  obtain ⟨φ, s, t, hs, ht, _, hφ⟩ := exists_starAlgHom_continuousLinearMap_eq_add hH
  refine ⟨star s, star t, fun x ↦ ⟨s * x, t * φ x, ?_⟩⟩
  -- The second commutator recovers the first coordinate of the amplification.
  have hfirst : φ x - t * φ x * star t = s * x * star s :=
    sub_eq_iff_eq_add.mpr (hφ x)
  simp only [← mul_assoc, hs, ht, one_mul, hfirst, sub_add_cancel]

/-- The algebraic span of commutators fills the bounded operators in zero or
infinite dimension. -/
theorem TauCeti.commutatorSubmodule_continuousLinearMap_eq_top
    (hH : Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H) :
    commutatorSubmodule 𝕜 (H →L[𝕜] H) = ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_forall_exists_eq_sum_two_commutators hH
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨y, z, rfl⟩ := hab x
  exact Submodule.add_mem _ (mul_sub_mul_mem_commutatorSubmodule 𝕜 _ a y)
    (mul_sub_mul_mem_commutatorSubmodule 𝕜 _ b z)

/-- Every tracial linear map on the bounded operators of a zero or infinite-dimensional
Hilbert space vanishes, with no regularity assumption on the map. -/
theorem LinearMap.eq_zero_of_mul_comm_of_not_finiteDimensional
    {V : Type*} [AddCommMonoid V] [Module 𝕜 V] (τ : (H →L[𝕜] H) →ₗ[𝕜] V)
    (hH : Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    τ = 0 := by
  have h := (commutatorSubmodule_le_ker_iff τ).mpr hτ
  rw [commutatorSubmodule_continuousLinearMap_eq_top hH, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

/-- A bounded operator is in the algebraic span of commutators precisely when its
linear trace vanishes. In infinite dimension this trace is identically zero. -/
theorem ContinuousLinearMap.mem_commutatorSubmodule_iff_trace_eq_zero (x : H →L[𝕜] H) :
    x ∈ commutatorSubmodule 𝕜 (H →L[𝕜] H) ↔ LinearMap.trace 𝕜 H x.toLinearMap = 0 := by
  by_cases h : FiniteDimensional 𝕜 H
  · let b := Module.finBasis 𝕜 H
    rw [← algEquiv_apply_mem_commutatorSubmodule_iff
      (Module.End.toContinuousLinearMap (𝕜 := 𝕜) H).symm,
      ← algEquiv_apply_mem_commutatorSubmodule_iff (LinearMap.toMatrixAlgEquiv b),
      mem_commutatorSubmodule_matrix_iff, LinearMap.trace_eq_matrix_trace 𝕜 b]
    -- These algebra equivalences act by forgetting continuity and taking the basis matrix.
    rfl
  · simp [commutatorSubmodule_continuousLinearMap_eq_top (Or.inr h),
      TauCeti.LinearMap.trace_eq_zero_of_not_finite h]

/-- The algebraic tracial functionals on bounded operators are exactly the scalar
multiples of the linear trace, including when that trace is zero. -/
theorem LinearMap.mul_comm_iff_exists_eq_mul_trace (τ : (H →L[𝕜] H) →ₗ[𝕜] 𝕜) :
    (∀ x y, τ (x * y) = τ (y * x)) ↔
      ∃ c : 𝕜, ∀ x, τ x = c * LinearMap.trace 𝕜 H x.toLinearMap := by
  rw [← commutatorSubmodule_le_ker_iff]
  constructor
  · intro hτ
    let tr : (H →L[𝕜] H) →ₗ[𝕜] 𝕜 := (LinearMap.trace 𝕜 H).comp (ContinuousLinearMap.coeLM 𝕜)
    have hker : LinearMap.ker tr ≤ LinearMap.ker τ :=
      fun x hx ↦ hτ (x.mem_commutatorSubmodule_iff_trace_eq_zero.mpr hx)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      (Module.Dual.mem_span_singleton_of_ker_le_ker hker)
    exact ⟨c, fun _ ↦ rfl⟩
  · rintro ⟨c, hc⟩ x hx
    rw [LinearMap.mem_ker, hc, x.mem_commutatorSubmodule_iff_trace_eq_zero.mp hx, mul_zero]
