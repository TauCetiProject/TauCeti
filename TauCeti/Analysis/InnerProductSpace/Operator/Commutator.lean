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
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.BoundedOperator
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.CyclicQuotient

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

## References

* P. R. Halmos, *Commutators of Operators, II*, Amer. J. Math. 76 (1954), 191–198.
-/

public section

open TauCeti

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Halmos's two-commutator theorem** with fixed first factors.
On a zero or infinite-dimensional Hilbert space there are two fixed operators
such that every operator is a sum of a commutator with each of them. -/
theorem TauCeti.exists_forall_exists_eq_sum_two_commutators_continuousLinearMap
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
  obtain ⟨a, b, hab⟩ := exists_forall_exists_eq_sum_two_commutators_continuousLinearMap hH
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨y, z, rfl⟩ := hab x
  exact Submodule.add_mem _ (mul_sub_mul_mem_commutatorSubmodule 𝕜 _ a y)
    (mul_sub_mul_mem_commutatorSubmodule 𝕜 _ b z)

/-- Every tracial linear map on the bounded operators of a zero or infinite-dimensional
Hilbert space vanishes, with no regularity assumption on the map. -/
theorem LinearMap.eq_zero_of_map_mul_comm_continuousLinearMap
    {V : Type*} [AddCommMonoid V] [Module 𝕜 V] (τ : (H →L[𝕜] H) →ₗ[𝕜] V)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hH : Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H) :
    τ = 0 := by
  have h := (commutatorSubmodule_le_ker_iff τ).mpr hτ
  rw [commutatorSubmodule_continuousLinearMap_eq_top hH, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

-- The inverse algebra equivalence forgets the continuity certificate.
private theorem Module.End.toContinuousLinearMap_symm_apply
    {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] (x : E →L[K] E) :
    (Module.End.toContinuousLinearMap (𝕜 := K) E).symm x = x.toLinearMap :=
  rfl

/-- A bounded operator is in the algebraic span of commutators precisely when its
linear trace vanishes. In infinite dimension this trace is identically zero. -/
theorem ContinuousLinearMap.mem_commutatorSubmodule_iff_trace_eq_zero (x : H →L[𝕜] H) :
    x ∈ commutatorSubmodule 𝕜 (H →L[𝕜] H) ↔ LinearMap.trace 𝕜 H x.toLinearMap = 0 := by
  by_cases h : FiniteDimensional 𝕜 H
  · rw [← algEquiv_apply_mem_commutatorSubmodule_iff
      (Module.End.toContinuousLinearMap (𝕜 := 𝕜) H).symm,
      Module.End.mem_commutatorSubmodule_iff_trace_eq_zero,
      Module.End.toContinuousLinearMap_symm_apply]
  · simp [commutatorSubmodule_continuousLinearMap_eq_top (Or.inr h),
      TauCeti.LinearMap.trace_eq_zero_of_not_finite h]

/-- Tracial linear maps on bounded operators scale a fixed vector by the linear
trace, and conversely. This includes the case when the trace is zero. -/
theorem LinearMap.forall_map_mul_comm_iff_exists_eq_trace_smul_continuousLinearMap
    {V : Type*} [AddCommMonoid V] [Module 𝕜 V] (τ : (H →L[𝕜] H) →ₗ[𝕜] V) :
    (∀ x y, τ (x * y) = τ (y * x)) ↔
      ∃ c : V, ∀ x, τ x = LinearMap.trace 𝕜 H x.toLinearMap • c := by
  constructor
  · intro hτ
    by_cases h : FiniteDimensional 𝕜 H
    · let e := Module.End.toContinuousLinearMap (𝕜 := 𝕜) H
      obtain ⟨c, hc⟩ := (τ.comp e.toLinearMap).forall_map_mul_comm_iff_exists_eq_trace_smul_end.mp
        (by
          intro x y
          simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
            using hτ (e x) (e y))
      refine ⟨c, fun x ↦ ?_⟩
      have hx := hc (e.symm x)
      rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply] at hx
      simpa only [e, Module.End.toContinuousLinearMap_symm_apply] using hx
    · rw [τ.eq_zero_of_map_mul_comm_continuousLinearMap hτ (Or.inr h)]
      exact ⟨0, fun x ↦ by simp⟩
  · rintro ⟨c, hc⟩ x y
    rw [hc, hc, ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul,
      LinearMap.trace_mul_comm]
