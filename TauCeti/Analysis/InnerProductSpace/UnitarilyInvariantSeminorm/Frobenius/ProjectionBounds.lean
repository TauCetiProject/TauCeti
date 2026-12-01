/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.InnerProductSpace.Projection.Trace

/-!
# Frobenius bounds for projection traces and compressed Gram operators

Testing an operator against an orthogonal projection costs only the square root of the rank
of the projection. In particular the Frobenius energy on a family of subspaces is controlled
by the Gram defects of the original maps, not by their operator norms.
-/

public section

open Module LinearMap Finset
open TauCeti (UnitarilyInvariantSeminorm)
open TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]

namespace Submodule

/-- The trace pairing with the orthogonal projection onto `U` has norm at most
`√(dim U)` times the Frobenius seminorm of the paired operator. -/
theorem norm_trace_starProjection_comp_le (U : Submodule 𝕜 V) (Q : V →ₗ[𝕜] V) :
    ‖trace 𝕜 V (U.starProjection.toLinearMap ∘ₗ Q)‖ ≤
      √(finrank 𝕜 U : ℝ) * frobenius 𝕜 V V Q := by
  have hnorm : frobenius 𝕜 V V U.starProjection.toLinearMap = √(finrank 𝕜 U : ℝ) := by
    rw [← sq_frobenius_starProjection U, Real.sqrt_sq (apply_nonneg ..)]
  simpa only [U.starProjection_isSymmetric.adjoint_eq, hnorm] using
    norm_trace_adjoint_comp_le U.starProjection.toLinearMap Q

end Submodule

namespace LinearMap

/-- The Frobenius energy of `A` on a subspace differs from its dimension by at most
`√(dim U)` times the Frobenius size of the Gram defect `A† A - 1`. -/
theorem abs_sq_frobenius_comp_starProjection_sub_finrank_le (A : V →ₗ[𝕜] H)
    (U : Submodule 𝕜 V) :
    |UnitarilyInvariantSeminorm.frobenius 𝕜 V H (A ∘ₗ U.starProjection.toLinearMap) ^ 2 -
      (finrank 𝕜 U : ℝ)| ≤
      √(finrank 𝕜 U : ℝ) * UnitarilyInvariantSeminorm.frobenius 𝕜 V V (A.adjoint ∘ₗ A - 1) := by
  have h := (RCLike.abs_re_le_norm _).trans
    (U.norm_trace_starProjection_comp_le (A.adjoint ∘ₗ A - 1))
  rw [comp_sub, map_sub, map_sub, Module.End.one_eq_id, comp_id, U.trace_starProjection,
    RCLike.natCast_re] at h
  have henergy := congrArg (RCLike.re : 𝕜 → ℝ) (sq_frobenius_comp_starProjection A U)
  rw [RCLike.ofReal_re, U.starProjection_isSymmetric.adjoint_eq] at henergy
  rwa [← henergy] at h

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, FiniteDimensional 𝕜 (E i)]

/-- For a finite family of source subspaces, the error between their total Frobenius energy
and their total dimension is bounded by the square root of that dimension times the
square root of the summed squared Gram defects. -/
theorem abs_sum_sq_frobenius_comp_starProjection_sub_sum_finrank_le
    (A : ∀ i, E i →ₗ[𝕜] H) (U : ∀ i, Submodule 𝕜 (E i)) :
    |(∑ i, frobenius 𝕜 (E i) H (A i ∘ₗ (U i).starProjection.toLinearMap) ^ 2) -
      ∑ i, (finrank 𝕜 (U i) : ℝ)| ≤
      √(∑ i, (finrank 𝕜 (U i) : ℝ)) *
        √(∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦
    (A i).abs_sq_frobenius_comp_starProjection_sub_finrank_le (U i)).trans ?_)
  simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ √(finrank 𝕜 (U i) : ℝ))
      (fun i ↦ frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1))

end TauCeti.UnitarilyInvariantSeminorm
