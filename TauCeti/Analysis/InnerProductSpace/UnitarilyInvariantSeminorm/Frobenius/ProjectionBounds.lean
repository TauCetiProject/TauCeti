/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.InnerProductSpace.Projection.Trace

/-!
# Frobenius energy on subspaces controlled by Gram defects

The Frobenius energy `‖A pr_U‖_F²` of a map on a subspace differs from `dim U` by at most
`√(dim U)` times the Frobenius size of the Gram defect `A† A - 1`, by the projection–trace
bound `Submodule.norm_trace_starProjection_comp_le`. Summed over a finite family of maps and
subspaces, the total energy is controlled by the Gram defects of the original maps, not by
their operator norms. On the whole spaces, a family whose summed squared Gram defect is at most
`e` times the total source dimension has total energy at least `1 - √e` times that dimension,
and one map with `‖A† A - 1‖² ≤ e dim` has `‖A† A‖ ≤ (1 + √e) √dim`. These are
`TauCeti.UnitarilyInvariantSeminorm.one_sub_sqrt_mul_sum_finrank_le_sum_sq_frobenius` and
`LinearMap.frobenius_adjoint_comp_self_le_of_sq_frobenius_le`.
-/

public section

open Module LinearMap Finset
open TauCeti (UnitarilyInvariantSeminorm)
open TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]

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

/-- If `‖A† A - 1‖_F² ≤ e dim V`, then `‖A† A‖_F ≤ (1 + √e) √(dim V)`. -/
theorem frobenius_adjoint_comp_self_le_of_sq_frobenius_le (A : V →ₗ[𝕜] H) {e : ℝ}
    (h : UnitarilyInvariantSeminorm.frobenius 𝕜 V V (A.adjoint ∘ₗ A - 1) ^ 2 ≤
      e * (finrank 𝕜 V : ℝ)) :
    UnitarilyInvariantSeminorm.frobenius 𝕜 V V (A.adjoint ∘ₗ A) ≤
      (1 + √e) * √(finrank 𝕜 V : ℝ) := by
  have hone : UnitarilyInvariantSeminorm.frobenius 𝕜 V V 1 = √(finrank 𝕜 V : ℝ) := by
    have h1 := sq_frobenius_starProjection (⊤ : Submodule 𝕜 V)
    simp only [Submodule.starProjection_top, ContinuousLinearMap.coe_id, finrank_top] at h1
    rw [Module.End.one_eq_id, ← h1, Real.sqrt_sq (apply_nonneg ..)]
  have hdefect := Real.le_sqrt_of_sq_le h
  rw [Real.sqrt_mul' e (Nat.cast_nonneg _)] at hdefect
  have htri := map_add_le_add (UnitarilyInvariantSeminorm.frobenius 𝕜 V V)
    (A.adjoint ∘ₗ A - 1) 1
  rw [sub_add_cancel, hone] at htri
  linarith only [htri, hdefect]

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

/-- If the summed squared Gram defects of a finite family are at most `e` times the total source
dimension `∑ i, dim (E i)`, then the total Frobenius energy `∑ i, ‖A i‖_F²` is at least
`1 - √e` times that dimension. -/
theorem one_sub_sqrt_mul_sum_finrank_le_sum_sq_frobenius (A : ∀ i, E i →ₗ[𝕜] H) {e : ℝ}
    (hgram : (∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2) ≤
      e * ∑ i, (finrank 𝕜 (E i) : ℝ)) :
    (1 - √e) * (∑ i, (finrank 𝕜 (E i) : ℝ)) ≤ ∑ i, frobenius 𝕜 (E i) H (A i) ^ 2 := by
  have h := (abs_le.mp
    (abs_sum_sq_frobenius_comp_starProjection_sub_sum_finrank_le A (fun _ ↦ ⊤))).1
  simp only [Submodule.starProjection_top, ContinuousLinearMap.coe_id, comp_id, finrank_top] at h
  let R := ∑ i, (finrank 𝕜 (E i) : ℝ)
  have hR : 0 ≤ R := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hbound : √R * √(∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2) ≤
      √e * R := by
    calc
      _ ≤ √R * √(e * R) := by gcongr
      _ = _ := by rw [Real.sqrt_mul' e hR, mul_left_comm, Real.mul_self_sqrt hR]
  linarith only [h, hbound]

end TauCeti.UnitarilyInvariantSeminorm
