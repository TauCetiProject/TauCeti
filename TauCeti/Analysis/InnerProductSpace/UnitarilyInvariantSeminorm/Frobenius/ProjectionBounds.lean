/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.InnerProductSpace.Projection.Trace

/-!
# Frobenius energy on subspaces controlled by Gram defects

The Frobenius energy `‖A pr_U‖_F²` of a map on a subspace differs from `dim U` by at most
`√(dim U)` times the Frobenius size of the Gram defect `A† A - 1`, by the projection–trace
bound `Submodule.norm_trace_starProjection_comp_le`. Summed over a finite family of maps and
subspaces, the total energy is controlled by the Gram defects of the original maps, not by
their operator norms. On the whole spaces, a family whose summed squared Gram defect is at most
`e` times the total source dimension has total energy at least `1 - √e` times that dimension. This
is `TauCeti.UnitarilyInvariantSeminorm.one_sub_sqrt_mul_sum_finrank_le_sum_sq_frobenius`.

A map that does not shrink the vectors of a subspace `U` has Frobenius energy at least `dim U`
(`TauCeti.UnitarilyInvariantSeminorm.finrank_le_sq_frobenius_of_forall_norm_le`). In particular the
fixed vectors of a square matrix `E` form a space of dimension at most `‖E‖_F²`, so the rank of
`1 - E` is at least the size of `E` minus `‖E‖_F²`
(`Matrix.card_sub_rank_one_sub_le_frobenius_norm_sq`).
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

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

omit [FiniteDimensional 𝕜 H] in
/-- **Dimension of a subspace that a map does not shrink.** If `‖u‖ ≤ ‖A u‖` for every `u` in a
subspace `U`, then `dim U ≤ ‖A‖_F²`: an orthonormal basis of `U` is an orthonormal family whose
images have squared norms at least one, and their sum is at most `‖A‖_F²`
(`LinearMap.sum_sq_norm_apply_orthonormal_le`). For instance, the space of fixed vectors of an
endomorphism `A` has dimension at most `‖A‖_F²`. -/
theorem finrank_le_sq_frobenius_of_forall_norm_le (A : V →ₗ[𝕜] H) {U : Submodule 𝕜 V}
    (hU : ∀ u ∈ U, ‖u‖ ≤ ‖A u‖) : (finrank 𝕜 U : ℝ) ≤ frobenius 𝕜 V H A ^ 2 := by
  let b := stdOrthonormalBasis 𝕜 U
  have hb (i) : ‖(b i : V)‖ = 1 := by rw [Submodule.norm_coe]; exact b.orthonormal.1 i
  calc (finrank 𝕜 U : ℝ) = ∑ i, ‖(b i : V)‖ ^ 2 := by simp [hb]
    _ ≤ ∑ i, ‖A (b i)‖ ^ 2 := by
        gcongr with i
        exact hU _ (b i).property
    _ ≤ ∑ i, ‖A (stdOrthonormalBasis 𝕜 V i)‖ ^ 2 :=
        A.sum_sq_norm_apply_orthonormal_le _ (b.orthonormal.comp_linearIsometry U.subtypeₗᵢ)
    _ = frobenius 𝕜 V H A ^ 2 := (sq_frobenius_apply _ A).symm

end TauCeti.UnitarilyInvariantSeminorm

namespace Matrix

open scoped Matrix.Norms.Frobenius in
/-- The space of fixed vectors of a square matrix `E` has dimension at most `‖E‖_F²`: the rank
of `1 - E` is at least the size of `E` minus its squared Frobenius norm. -/
theorem card_sub_rank_one_sub_le_frobenius_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n 𝕜) : (Fintype.card n : ℝ) - (1 - E).rank ≤ ‖E‖ ^ 2 := by
  have hU : ∀ u ∈ LinearMap.ker (toEuclideanLin (1 - E)), ‖u‖ ≤ ‖toEuclideanLin E u‖ :=
    fun u hu ↦ by
      rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero] at hu
      simp [← hu]
  have h := finrank_le_sq_frobenius_of_forall_norm_le _ hU
  rw [frobenius_toEuclideanLin] at h
  have hrn := (toEuclideanLin (1 - E)).finrank_range_add_finrank_ker
  rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at hrn
  have hcard : (Fintype.card n : ℝ) =
      (1 - E).rank + finrank 𝕜 (LinearMap.ker (toEuclideanLin (1 - E))) := by
    exact_mod_cast hrn.symm
  linarith

end Matrix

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
