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
`e` times the total source dimension has total energy at least `1 - √e` times that dimension. This
is `TauCeti.UnitarilyInvariantSeminorm.one_sub_sqrt_mul_sum_finrank_le_sum_sq_frobenius`. In the
other direction,
`TauCeti.UnitarilyInvariantSeminorm.sum_sq_frobenius_le_of_sum_sq_frobenius_sub_one_le`
bounds `∑ i, ‖B i‖_F²` for endomorphisms `B i` with `∑ i, ‖B i - 1‖_F²` at most `e` times the total
dimension; it applies to the Gram operators `B i = A i† A i`.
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

/-- Let `d i = dim (E i)`. If endomorphisms `B i` satisfy `∑ i, ‖B i - 1‖_F² ≤ e ∑ i, d i`, then
`∑ i, ‖B i‖_F² ≤ (1 + √e)² ∑ i, d i`. -/
theorem sum_sq_frobenius_le_of_sum_sq_frobenius_sub_one_le (B : ∀ i, End 𝕜 (E i)) {e : ℝ}
    (h : (∑ i, frobenius 𝕜 (E i) (E i) (B i - 1) ^ 2) ≤ e * ∑ i, (finrank 𝕜 (E i) : ℝ)) :
    ∑ i, frobenius 𝕜 (E i) (E i) (B i) ^ 2 ≤
      (1 + √e) ^ 2 * ∑ i, (finrank 𝕜 (E i) : ℝ) := by
  set d := fun i ↦ (finrank 𝕜 (E i) : ℝ)
  set g := fun i ↦ frobenius 𝕜 (E i) (E i) (B i - 1)
  have hd (i : ι) : 0 ≤ d i := Nat.cast_nonneg _
  have hR : 0 ≤ ∑ i, d i := sum_nonneg fun i _ ↦ hd i
  have htri (i : ι) : frobenius 𝕜 (E i) (E i) (B i) ≤ g i + √(d i) := by
    have h' := map_add_le_add (frobenius 𝕜 (E i) (E i)) (B i - 1) 1
    rwa [sub_add_cancel, frobenius_one] at h'
  have hg : ∑ i, g i ^ 2 ≤ √e ^ 2 * ∑ i, d i :=
    h.trans (mul_le_mul_of_nonneg_right (by rw [Real.sq_sqrt']; exact le_max_left _ _) hR)
  have hcross : ∑ i, g i * √(d i) ≤ √e * ∑ i, d i := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [Real.sq_sqrt (hd _)]
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _), mul_assoc,
      Real.mul_self_sqrt hR]
  refine (sum_le_sum fun i _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (htri i) 2).trans ?_
  simp only [add_sq, Real.sq_sqrt (hd _), sum_add_distrib, mul_assoc, ← mul_sum]
  have hsquare : (1 + √e) ^ 2 * ∑ i, d i =
      √e ^ 2 * ∑ i, d i + 2 * (√e * ∑ i, d i) + ∑ i, d i := by ring
  linarith only [hsquare, hg, hcross]

end TauCeti.UnitarilyInvariantSeminorm
