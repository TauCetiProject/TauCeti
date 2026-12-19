/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.InnerProductSpace.Projection.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm

/-!
# The quadratic trace invariant near a multiple of a projection

For an endomorphism `S` of a finite-dimensional real inner product space `V`, the quadratic
invariant `(tr S)² - tr (S²)` is twice the second elementary symmetric function of its
eigenvalues. For the shape operator `S_ν` of a hypersurface of dimension `m`, it is the second
fundamental form term `m² |H|² - |B|²` of the scalar Gauss equation, with `H` the normalized mean
curvature vector and `|B|²` the squared norm of the second fundamental form. This is how principal
curvature estimates become scalar curvature estimates.

If `S` is the multiple `c P` of the orthogonal projection `P` onto a subspace `K` of dimension `p`,
then `(tr S)² - tr (S²) = p (p - 1) c²`. This file proves the corresponding lower bound when `S`
is only close to `c P`: if `‖S v - c P v‖ ≤ C ‖v‖` for every `v`, then
`(tr S)² - tr (S²) ≥ p (p - 1) c² - 2 (p + 1) m |c| C - m C²`, with `m = dim V`
(`LinearMap.le_sq_trace_sub_trace_mul_self`). For the shape operator of the distance tube of
radius `r` about a submanifold of codimension `q`, `p = q - 1` and `c = ± 1 / r`, and the bound
reads `(q - 1) (q - 2) / r² - O(1 / r) - O(1)`.
-/

public section

open Module
open scoped InnerProductSpace

namespace LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The quadratic trace invariant near a multiple of a projection.** Let `P` be the orthogonal
projection onto a subspace `K` of dimension `p` of a real inner product space of dimension `m`.
If `‖S v - c P v‖ ≤ C ‖v‖` for every `v`, then
`p (p - 1) c² - 2 (p + 1) m |c| C - m C² ≤ (tr S)² - tr (S²)`. -/
theorem le_sq_trace_sub_trace_mul_self (S : V →ₗ[ℝ] V) (K : Submodule ℝ V) {c C : ℝ}
    (hS : ∀ v, ‖S v - c • K.starProjection v‖ ≤ C * ‖v‖) :
    (finrank ℝ K : ℝ) * (finrank ℝ K - 1) * c ^ 2 -
        2 * (finrank ℝ K + 1) * finrank ℝ V * |c| * C - finrank ℝ V * C ^ 2 ≤
      trace ℝ V S ^ 2 - trace ℝ V (S * S) := by
  set P : V →ₗ[ℝ] V := K.starProjection.toLinearMap
  set T : V →ₗ[ℝ] V := S - c • P
  have hST : S = c • P + T := by simp [T]
  have hPP : P * P = P := K.isSymmetricProjection_starProjection.isIdempotentElem.eq
  have hTv (v : V) : ‖T v‖ ≤ C * ‖v‖ := by simpa [T, P] using hS v
  -- Expand both traces in `S = c P + T`.
  have htrS : trace ℝ V S = c * finrank ℝ K + trace ℝ V T := by
    rw [hST, map_add, map_smul, K.trace_starProjection, smul_eq_mul]
  have htrSS : trace ℝ V (S * S) =
      c ^ 2 * finrank ℝ K + 2 * c * trace ℝ V (P * T) + trace ℝ V (T * T) := by
    have htrP : trace ℝ V P = finrank ℝ K := K.trace_starProjection
    rw [hST]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hPP, map_add, map_smul,
      smul_eq_mul, htrP, trace_mul_comm ℝ T P]
    ring
  -- The traces of `T`, `P T` and `T²` are controlled by `C`.
  have hT : ‖trace ℝ V T‖ ≤ finrank ℝ V * C := norm_trace_le_of_forall_norm_apply_le T hTv
  have hPT : ‖trace ℝ V (P * T)‖ ≤ finrank ℝ V * C :=
    norm_trace_le_of_forall_norm_apply_le _ fun v ↦
      (K.norm_starProjection_apply_le (T v)).trans (hTv v)
  have hTT : ‖trace ℝ V (T * T)‖ ≤ finrank ℝ V * C ^ 2 := by
    refine norm_trace_le_of_forall_norm_apply_le _ fun v ↦ (hTv (T v)).trans ?_
    rcases le_or_gt 0 C with hC | hC
    · rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hTv v) hC
    · -- A negative `C` forces `V = 0`.
      have hv : ‖v‖ = 0 := le_antisymm
        (nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (hTv v)) hC) (norm_nonneg v)
      have hTv0 : ‖T v‖ = 0 := le_antisymm (by simpa [hv] using hTv v) (norm_nonneg _)
      simp [hv, hTv0]
  rw [Real.norm_eq_abs] at hT hPT hTT
  have hcT : |c * trace ℝ V T| ≤ |c| * (finrank ℝ V * C) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hT (abs_nonneg c)
  have hcPT : |c * trace ℝ V (P * T)| ≤ |c| * (finrank ℝ V * C) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hPT (abs_nonneg c)
  have hp : (0 : ℝ) ≤ finrank ℝ K := Nat.cast_nonneg _
  rw [htrS, htrSS]
  nlinarith [abs_le.1 hcT, abs_le.1 hcPT, abs_le.1 hTT, sq_nonneg (trace ℝ V T),
    mul_nonneg hp (neg_le_iff_add_nonneg.1 (abs_le.1 hcT).1)]

end LinearMap
