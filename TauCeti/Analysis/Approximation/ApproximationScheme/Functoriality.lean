/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.ApproxSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Functoriality of approximation spaces

A bounded additive map carrying each level of one approximation scheme into the corresponding
level of another restricts to a map of approximation spaces with the same bound. In particular,
a change of ambient quasi-norm that preserves the approximants costs only the original comparison
constant, independently of smoothness and summability.

* `TauCeti.ApproximationScheme.approxNorm_map_le` transfers the bound to Pietsch's quasi-norm.
* `TauCeti.ApproximationScheme.approxNormDyadic_map_le` requires only preservation of the
  dyadic levels to transfer the bound to the dyadic quasi-norm.
* `TauCeti.ApproximationScheme.mapsTo_approxSpace` requires only dyadic level preservation.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.ApproximationScheme

variable {𝕜 𝕝 X Y : Type*} [NormedField 𝕜] [NormedField 𝕝]
  [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕝 Y]
  {N : QuasiENorm 𝕜 X} {P : QuasiENorm 𝕝 Y}
  (A : ApproximationScheme N) (B : ApproximationScheme P)
  {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y] {T : F} {M : ℝ≥0}
  (hT : ∀ x, P (T x) ≤ M * N x)

include hT

private theorem weightedError_map_le (w : ℕ → ℝ≥0∞) (l : ℕ → ℕ)
    (h : ∀ k, Set.MapsTo T (A.level (l k)) (B.level (l k))) (q : ℝ≥0∞) (f : X) :
    eLpNorm (fun k ↦ w k * B.approxError (l k) (T f)) q Measure.count ≤
      M * eLpNorm (fun k ↦ w k * A.approxError (l k) f) q Measure.count := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' .of_discrete (.of_forall fun k ↦ ?_) q
  rw [eNorm_eq_self, eNorm_eq_self, mul_left_comm (M : ℝ≥0∞)]
  exact mul_le_mul_right (A.approxError_map_le B hT (h k) f) _

/-- A level-preserving additive map has the same bound for Pietsch's quasi-norm. -/
theorem approxNorm_map_le (h : ∀ n, Set.MapsTo T (A.level n) (B.level n))
    (s : ℝ) (q : ℝ≥0∞) (f : X) :
    B.approxNorm s q (T f) ≤ M * A.approxNorm s q f := by
  rw [approxNorm_def, approxNorm_def]
  exact A.weightedError_map_le B hT (fun n ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal)) id h q f

/-- Preserving just the levels `2 ^ k` suffices for the dyadic quasi-norm bound. -/
theorem approxNormDyadic_map_le (h : ∀ k : ℕ, Set.MapsTo T (A.level (2 ^ k)) (B.level (2 ^ k)))
    (s : ℝ) (q : ℝ≥0∞) (f : X) :
    B.approxNormDyadic s q (T f) ≤ M * A.approxNormDyadic s q f := by
  rw [approxNormDyadic_def, approxNormDyadic_def, mul_add]
  refine add_le_add (hT f) ?_
  exact A.weightedError_map_le B hT (fun k ↦ 2 ^ (s * k)) (fun k ↦ 2 ^ k) h q f

/-- A bounded additive map preserving dyadic levels sends each approximation space into the
corresponding approximation space, even over different scalar fields. -/
theorem mapsTo_approxSpace (h : ∀ k : ℕ, Set.MapsTo T (A.level (2 ^ k)) (B.level (2 ^ k)))
    (s : ℝ) (q : ℝ≥0∞) :
    Set.MapsTo T (A.approxSpace s q) (B.approxSpace s q) := by
  intro f hf
  rcases eq_or_ne q 0 with rfl | hq
  · simp [approxSpace_exponent_zero]
  rw [SetLike.mem_coe, mem_approxSpace_iff_approxNormDyadic_lt_top hq] at hf ⊢
  exact (A.approxNormDyadic_map_le B hT h s q f).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)

end TauCeti.ApproximationScheme
