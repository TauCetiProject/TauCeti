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

* `TauCeti.ApproximationScheme.approxError_map_le` compares errors at any two levels related by
  the map.
* `TauCeti.ApproximationScheme.approxNorm_map_le` and
  `TauCeti.ApproximationScheme.approxNormDyadic_map_le` transfer the bound to Pietsch's and the
  dyadic quasi-norms.
* `TauCeti.ApproximationScheme.mapsTo_approxSpace` gives the resulting inclusion.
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

/-- If `T` sends level `m` into level `n`, its ambient bound controls the error at level `n`
by the original error at level `m`. -/
theorem approxError_map_le (hT : ∀ x, P (T x) ≤ M * N x) {m n : ℕ}
    (h : Set.MapsTo T (A.level m) (B.level n)) (f : X) :
    B.approxError n (T f) ≤ M * A.approxError m f := by
  have : Nonempty (A.level m) := ⟨⟨0, A.zero_mem_level m⟩⟩
  rw [A.approxError_def, ← iInf_subtype'' (A.level m),
    ENNReal.mul_iInf fun e ↦ (ENNReal.coe_ne_top e).elim]
  refine le_iInf fun a ↦ (approxError_le_of_mem (h a.property)).trans ?_
  rw [← map_sub]
  exact hT _

variable (hT : ∀ x, P (T x) ≤ M * N x) (h : ∀ n, Set.MapsTo T (A.level n) (B.level n))
include hT h

private theorem weightedError_map_le (w : ℕ → ℝ≥0∞) (l : ℕ → ℕ) (q : ℝ≥0∞) (f : X) :
    eLpNorm (fun k ↦ w k * B.approxError (l k) (T f)) q Measure.count ≤
      M * eLpNorm (fun k ↦ w k * A.approxError (l k) f) q Measure.count := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' .of_discrete (.of_forall fun k ↦ ?_) q
  rw [eNorm_eq_self, eNorm_eq_self, mul_left_comm (M : ℝ≥0∞)]
  exact mul_le_mul_right (A.approxError_map_le B hT (h (l k)) f) _

/-- A level-preserving additive map has the same bound for Pietsch's quasi-norm. -/
theorem approxNorm_map_le (s : ℝ) (q : ℝ≥0∞) (f : X) :
    B.approxNorm s q (T f) ≤ M * A.approxNorm s q f := by
  rw [approxNorm_def, approxNorm_def]
  exact A.weightedError_map_le B hT h (fun n ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal)) id q f

/-- The dyadic quasi-norm also preserves the ambient bound without a comparison factor. -/
theorem approxNormDyadic_map_le (s : ℝ) (q : ℝ≥0∞) (f : X) :
    B.approxNormDyadic s q (T f) ≤ M * A.approxNormDyadic s q f := by
  rw [approxNormDyadic_def, approxNormDyadic_def, mul_add]
  refine add_le_add (hT f) ?_
  exact A.weightedError_map_le B hT h (fun k ↦ 2 ^ (s * k)) (fun k ↦ 2 ^ k) q f

/-- A bounded additive map preserving the levels sends each approximation space into the
corresponding approximation space, even over different scalar fields. -/
theorem mapsTo_approxSpace (s : ℝ) (q : ℝ≥0∞) :
    Set.MapsTo T (A.approxSpace s q) (B.approxSpace s q) := by
  intro f hf
  exact mem_approxSpace_iff.2 ((A.approxNorm_map_le B hT h s q f).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (mem_approxSpace_iff.1 hf)))

end TauCeti.ApproximationScheme
