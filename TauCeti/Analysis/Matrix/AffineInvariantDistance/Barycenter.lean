/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.AffineInvariantDistance
import TauCeti.Analysis.Matrix.AffineInvariantDistance.NonpositiveCurvature
import TauCeti.Analysis.Matrix.AffineInvariantDistance.PosDefCone
import TauCeti.Analysis.Real.Inequalities
import TauCeti.Topology.MetricSpace.CATZero.Barycenter

/-!
# The Karcher barycenter of positive definite matrices

Let `δ` be the affine-invariant distance `Matrix.riemDist` on the positive definite matrices over
`ℝ` or `ℂ`. For positive definite matrices `A i` and weights `w i ≥ 0` with positive sum, the
function `X ↦ ∑ i, w i * δ(X, A i)²` has exactly one positive definite minimizer, the *Karcher
barycenter* of the family, also called its Riemannian or geometric mean. This holds because the
positive definite matrices with `δ` form a complete CAT(0) space (`Matrix.PosDefCone`).

The barycenter of `A` and `B` with weights `1 - t` and `t`, for `0 ≤ t ≤ 1`, is the weighted
geometric mean `A #ₜ B`. More generally, for every real `t` the matrix `A #ₜ B` is the only
minimizer of `(1 - t) δ(X, A)² + t δ(X, B)²`. The CAT(0) inequality gives uniqueness on
`[0, 1]`. Outside this interval the triangle inequalities force the distances of a minimizer to
`A` and `B` to equal those of `A #ₜ B`, which determine the point even when `A = B`.

## Main results

* `Matrix.existsUnique_barycenter`: existence and uniqueness of the Karcher barycenter.
* `Matrix.PosDef.forall_riemDist_sq_le_iff_eq_wgm`: the barycenter of `A` and `B` with weights
  `1 - t` and `t` is `A #ₜ B`.

## References

* J. Jost, *Nonpositive Curvature: Geometric and Analytic Aspects*, Birkhäuser, 1997, Thm 3.2.1,
  p. 65.
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007, Chapter 6.
-/

public section

open Finset
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The Karcher barycenter** exists and is unique: for positive definite matrices `A i` and
weights `w i ≥ 0` with positive sum, there is exactly one positive definite `X` that minimizes
`∑ wᵢ δ(X, Aᵢ)²` among the positive definite matrices, where `δ` is the affine-invariant distance
`Matrix.riemDist`. -/
theorem existsUnique_barycenter {ι : Type*} [Fintype ι] (A : ι → Matrix n n 𝕜)
    (hA : ∀ i, (A i).PosDef) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) :
    ∃! X : Matrix n n 𝕜, X.PosDef ∧ ∀ Y : Matrix n n 𝕜, Y.PosDef →
      ∑ i, w i * riemDist X (A i) ^ 2 ≤ ∑ i, w i * riemDist Y (A i) ^ 2 := by
  obtain ⟨b, ⟨-, hb⟩, huniq⟩ :=
    TauCeti.IsCATZeroSpace.existsUnique_isMinOn_sum_mul_dist_sq isComplete_univ Set.univ_nonempty
      TauCeti.isGeodesicallyConvexSet_univ (fun i _ ↦ hw i) hpos
      fun i ↦ (⟨A i, hA i⟩ : PosDefCone n 𝕜)
  refine ⟨b.toMatrix, ⟨b.posDef, fun Y hY ↦ ?_⟩, fun X ⟨hX, hmin⟩ ↦ ?_⟩
  · simpa only [PosDefCone.dist_def] using isMinOn_iff.1 hb ⟨Y, hY⟩ (Set.mem_univ _)
  · refine congrArg PosDefCone.toMatrix (huniq ⟨X, hX⟩ ⟨Set.mem_univ _, isMinOn_iff.2 fun Y _ ↦ ?_⟩)
    simpa only [PosDefCone.dist_def] using hmin Y.toMatrix Y.posDef

/-- **The barycenter of two matrices is their weighted geometric mean.** For positive definite `A`,
`B` and `X` and every real `t`, `X` minimizes `(1 - t) δ(X, A)² + t δ(X, B)²` among the positive
definite matrices if and only if `X = A #ₜ B`. For `t ∈ [0, 1]` this is the barycenter of `A` and
`B` with weights `1 - t` and `t`. -/
theorem PosDef.forall_riemDist_sq_le_iff_eq_wgm {A B X : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hX : X.PosDef) (t : ℝ) :
    (∀ Y : Matrix n n 𝕜, Y.PosDef →
      (1 - t) * riemDist X A ^ 2 + t * riemDist X B ^ 2 ≤
        (1 - t) * riemDist Y A ^ 2 + t * riemDist Y B ^ 2) ↔ X = TauCeti.wgm t A B := by
  have hW : (TauCeti.wgm t A B).PosDef := by
    simpa using (PosDefCone.wgm t ⟨A, hA⟩ ⟨B, hB⟩).posDef
  have hval : (1 - t) * riemDist (TauCeti.wgm t A B) A ^ 2 +
      t * riemDist (TauCeti.wgm t A B) B ^ 2 = t * (1 - t) * riemDist A B ^ 2 := by
    rw [riemDist_comm hW hA, riemDist_left_wgm hA hB, riemDist_wgm_right hA hB, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · constructor
    · intro h
      apply (riemDist_eq_zero_iff hX hW).mp
      apply (pow_eq_zero_iff two_ne_zero).mp
      exact le_antisymm ((hA.riemDist_wgm_sq_le hB hX ht).trans
        (sub_nonpos.mpr ((h _ hW).trans_eq hval))) (sq_nonneg _)
    · rintro rfl Y hY
      exact hval.trans_le (sub_nonneg.mp ((sq_nonneg _).trans (hA.riemDist_wgm_sq_le hB hY ht)))
  have key {Y : Matrix n n 𝕜} (hY : Y.PosDef) :=
    Real.mul_one_sub_mul_sq_le_of_triangle_of_notMem_Icc
      (riemDist_comm hA hY ▸ riemDist_triangle (A := A) hY hB)
      (riemDist_comm hB hA ▸ (riemDist_triangle (A := Y) hB hA).trans_eq (add_comm _ _))
      ((riemDist_triangle (A := Y) hA hB).trans_eq (add_comm _ _)) ht
  refine ⟨fun h ↦ ?_, fun h Y hY ↦ h ▸ hval.trans_le (key hY).1⟩
  obtain ⟨hXA, hXB⟩ := (key hX).2 ((h _ hW).trans_eq hval)
  exact eq_wgm_of_riemDist_eq_abs_mul_of_riemDist_eq_abs_mul hA hB hX
    (riemDist_comm hA hX ▸ hXA) hXB

end Matrix
