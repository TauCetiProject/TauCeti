/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.AffineInvariantDistance
import TauCeti.Analysis.Matrix.AffineInvariantDistance.PosDefCone
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.WeightedGeometricMean
import TauCeti.Topology.MetricSpace.CATZero.Barycenter.Existence

/-!
# The Karcher barycenter of positive definite matrices

Let `δ` be the affine-invariant distance `Matrix.riemDist` on the positive definite matrices over
`ℝ` or `ℂ`. For positive definite matrices `A i` and weights `w i ≥ 0` with positive sum, the
function `X ↦ ∑ i, w i * δ(X, A i)²` has exactly one positive definite minimizer, the *Karcher
barycenter* of the family, also called its Riemannian or geometric mean. This holds because the
positive definite matrices with `δ` form a complete CAT(0) space (`Matrix.PosDefCone`).

The barycenter of `A` and `B` with weights `1 - t` and `t`, for `0 ≤ t ≤ 1`, is the weighted
geometric mean `A #ₜ B`. More generally, for every real `t` the matrix `A #ₜ B` is the only
minimizer of `(1 - t) δ(X, A)² + t δ(X, B)²`. With `D = δ(A, B)`, the triangle inequalities show
that this is at least `t (1 - t) D²`, with equality only if `δ(X, A) = |t| D` and
`δ(X, B) = |1 - t| D`. These distances determine `X`, a point of the geodesic line through `A` and
`B`.

## Main results

* `Matrix.existsUnique_barycenter`: existence and uniqueness of the Karcher barycenter.
* `Matrix.eq_wgm_of_riemDist_eq_abs_mul_of_riemDist_eq_abs_mul`: the points of the geodesic line
  through `A` and `B` are determined by their distances to `A` and `B`.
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

/-- The two-point problem on distances. If `D`, `a`, `b` satisfy the triangle inequalities, then
`t (1 - t) D² ≤ (1 - t) a² + t b²` for every real `t`, and equality holds only for `a = |t| D` and
`b = |1 - t| D`. -/
private theorem two_point_le {a b D : ℝ} (h₁ : D ≤ a + b) (h₂ : a ≤ D + b) (h₃ : b ≤ D + a)
    (t : ℝ) :
    t * (1 - t) * D ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 ∧
      ((1 - t) * a ^ 2 + t * b ^ 2 ≤ t * (1 - t) * D ^ 2 → a = |t| * D ∧ b = |1 - t| * D) := by
  -- Exchanging `a` and `b` replaces `t` by `1 - t`.
  wlog ht₁ : t ≤ 1 generalizing a b t
  · obtain ⟨h, h'⟩ := this (by linarith) h₃ h₂ (1 - t) (by linarith)
    rw [sub_sub_cancel] at h h'
    exact ⟨by linarith, fun hle ↦ (h' (by linarith)).symm⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hD : 0 ≤ D := by linarith
  obtain ht | ht := lt_or_ge t 0
  · have hsq : 0 ≤ -t * ((D + a) ^ 2 - b ^ 2) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (pow_le_pow_left₀ hb h₃ 2))
    refine ⟨by linarith [sq_nonneg (a + t * D)], fun h ↦ ?_⟩
    have ha' : a + t * D = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    have hb' : b = D + a := (pow_left_inj₀ hb (by positivity) two_ne_zero).1 <|
      le_antisymm (pow_le_pow_left₀ hb h₃ 2) (by nlinarith [sq_nonneg (a + t * D)])
    rw [abs_of_neg ht, abs_of_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · have hsq : 0 ≤ t * (1 - t) * ((a + b) ^ 2 - D ^ 2) :=
      mul_nonneg (mul_nonneg ht (sub_nonneg.2 ht₁)) (sub_nonneg.2 (pow_le_pow_left₀ hD h₁ 2))
    refine ⟨by linarith [sq_nonneg ((1 - t) * a - t * b)], fun h ↦ ?_⟩
    have hab : (1 - t) * a - t * b = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.2 ht₁)]
    -- `a = t (a + b)` and `b = (1 - t) (a + b)`; at `t = 0` and `t = 1` the triangle inequalities
    -- `b ≤ D + a` and `a ≤ D + b` give `a + b = D`.
    have hsum : a + b = D := by
      rcases ht.eq_or_lt with rfl | ht₀
      · linarith
      rcases ht₁.eq_or_lt with rfl | ht₁'
      · linarith
      have h0 : t * (1 - t) * ((a + b) ^ 2 - D ^ 2) = 0 :=
        le_antisymm (by linarith [sq_nonneg ((1 - t) * a - t * b)]) hsq
      exact (pow_left_inj₀ (add_nonneg ha hb) hD two_ne_zero).1 <| sub_eq_zero.1 <|
        (mul_eq_zero.1 h0).resolve_left (mul_pos ht₀ (sub_pos.2 ht₁')).ne'
    rw [← hsum]
    exact ⟨by linarith, by linarith⟩

/-- A positive definite `X` with `δ(A, X) = t δ(A, B)` and `δ(X, B) = (t - 1) δ(A, B)` is
`A #ₜ B`. -/
private theorem eq_wgm_of_riemDist_eq_sub_one_mul {A B X : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hX : X.PosDef) {t : ℝ} (hAX : riemDist A X = t * riemDist A B)
    (hXB : riemDist X B = (t - 1) * riemDist A B) : X = TauCeti.wgm t A B := by
  obtain ht | ht := le_or_gt t 1
  · -- The distance `(t - 1) δ(A, B)` is nonnegative, so it is `0`.
    have h₁ : 0 ≤ (1 - t) * riemDist A B := mul_nonneg (sub_nonneg.2 ht) (riemDist_nonneg A B)
    have h₂ := riemDist_nonneg X B
    exact eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul hA hB hX hAX (by linarith)
  -- For `t > 1`, `B` lies on the geodesic from `A` to `X`.
  have ht₀ : t ≠ 0 := by linarith
  have hB' : B = TauCeti.wgm t⁻¹ A X := by
    refine eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul hA hX hB ?_ ?_
    · rw [hAX, inv_mul_cancel_left₀ ht₀]
    · rw [riemDist_comm hB hX, hXB, hAX]
      field_simp
  conv_rhs => rw [hB', TauCeti.wgm_wgm _ _ hA.isStrictlyPositive hX.isStrictlyPositive,
    inv_mul_cancel₀ ht₀, TauCeti.wgm_one hA.isStrictlyPositive hX.isHermitian]

/-- **Uniqueness of the geodesic line**: for every real `t`, a positive definite `X` with
`δ(A, X) = |t| δ(A, B)` and `δ(X, B) = |1 - t| δ(A, B)` is the weighted geometric mean `A #ₜ B`. For
`t ∈ [0, 1]` this is `Matrix.eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul`. -/
theorem eq_wgm_of_riemDist_eq_abs_mul_of_riemDist_eq_abs_mul {A B X : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (hX : X.PosDef) {t : ℝ}
    (hAX : riemDist A X = |t| * riemDist A B) (hXB : riemDist X B = |1 - t| * riemDist A B) :
    X = TauCeti.wgm t A B := by
  obtain ht | ht := lt_or_ge t 0
  · rw [abs_of_neg ht] at hAX
    rw [abs_of_pos (by linarith)] at hXB
    rw [TauCeti.wgm_symm t hA.isStrictlyPositive hB.isStrictlyPositive]
    refine eq_wgm_of_riemDist_eq_sub_one_mul hB hA hX ?_ ?_
    · rw [riemDist_comm hB hX, riemDist_comm hB hA, hXB]
    · rw [riemDist_comm hX hA, riemDist_comm hB hA, hAX]
      ring
  obtain ht₁ | ht₁ := le_or_gt t 1
  · rw [abs_of_nonneg ht] at hAX
    rw [abs_of_nonneg (sub_nonneg.2 ht₁)] at hXB
    exact eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul hA hB hX hAX hXB
  · rw [abs_of_nonneg ht] at hAX
    rw [abs_of_neg (by linarith), neg_sub] at hXB
    exact eq_wgm_of_riemDist_eq_sub_one_mul hA hB hX hAX hXB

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
  have key {Y : Matrix n n 𝕜} (hY : Y.PosDef) := two_point_le
    (riemDist_comm hA hY ▸ riemDist_triangle (A := A) hY hB)
    (riemDist_comm hB hA ▸ (riemDist_triangle (A := Y) hB hA).trans_eq (add_comm _ _))
    ((riemDist_triangle (A := Y) hA hB).trans_eq (add_comm _ _)) t
  refine ⟨fun h ↦ ?_, fun h Y hY ↦ h ▸ hval.trans_le (key hY).1⟩
  obtain ⟨hXA, hXB⟩ := (key hX).2 ((h _ hW).trans_eq hval)
  exact eq_wgm_of_riemDist_eq_abs_mul_of_riemDist_eq_abs_mul hA hB hX
    (riemDist_comm hA hX ▸ hXA) hXB

end Matrix
