/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Asymptotic
public import TauCeti.Analysis.Convex.Sequence.MinimalSlope
public import TauCeti.Examples.Analysis.Convex.Sequence.FirstBreak

/-!
# Vertices versus contact points

Three explicit height sequences separate the vertices of a lower convex envelope
(`TauCeti.IsVertex`) from its contact points, the indices where it touches the original points.

* **The diagonal.** The heights `n ↦ n` are convex, so every index is a contact point of their
  envelope, the ray of slope `1` from the origin; only `0` is a vertex. Calling every contact
  point a vertex would make every index one.
* **Three collinear points.** The points `(0, 0), (1, 1), (2, 2)` form one segment of slope `1`,
  whose vertices are `0` and `2` only: collinear pieces are merged.
* **A last contact point on a ray.** For the heights `0, 0, 1/2, 1/3, …` the minimal secant slope
  from the origin is `0`, attained only at `1`. From `1` the secant slopes decrease to `0`
  without reaching it, and the envelope is the horizontal ray from the origin, so `1` is a contact
  point but not a vertex. Hence `TauCeti.isVertex_lowerConvexEnvelope_of_isGreatest` needs its
  hypothesis that the minimal secant slope from the largest attaining index be attained.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter IV §§3–4.
-/

public section

namespace TauCeti.VertexExample

/-! ### The diagonal -/

/-- The heights `n ↦ n`. -/
noncomputable def diagonalHeights (n : ℕ) : WithTop ℝ :=
  ((n : ℝ) : WithTop ℝ)

/-- The defining formula for the diagonal heights. -/
theorem diagonalHeights_def (n : ℕ) : diagonalHeights n = ((n : ℝ) : WithTop ℝ) := (rfl)

/-- The diagonal heights are the affine sequence of intercept `0` and slope `1`. -/
theorem diagonalHeights_eq_affine :
    diagonalHeights = fun n : ℕ => ((0 + 1 * n : ℝ) : WithTop ℝ) := by
  ext n
  simp [diagonalHeights_def]

/-- The diagonal heights are their own lower convex envelope, so every index is a contact
point. -/
@[simp] theorem lowerConvexEnvelope_diagonalHeights :
    lowerConvexEnvelope diagonalHeights = diagonalHeights := by
  rw [diagonalHeights_eq_affine]
  exact (isConvexSeq_affine 0 1).lowerConvexEnvelope_eq

/-- The only vertex of the envelope of the diagonal heights is `0`. -/
theorem setOf_isVertex_lowerConvexEnvelope_diagonalHeights :
    {n | IsVertex (lowerConvexEnvelope diagonalHeights) n} = {0} := by
  ext n
  rw [lowerConvexEnvelope_diagonalHeights, diagonalHeights_eq_affine]
  exact isVertex_affine_iff

/-! ### Three collinear points -/

/-- The three collinear points `(0, 0), (1, 1), (2, 2)`. -/
noncomputable def segmentHeights (n : ℕ) : WithTop ℝ :=
  if n ≤ 2 then ((n : ℝ) : WithTop ℝ) else ⊤

/-- The defining formula for the three collinear points. -/
theorem segmentHeights_def (n : ℕ) :
    segmentHeights n = if n ≤ 2 then ((n : ℝ) : WithTop ℝ) else ⊤ := (rfl)

/-- The three collinear points have vertices `0` and `2` only. -/
theorem setOf_isVertex_segmentHeights : {n | IsVertex segmentHeights n} = {0, 2} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain _ | _ | _ | m := n
  · simp [segmentHeights_def]
  · norm_num [isVertex_add_one_iff, segmentHeights_def, unitSlope_def]
  · norm_num [isVertex_add_one_iff, segmentHeights_def]
  · simp [isVertex_add_one_iff, segmentHeights_def]

/-! ### A last contact point on a ray -/

open FirstBreakExample

/-- The envelope of the heights `0, 0, 1/2, 1/3, …` is the horizontal ray of height `0`. -/
@[simp] theorem lowerConvexEnvelope_heights : lowerConvexEnvelope heights = 0 := by
  have hnonneg : 0 ≤ heights := fun n => by
    simpa using isSupportingLine_iff_forall.mp isSupportingLine_heights n
  have hle : (fun n => (heights n).toEReal) ≤ fun _ => ((1 : ℝ) : EReal) := fun n => by
    dsimp only
    rw [heights_def]
    split_ifs with hn
    · rw [← WithTop.coe_zero, WithTop.toEReal_coe]
      exact EReal.coe_le_coe_iff.mpr zero_le_one
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      rw [WithTop.toEReal_coe]
      exact EReal.coe_le_coe_iff.mpr (inv_le_one_of_one_le₀ h1)
  have hgrowth : LinearGrowth.linearGrowthInf (fun n => (heights n).toEReal) ≤ 0 :=
    (LinearGrowth.linearGrowthInf_monotone hle).trans_eq
      (LinearGrowth.linearGrowthInf_const (EReal.coe_ne_bot 1) (EReal.coe_ne_top 1))
  exact ((isLowerConvexEnvelope_zero_of_linearGrowthInf_nonpos heights_zero hnonneg
    hgrowth).eq_lowerConvexEnvelope).symm

/-- The minimal secant slope from the origin is `0`. -/
theorem sInf_secantSlopes_heights_zero : sInf (secantSlopes heights 0) = 0 := by
  refine IsLeast.csInf_eq ⟨mem_secantSlopes.mpr ⟨1, one_pos, by simp, by simp⟩, ?_⟩
  intro σ hσ
  obtain ⟨n, -, -, rfl⟩ := mem_secantSlopes.mp hσ
  rw [heights_zero, WithTop.untop₀_zero, Nat.cast_zero, sub_zero, sub_zero, heights_def]
  split_ifs
  · simp
  · rw [WithTop.untop₀_coe]
    positivity

/-- The index `1` is the largest one attaining the minimal secant slope from the origin. -/
theorem isGreatest_setOf_secantSlope_eq_sInf_secantSlopes_heights_zero :
    IsGreatest {n | 0 < n ∧ heights n ≠ ⊤ ∧
      ((heights n).untop₀ - (heights 0).untop₀) / ((n : ℝ) - (0 : ℕ)) =
        sInf (secantSlopes heights 0)} 1 := by
  refine ⟨⟨one_pos, by simp, by simp [sInf_secantSlopes_heights_zero]⟩, ?_⟩
  rintro n ⟨hn, -, hslope⟩
  by_contra h1
  rw [sInf_secantSlopes_heights_zero, heights_zero, heights_def,
    ite_eq_right (by omega : ¬n ≤ 1)] at hslope
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [WithTop.untop₀_coe, WithTop.untop₀_zero, sub_zero, Nat.cast_zero] at hslope
  exact (div_pos (inv_pos.mpr hpos) hpos).ne' hslope

/-- The index `1` is a contact point of the envelope of the heights `0, 0, 1/2, 1/3, …`. -/
theorem lowerConvexEnvelope_heights_one : lowerConvexEnvelope heights 1 = heights 1 := by
  simp

/-- The largest index attaining the minimal secant slope from the origin is not a vertex of the
envelope of the heights `0, 0, 1/2, 1/3, …`. -/
theorem not_isVertex_lowerConvexEnvelope_heights_one :
    ¬IsVertex (lowerConvexEnvelope heights) 1 := by
  simp [isVertex_add_one_iff, unitSlope_def]

end TauCeti.VertexExample
