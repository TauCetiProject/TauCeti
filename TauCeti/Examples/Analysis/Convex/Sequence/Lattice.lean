/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Lattice

/-!
# An infimum of polygons that is not the pointwise minimum

The rays `n ↦ n` and `n ↦ 2 - n` are convex height sequences. Their pointwise minimum
`0, 1, 0, -1, -2, …` is not convex, because its height `1` at index `1` exceeds the average `0`
of the neighbouring heights. Their infimum in `TauCeti.ConvexSeq` is instead the ray `n ↦ -n` of
slope `-1` from the origin. A polygon below both rays has height at most `0` at the origin and at
most `2 - k` at every index `k`. Its chord from `0` to `k` puts its height at `n ≤ k` at most
`2 n / k - n`, and letting `k` grow gives the bound `-n`. The secant slopes `(2 - k) / k` from the
origin decrease to `-1` without reaching it, so the slope of the infimum is attained by no point
of the second ray.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition, Graduate
  Texts in Mathematics 58, Springer, 1984, Chapter IV §3.
-/

public section

namespace TauCeti.ConvexSeqExample

/-- The affine ray `n ↦ c + m n`, as a polygon. -/
noncomputable def ray (c m : ℝ) : ConvexSeq :=
  ⟨fun n => ((c + m * n : ℝ) : WithTop ℝ), isConvexSeq_affine c m⟩

/-- The heights of the ray `n ↦ c + m n`. -/
@[simp]
theorem ray_apply (c m : ℝ) (n : ℕ) : ray c m n = ((c + m * n : ℝ) : WithTop ℝ) :=
  (rfl)

/-- The pointwise minimum of the rays `n ↦ n` and `n ↦ 2 - n` is not convex. -/
theorem not_isConvexSeq_coe_ray_inf_coe_ray : ¬IsConvexSeq (⇑(ray 0 1) ⊓ ⇑(ray 2 (-1))) := by
  intro h
  have h₁ := (isConvexSeq_iff_two_mul_le.mp h).2 0 (by simp) (by simp)
  norm_num [← WithTop.coe_min] at h₁

/-- A polygon below the rays `n ↦ n` and `n ↦ 2 - n` lies below the ray `n ↦ -n`. -/
theorem le_ray_zero_neg_one {g : ConvexSeq} (h₁ : g ≤ ray 0 1) (h₂ : g ≤ ray 2 (-1)) :
    g ≤ ray 0 (-1) := by
  refine ConvexSeq.le_def.mpr fun n => ?_
  -- The heights of `g` are finite, at most `0` at the origin and at most `2 - k` at `k`.
  have hle (k : ℕ) : g k ≤ ((2 - k : ℝ) : WithTop ℝ) := by
    simpa [sub_eq_add_neg] using ConvexSeq.le_def.mp h₂ k
  have hne (k : ℕ) : g k ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hle k)
  have h₀ : (g 0).untop₀ ≤ 0 := by
    simpa using WithTop.untop₀_le_untop₀ WithTop.coe_ne_top (ConvexSeq.le_def.mp h₁ 0)
  have hk (k : ℕ) : (g k).untop₀ ≤ 2 - k := by
    have := WithTop.untop₀_le_untop₀ WithTop.coe_ne_top (hle k)
    rwa [WithTop.untop₀_coe] at this
  rw [← WithTop.coe_untop₀_of_ne_top (hne n), ray_apply, WithTop.coe_le_coe]
  by_contra! hlt
  -- Choose `k > n` so large that the chord from `0` to `k` lies below `g n` at `n`.
  set ε := (g n).untop₀ + n
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hkn⟩ := exists_nat_gt (n + 2 * n / ε)
  have hnk : (n : ℝ) ≤ k := by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * n) hε.le]
  have hkε : 2 * n < k * ε := by
    have := (div_lt_iff₀ hε).mp (show 2 * (n : ℝ) / ε < k by linarith)
    linarith
  have hchord := g.isConvexSeq.chord_inequality (hne 0) (hne k) (Nat.zero_le n)
    (Nat.cast_le.mp hnk)
  push_cast at hchord
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hnk) h₀,
    mul_le_mul_of_nonneg_left (hk k) (Nat.cast_nonneg (α := ℝ) n)]

/-- The infimum of the rays `n ↦ n` and `n ↦ 2 - n` among polygons is the ray `n ↦ -n`. -/
theorem ray_inf_ray : ray 0 1 ⊓ ray 2 (-1) = ray 0 (-1) := by
  refine le_antisymm (le_ray_zero_neg_one inf_le_left inf_le_right)
    (le_inf (ConvexSeq.le_def.mpr fun n => ?_) (ConvexSeq.le_def.mpr fun n => ?_)) <;>
  · simp only [ray_apply, WithTop.coe_le_coe]
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The infimum of the rays `n ↦ n` and `n ↦ 2 - n` is not their pointwise minimum. -/
theorem coe_ray_inf_ray_ne : ⇑(ray 0 1 ⊓ ray 2 (-1)) ≠ ⇑(ray 0 1) ⊓ ⇑(ray 2 (-1)) :=
  fun h => not_isConvexSeq_coe_ray_inf_coe_ray (h ▸ ConvexSeq.isConvexSeq _)

end TauCeti.ConvexSeqExample
