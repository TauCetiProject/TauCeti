/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Star

/-!
# The Stein series in a normed ring

If the powers of `g` tend to zero, they decay at a geometric rate. The factors
`star g ^ k * q` stay bounded by continuity of the involution. Thus the series
`∑' k, star g ^ k * q * g ^ k` converges in a complete ring, even when the involution
does not preserve the norm.

In a normed ring, `IsTopologicallyNilpotent.star_mul_mul_sub_eq_neg_iff` identifies this sum
as the unique solution of the Stein equation. The difference of any two solutions vanishes by
`IsTopologicallyNilpotent.eq_zero_of_star_mul_mul_eq`.
-/

public section

open Filter

namespace IsTopologicallyNilpotent

/-- The Stein series converges for every right-hand side. -/
theorem summable_star_pow_mul_mul_pow {R : Type*} [SeminormedRing R] [StarMul R]
    [ContinuousStar R] [CompleteSpace R] {g : R} (hg : IsTopologicallyNilpotent g) (q : R) :
    Summable fun k : ℕ ↦ star g ^ k * q * g ^ k := by
  have hr := TauCeti.isTopologicallyNilpotent_iff_gelfandRadius_lt_one.mp hg
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hr
  have hr₀ := (gelfandRadius_nonneg g).trans hr₁.le
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt g hr₁
  unfold IsTopologicallyNilpotent at hg
  obtain ⟨B, hB⟩ := (hg.star.mul_const q).norm.isBoundedUnder_le.eventually_le
  refine Summable.of_norm_bounded_eventually_nat
    (((summable_geometric_of_lt_one hr₀ hr₂).mul_left C).mul_left B) ?_
  filter_upwards [hB] with k hk
  simp only [star_pow] at hk
  exact (norm_mul_le _ _).trans (mul_le_mul hk (hC k) (norm_nonneg _) ((norm_nonneg _).trans hk))

/-- The Stein equation has a unique solution, given by the Stein series. -/
theorem star_mul_mul_sub_eq_neg_iff {R : Type*} [NormedRing R] [StarMul R]
    [ContinuousStar R] [CompleteSpace R] {g : R} (hg : IsTopologicallyNilpotent g) (p q : R) :
    star g * p * g - p = -q ↔ p = ∑' k : ℕ, star g ^ k * q * g ^ k := by
  have hs := hg.summable_star_pow_mul_mul_pow q
  let s := ∑' k : ℕ, star g ^ k * q * g ^ k
  -- Removing the zeroth term amounts to multiplying the sum on the left and right.
  have he : s - star g * s * g = q := by
    rw [sub_eq_iff_eq_add]
    unfold s
    conv_lhs => rw [hs.tsum_eq_zero_add]
    rw [← hs.tsum_mul_left, ← (hs.mul_left (star g)).tsum_mul_right]
    simp only [pow_zero, one_mul, mul_one, pow_succ' (star g), pow_succ g, mul_assoc]
  rw [← neg_sub, neg_inj]
  refine ⟨fun hp ↦ sub_eq_zero.mp ?_, fun h ↦ h.symm ▸ he⟩
  apply hg.eq_zero_of_star_mul_mul_eq
  rw [mul_sub, sub_mul]
  exact (sub_eq_sub_iff_sub_eq_sub.mp (hp.trans he.symm)).symm

end IsTopologicallyNilpotent
