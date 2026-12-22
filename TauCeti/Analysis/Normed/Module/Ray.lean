/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Ray
public import TauCeti.LinearAlgebra.Ray
import TauCeti.Analysis.Convex.Topology

/-!
# Norm estimates and partitions of rays

`TauCeti.sameRay_of_partition` chains ray relations along a finite ordered partition of an
interval in a linear order, provided a map `w` vanishes at a point of the interval only if it
vanishes at every earlier point. For a map into a normed additive group, this vanishing condition
follows from monotonicity of the norm. No compatibility between the norm and scalar
multiplication is needed.

For vectors on distinct rays, the norm of the difference of nonnegative multiples controls the
sum of the coefficients, with a constant depending only on the two vectors.

In a real normed space, the segment between two points of a ray keeps any lower bound on the norm
of its ends, since the norm is additive along a ray (`SameRay.norm_add`).

Near its endpoint `c`, a segment `[c, a]` coincides with the ray from `c` through `a`, and the
points of a ray from `c` tend to `c` without reaching it.

## Main results

* `TauCeti.sameRay_of_partition_of_monotoneOn_norm`: rays chain through a partition when the norm
  is nondecreasing.
* `TauCeti.exists_mul_add_le_norm_sub_of_not_sameRay`: distinct rays have a uniform
  lower bound for differences of nonnegative multiples.
* `TauCeti.tendsto_add_smul_nhdsGT_nhdsNE`: a ray from `c` tends to `c` through points other than
  `c`.
* `TauCeti.eventually_mem_segment_iff_sameRay`: near its endpoint `c`, a segment from `c` is the ray
  from `c` through its other endpoint.
* `SameRay.le_norm_smul_add_smul`: a convex combination of two points of a ray of norm at least
  `r` has norm at least `r`.
-/

public section

open Set

namespace TauCeti

variable {R α F : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [LinearOrder α] [NormedAddCommGroup F] [Module R F] {w : α → F}

/-- **Rays chain through a partition, normed form.** If a map `w` into a normed additive group with
an ordered scalar module structure lies, on each piece of an ordered partition, on the ray of its
value at the end of that piece, and its norm is nondecreasing, then every value lies on the ray of
the final value. -/
theorem sameRay_of_partition_of_monotoneOn_norm {k : ℕ} (τ : Fin (k + 2) → α)
    (hτ : ∀ i : Fin (k + 1), τ i.castSucc ≤ τ i.succ)
    (hpiece : ∀ i : Fin (k + 1), ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
      SameRay R (w t) (w (τ i.succ)))
    (hmono : MonotoneOn (fun t ↦ ‖w t‖) (Icc (τ 0) (τ (Fin.last (k + 1)))))
    {t : α} (ht : t ∈ Icc (τ 0) (τ (Fin.last (k + 1)))) :
    SameRay R (w t) (w (τ (Fin.last (k + 1)))) :=
  sameRay_of_partition τ hτ hpiece (fun _ hs _ hu hsu hu0 ↦ by simpa [hu0] using hmono hs hu hsu)
    ht

section Separation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The difference of nonnegative multiples of vectors on distinct rays has norm bounded
below by a positive constant times the sum of the coefficients.

Adapted from Ayush Khaitan's Meeks–Yau corner formalization. -/
theorem exists_mul_add_le_norm_sub_of_not_sameRay {v₁ v₂ : E} (h : ¬ SameRay ℝ v₁ v₂) :
    ∃ m > 0, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → m * (a + b) ≤ ‖a • v₁ - b • v₂‖ := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_segment ℝ v₁ (-v₂)).exists_isMinOn
    ⟨v₁, left_mem_segment ℝ v₁ (-v₂)⟩ continuous_norm.continuousOn
  have hz0 : z ≠ 0 := by
    intro heq
    have hr : SameRay ℝ (-v₁) (-v₂) := by
      simpa [heq] using mem_segment_iff_sameRay.1 hz
    exact h hr.of_neg
  refine ⟨‖z‖, norm_pos_iff.2 hz0, fun a b ha hb ↦ ?_⟩
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · rw [← hab, mul_zero]
    exact norm_nonneg _
  have hv : (a / (a + b)) • v₁ + (b / (a + b)) • (-v₂) ∈ segment ℝ v₁ (-v₂) :=
    mem_segment_iff_div.2 ⟨a, b, ha, hb, hab, rfl⟩
  have heq : a • v₁ - b • v₂ =
      (a + b) • ((a / (a + b)) • v₁ + (b / (a + b)) • (-v₂)) := by
    simp [smul_add, smul_smul, mul_div_cancel₀, hab.ne', sub_eq_add_neg]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hab]
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hmin hv) hab.le)

end Separation

section Germ

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a c w : E}

/-- Along the ray from `c` in a nonzero direction `w`, the points `c + t • w` tend to `c` through
points other than `c` as `t` decreases to `0`. -/
theorem tendsto_add_smul_nhdsGT_nhdsNE (hw : w ≠ 0) :
    Tendsto (fun t : ℝ => c + t • w) (𝓝[>] 0) (𝓝[≠] c) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun t : ℝ => c + t • w).tendsto'
    0 c (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [ht.ne', hw]

/-- **Near its endpoint `c`, the segment `[c, a]` is the ray from `c` through `a`.** -/
theorem eventually_mem_segment_iff_sameRay (ha : a ≠ c) :
    ∀ᶠ z in 𝓝[≠] c, z ∈ segment ℝ c a ↔ SameRay ℝ (z - c) (a - c) := by
  have ha' : a - c ≠ 0 := sub_ne_zero.2 ha
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (Metric.ball_mem_nhds c (norm_pos_iff.2 ha')), self_mem_nhdsWithin] with z hz hzc
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [add_sub_cancel_left]
    exact SameRay.sameRay_nonneg_smul_left _ ht.1
  · intro h
    obtain ⟨r, hr, hrz⟩ := h.symm.exists_pos_left ha' (sub_ne_zero.2 hzc)
    refine ⟨r, ⟨hr.le, ?_⟩, by simp only [hrz, add_sub_cancel]⟩
    rw [dist_eq_norm, ← hrz, norm_smul, Real.norm_of_nonneg hr.le] at hz
    exact ((mul_lt_iff_lt_one_left (norm_pos_iff.2 ha')).1 hz).le

end Germ

end TauCeti

namespace SameRay

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x y : E} {a b r : ℝ}

/-- **The segment between two points of a ray keeps a lower bound on the norm.** If `x` and `y`
lie on the same ray and both have norm at least `r`, then so does every convex combination
`a • x + b • y`. -/
theorem le_norm_smul_add_smul (h : SameRay ℝ x y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) : r ≤ ‖a • x + b • y‖ := by
  rw [((h.nonneg_smul_left ha).nonneg_smul_right hb).norm_add, norm_smul_of_nonneg ha,
    norm_smul_of_nonneg hb]
  have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
  have h₁ := mul_le_mul_of_nonneg_left hx ha
  have h₂ := mul_le_mul_of_nonneg_left hy hb
  linarith

end SameRay
