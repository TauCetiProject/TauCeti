/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Real.DiniDeriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSub

/-!
# Dini derivatives of typical continuous functions

A property holds for the typical continuous function on `[a, b]` if the continuous functions without
it form a meagre set in `C(Icc a b, ℝ)`. Functions on `[a, b]` are extended to `ℝ` by
`Set.IccExtend`; this does not affect the right Dini derivatives at points of `[a, b)`.

## Main results

- `isMeagre_setOf_exists_rightDini_finite`: the Banach–Mazurkiewicz theorem on `[a, b]`, `a ≤ b`.
- `residual_forall_not_differentiableAt`: for `a ≤ b`, the typical continuous function on `[a, b]`
  is differentiable at no point of `(a, b)`.

## References

- E. Hewitt and K. Stromberg, *Real and Abstract Analysis*, Springer-Verlag, 1965,
  §17, Theorem (17.8), p. 260.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Exercise (8.6), p. 42.
-/

public section

open Filter Set
open scoped Real Topology

namespace TauCeti.Real

/-- For `a ≤ b`, `δ > 0` and `K` real, the continuous functions `g` on `[a, b]` that satisfy
`|g y - g x| ≤ K * (y - x)` on `(x, x + δ]`, for some `x ∈ [a, b - δ]`, form a nowhere dense set. -/
private theorem isNowhereDense_setOf_exists_forall_abs_sub_le {a b : ℝ} (hab : a ≤ b) (K : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    IsNowhereDense {g : C(Icc a b, ℝ) | ∃ x ∈ Icc a (b - δ), ∀ y ∈ Ioc x (x + δ),
      |IccExtend hab g y - IccExtend hab g x| ≤ K * (y - x)} := by
  rw [isNowhereDense_iff_forall_notMem_nhds]
  intro g₀ _ hg₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hg₀
  obtain ⟨d, hd, hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g₀.continuous) (r / 8) (by positivity)
  -- The period `η` of the cosine that is added to `g₀`.
  obtain ⟨p, hp, hKp⟩ := exists_pos_mul_lt (by positivity : 0 < r / 8) |K|
  obtain ⟨η, hη, hηp, hηδ, hηd⟩ : ∃ η > 0, η ≤ p ∧ η ≤ δ ∧ η ≤ d / 2 :=
    ⟨min p (min δ (d / 2)), by positivity, by simp⟩
  let w : C(Icc a b, ℝ) := ⟨fun t ↦ r / 2 * Real.cos (2 * π / η * t), by fun_prop⟩
  have hw : g₀ + w ∈ Metric.ball g₀ r := by
    rw [Metric.mem_ball, dist_self_add_left]
    refine ((ContinuousMap.norm_le _ (half_pos hr).le).2 fun t ↦ ?_).trans_lt (half_lt_self hr)
    simp only [w, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr)]
    exact mul_le_of_le_one_right (half_pos hr).le (Real.abs_cos_le_one _)
  obtain ⟨g, ⟨x, hx, hxg⟩, hg⟩ := Metric.mem_closure_iff.1 (hball hw) (r / 16) (by positivity)
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Ioc x (x + η),
      1 ≤ |Real.cos (2 * π / η * y) - Real.cos (2 * π / η * x)| := by
    obtain ⟨s, hs, hxs⟩ := Real.exists_mem_Ioc_one_le_abs_cos_sub_cos (2 * π / η * x)
    obtain ⟨y, rfl⟩ : ∃ y, s = 2 * π / η * y := ⟨η / (2 * π) * s, by field_simp⟩
    have hc : 0 < 2 * π / η := by positivity
    rw [show 2 * π / η * x + 2 * π = 2 * π / η * (x + η) by field_simp] at hs
    exact ⟨y, ⟨lt_of_mul_lt_mul_left hs.1 hc.le, le_of_mul_le_mul_left hs.2 hc⟩, hxs⟩
  have hxI : x ∈ Icc a b := ⟨hx.1, by linarith [hx.2]⟩
  have hyI : y ∈ Icc a b := ⟨hx.1.trans hy.1.le, by linarith [hx.2, hy.2]⟩
  have hslope := hxg y ⟨hy.1, by linarith [hy.2]⟩
  rw [IccExtend_of_mem _ _ hyI, IccExtend_of_mem _ _ hxI] at hslope
  have hg₀xy : |g₀ ⟨y, hyI⟩ - g₀ ⟨x, hxI⟩| < r / 8 := by
    refine hunif (Subtype.dist_eq _ _ |>.trans_lt ?_)
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy.1)]
    linarith [hy.2]
  have hgy := (ContinuousMap.dist_apply_le_dist (f := g₀ + w) (g := g) ⟨y, hyI⟩).trans_lt hg
  have hgx := (ContinuousMap.dist_apply_le_dist (f := g₀ + w) (g := g) ⟨x, hxI⟩).trans_lt hg
  rw [Real.dist_eq, add_apply] at hgy hgx
  have hKxy : K * (y - x) < r / 8 :=
    (mul_le_mul (le_abs_self K) (by linarith [hy.2]) (sub_nonneg.2 hy.1.le)
      (abs_nonneg K)).trans_lt hKp
  have hcxy : r / 2 ≤ |w ⟨y, hyI⟩ - w ⟨x, hxI⟩| := by
    simp only [w, ContinuousMap.coe_mk]
    rw [← mul_sub, abs_mul, abs_of_pos (half_pos hr)]
    exact le_mul_of_one_le_right (half_pos hr).le hxy
  grind

/-- The **Banach–Mazurkiewicz theorem**: for `a ≤ b`, the continuous functions on `[a, b]` having,
at some point of `[a, b)`, an upper right Dini derivative other than `+∞` and a lower right Dini
derivative other than `-∞` form a meagre set (Hewitt–Stromberg, (17.8)). -/
theorem isMeagre_setOf_exists_rightDini_finite {a b : ℝ} (hab : a ≤ b) :
    IsMeagre {g : C(Icc a b, ℝ) | ∃ x ∈ Ico a b,
      upperRightDini (IccExtend hab ⇑g) x ≠ ⊤ ∧
        lowerRightDini (IccExtend hab ⇑g) x ≠ ⊥} := by
  refine (isMeagre_iUnion fun n : ℕ ↦ (isNowhereDense_setOf_exists_forall_abs_sub_le hab n
    (Nat.one_div_pos_of_nat (n := n) (α := ℝ))).isMeagre).mono ?_
  rintro g ⟨x, hx, hu, hl⟩
  simp only [upperRightDini_def, lowerRightDini_def] at hu hl
  obtain ⟨C, hC⟩ := exists_eventually_abs_sub_le_of_limsup_slope_ne_top_of_liminf_slope_ne_bot hu hl
  obtain ⟨u, hxu, hCu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hC
  obtain ⟨n, hCn, hnu, hnb⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop C).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.2 hxu)).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.2 hx.2)))).exists
  refine mem_iUnion.2 ⟨n, x, ⟨hx.1, by linarith⟩, fun y hy ↦ ?_⟩
  have h := hCu ⟨hy.1, by linarith [hy.2]⟩
  rw [mem_ofPred_eq, abs_of_pos (sub_pos.2 hy.1)] at h
  exact h.trans (mul_le_mul_of_nonneg_right hCn (sub_nonneg.2 hy.1.le))

/-- For `a ≤ b`, the typical continuous function on `[a, b]` is differentiable at no point of
`(a, b)`: the continuous functions with this property form a residual set (Kechris, Exercise
(8.6)). -/
theorem residual_forall_not_differentiableAt {a b : ℝ} (hab : a ≤ b) :
    ∀ᶠ g : C(Icc a b, ℝ) in residual C(Icc a b, ℝ),
      ∀ x ∈ Ioo a b, ¬ DifferentiableAt ℝ (IccExtend hab ⇑g) x := by
  have hmeagre := isMeagre_setOf_exists_rightDini_finite hab
  rw [IsMeagre] at hmeagre
  filter_upwards [hmeagre] with g hg x hx hd
  obtain ⟨hu, hl, -⟩ := hasDerivAt_iff_dini.1 hd.hasDerivAt
  exact hg ⟨x, Ioo_subset_Ico_self hx, hu.trans_ne (EReal.coe_ne_top _),
    hl.trans_ne (EReal.coe_ne_bot _)⟩

end TauCeti.Real
