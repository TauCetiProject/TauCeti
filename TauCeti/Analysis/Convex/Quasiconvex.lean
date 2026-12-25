/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Convex.Quasiconvex
public import TauCeti.Order.Filter.Extr
import TauCeti.Analysis.Convex.Segment

/-!
# Quasiconvex and quasiconcave functions

A function quasiconvex on `s` is bounded on each segment between two points of `s` by the larger
of its values at the endpoints (`QuasiconvexOn.le_max_of_mem_segment`), and in a linearly ordered
field likewise on each interval `[x, z]` with `x, z ∈ s` (`QuasiconvexOn.le_max_of_mem_Icc`).
These are the quasiconvex counterparts of Mathlib's `ConvexOn.le_max_of_mem_segment` and
`ConvexOn.le_max_of_mem_Icc`.

An even quasiconvex function increases along rays from the origin
(`QuasiconvexOn.apply_smul_le_apply_smul`), so it is smallest there
(`QuasiconvexOn.apply_zero_le_apply`).
On a linearly ordered field, an even function that is nondecreasing on `[0, ∞)` is quasiconvex
(`Function.Even.quasiconvexOn_univ`).

For a codirected target, quasiconcavity forces the domain to be convex, so it fails on every
finite set with at least two points (`Set.Nontrivial.not_quasiconcaveOn_of_finite`). The feasible
maximizers of a quasiconcave payoff form a convex set (`QuasiconcaveOn.convex_argmaxCorr`).
-/

public section

/-- A quasiconvex function is bounded on a segment by the larger of its values at the
endpoints. -/
theorem QuasiconvexOn.le_max_of_mem_segment {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] {s : Set E} {f : E → β} {x y z : E}
    (hf : QuasiconvexOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ segment 𝕜 x z) :
    f y ≤ max (f x) (f z) :=
  ((hf (max (f x) (f z))).segment_subset ⟨hx, le_max_left _ _⟩ ⟨hz, le_max_right _ _⟩ hy).2

/-- A function quasiconvex on a set `s` of a linearly ordered field is bounded on an interval
`[x, z]` with `x, z ∈ s` by the larger of its values at the endpoints. -/
theorem QuasiconvexOn.le_max_of_mem_Icc {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [LinearOrder β] {s : Set 𝕜} {f : 𝕜 → β} {x y z : 𝕜}
    (hf : QuasiconvexOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ Set.Icc x z) :
    f y ≤ max (f x) (f z) :=
  hf.le_max_of_mem_segment hx hz (Icc_subset_segment hy)

/-- An even function on a linearly ordered field that is nondecreasing on `[0, ∞)` is
quasiconvex. -/
theorem Function.Even.quasiconvexOn_univ {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [LinearOrder β] {f : 𝕜 → β} (hf : f.Even)
    (hmono : MonotoneOn f (Set.Ici 0)) : QuasiconvexOn 𝕜 Set.univ f := by
  have habs (x : 𝕜) : f |x| = f x := by
    rcases abs_choice x with h | h <;> rw [h]
    exact hf x
  refine quasiconvexOn_iff_le_max.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [← habs x, ← habs y, ← hmono.map_max (abs_nonneg x) (abs_nonneg y), ← habs]
  refine hmono (abs_nonneg _) ((abs_nonneg x).trans (le_max_left _ _)) ?_
  calc |a • x + b • y| ≤ a * |x| + b * |y| := by
        simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
          abs_add_le (a • x) (b • y)
    _ ≤ a * max |x| |y| + b * max |x| |y| := by gcongr <;> simp
    _ = max |x| |y| := by rw [← add_mul, hab, one_mul]

/-- **An even quasiconvex function increases along rays from the origin.** Its value at `a • x` is
at most its value at `b • x` when `|a| ≤ |b|`. -/
@[to_dual (dont_translate := 𝕜)
/-- **An even quasiconcave function decreases along rays from the origin.** Its value at `b • x` is
at most its value at `a • x` when `|a| ≤ |b|`. -/]
theorem QuasiconvexOn.apply_smul_le_apply_smul {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [LinearOrder β] {f : E → β}
    (hf : QuasiconvexOn 𝕜 Set.univ f) (hfe : f.Even) {a b : 𝕜} (hab : |a| ≤ |b|) (x : E) :
    f (a • x) ≤ f (b • x) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [abs_zero, abs_nonpos_iff] at hab
    rw [hab]
  -- `a • x` lies on the segment between `b • x` and `-(b • x)`.
  have hc : |a / b| ≤ 1 := by rwa [abs_div, div_le_one (abs_pos.2 hb)]
  have h := (quasiconvexOn_iff_le_max.1 hf).2 (Set.mem_univ (b • x)) (Set.mem_univ (-(b • x)))
    (by linarith [neg_le_of_abs_le hc] : 0 ≤ (1 + a / b) / 2)
    (by linarith [le_of_abs_le hc] : 0 ≤ (1 - a / b) / 2) (by ring)
  have hseg : ((1 + a / b) / 2) • b • x + ((1 - a / b) / 2) • -(b • x) = a • x := by
    have hcoef : (1 + a / b) / 2 * b - (1 - a / b) / 2 * b = a := by
      field_simp
      ring
    simp only [smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul, hcoef]
  rwa [hfe, max_self, hseg] at h

/-- An even quasiconvex function is smallest at the origin. -/
@[to_dual (dont_translate := 𝕜) apply_le_apply_zero
/-- An even quasiconcave function is largest at the origin. -/]
theorem QuasiconvexOn.apply_zero_le_apply {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [LinearOrder β] {f : E → β}
    (hf : QuasiconvexOn 𝕜 Set.univ f) (hfe : f.Even) (x : E) : f 0 ≤ f x := by
  simpa using hf.apply_smul_le_apply_smul hfe (a := 0) (b := 1) (by simp) x

/-- The feasible maximizers of a payoff that is quasiconcave on the feasible set form a convex
set. -/
theorem QuasiconcaveOn.convex_argmaxCorr {α 𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Preorder β] {φ : α → Set E} {f : α → E → β} {x : α}
    (hf : QuasiconcaveOn 𝕜 (φ x) (f x)) : Convex 𝕜 (TauCeti.argmaxCorr φ f x) := by
  rw [TauCeti.argmaxCorr_def]
  intro y hy z hz a b ha hb hab
  -- The combination lies in the superlevel set at the payoff of each feasible point.
  have h (t : E) (ht : t ∈ φ x) := hf _ ⟨hy.1, hy.2 t ht⟩ ⟨hz.1, hz.2 t ht⟩ ha hb hab
  exact ⟨(h y hy.1).1, fun t ht ↦ (h t ht).2⟩

/-- No function into a codirected order is quasiconcave on a finite set with at least two points
of a vector space. -/
theorem Set.Nontrivial.not_quasiconcaveOn_of_finite {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [LE β] [IsCodirectedOrder β]
    {s : Set E} (hs : s.Nontrivial) (hfin : s.Finite) (f : E → β) : ¬ QuasiconcaveOn 𝕜 s f :=
  fun hf ↦ hf.convex.infinite_of_nontrivial hs hfin
