/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Topology

/-!
# Convexity from midpoint convexity

A function `f` is *midpoint convex* on a set `s` when `f (midpoint ℝ x y) ≤ (f x + f y) / 2` for
all `x, y ∈ s`. Jensen's theorem says that on a convex set a continuous midpoint-convex function is
convex. Upper semicontinuity already suffices, and so does boundedness from above on the segments
of the set. This is how convexity is usually checked when only a two-point inequality at midpoints
is available, as in the Bruhat--Tits form of nonpositive curvature in metric geometry.

## Main results

* `TauCeti.le_chord_of_midpoint` — on `[0, 1]`, an upper semicontinuous midpoint-convex real
  function lies below the chord joining its values at `0` and `1`.
* `TauCeti.convexOn_of_midpoint` — on a convex subset of a real topological vector space, an
  upper semicontinuous midpoint-convex function is convex.
* `TauCeti.le_chord_of_midpoint_of_bddAbove`, `TauCeti.convexOn_of_midpoint_of_bddAbove` — the same
  for midpoint-convex functions that are bounded above on segments, with no continuity assumption.
* `IsClosed.convex_of_midpoint_mem` — the set version: a closed set in a real topological vector
  space that contains the midpoint of any two of its points is convex.

## References

* J. L. W. V. Jensen, *Sur les fonctions convexes et les inégalités entre les valeurs moyennes*,
  Acta Math. 30 (1906), 175--193.
-/

public section

namespace TauCeti

open Set

/-- In a division ring in which `2` is invertible, such as `ℝ`, the midpoint of `x` and `y` is
`(x + y) / 2`. -/
theorem midpoint_eq_add_div_two {k : Type*} [DivisionRing k] [Invertible (2 : k)] (x y : k) :
    midpoint k x y = (x + y) / 2 := by
  rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, div_eq_mul_inv,
    (Commute.ofNat_left 2 (x + y)).inv_left₀.eq]

/-- On `[0, 1]`, a midpoint-convex function that is bounded above lies below its chord: its value
at `t` is at most `(1 - t) * g 0 + t * g 1`. No continuity is assumed. -/
theorem le_chord_of_midpoint_of_bddAbove {g : ℝ → ℝ} (hg : BddAbove (g '' Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g (midpoint ℝ s t) ≤ (g s + g t) / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ≤ (1 - t) * g 0 + t * g 1 := by
  -- The gap `c` between `g` and its chord vanishes at both ends of `[0, 1]`, and every point of
  -- `[0, 1]` is the midpoint of an end and another point. So `c` is at most half its supremum.
  set c : ℝ → ℝ := fun u => g u + ((u - 1) * g 0 - u * g 1) with hc_def
  obtain ⟨B, hB⟩ := hg
  have hbdd : BddAbove (c '' Icc 0 1) := by
    refine ⟨B + (|g 0| + |g 1|), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h0 : (u - 1) * g 0 ≤ |g 0| := by
      nlinarith [neg_abs_le (g 0), le_abs_self (g 0), hu.1, hu.2, abs_nonneg (g 0)]
    have h1 : -(u * g 1) ≤ |g 1| := by
      nlinarith [neg_abs_le (g 1), le_abs_self (g 1), hu.1, hu.2, abs_nonneg (g 1)]
    simp only [hc_def]
    linarith [hB ⟨u, hu, rfl⟩]
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, c ((s + u) / 2) ≤ (c s + c u) / 2 := by
    intro s hs u hu
    have := h s hs u hu
    rw [midpoint_eq_add_div_two] at this
    simp only [hc_def]
    linarith
  have hc0 : c 0 = 0 := by simp [hc_def]
  have hc1 : c 1 = 0 := by simp [hc_def]
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, c u ≤ sSup (c '' Icc 0 1) / 2 := by
    intro u hu
    rcases le_total u (1 / 2) with hu' | hu'
    · have hv : 2 * u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
      have := hmid 0 ⟨le_rfl, zero_le_one⟩ _ hv
      rw [zero_add, mul_div_cancel_left₀ u two_ne_zero, hc0] at this
      linarith [le_csSup hbdd ⟨_, hv, rfl⟩]
    · have hv : 2 * u - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2]⟩
      have := hmid 1 ⟨zero_le_one, le_rfl⟩ _ hv
      rw [add_sub_cancel, mul_div_cancel_left₀ u two_ne_zero, hc1] at this
      linarith [le_csSup hbdd ⟨_, hv, rfl⟩]
  have hsup : sSup (c '' Icc 0 1) ≤ sSup (c '' Icc 0 1) / 2 :=
    csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (forall_mem_image.2 hle)
  have := hle t ht
  simp only [hc_def] at this hsup
  linarith

/-- On `[0, 1]`, an upper semicontinuous midpoint-convex function lies below its chord: its value
at `t` is at most `(1 - t) * g 0 + t * g 1`. -/
theorem le_chord_of_midpoint {g : ℝ → ℝ} (hg : UpperSemicontinuousOn g (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g (midpoint ℝ s t) ≤ (g s + g t) / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ≤ (1 - t) * g 0 + t * g 1 :=
  le_chord_of_midpoint_of_bddAbove (hg.bddAbove_of_isCompact isCompact_Icc) h ht

/-- A midpoint-convex function on a convex set that is bounded above on every segment of the set is
convex. No continuity is assumed, and the function may jump at the boundary of the set. -/
theorem convexOn_of_midpoint_of_bddAbove {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    {f : E → ℝ} (hs : Convex ℝ s) (hf : ∀ x ∈ s, ∀ y ∈ s, BddAbove (f '' segment ℝ x y))
    (h : ∀ x ∈ s, ∀ y ∈ s, f (midpoint ℝ x y) ≤ (f x + f y) / 2) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  have hmaps : MapsTo (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) s := fun t ht =>
    hs.lineMap_mem hx hy ht
  have key := le_chord_of_midpoint_of_bddAbove (g := fun t => f (AffineMap.lineMap x y t))
    (by simpa only [segment_eq_image_lineMap, image_image] using hf x hx y hy)
    (fun s' hs' t ht => by
      simpa only [AffineMap.map_midpoint] using h _ (hmaps hs') _ (hmaps ht))
    (t := b) ⟨hb, by linarith⟩
  rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_module,
    ← eq_sub_of_add_eq hab] at key
  simpa only [smul_eq_mul] using key

/-- **Jensen's theorem.** On a convex subset of a real topological vector space, an upper
semicontinuous function that is midpoint convex is convex. In particular, so is a continuous one. -/
theorem convexOn_of_midpoint {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {s : Set E} {f : E → ℝ} (hs : Convex ℝ s)
    (hf : UpperSemicontinuousOn f s)
    (h : ∀ x ∈ s, ∀ y ∈ s, f (midpoint ℝ x y) ≤ (f x + f y) / 2) :
    ConvexOn ℝ s f := by
  refine convexOn_of_midpoint_of_bddAbove hs (fun x hx y hy ↦ ?_) h
  exact (hf.mono (hs.segment_subset hx hy)).bddAbove_of_isCompact (isCompact_segment ℝ x y)

/-- A closed set of reals that contains the midpoint `(x + y) / 2` of any two of its points
`x < y` contains `[a, b]` whenever it contains `a` and `b`. -/
private theorem _root_.IsClosed.Icc_subset_of_midpoint_mem {S : Set ℝ} (hS : IsClosed S)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, x < y → (x + y) / 2 ∈ S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    Icc a b ⊆ S := by
  -- If `σ ∈ [a, b]` were missing, the closest points `u < σ < v` of `S` on either side of it
  -- would have their midpoint in `S`, strictly between `u` and `v`, contradicting their choice.
  intro σ hσ
  by_contra hσS
  have hS₁ : IsClosed (S ∩ Icc a σ) := hS.inter isClosed_Icc
  have hS₂ : IsClosed (S ∩ Icc σ b) := hS.inter isClosed_Icc
  have hbdd₁ : BddAbove (S ∩ Icc a σ) := ⟨σ, fun x hx ↦ hx.2.2⟩
  have hbdd₂ : BddBelow (S ∩ Icc σ b) := ⟨σ, fun x hx ↦ hx.2.1⟩
  have hu := hS₁.csSup_mem ⟨a, ha, left_mem_Icc.2 hσ.1⟩ hbdd₁
  have hv := hS₂.csInf_mem ⟨b, hb, right_mem_Icc.2 hσ.2⟩ hbdd₂
  set u := sSup (S ∩ Icc a σ)
  set v := sInf (S ∩ Icc σ b)
  have huσ : u < σ := hu.2.2.lt_of_ne fun h ↦ hσS (h ▸ hu.1)
  have hσv : σ < v := hv.2.1.lt_of_ne' fun h ↦ hσS (h ▸ hv.1)
  have hm := hmid u hu.1 v hv.1 (huσ.trans hσv)
  rcases le_total ((u + v) / 2) σ with h | h
  · linarith [le_csSup hbdd₁ ⟨hm, by linarith [hu.2.1], h⟩]
  · linarith [csInf_le hbdd₂ ⟨hm, h, by linarith [hv.2.2]⟩]

/-- **A closed midpoint-convex set is convex.** In a real topological vector space, a closed set
`S` that contains the midpoint of any two of its points is convex. This is how a property is
propagated along segments when it is preserved under passing to midpoints and under limits, as
in the bisection form of convexity arguments. -/
theorem _root_.IsClosed.convex_of_midpoint_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} (hS : IsClosed S)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, midpoint ℝ x y ∈ S) : Convex ℝ S := by
  refine convex_iff_segment_subset.2 fun x hx y hy ↦ ?_
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  -- The parameters of the points of `S` on the line through `x` and `y` form a closed set of reals
  -- containing `0` and `1` and the midpoint of any two of its points.
  have hc : Continuous (AffineMap.lineMap (k := ℝ) x y) := by
    simp only [funext (AffineMap.lineMap_apply_module' x y)]
    fun_prop
  have hT : IsClosed (AffineMap.lineMap (k := ℝ) x y ⁻¹' S) := hS.preimage hc
  refine hT.Icc_subset_of_midpoint_mem (fun u hu v hv _ ↦ ?_) (by simpa using hx)
    (by simpa using hy) ht
  rw [mem_preimage, ← midpoint_eq_add_div_two, AffineMap.map_midpoint]
  exact hmid _ hu _ hv

end TauCeti
