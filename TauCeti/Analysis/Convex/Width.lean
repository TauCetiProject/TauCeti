/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SupportFunction
import TauCeti.Analysis.Convex.Separation
import TauCeti.Topology.EMetricSpace.Bounded

/-!
# The width function of a set

For a set `K` in a real inner product space `E`, the *width* of `K` in the direction `u` is

`w_K(u) = h_K(u) + h_K(-u)`,

where `h_K = Set.realSupportFunction K` is the real support function (`Set.widthFunction`). It is
`sSup ⟪K, u⟫ - sInf ⟪K, u⟫` (`Set.widthFunction_eq_sSup_sub_sInf`), so for a nonempty bounded
`K` and a unit vector `u` it is the diameter of the orthogonal projection of `K` on the line `ℝ u`,
the distance between the two hyperplanes orthogonal to `u` supporting the closed convex hull
of `K`.

For bounded sets the width is the support function of the difference body `K - K`
(`Set.widthFunction_eq_realSupportFunction_sub`), so it is nonnegative, even, additive under
Minkowski sums of nonempty sets, positively homogeneous in the set, monotone, invariant under
translations and equivariant under linear isometry equivalences. (The sum of an empty set and `K` is
empty, of width `0`.) It is bounded by `diam K * ‖u‖`, and the diameter of a compact set in a
nontrivial space is its greatest width in a unit direction
(`IsCompact.isGreatest_widthFunction_sphere`). Averaging the width over the unit sphere gives the
mean width.

## Main declarations

* `Set.widthFunction K u`: the width `h_K(u) + h_K(-u)` of `K` in direction `u`.
* `Set.widthFunction_eq_realSupportFunction_sub`: `w_K = h_{K - K}` for bounded `K`.
* `Set.widthFunction_nonneg`, `Set.widthFunction_add`, `Set.widthFunction_smul`,
  `Set.widthFunction_mono`, `Set.widthFunction_vadd`,
  `Set.widthFunction_image_linearIsometryEquiv`: the calculus of widths.
* `Set.widthFunction_le_diam_mul_norm` and `IsCompact.isGreatest_widthFunction_sphere`: the
  diameter of a compact set in a nontrivial space is its greatest width over the unit sphere.
* `Convex.exists_widthFunction_eq_zero_of_interior_eq_empty`: a convex set with empty interior in a
  nontrivial finite-dimensional space has width zero in some unit direction.
* `Set.widthFunction_segment`: the segment `[x, y]` has width `|⟪x - y, u⟫|` in direction `u`.
* `Set.widthFunction_triple`, `Set.widthFunction_quadrilateral`: the width of a triangle, or of a
  quadrilateral whose diagonals meet, is half the sum of the widths of its sides.

## References

* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University
  Press, 2014, §1.7 (support and width functions).
-/

public section

noncomputable section

open Bornology Metric
open scoped RealInnerProductSpace Pointwise

namespace Set

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {K L : Set E}

/-- The width `h_K(u) + h_K(-u)` of a set `K` in the direction `u`, where `h_K` is the real
support function. For a unit vector `u` and a nonempty bounded `K` it is the distance between the
two hyperplanes orthogonal to `u` supporting the closed convex hull of `K`. -/
def widthFunction (K : Set E) (u : E) : ℝ :=
  realSupportFunction K u + realSupportFunction K (-u)

/-- The defining formula for the width function. -/
theorem widthFunction_def (K : Set E) (u : E) :
    widthFunction K u = realSupportFunction K u + realSupportFunction K (-u) := (rfl)

/-- The width function is even. -/
@[simp] theorem widthFunction_neg (K : Set E) (u : E) :
    widthFunction K (-u) = widthFunction K u := by
  rw [widthFunction_def, widthFunction_def, neg_neg, add_comm]

/-- The width of the empty set is zero. -/
@[simp] theorem widthFunction_empty (u : E) : widthFunction (∅ : Set E) u = 0 := by
  simp [widthFunction_def]

/-- A point has width zero in every direction. -/
@[simp] theorem widthFunction_singleton (x u : E) : widthFunction {x} u = 0 := by
  simp [widthFunction_def, inner_neg_right]

/-- Taking the convex hull of a set does not change its width. -/
@[simp] theorem widthFunction_convexHull (K : Set E) :
    widthFunction (convexHull ℝ K) = widthFunction K := by
  funext u
  simp only [widthFunction_def, realSupportFunction_convexHull]

/-- Taking the closure of a set does not change its width. -/
@[simp] theorem widthFunction_closure (K : Set E) :
    widthFunction (closure K) = widthFunction K := by
  funext u
  simp only [widthFunction_def, realSupportFunction_closure]

/-- The width is the supremum minus the infimum of the inner products with `u` on `K`. Both
sides use the conventions of `sSup` and `sInf` on `ℝ` for empty or unbounded images. -/
theorem widthFunction_eq_sSup_sub_sInf (K : Set E) (u : E) :
    widthFunction K u = sSup ((fun x ↦ ⟪x, u⟫) '' K) - sInf ((fun x ↦ ⟪x, u⟫) '' K) := by
  rw [widthFunction_def, realSupportFunction_eq_sSup, realSupportFunction_eq_sSup, sub_eq_add_neg,
    ← Real.sSup_neg, ← image_neg_eq_neg, image_image]
  simp only [inner_neg_right]

/-- The width of a bounded set is nonnegative. -/
theorem widthFunction_nonneg (hK : IsBounded K) (u : E) : 0 ≤ widthFunction K u := by
  obtain rfl | hne := K.eq_empty_or_nonempty
  · simp
  rw [widthFunction_eq_sSup_sub_sInf, sub_nonneg]
  exact csInf_le_csSup (hne.image _) (hK.image_inner u).bddBelow (hK.image_inner u).bddAbove

/-- The width of a bounded set is continuous in the direction. -/
theorem continuous_widthFunction (hK : IsBounded K) : Continuous (widthFunction K) :=
  (continuous_realSupportFunction hK).add ((continuous_realSupportFunction hK).comp continuous_neg)

/-- The width is monotone under inclusion in a bounded set. -/
theorem widthFunction_mono (hKL : K ⊆ L) (hL : IsBounded L) (u : E) :
    widthFunction K u ≤ widthFunction L u := by
  obtain rfl | hK := K.eq_empty_or_nonempty
  · simpa using widthFunction_nonneg hL u
  exact add_le_add (realSupportFunction_mono hK hKL (hL.image_inner u).bddAbove)
    (realSupportFunction_mono hK hKL (hL.image_inner (-u)).bddAbove)

/-- The width is additive under Minkowski sums of nonempty bounded sets. -/
theorem widthFunction_add (hK : K.Nonempty) (hL : L.Nonempty) (hKb : IsBounded K)
    (hLb : IsBounded L) (u : E) :
    widthFunction (K + L) u = widthFunction K u + widthFunction L u := by
  simp only [widthFunction_def, realSupportFunction_add_of_bddAbove hK hL _
    (hKb.image_inner _).bddAbove (hLb.image_inner _).bddAbove]
  ring

/-- Scaling a set by `c ≥ 0` scales its width by `c`. -/
theorem widthFunction_smul (K : Set E) (u : E) {c : ℝ} (hc : 0 ≤ c) :
    widthFunction (c • K) u = c * widthFunction K u := by
  simp only [widthFunction_def, realSupportFunction_smul _ _ hc, mul_add]

/-- The width of a bounded set is invariant under translation. -/
theorem widthFunction_vadd (hK : IsBounded K) (a u : E) :
    widthFunction (a +ᵥ K) u = widthFunction K u := by
  obtain rfl | hne := K.eq_empty_or_nonempty
  · simp
  -- Mathlib states no identity between `a +ᵥ K` and `{a} + K`, so we derive it from the image
  -- descriptions `image_vadd` and `singleton_add` in order to apply `widthFunction_add`.
  have hvadd : a +ᵥ K = {a} + K := by simp only [← image_vadd, singleton_add, vadd_eq_add]
  rw [hvadd, widthFunction_add (singleton_nonempty a) hne isBounded_singleton hK,
    widthFunction_singleton, zero_add]

/-- The width of the image of a set under a linear isometric equivalence `f` is the width of the
set in the direction `f.symm u`. -/
theorem widthFunction_image_linearIsometryEquiv {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : E ≃ₗᵢ[ℝ] F) (K : Set E) (u : F) :
    widthFunction (f '' K) u = widthFunction K (f.symm u) := by
  simp only [widthFunction_def, realSupportFunction_image_linearIsometryEquiv, map_neg]

/-- The width of a bounded set is the support function of its difference body `K - K`. -/
theorem widthFunction_eq_realSupportFunction_sub (hKb : IsBounded K) (u : E) :
    widthFunction K u = realSupportFunction (K - K) u := by
  obtain rfl | hK := K.eq_empty_or_nonempty
  · simp
  rw [sub_eq_add_neg, realSupportFunction_add_of_bddAbove hK hK.neg u
    (hKb.image_inner u).bddAbove (hKb.neg.image_inner u).bddAbove,
    realSupportFunction_neg, widthFunction_def]

/-- The width of a bounded set in the direction `u` is at most its diameter times `‖u‖`. -/
theorem widthFunction_le_diam_mul_norm (hK : IsBounded K) (u : E) :
    widthFunction K u ≤ diam K * ‖u‖ := by
  obtain rfl | hne := K.eq_empty_or_nonempty
  · simp
  -- It suffices that `⟪x, u⟫ + ⟪y, -u⟫ = ⟪x - y, u⟫ ≤ ‖x - y‖ ‖u‖` for all `x, y ∈ K`.
  rw [widthFunction_def, ← le_sub_iff_add_le',
    realSupportFunction_le_iff hne (hK.image_inner _).bddAbove]
  intro y hy
  rw [le_sub_comm, realSupportFunction_le_iff hne (hK.image_inner _).bddAbove]
  intro x hx
  have h := real_inner_le_norm (x - y) u
  rw [inner_sub_left, ← dist_eq_norm] at h
  have := mul_le_mul_of_nonneg_right (dist_le_diam_of_mem hK hx hy) (norm_nonneg u)
  rw [inner_neg_right]
  linarith

/-- The width of the segment `[x, y]` in the direction `u` is `|⟪x - y, u⟫|`. -/
@[simp] theorem widthFunction_segment (x y u : E) :
    widthFunction (segment ℝ x y) u = |⟪x - y, u⟫| := by
  have h (a b : ℝ) : max a b + max (-a) (-b) = |a - b| := by
    rw [max_neg_neg, ← sub_eq_add_neg, max_sub_min_eq_abs']
  rw [widthFunction_def, realSupportFunction_segment, realSupportFunction_segment,
    inner_neg_right, inner_neg_right, h, inner_sub_left]

/-- **The width of a convex quadrilateral.** If the diagonals `[a, c]` and `[b, d]` meet, the width
of `{a, b, c, d}` in the direction `u` is half the sum of the widths `|⟪a - b, u⟫|`, `|⟪b - c, u⟫|`,
`|⟪c - d, u⟫|` and `|⟪d - a, u⟫|` of the four sides. -/
theorem widthFunction_quadrilateral {a b c d : E}
    (h : (segment ℝ a c ∩ segment ℝ b d).Nonempty) (u : E) :
    widthFunction {a, b, c, d} u =
      (|⟪a - b, u⟫| + |⟪b - c, u⟫| + |⟪c - d, u⟫| + |⟪d - a, u⟫|) / 2 := by
  have hins (v : E) : realSupportFunction {a, b, c, d} v =
      max ⟪a, v⟫ (max ⟪b, v⟫ (max ⟪c, v⟫ ⟪d, v⟫)) := by
    rw [realSupportFunction_insert _ (insert_nonempty _ _) ((toFinite _).image _).bddAbove,
      realSupportFunction_insert _ (insert_nonempty _ _) ((toFinite _).image _).bddAbove,
      realSupportFunction_pair]
  -- At a common point `p` of the diagonals, `⟪·, u⟫` lies between its values at `a` and `c`, and
  -- between its values at `b` and `d`.
  obtain ⟨p, hac, hbd⟩ := h
  have hmem {x y : E} (hp : p ∈ segment ℝ x y) : ⟪p, u⟫ ∈ segment ℝ ⟪x, u⟫ ⟪y, u⟫ := by
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
    exact ⟨s, t, hs, ht, hst, by simp [inner_add_left, real_inner_smul_left]⟩
  have hac' := hmem hac
  have hbd' := hmem hbd
  rw [segment_eq_uIcc, mem_uIcc] at hac' hbd'
  simp only [widthFunction_def, hins, inner_neg_right, inner_sub_left]
  grind

/-- **The width of a triangle** in the direction `u` is half the sum of the widths `|⟪a - b, u⟫|`,
`|⟪b - c, u⟫|` and `|⟪c - a, u⟫|` of its sides. -/
theorem widthFunction_triple (a b c u : E) :
    widthFunction {a, b, c} u = (|⟪a - b, u⟫| + |⟪b - c, u⟫| + |⟪c - a, u⟫|) / 2 := by
  have h := widthFunction_quadrilateral (a := a) (b := b) (c := c) (d := c)
    ⟨c, right_mem_segment ℝ a c, right_mem_segment ℝ b c⟩ u
  simpa using h

end Set

namespace IsCompact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

open Set

/-- **The diameter is the greatest width.** In a nontrivial real inner product space, the
diameter of a compact set is the greatest value of its width function on the unit sphere. -/
theorem isGreatest_widthFunction_sphere [Nontrivial E] (hK : IsCompact K) :
    IsGreatest (widthFunction K '' sphere (0 : E) 1) (diam K) := by
  refine ⟨?_, forall_mem_image.2 fun u hu ↦ ?_⟩
  · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have he' : e ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 he
    obtain rfl | hne := K.eq_empty_or_nonempty
    · exact ⟨e, he', by simp⟩
    -- A pair `(x, y)` of points of `K` at maximal distance realizes the diameter.
    obtain ⟨x, hx, y, hy, hxy⟩ := hK.exists_mem_ediam_eq_edist hne
    have hdiam : diam K = ‖x - y‖ := by
      rw [diam, hxy, edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm]
    rcases eq_or_ne x y with rfl | hxy
    · refine ⟨e, he', le_antisymm ?_ ?_⟩
      · simpa [he] using widthFunction_le_diam_mul_norm hK.isBounded e
      · simpa [hdiam] using widthFunction_nonneg hK.isBounded e
    · -- Otherwise the unit vector along `x - y` has width at least `‖x - y‖`.
      have hv : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
      refine ⟨‖x - y‖⁻¹ • (x - y), by simp [norm_smul, hv], le_antisymm ?_ ?_⟩
      · simpa [norm_smul, hv] using
          widthFunction_le_diam_mul_norm hK.isBounded (‖x - y‖⁻¹ • (x - y))
      · have hb := fun u ↦ (hK.isBounded.image_inner u).bddAbove
        have h1 := le_realSupportFunction hx (hb (‖x - y‖⁻¹ • (x - y)))
        have h2 := le_realSupportFunction hy (hb (-(‖x - y‖⁻¹ • (x - y))))
        have h3 : ⟪x, ‖x - y‖⁻¹ • (x - y)⟫ + ⟪y, -(‖x - y‖⁻¹ • (x - y))⟫ = ‖x - y‖ := by
          rw [inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq]
          field_simp
        rw [hdiam, widthFunction_def]
        linarith
  · simpa [mem_sphere_zero_iff_norm.1 hu] using widthFunction_le_diam_mul_norm hK.isBounded u

end IsCompact

/-- A convex set with empty interior in a nontrivial finite-dimensional real inner product space
has width zero in some unit direction, namely one orthogonal to its affine span. -/
theorem Convex.exists_widthFunction_eq_zero_of_interior_eq_empty {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK : Convex ℝ K) (hint : interior K = ∅) :
    ∃ u ∈ sphere (0 : E) 1, K.widthFunction u = 0 := by
  obtain rfl | ⟨p, hp⟩ := K.eq_empty_or_nonempty
  · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    exact ⟨e, mem_sphere_zero_iff_norm.2 he, by simp⟩
  -- The inner product with some `v ≠ 0`, hence with the unit vector along `v`, is constant on `K`.
  obtain ⟨v, hv0, hv⟩ := hK.exists_ne_zero_forall_closure_inner_eq_of_interior_eq_empty hint hp
  refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0], ?_⟩
  have himg : (fun x ↦ ⟪x, ‖v‖⁻¹ • v⟫) '' K = {⟪p, ‖v‖⁻¹ • v⟫} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only [inner_smul_right, hv x (subset_closure hx)]
  rw [Set.widthFunction_eq_sSup_sub_sInf, himg, csSup_singleton, csInf_singleton, sub_self]
