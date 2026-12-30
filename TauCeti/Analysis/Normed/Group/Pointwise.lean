/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Pointwise
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.IsometricSMul
import TauCeti.Algebra.Group.Pointwise.Set.Pow

/-!
# Pointwise sums and image diameters in seminormed groups

A point lies outside `s + closedBall 0 r` whenever the closed ball of radius `r` around it misses
`s`. This locates the support of a convolution with a kernel supported in `closedBall 0 r`.

Subtracting a point of `closedBall 0 r` from a point of `s` gives a point of the closed
`r`-thickening of `s`.

Adding a closed ball of radius `R₁` about `0` to an annulus `closedBall 0 R₂ \ ball 0 r` gives a
subset of the annulus `closedBall 0 (R₁ + R₂) \ ball 0 (r - R₁)`: the outer radius grows and the
inner radius shrinks by `R₁`. This locates the frequencies of a product of a function with
frequencies in a ball and a function with frequencies in an annulus.

When left and right translations are isometries, as in every seminormed commutative group, the
extended distance from `x + y` to a Minkowski sum `s + t` is at most `infEDist x s + infEDist y t`
(`Metric.infEDist_add_add_le`), and the Hausdorff extended distance between Minkowski sums
`s₁ + s₂` and `t₁ + t₂` is at most `hausdorffEDist s₁ t₁ + hausdorffEDist s₂ t₂`
(`Metric.hausdorffEDist_add_add_le`). Hence the distance to a set closed under addition is
subadditive (`AddMemClass.infDist_add_le`).

## Main declarations

* `TauCeti.ediam_image_mul_le` and `TauCeti.ediam_image_add_le` bound the oscillation of a product
  or sum by the sum of the oscillations.
* `TauCeti.sum_ediam_image_mul_le` and `TauCeti.sum_ediam_image_add_le` sum these bounds over a
  finite family of sets.
* `TauCeti.notMem_add_closedBall_zero_of_disjoint`: a point whose closed `r`-ball misses `s` is
  not in `s + closedBall 0 r`.
* `TauCeti.closedBall_zero_add_diff_ball_subset`: the sum of a closed ball about `0` and an
  annulus lies in an annulus.
* `TauCeti.sub_mem_cthickening`: `x - t ∈ cthickening r s` for `x ∈ s` and `‖t‖ ≤ r`.
* `Metric.infEDist_mul_mul_le`, `Metric.hausdorffEDist_mul_mul_le`, with additive versions
  `Metric.infEDist_add_add_le`, `Metric.hausdorffEDist_add_add_le`: subadditivity of extended
  point-to-set and Hausdorff distances under pointwise products and Minkowski sums.
* `MulMemClass.infDist_mul_le`, `AddMemClass.infDist_add_le`: the distance to a set closed under
  multiplication satisfies `dist(x * y, C) ≤ dist(x, C) + dist(y, C)`, and likewise for addition.
* `IsCompact.exists_pos_forall_add_mem_of_mem_nhdsSet`: a neighbourhood of a compact set `K`
  contains `y + e` for `y` in a `δ`-thickening of `K` and `‖e‖ ≤ δ`, for some `δ > 0`.
* `Set.norm_comp_inv_mul_sub_le_of_mem_pow`, `Set.norm_comp_neg_add_sub_le_of_mem_nsmul`: iterated
  pointwise almost-period bounds along powers (or multiples) of a set.
-/

public section

open Metric Set
open scoped Pointwise Topology

namespace TauCeti

/-- A point whose closed ball of radius `r` misses `s` is not in `s + closedBall 0 r`. -/
theorem notMem_add_closedBall_zero_of_disjoint {E : Type*} [SeminormedAddCommGroup E]
    {s : Set E} {y : E} {r : ℝ} (hy : Disjoint (closedBall y r) s) :
    y ∉ s + closedBall (0 : E) r := by
  rintro ⟨b, hb, a, ha, rfl⟩
  refine hy.notMem_of_mem_left ?_ hb
  rw [mem_closedBall, dist_eq_norm]
  simpa [norm_neg] using ha

/-- The sum of the closed ball of radius `R₁` about `0` and the annulus
`closedBall 0 R₂ \ ball 0 r` lies in the annulus `closedBall 0 (R₁ + R₂) \ ball 0 (r - R₁)`. -/
theorem closedBall_zero_add_diff_ball_subset {E : Type*} [SeminormedAddCommGroup E]
    (R₁ R₂ r : ℝ) :
    closedBall (0 : E) R₁ + (closedBall 0 R₂ \ ball 0 r) ⊆
      closedBall 0 (R₁ + R₂) \ ball 0 (r - R₁) := by
  rintro _ ⟨x, hx, y, ⟨hy, hy'⟩, rfl⟩
  simp only [mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_sdiff] at hx hy hy' ⊢
  have := norm_sub_le (x + y) x
  rw [add_sub_cancel_left] at this
  exact ⟨(norm_add_le x y).trans (add_le_add hx hy), by linarith⟩

/-- Subtracting a point of `closedBall 0 r` from a point of `s` moves it by at most `r`, so the
difference stays in the closed `r`-thickening of `s`. This locates the points read by a convolution
with a kernel supported in `closedBall 0 r`. -/
theorem sub_mem_cthickening {E : Type*} [SeminormedAddCommGroup E] {s : Set E} {x t : E} {r : ℝ}
    (hx : x ∈ s) (ht : t ∈ closedBall (0 : E) r) : x - t ∈ cthickening r s := by
  refine mem_cthickening_of_dist_le _ x _ _ hx ?_
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact mem_closedBall_zero_iff.1 ht

/-- The oscillation of a product on a set is at most the sum of the two oscillations. -/
@[to_additive /-- The oscillation of a sum on a set is at most the sum of the two oscillations. -/]
theorem ediam_image_mul_le {α E : Type*} [SeminormedCommGroup E] (F G : α → E) (s : Set α) :
    ediam ((F * G) '' s) ≤ ediam (F '' s) + ediam (G '' s) := by
  refine le_trans (ediam_mono ?_) (ediam_mul_le (F '' s) (G '' s))
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mul_mem_mul (mem_image_of_mem F hx) (mem_image_of_mem G hx)

/-- Over a finite family of sets, the sum of oscillations of a product is bounded by the
sum of the oscillations of both factors. -/
@[to_additive /-- The sum of oscillations over a finite family of sets is subadditive in the
function. -/]
theorem sum_ediam_image_mul_le {α ι E : Type*} [SeminormedCommGroup E]
    (F G : α → E) (s : Finset ι) (A : ι → Set α) :
    ∑ i ∈ s, ediam ((F * G) '' A i) ≤
      (∑ i ∈ s, ediam (F '' A i)) + ∑ i ∈ s, ediam (G '' A i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ ediam_image_mul_le F G _

end TauCeti

/-- A neighbourhood `U` of a compact set `K` contains `y + e` for every point `y` of a
`δ`-thickening of `K` and every `e` with `‖e‖ ≤ δ`, for some `δ > 0`. -/
theorem IsCompact.exists_pos_forall_add_mem_of_mem_nhdsSet {E : Type*} [SeminormedAddCommGroup E]
    {K U : Set E} (hK : IsCompact K) (hU : U ∈ 𝓝ˢ K) :
    ∃ δ > 0, ∀ y ∈ thickening δ K, ∀ e : E, ‖e‖ ≤ δ → y + e ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := (hasBasis_nhdsSet_thickening hK).mem_iff.1 hU
  refine ⟨δ / 2, half_pos hδ, fun y hy e he ↦ hδU (mem_thickening_iff.2 ?_)⟩
  obtain ⟨k, hk, hyk⟩ := mem_thickening_iff.1 hy
  refine ⟨k, hk, ?_⟩
  rw [dist_eq_norm] at hyk ⊢
  rw [add_sub_right_comm]
  linarith [norm_add_le (y - k) e]

namespace Set

/-- Iterated pointwise almost periods: if every `x ∈ A` translates `h : G → E` by at most `δ` at
every point, then every `x ∈ A ^ j` translates `h` by at most `j * δ` at every point. -/
@[to_additive
/-- Iterated pointwise almost periods (additive): if every `x ∈ A` satisfies
`‖h (-x + y) - h y‖ ≤ δ` for all `y`, then every `x ∈ j • A` satisfies
`‖h (-x + y) - h y‖ ≤ j * δ` for all `y`. -/]
theorem norm_comp_inv_mul_sub_le_of_mem_pow {G E : Type*} [Group G] [SeminormedAddGroup E]
    {h : G → E} {A : Set G} {δ : ℝ} (hA : ∀ x ∈ A, ∀ y, ‖h (x⁻¹ * y) - h y‖ ≤ δ) (j : ℕ)
    {x : G} (hx : x ∈ A ^ j) (y : G) :
    ‖h (x⁻¹ * y) - h y‖ ≤ j * δ := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [pow_zero, Set.mem_one] at hx
    simp [hx]
  have hA_nonempty : A.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [hempty, empty_pow hj] at hx
  obtain ⟨a₀, ha₀⟩ := hA_nonempty
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hA a₀ ha₀ 1)
  have hbound : (⨆ z, ‖h (x⁻¹ * z) - h z‖ₑ) ≤ j • ENNReal.ofReal δ :=
    Set.comp_inv_mul_sub_le_of_mem_pow (ν := fun f : G → E ↦ ⨆ z, ‖f z‖ₑ) (by simp)
      (fun f g ↦ iSup_le fun z ↦ (eNorm_add_le (f z) (g z)).trans
        (add_le_add (le_iSup (fun z ↦ ‖f z‖ₑ) z) (le_iSup (fun z ↦ ‖g z‖ₑ) z)))
      (fun f g ↦ (Equiv.mulLeft g).iSup_comp (g := fun z ↦ ‖f z‖ₑ))
      (fun a ha ↦ iSup_le fun z ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hA a ha z))
      j hx
  have hy : ‖h (x⁻¹ * y) - h y‖ₑ ≤ ENNReal.ofReal ((j : ℝ) * δ) :=
    (le_iSup (fun z ↦ ‖h (x⁻¹ * z) - h z‖ₑ) y).trans
      (hbound.trans_eq (by rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]))
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg j) hδ₀)).1
    (by rwa [ofReal_norm])

end Set

namespace Metric

variable {E : Type*} [Mul E] [PseudoEMetricSpace E] [IsIsometricSMul E E] [IsIsometricSMul Eᵐᵒᵖ E]

/-- When left and right multiplications are isometries, the extended distance from `x * y` to the
pointwise product `s * t` is at most the sum of the extended distances from `x` to `s` and from
`y` to `t`. -/
@[to_additive
/-- When left and right translations are isometries, the extended distance from `x + y` to the
Minkowski sum `s + t` is at most the sum of the extended distances from `x` to `s` and from `y`
to `t`. -/]
theorem infEDist_mul_mul_le (x y : E) (s t : Set E) :
    infEDist (x * y) (s * t) ≤ infEDist x s + infEDist y t := by
  simp only [infEDist]
  refine ENNReal.le_iInf_add_iInf fun a b ↦ ENNReal.le_iInf_add_iInf fun ha hb ↦ ?_
  refine (iInf₂_le (a * b) (mul_mem_mul ha hb)).trans ((edist_triangle _ (a * y) _).trans_eq ?_)
  rw [edist_mul_right, edist_mul_left]

/-- When left and right multiplications are isometries, the Hausdorff extended distance between
pointwise products is at most the sum of the Hausdorff extended distances of the factors. -/
@[to_additive
/-- When left and right translations are isometries, the Hausdorff extended distance between
Minkowski sums is at most the sum of the Hausdorff extended distances of the summands. -/]
theorem hausdorffEDist_mul_mul_le (s₁ s₂ t₁ t₂ : Set E) :
    hausdorffEDist (s₁ * s₂) (t₁ * t₂) ≤ hausdorffEDist s₁ t₁ + hausdorffEDist s₂ t₂ := by
  refine hausdorffEDist_le_of_infEDist ?_ ?_
  · rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    exact (infEDist_mul_mul_le x₁ x₂ t₁ t₂).trans
      (add_le_add (infEDist_le_hausdorffEDist_of_mem hx₁) (infEDist_le_hausdorffEDist_of_mem hx₂))
  · rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [hausdorffEDist_comm (s := s₁), hausdorffEDist_comm (s := s₂)]
    exact (infEDist_mul_mul_le y₁ y₂ s₁ s₂).trans
      (add_le_add (infEDist_le_hausdorffEDist_of_mem hy₁) (infEDist_le_hausdorffEDist_of_mem hy₂))

end Metric

/-- **The distance to a set closed under multiplication is subadditive on products**, when left and
right multiplications are isometries: `dist(x * y, C) ≤ dist(x, C) + dist(y, C)`. -/
@[to_additive
/-- **The distance to a set closed under addition is subadditive**, when left and right
translations are isometries: `dist(x + y, C) ≤ dist(x, C) + dist(y, C)`. This applies to additive
submonoids of a seminormed commutative group, and so to pointed cones. -/]
theorem MulMemClass.infDist_mul_le {E T : Type*} [Mul E] [PseudoMetricSpace E]
    [IsIsometricSMul E E] [IsIsometricSMul Eᵐᵒᵖ E] [SetLike T E] [MulMemClass T E]
    (C : T) (x y : E) :
    infDist (x * y) (C : Set E) ≤ infDist x (C : Set E) + infDist y (C : Set E) := by
  simp only [infDist]
  refine ENNReal.toReal_le_add_of_top_imp_top
    ((infEDist_anti (Set.mul_subset_iff.2 fun _ ha _ hb ↦ mul_mem ha hb)).trans
      (infEDist_mul_mul_le x y C C)) ?_ ?_ <;>
  simp only [infEDist_eq_top_iff, imp_self]
