/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Strip
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Planar sets stable under a nearly flat cone

Let `b` be an orthonormal basis of a real inner product plane, and let `v` be a vector with
`⟪v, b 0⟫ < 0 < ⟪v, b 1⟫`. A set `D` is stable under the closed cone spanned by `b 0` and `v` when
`x + s • b 0 + t • v ∈ D` for all `x ∈ D` and `s, t ≥ 0`. Membership in a stable set then
propagates upwards, to the right, and to the left with a rise of `⟪v, b 1⟫ / (-⟪v, b 0⟫)` per
unit of horizontal distance. When `v` approaches `-b 0`, this slope tends to zero and the cone
approaches the closed upper half-plane `{y | 0 ≤ ⟪y, b 1⟫}`.

The main theorem `exists_eventually_hausdorffEDist_inter_closedBall_le` shows that the
standard Gaussian measure then pins the set down. Fix `ε > 0`. For every sufficiently large
radius `R` and every `η > 0`, once `v` is close enough to `-b 0`, every stable set `D` of
Gaussian measure `m ∈ [ε, 1 - ε]` lies within extended Hausdorff distance `η` of the half-plane
`{y | Φ(-⟪y, b 1⟫) ≤ m}` of the same measure, after intersecting both with the closed ball of
radius `R`. Here `Φ` is the standard normal distribution function. The bound is uniform in `D`,
and `D` need not be measurable: its measure is the outer measure.

The cone order fixes the set above and below a point of the vertical axis up to an error
proportional to the slope. Comparing Gaussian masses of the resulting enclosing sets puts
`(c + δ) • b 1` inside `D` and `(c - δ) • b 1` outside, where `{y | c ≤ ⟪y, b 1⟫}` is the
half-plane of the same mass. Inside a large ball, convex combinations with a point high on the
vertical axis then move each point of one set into the other.

This is the convergence step of Ehrhard's planar approximation of Gaussian symmetrisation:
successive one-dimensional symmetrisations produce sets stable under cones that increase to a
half-plane, and these sets converge to the two-dimensional symmetral.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983), 281–301,
  Proposition 1.5.
-/

public section

open Set Metric MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace TauCeti.Probability

/-- Moving along the cone: if `D` is stable under the cone spanned by `b 0` and `v`, whose
slope is at most `κ`, then `D` contains every point lying above a point of `D` by at least `κ`
times their horizontal distance. -/
private theorem mem_of_add_mul_abs_le (b : OrthonormalBasis (Fin 2) ℝ E) {v : E} {D : Set E}
    (hD : ∀ x ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → x + s • b 0 + t • v ∈ D)
    (hα : 0 < -⟪v, b 0⟫) (hβ : 0 < ⟪v, b 1⟫) {κ : ℝ} (hκ : ⟪v, b 1⟫ ≤ κ * -⟪v, b 0⟫)
    {x y : E} (hx : x ∈ D) (hxy : ⟪x, b 1⟫ + κ * |⟪x, b 0⟫ - ⟪y, b 0⟫| ≤ ⟪y, b 1⟫) :
    y ∈ D := by
  set α := -⟪v, b 0⟫ with hαdef
  set β := ⟪v, b 1⟫
  have hκ0 : 0 ≤ κ := by
    by_contra h
    nlinarith
  have hrise : 0 ≤ ⟪y, b 1⟫ - ⟪x, b 1⟫ := by
    have := mul_nonneg hκ0 (abs_nonneg (⟪x, b 0⟫ - ⟪y, b 0⟫))
    linarith
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t * β = ⟪y, b 1⟫ - ⟪x, b 1⟫ :=
    ⟨_, div_nonneg hrise hβ.le, div_mul_cancel₀ _ hβ.ne'⟩
  have hs : 0 ≤ ⟪y, b 0⟫ - ⟪x, b 0⟫ + α * t := by
    have habs := le_abs_self (⟪x, b 0⟫ - ⟪y, b 0⟫)
    have h1 : κ * α * |⟪x, b 0⟫ - ⟪y, b 0⟫| ≤ α * (⟪y, b 1⟫ - ⟪x, b 1⟫) := by nlinarith
    have h2 : β * (⟪x, b 0⟫ - ⟪y, b 0⟫) ≤ κ * α * |⟪x, b 0⟫ - ⟪y, b 0⟫| := by
      nlinarith [abs_nonneg (⟪x, b 0⟫ - ⟪y, b 0⟫)]
    rw [← ht] at h1
    nlinarith
  convert hD x hx _ t hs ht0 using 1
  refine InnerProductSpace.ext_inner_right_basis b.toBasis (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [b.coe_toBasis, inner_add_left, real_inner_smul_left, b.inner_eq_one]
    linear_combination (-t) * hαdef
  · simp only [b.coe_toBasis, inner_add_left, real_inner_smul_left,
      b.inner_eq_zero (show (0 : Fin 2) ≠ 1 by decide)]
    linear_combination (-1 : ℝ) * ht

/-- A cone of positive slope bound has nonnegative slope bound. -/
private theorem slope_nonneg {α β κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hκ : β ≤ κ * α) :
    0 ≤ κ := by
  by_contra h
  nlinarith

private theorem inner_smul_basis_one_zero (b : OrthonormalBasis (Fin 2) ℝ E) (r : ℝ) :
    ⟪r • b 1, b 0⟫ = 0 := by
  rw [real_inner_smul_left, b.inner_eq_zero (by decide), mul_zero]

private theorem inner_smul_basis_one_one (b : OrthonormalBasis (Fin 2) ℝ E) (r : ℝ) :
    ⟪r • b 1, b 1⟫ = r := by
  rw [real_inner_smul_left, b.inner_eq_one, mul_one]

/-- A stable set containing the point `r • b 1` of the vertical axis contains every point at
horizontal distance at most `M` and height at least `r + κ * M`. -/
private theorem mem_of_smul_mem (b : OrthonormalBasis (Fin 2) ℝ E) {v : E} {D : Set E}
    (hD : ∀ x ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → x + s • b 0 + t • v ∈ D)
    (hα : 0 < -⟪v, b 0⟫) (hβ : 0 < ⟪v, b 1⟫) {κ : ℝ} (hκ : ⟪v, b 1⟫ ≤ κ * -⟪v, b 0⟫)
    {r M : ℝ} (hr : r • b 1 ∈ D) {y : E} (hyM : |⟪y, b 0⟫| ≤ M) (hy : r + κ * M ≤ ⟪y, b 1⟫) :
    y ∈ D := by
  refine mem_of_add_mul_abs_le b hD hα hβ hκ hr ?_
  rw [inner_smul_basis_one_zero, inner_smul_basis_one_one, zero_sub, abs_neg]
  nlinarith [mul_le_mul_of_nonneg_left hyM (slope_nonneg hα hβ hκ)]

/-- A stable set missing the point `r • b 1` of the vertical axis lies, at horizontal distance at
most `M`, strictly above height `r - κ * M`. -/
private theorem sub_mul_lt_inner_of_smul_notMem (b : OrthonormalBasis (Fin 2) ℝ E) {v : E}
    {D : Set E} (hD : ∀ x ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → x + s • b 0 + t • v ∈ D)
    (hα : 0 < -⟪v, b 0⟫) (hβ : 0 < ⟪v, b 1⟫) {κ : ℝ} (hκ : ⟪v, b 1⟫ ≤ κ * -⟪v, b 0⟫)
    {r M : ℝ} (hr : r • b 1 ∉ D) {y : E} (hy : y ∈ D) (hyM : |⟪y, b 0⟫| ≤ M) :
    r - κ * M < ⟪y, b 1⟫ := by
  by_contra h
  refine hr (mem_of_add_mul_abs_le b hD hα hβ hκ hy ?_)
  rw [inner_smul_basis_one_zero, inner_smul_basis_one_one, sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left hyM (slope_nonneg hα hβ hκ)]

section Gaussian

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If a stable set misses `r • b 1`, its Gaussian measure is at most that of the half-plane
above `r - κ * M` plus that of the complement of the vertical strip of half-width `M`. -/
private theorem measureReal_le_of_smul_notMem (b : OrthonormalBasis (Fin 2) ℝ E) {v : E}
    {D : Set E} (hD : ∀ x ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → x + s • b 0 + t • v ∈ D)
    (hα : 0 < -⟪v, b 0⟫) (hβ : 0 < ⟪v, b 1⟫) {κ : ℝ} (hκ : ⟪v, b 1⟫ ≤ κ * -⟪v, b 0⟫)
    {r M : ℝ} (hM : 0 ≤ M) (hr : r • b 1 ∉ D) :
    (stdGaussian E).real D ≤
      (1 - cdf (gaussianReal 0 1) (r - κ * M)) + (2 - 2 * cdf (gaussianReal 0 1) M) := by
  have hsub : D ⊆ {y | r - κ * M < ⟪y, b 1⟫} ∪ {y | M < |⟪y, b 0⟫|} := by
    intro y hy
    by_cases hyM : |⟪y, b 0⟫| ≤ M
    · exact Or.inl (sub_mul_lt_inner_of_smul_notMem b hD hα hβ hκ hr hy hyM)
    · exact Or.inr (not_le.1 hyM)
  calc (stdGaussian E).real D
      ≤ (stdGaussian E).real ({y | r - κ * M < ⟪y, b 1⟫} ∪ {y | M < |⟪y, b 0⟫|}) :=
        measureReal_mono hsub
    _ ≤ (stdGaussian E).real {y | r - κ * M < ⟪y, b 1⟫} +
        (stdGaussian E).real {y | M < |⟪y, b 0⟫|} := measureReal_union_le _ _
    _ = _ := by
      rw [measureReal_stdGaussian_setOf_lt_inner (b.norm_eq_one 1),
        measureReal_stdGaussian_setOf_lt_abs_inner (b.norm_eq_one 0) hM]

/-- If a stable set contains `r • b 1`, its Gaussian measure is at least that of the half-plane
above `r + κ * M` minus that of the complement of the vertical strip of half-width `M`. -/
private theorem le_measureReal_of_smul_mem (b : OrthonormalBasis (Fin 2) ℝ E) {v : E}
    {D : Set E} (hD : ∀ x ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → x + s • b 0 + t • v ∈ D)
    (hα : 0 < -⟪v, b 0⟫) (hβ : 0 < ⟪v, b 1⟫) {κ : ℝ} (hκ : ⟪v, b 1⟫ ≤ κ * -⟪v, b 0⟫)
    {r M : ℝ} (hM : 0 ≤ M) (hr : r • b 1 ∈ D) :
    (1 - cdf (gaussianReal 0 1) (r + κ * M)) - (2 - 2 * cdf (gaussianReal 0 1) M) ≤
      (stdGaussian E).real D := by
  have hsub : {y | r + κ * M ≤ ⟪y, b 1⟫} ⊆ D ∪ {y | M < |⟪y, b 0⟫|} := by
    intro y hy
    by_cases hyM : |⟪y, b 0⟫| ≤ M
    · exact Or.inl (mem_of_smul_mem b hD hα hβ hκ hr hyM hy)
    · exact Or.inr (not_le.1 hyM)
  have := (measureReal_mono (μ := stdGaussian E) hsub).trans (measureReal_union_le _ _)
  rw [measureReal_stdGaussian_setOf_le_inner (b.norm_eq_one 1),
    measureReal_stdGaussian_setOf_lt_abs_inner (b.norm_eq_one 0) hM] at this
  linarith

/-- The Gaussian mass pins a stable set at the vertical axis. Let `{y | c ≤ ⟪y, b 1⟫}` have the
Gaussian measure of `D`. If the Gaussian mass outside the vertical strip of half-width `M` is
smaller than the masses of the horizontal strips of width `δ / 2` on both sides of height `c`,
and the slope bound `κ` satisfies `κ * M ≤ δ / 2`, then `(c + δ) • b 1 ∈ D` and
`(c - δ) • b 1 ∉ D`. -/
private theorem smul_mem_and_smul_notMem (b : OrthonormalBasis (Fin 2) ℝ E) {v : E}
    {D : Set E} (hD : ∀ x ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → x + s • b 0 + t • v ∈ D)
    (hα : 0 < -⟪v, b 0⟫) (hβ : 0 < ⟪v, b 1⟫) {κ : ℝ} (hκ : ⟪v, b 1⟫ ≤ κ * -⟪v, b 0⟫)
    {c δ M : ℝ} (hM : 0 ≤ M) (hκM : κ * M ≤ δ / 2)
    (hc : cdf (gaussianReal 0 1) c = 1 - (stdGaussian E).real D)
    (hgap₁ : 2 - 2 * cdf (gaussianReal 0 1) M <
      cdf (gaussianReal 0 1) (c + δ / 2) - cdf (gaussianReal 0 1) c)
    (hgap₂ : 2 - 2 * cdf (gaussianReal 0 1) M <
      cdf (gaussianReal 0 1) c - cdf (gaussianReal 0 1) (c - δ / 2)) :
    (c + δ) • b 1 ∈ D ∧ (c - δ) • b 1 ∉ D := by
  have hmono := (cdf (gaussianReal 0 1)).mono
  constructor
  · by_contra h
    have h₁ := measureReal_le_of_smul_notMem b hD hα hβ hκ hM h
    have h₂ := hmono (show c + δ / 2 ≤ c + δ - κ * M by linarith)
    linarith
  · intro h
    have h₁ := le_measureReal_of_smul_mem b hD hα hβ hκ hM h
    have h₂ := hmono (show c - δ + κ * M ≤ c - δ / 2 by linarith)
    linarith

end Gaussian

/-- Inside a closed ball, a point at height at least `a - d` can be moved to height at least `a`
by a displacement of length at most `2 * R * d`, by a convex combination with a point of the ball
at height at least `a + 1`. -/
private theorem exists_mem_closedBall_le_inner {ν p q : E} {R a d : ℝ} (hd : 0 ≤ d)
    (hp : p ∈ closedBall (0 : E) R) (hq : q ∈ closedBall (0 : E) R) (hpa : a - d ≤ ⟪p, ν⟫)
    (hqa : a + 1 ≤ ⟪q, ν⟫) :
    ∃ p' ∈ closedBall (0 : E) R, a ≤ ⟪p', ν⟫ ∧ dist p p' ≤ 2 * R * d := by
  set l := d / (1 + d)
  have hl0 : 0 ≤ l := by positivity
  have hl : l * (1 + d) = d := div_mul_cancel₀ _ (by positivity)
  have hld : l ≤ d := by nlinarith
  refine ⟨p + l • (q - p), (convex_closedBall 0 R).add_smul_sub_mem hp hq ⟨hl0, by nlinarith⟩,
    ?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, inner_sub_left]
    nlinarith
  · rw [mem_closedBall_zero_iff] at hp hq
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hl0]
    have hqp : ‖q - p‖ ≤ 2 * R := (norm_sub_le q p).trans (by linarith)
    have hR : 0 ≤ R := (norm_nonneg p).trans hp
    nlinarith

/-- A stable set pinned at the vertical axis, between `(c - δ) • b 1 ∉ D` and
`(c + δ) • b 1 ∈ D`, is within Hausdorff distance `4 * R * δ` of the half-plane
`{y | c ≤ ⟪y, b 1⟫}` inside the ball of radius `R`, once `κ * R ≤ δ` and the ball contains
the points of the vertical axis up to height `|c| + 2 * δ + 1`. -/
private theorem hausdorffEDist_inter_closedBall_le_of_smul_mem
    (b : OrthonormalBasis (Fin 2) ℝ E) {v : E} {D : Set E}
    (hD : ∀ x ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → x + s • b 0 + t • v ∈ D)
    (hα : 0 < -⟪v, b 0⟫) (hβ : 0 < ⟪v, b 1⟫) {κ : ℝ} (hκ : ⟪v, b 1⟫ ≤ κ * -⟪v, b 0⟫)
    {c δ R : ℝ} (hδ : 0 ≤ δ) (hκR : κ * R ≤ δ) (hcR : |c| + 2 * δ + 1 ≤ R)
    (hin : (c + δ) • b 1 ∈ D) (hout : (c - δ) • b 1 ∉ D) :
    hausdorffEDist (D ∩ closedBall 0 R) ({y | c ≤ ⟪y, b 1⟫} ∩ closedBall 0 R) ≤
      ENNReal.ofReal (2 * R * (2 * δ)) := by
  have hR : 0 ≤ R := by linarith [abs_nonneg c]
  have habs {x : E} (hx : x ∈ closedBall (0 : E) R) : |⟪x, b 0⟫| ≤ R := by
    rw [mem_closedBall_zero_iff] at hx
    exact (abs_real_inner_le_norm x (b 0)).trans (by rw [b.norm_eq_one 0, mul_one]; exact hx)
  have hball {r : ℝ} (hr : |r| ≤ R) : r • b 1 ∈ closedBall (0 : E) R := by
    rwa [mem_closedBall_zero_iff, norm_smul, b.norm_eq_one 1, mul_one, Real.norm_eq_abs]
  have hedist {x y : E} (h : dist x y ≤ 2 * R * (2 * δ)) :
      edist x y ≤ ENNReal.ofReal (2 * R * (2 * δ)) := (edist_le_ofReal (by positivity)).2 h
  refine hausdorffEDist_le_of_mem_edist (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hlow := sub_mul_lt_inner_of_smul_notMem b hD hα hβ hκ hout hx.1 (habs hx.2)
    obtain ⟨p, hp, hcp, hdist⟩ := exists_mem_closedBall_le_inner (by positivity) hx.2
      (hball (abs_le.2 ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩))
      (show c - 2 * δ ≤ ⟪x, b 1⟫ by linarith) (inner_smul_basis_one_one b _).ge
    exact ⟨p, ⟨hcp, hp⟩, hedist hdist⟩
  · obtain ⟨p, hp, hcp, hdist⟩ := exists_mem_closedBall_le_inner (a := c + 2 * δ)
      (by positivity) hx.2
      (hball (abs_le.2 ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩))
      (show c + 2 * δ - 2 * δ ≤ ⟪x, b 1⟫ by linarith [hx.1.out]) (inner_smul_basis_one_one b _).ge
    exact ⟨p, ⟨mem_of_smul_mem b hD hα hβ hκ hin (habs hp) (by linarith), hp⟩, hedist hdist⟩

/-- For `δ > 0` and `L ≥ 0` there is a vertical strip whose complement has smaller standard
Gaussian mass than every horizontal strip of width `δ / 2` with an edge at a height in
`[-L, L]`. -/
private theorem exists_cdf_gap {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ M, 0 ≤ M ∧ ∀ c ∈ Icc (-L) L,
      2 - 2 * cdf (gaussianReal 0 1) M <
        cdf (gaussianReal 0 1) (c + δ / 2) - cdf (gaussianReal 0 1) c ∧
      2 - 2 * cdf (gaussianReal 0 1) M <
        cdf (gaussianReal 0 1) c - cdf (gaussianReal 0 1) (c - δ / 2) := by
  set Φ := cdf (gaussianReal 0 1)
  have hΦm : StrictMono Φ := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hΦc : Continuous Φ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  set g : ℝ → ℝ := fun c ↦ min (Φ (c + δ / 2) - Φ c) (Φ c - Φ (c - δ / 2))
  obtain ⟨c₀, -, hc₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : -L ≤ L))
    (by fun_prop : Continuous g).continuousOn
  have hg : 0 < g c₀ := lt_min (sub_pos.2 (hΦm (by linarith))) (sub_pos.2 (hΦm (by linarith)))
  obtain ⟨M, hM, hM0⟩ : ∃ M, 1 - g c₀ / 2 < Φ M ∧ 0 ≤ M :=
    (((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds (by linarith))).and
      (eventually_ge_atTop 0)).exists
  refine ⟨M, hM0, fun c hc ↦ ?_⟩
  have hgc : g c₀ ≤ g c := hc₀ hc
  exact ⟨by linarith [min_le_left (Φ (c + δ / 2) - Φ c) (Φ c - Φ (c - δ / 2))],
    by linarith [min_le_right (Φ (c + δ / 2) - Φ c) (Φ c - Φ (c - δ / 2))]⟩

/-- The quantitative form of the main theorem for one stable set `D`, with explicit constants:
the slope bound `κ`, the half-width `M` of a vertical strip carrying enough Gaussian mass, the
pinning tolerance `δ` and the radius `R`. The level `L` bounds the heights of the half-planes
whose Gaussian measure lies in `[ε, 1 - ε]`. -/
private theorem hausdorffEDist_inter_closedBall_le_of_cdf_gap [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : OrthonormalBasis (Fin 2) ℝ E) {v : E} {D : Set E}
    (hD : ∀ x ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → x + s • b 0 + t • v ∈ D)
    (hα : 0 < -⟪v, b 0⟫) (hβ : 0 < ⟪v, b 1⟫) {κ : ℝ} (hκ : ⟪v, b 1⟫ ≤ κ * -⟪v, b 0⟫)
    {ε L δ M R : ℝ} (hL : 1 - ε < cdf (gaussianReal 0 1) L) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hgap : ∀ c ∈ Icc (-L) L,
      2 - 2 * cdf (gaussianReal 0 1) M <
        cdf (gaussianReal 0 1) (c + δ / 2) - cdf (gaussianReal 0 1) c ∧
      2 - 2 * cdf (gaussianReal 0 1) M <
        cdf (gaussianReal 0 1) c - cdf (gaussianReal 0 1) (c - δ / 2))
    (hκM : κ * M ≤ δ / 2) (hκR : κ * R ≤ δ) (hLR : L + 2 * δ + 1 ≤ R)
    (hD₁ : ε ≤ (stdGaussian E).real D) (hD₂ : (stdGaussian E).real D ≤ 1 - ε) :
    hausdorffEDist (D ∩ closedBall 0 R)
      ({y | cdf (gaussianReal 0 1) (-⟪y, b 1⟫) ≤ (stdGaussian E).real D} ∩ closedBall 0 R) ≤
      ENNReal.ofReal (2 * R * (2 * δ)) := by
  set Φ := cdf (gaussianReal 0 1) with hΦ
  have hΦm : StrictMono Φ := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hΦc : Continuous Φ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  set m := (stdGaussian E).real D
  -- The level `c` of the half-plane with the mass of `D`.
  obtain ⟨c, hcL, hc⟩ : ∃ c ∈ Icc (-L) L, Φ c = 1 - m := by
    have hL0 : 0 ≤ L := by
      by_contra h
      have := hΦm (not_le.1 h)
      rw [hΦ, cdf_gaussianReal_self 0 one_ne_zero] at this
      linarith
    refine intermediate_value_Icc (by linarith) hΦc.continuousOn ⟨?_, by linarith⟩
    rw [hΦ, cdf_gaussianReal_zero_one_neg]
    linarith
  have hH : {y : E | Φ (-⟪y, b 1⟫) ≤ m} = {y | c ≤ ⟪y, b 1⟫} := by
    ext y
    have hneg : Φ (-⟪y, b 1⟫) = 1 - Φ ⟪y, b 1⟫ := cdf_gaussianReal_zero_one_neg _
    simp only [mem_ofPred_eq, hneg]
    constructor
    · intro h
      exact hΦm.le_iff_le.1 (by linarith)
    · intro h
      linarith [hΦm.monotone h]
  obtain ⟨hin, hout⟩ := smul_mem_and_smul_notMem b hD hα hβ hκ hM hκM hc (hgap c hcL).1
    (hgap c hcL).2
  rw [hH]
  exact hausdorffEDist_inter_closedBall_le_of_smul_mem b hD hα hβ hκ hδ.le hκR
    (by linarith [abs_le.2 ⟨hcL.1, hcL.2⟩]) hin hout

/-- **Planar cone-stable sets converge to half-planes.** Let `b` be an orthonormal basis of a
plane and `ε > 0`. There is a radius `R₀` such that, for every `R ≥ R₀` and `η > 0`, once `v`
is close enough to `-b 0` with `0 < ⟪v, b 1⟫`, every set `D` stable under the cone spanned by
`b 0` and `v`, with Gaussian measure `m` in `[ε, 1 - ε]`, lies within Hausdorff distance `η` of
the half-plane `{y | Φ(-⟪y, b 1⟫) ≤ m}` of measure `m`, after intersecting both with the closed
ball of radius `R`. Here `Φ` is the standard normal distribution function and the Gaussian
measure of `D` is its outer measure. The Hausdorff distance is the extended one, so the bound
also shows that the two intersections are both nonempty. -/
theorem exists_eventually_hausdorffEDist_inter_closedBall_le [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : OrthonormalBasis (Fin 2) ℝ E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R₀, ∀ R, R₀ ≤ R → ∀ η, 0 < η →
      ∀ᶠ v in 𝓝[{v | 0 < ⟪v, b 1⟫}] (-b 0), ∀ D : Set E,
        ε ≤ (stdGaussian E).real D → (stdGaussian E).real D ≤ 1 - ε →
        (∀ x ∈ D, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → x + s • b 0 + t • v ∈ D) →
        hausdorffEDist (D ∩ closedBall 0 R)
          ({y | cdf (gaussianReal 0 1) (-⟪y, b 1⟫) ≤ (stdGaussian E).real D} ∩
            closedBall 0 R) ≤ ENNReal.ofReal η := by
  -- Every level `c` with `Φ c ∈ [ε, 1 - ε]` lies in `[-L, L]`.
  obtain ⟨L, hL, hL0⟩ : ∃ L, 1 - ε < cdf (gaussianReal 0 1) L ∧ 0 ≤ L :=
    (((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds (by linarith))).and
      (eventually_ge_atTop 0)).exists
  refine ⟨L + 2, fun R hR η hη ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨δ, hδ0, hδ1, hδη⟩ : ∃ δ, 0 < δ ∧ 2 * δ ≤ 1 ∧ 2 * R * (2 * δ) ≤ η := by
    have h₁ := min_le_left (1 / 2) (η / (4 * R))
    have h := min_le_right (1 / 2) (η / (4 * R))
    refine ⟨min (1 / 2) (η / (4 * R)), by positivity, by linarith, ?_⟩
    have h' : 4 * R * (η / (4 * R)) = η := mul_div_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨M, hM0, hgap⟩ := exists_cdf_gap hL0 hδ0
  -- The slope bound `κ` that makes the cone errors smaller than `δ / 2` on the vertical strip
  -- of half-width `M` and smaller than `δ` on the ball of radius `R`.
  set κ := δ / (2 * M + R + 1)
  have hden : 0 < 2 * M + R + 1 := by positivity
  have hκM : κ * M ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden two_pos]
    nlinarith
  have hκR : κ * R ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  -- Near `-b 0`, the cone spanned by `b 0` and `v` has slope at most `κ`.
  have hev₁ : ∀ᶠ v in 𝓝 (-b 0), 1 / 2 < -⟪v, b 0⟫ := by
    refine (continuous_id.inner continuous_const).neg.continuousAt.eventually
      (lt_mem_nhds ?_)
    simp only [Pi.neg_apply, id_eq, inner_neg_left, neg_neg, b.inner_eq_one]
    norm_num
  have hev₂ : ∀ᶠ v in 𝓝 (-b 0), ⟪v, b 1⟫ < κ / 2 := by
    refine (continuous_id.inner continuous_const).continuousAt.eventually (gt_mem_nhds ?_)
    simp only [id_eq, inner_neg_left, b.inner_eq_zero (show (0 : Fin 2) ≠ 1 by decide),
      neg_zero]
    positivity
  filter_upwards [nhdsWithin_le_nhds hev₁, nhdsWithin_le_nhds hev₂, self_mem_nhdsWithin]
    with v hv₁ hv₂ hv₃ D hD₁ hD₂ hD
  have hκv : ⟪v, b 1⟫ ≤ κ * -⟪v, b 0⟫ := by nlinarith
  exact (hausdorffEDist_inter_closedBall_le_of_cdf_gap b hD (by linarith) hv₃ hκv hL hδ0 hM0
    hgap hκM hκR (by linarith) hD₁ hD₂).trans (ENNReal.ofReal_le_ofReal hδη)

end TauCeti.Probability
