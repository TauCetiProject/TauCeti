/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.Opens

import TauCeti.Analysis.Normed.Module.HalfSpace

/-!
# Inner-product half-spaces

A translation orthogonal to the normal vector preserves a strict half-space, and the open and
closed half-spaces are convex (`TauCeti.convex_of_halfSpace`, `TauCeti.convex_setOf_le_inner`).
The ball of radius `r` about a unit vector `x` lies in the half-space `{z | 1 - r ≤ ⟪x, z⟫}`, and
more generally a closed ball `closedBall w r` lies in `{y | ⟪y, ν⟫ < c}` whenever
`⟪w, ν⟫ + r * ‖ν‖ < c` (`TauCeti.closedBall_subset_setOf_inner_lt`) and in `{y | c < ⟪y, ν⟫}`
whenever `c + r * ‖ν‖ < ⟪w, ν⟫` (`TauCeti.closedBall_subset_setOf_lt_inner`); for `ν ≠ 0`, an
open ball `ball w r` lies in `{y | c < ⟪y, ν⟫}` already when `c + r * ‖ν‖ ≤ ⟪w, ν⟫`
(`TauCeti.ball_subset_setOf_lt_inner`). For `ν ≠ 0` and `x` in the closed half-space
`{z | c ≤ ⟪z, ν⟫}`, the open ball of radius `ρ` about `x + (ρ / ‖ν‖) ν` lies in the open
half-space `{z | c < ⟪z, ν⟫}` (`TauCeti.ball_add_smul_subset_setOf_lt_inner`). For `ν ≠ 0`, the
foot `x - ((⟪x, ν⟫ - c) / ‖ν‖²) ν` of the perpendicular from `x` lies on the hyperplane
`{y | ⟪y, ν⟫ = c}`, at distance `|⟪x, ν⟫ - c| / ‖ν‖` from `x`
(`TauCeti.exists_inner_eq_and_dist_eq`), and every point of that hyperplane lies at distance at
least `(⟪x, ν⟫ - c) / ‖ν‖` from `x`. For `ν ≠ 0`, the half-space `{x | ⟪x, ν⟫ < c}` is the
half-space `{x | ⟪x, ‖ν‖⁻¹ • ν⟫ < c / ‖ν‖}` of a unit vector
(`TauCeti.setOf_inner_lt_eq_smul_inv_norm`), and likewise for the hyperplane
`{x | ⟪x, ν⟫ = c}` (`TauCeti.setOf_inner_eq_eq_smul_inv_norm`). Moving by `c ν` along a unit
normal `ν` raises the height `⟪·, ν⟫` by `c` (`TauCeti.real_inner_add_smul_self_of_norm_eq_one`).
The half-space `{z | ⟪z - x, ν⟫ < b}` is open (`TauCeti.isOpen_setOf_inner_sub_lt`), and
translating `{x | ⟪x, ν⟫ < s}` by any `v` gives `{x | ⟪x, ν⟫ < s + ⟪v, ν⟫}`
(`TauCeti.vadd_setOf_inner_lt`).
Being strictly closer to `p` than to `q` is the strict half-space
`{x | ⟪x - c, q - p⟫ < (‖q - c‖² - ‖p - c‖²) / 2}` for any basepoint `c`
(`TauCeti.norm_sub_lt_norm_sub_iff_inner_sub_lt`), with right-hand side `0` when `c` is
equidistant from `p` and `q` (`TauCeti.norm_sub_lt_norm_sub_iff_inner_sub_neg`).
If a set `Ω` agrees with the half-space `{x | c < ⟪x, ν⟫}` on a ball and `ν ≠ 0`, every point
of the hyperplane `{x | ⟪x, ν⟫ = c}` in that ball is a limit of points outside `closure Ω`
(`TauCeti.mem_closure_compl_closure_of_inter_ball_eq`).
In rigid coordinates `e : F ≃ᵃⁱ ℝ × E`, the normal coordinate `(e x).fst` is `⟪x, ν⟫` plus a
constant, so the region where it is positive is a half-space.

The half-space `{x | 0 < ⟪e, x⟫}` bounded by a hyperplane through the origin is bundled as an open
set, `TauCeti.openHalfSpace e`. It depends only on the direction of `e`
(`TauCeti.openHalfSpace_smul`). For `e ≠ 0` its closure is `{x | 0 ≤ ⟪e, x⟫}` and its frontier is
the hyperplane `{x | ⟪e, x⟫ = 0}` (`TauCeti.closure_openHalfSpace`,
`TauCeti.frontier_openHalfSpace`); the inclusions hold for every `e`
(`TauCeti.closure_openHalfSpace_subset`, `TauCeti.frontier_openHalfSpace_subset`). It is convex
(`TauCeti.convex_openHalfSpace`), and the distance from `x` to its complement is `⟪e, x⟫ / ‖e‖`, or
`0` if this is negative (`TauCeti.infEDist_compl_openHalfSpace`).

The half-space `{x | r < ⟪e, x - c⟫}`, bounded by any hyperplane, is bundled as the open set
`TauCeti.affineOpenHalfSpace c e r`. It is convex (`TauCeti.convex_affineOpenHalfSpace`), and the
opposite half-space `{x | ⟪e, x - c⟫ < r}` is `TauCeti.affineOpenHalfSpace c (-e) (-r)`
(`TauCeti.mem_affineOpenHalfSpace_neg_neg`). For `c = 0` and `r = 0` it is `TauCeti.openHalfSpace e`
(`TauCeti.affineOpenHalfSpace_zero_zero`).
-/

public section

namespace TauCeti

open scoped InnerProductSpace Pointwise

/-- Every translation parallel to the boundary of the half-space `{x | c < ⟪x, ν⟫}` maps it into
itself. -/
theorem mapsTo_add_smul_of_halfSpace {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} {ν τ : E} {c : ℝ}
    (hΩ : ∀ x, x ∈ s ↔ c < ⟪x, ν⟫_ℝ) (hτ : ⟪τ, ν⟫_ℝ = 0) (t : ℝ) :
    Set.MapsTo (· + t • τ) s s := fun x hx =>
  (hΩ _).2 (by simpa [inner_add_left, real_inner_smul_left, hτ] using (hΩ x).1 hx)

/-- The half-space `{x | c < ⟪x, ν⟫}` is convex. -/
theorem convex_of_halfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {ν : E} {c : ℝ} (hΩ : ∀ x, x ∈ s ↔ c < ⟪x, ν⟫_ℝ) : Convex ℝ s := by
  obtain rfl : s = {x | c < ⟪x, ν⟫_ℝ} := Set.ext hΩ
  simpa only [LinearMap.flip_apply, innerₗ_apply_apply] using
    convex_halfSpace_gt ((innerₗ E).flip ν).isLinear c

/-- The closed half-space `{x | c ≤ ⟪x, ν⟫}` is convex. -/
theorem convex_setOf_le_inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : E) (c : ℝ) : Convex ℝ {x : E | c ≤ ⟪x, ν⟫_ℝ} :=
  convex_halfSpace_ge ⟨fun x y => inner_add_left x y ν, fun a x => real_inner_smul_left x ν a⟩ c

/-- The inner product of a unit vector `x` with `z` is at least `1 - ‖z - x‖`. -/
theorem one_sub_norm_sub_le_inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) (z : E) : 1 - ‖z - x‖ ≤ ⟪x, z⟫_ℝ := by
  have h := real_inner_le_norm x (x - z)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hx, norm_sub_rev] at h
  linarith

/-- A closed ball `Metric.closedBall w r` lies in the open half-space `{y | ⟪y, ν⟫ < c}` whenever
`⟪w, ν⟫ + r * ‖ν‖ < c`. -/
theorem closedBall_subset_setOf_inner_lt {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w ν : E} {r c : ℝ} (h : ⟪w, ν⟫_ℝ + r * ‖ν‖ < c) :
    Metric.closedBall w r ⊆ {y | ⟪y, ν⟫_ℝ < c} := fun y hy => by
  have hyw := (real_inner_le_norm (y - w) ν).trans
    (mul_le_mul_of_nonneg_right (mem_closedBall_iff_norm.1 hy) (norm_nonneg ν))
  rw [inner_sub_left] at hyw
  exact Set.mem_ofPred.2 (by linarith)

/-- A closed ball `Metric.closedBall w r` lies in the open half-space `{y | c < ⟪y, ν⟫}` whenever
`c + r * ‖ν‖ < ⟪w, ν⟫`. -/
theorem closedBall_subset_setOf_lt_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w ν : E} {r c : ℝ} (h : c + r * ‖ν‖ < ⟪w, ν⟫_ℝ) :
    Metric.closedBall w r ⊆ {y | c < ⟪y, ν⟫_ℝ} := fun y hy => by
  have h' : ⟪w, -ν⟫_ℝ + r * ‖-ν‖ < -c := by
    rw [inner_neg_right, norm_neg]
    linarith
  simpa [inner_neg_right] using closedBall_subset_setOf_inner_lt h' hy

/-- An open ball `Metric.ball w r` lies in the open half-space `{y | c < ⟪y, ν⟫}` whenever
`ν ≠ 0` and `c + r * ‖ν‖ ≤ ⟪w, ν⟫`. -/
theorem ball_subset_setOf_lt_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w ν : E} {r c : ℝ} (hν : ν ≠ 0) (h : c + r * ‖ν‖ ≤ ⟪w, ν⟫_ℝ) :
    Metric.ball w r ⊆ {y | c < ⟪y, ν⟫_ℝ} := by
  intro y hy
  have hyw : ‖w - y‖ < r := by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
  have hcs : ⟪w - y, ν⟫_ℝ < r * ‖ν‖ :=
    (real_inner_le_norm (w - y) ν).trans_lt
      (mul_lt_mul_of_pos_right hyw (norm_pos_iff.2 hν))
  rw [inner_sub_left] at hcs
  exact Set.mem_ofPred.2 (by linarith)

/-- For a point `x` of the closed half-space `{z | c ≤ ⟪z, ν⟫}`, `ν ≠ 0`, the open ball of radius
`ρ` about `x + (ρ / ‖ν‖) ν` lies in the open half-space `{z | c < ⟪z, ν⟫}`. -/
theorem ball_add_smul_subset_setOf_lt_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν x : E} {c ρ : ℝ} (hν : ν ≠ 0) (hx : c ≤ ⟪x, ν⟫_ℝ) :
    Metric.ball (x + (ρ / ‖ν‖) • ν) ρ ⊆ {z | c < ⟪z, ν⟫_ℝ} :=
  ball_subset_setOf_lt_inner hν (by
    have h : ρ / ‖ν‖ * ‖ν‖ ^ 2 = ρ * ‖ν‖ := by
      rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hν)]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h]
    linarith)

/-- The vector `(t / ‖ν‖²) ν` has norm `|t| / ‖ν‖`. -/
theorem norm_div_norm_sq_smul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (ν : E) : ‖(t / ‖ν‖ ^ 2) • ν‖ = |t| / ‖ν‖ := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖ν‖ ^ 2)]
  field_simp

/-- The foot `x - ((⟪x, ν⟫ - c) / ‖ν‖²) ν` of the perpendicular from `x` to the hyperplane
`{y | ⟪y, ν⟫ = c}` lies on that hyperplane. -/
theorem real_inner_sub_div_norm_sq_smul_self_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ν ≠ 0) (x : E) (c : ℝ) :
    ⟪x - ((⟪x, ν⟫_ℝ - c) / ‖ν‖ ^ 2) • ν, ν⟫_ℝ = c := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_pos (norm_pos_iff.2 hν) 2).ne', sub_sub_cancel]

/-- For a unit vector `ν`, the height `⟪·, ν⟫` of `y + c ν` is that of `y` plus `c`. -/
theorem real_inner_add_smul_self_of_norm_eq_one {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ‖ν‖ = 1) (y : E) (c : ℝ) :
    ⟪y + c • ν, ν⟫_ℝ = ⟪y, ν⟫_ℝ + c := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
  ring

/-- The half-space `{z | ⟪z - x, ν⟫ < b}` below a level of `z ↦ ⟪z - x, ν⟫` is open. -/
theorem isOpen_setOf_inner_sub_lt {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x ν : E) (b : ℝ) : IsOpen {z : E | ⟪z - x, ν⟫_ℝ < b} :=
  isOpen_lt (by fun_prop) continuous_const

/-- Translating the half-space `{x | ⟪x, ν⟫ < s}` by `v` gives
`{x | ⟪x, ν⟫ < s + ⟪v, ν⟫}`. -/
theorem vadd_setOf_inner_lt {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v ν : E) (s : ℝ) :
    v +ᵥ {x : E | ⟪x, ν⟫_ℝ < s} = {x | ⟪x, ν⟫_ℝ < s + ⟪v, ν⟫_ℝ} := by
  ext x
  simp [Set.mem_vadd_set_iff_neg_vadd_mem, ← sub_eq_neg_add, inner_sub_left, sub_lt_iff_lt_add]

/-- Every point `w` of the hyperplane `{y | ⟪y, ν⟫ = c}` lies at distance at least
`(⟪x, ν⟫ - c) / ‖ν‖` from `x`. -/
theorem div_norm_le_dist_of_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x w ν : E} {c : ℝ} (hw : ⟪w, ν⟫_ℝ = c) : (⟪x, ν⟫_ℝ - c) / ‖ν‖ ≤ dist x w := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  rw [div_le_iff₀ (norm_pos_iff.2 hν), dist_eq_norm, ← hw, ← inner_sub_left]
  exact real_inner_le_norm _ _

/-- **The foot of the perpendicular.** For `ν ≠ 0`, some point of the hyperplane
`{y | ⟪y, ν⟫ = c}` lies at distance exactly `|⟪w, ν⟫ - c| / ‖ν‖` from `w`, namely
`w - ((⟪w, ν⟫ - c) / ‖ν‖²) ν`. -/
theorem exists_inner_eq_and_dist_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ν ≠ 0) (w : E) (c : ℝ) :
    ∃ z, ⟪z, ν⟫_ℝ = c ∧ dist w z = |⟪w, ν⟫_ℝ - c| / ‖ν‖ :=
  ⟨w - ((⟪w, ν⟫_ℝ - c) / ‖ν‖ ^ 2) • ν, real_inner_sub_div_norm_sq_smul_self_eq hν w c, by
    rw [dist_eq_norm, sub_sub_cancel, norm_div_norm_sq_smul_self]⟩

/-- For a nonzero `ν`, `{x | ⟪x, ν⟫ < c}` is the half-space of the unit vector `‖ν‖⁻¹ • ν` at
level `c / ‖ν‖`. -/
theorem setOf_inner_lt_eq_smul_inv_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ν ≠ 0) (c : ℝ) :
    {x : E | ⟪x, ν⟫_ℝ < c} = {x | ⟪x, ‖ν‖⁻¹ • ν⟫_ℝ < c / ‖ν‖} := by
  have hn : 0 < ‖ν‖ := norm_pos_iff.2 hν
  ext x
  simp only [Set.mem_ofPred_eq, real_inner_smul_right, lt_div_iff₀ hn]
  field_simp

/-- For a nonzero `ν`, the hyperplane `{x | ⟪x, ν⟫ = c}` is the hyperplane of the unit vector
`‖ν‖⁻¹ • ν` at level `c / ‖ν‖`. -/
theorem setOf_inner_eq_eq_smul_inv_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ν ≠ 0) (c : ℝ) :
    {x : E | ⟪x, ν⟫_ℝ = c} = {x | ⟪x, ‖ν‖⁻¹ • ν⟫_ℝ = c / ‖ν‖} := by
  ext x
  simp only [Set.mem_ofPred_eq, real_inner_smul_right, inv_mul_eq_div]
  exact (div_left_inj₀ (norm_ne_zero_iff.2 hν)).symm

/-- Comparing distances from two points is equivalent to a strict affine bisector inequality,
written relative to an arbitrary basepoint. -/
theorem norm_sub_lt_norm_sub_iff_inner_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x p q c : E} :
    ‖x - p‖ < ‖x - q‖ ↔ ⟪x - c, q - p⟫_ℝ < (‖q - c‖ ^ 2 - ‖p - c‖ ^ 2) / 2 := by
  have hp : x - p = (x - c) - (p - c) := by abel
  have hq : x - q = (x - c) - (q - c) := by abel
  have hqp : q - p = (q - c) - (p - c) := by abel
  rw [hp, hq, hqp, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real (x - c),
    norm_sub_sq_real (x - c), inner_sub_right (x - c) (q - c)]
  constructor <;> intro h <;> linarith

/-- Relative to a point `c` equidistant from `p` and `q`, being strictly closer to `p` than to
`q` is the strict half-space `{x | ⟪x - c, q - p⟫ < 0}`. -/
theorem norm_sub_lt_norm_sub_iff_inner_sub_neg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x p q c : E} (h : ‖p - c‖ = ‖q - c‖) :
    ‖x - p‖ < ‖x - q‖ ↔ ⟪x - c, q - p⟫_ℝ < 0 := by
  rw [norm_sub_lt_norm_sub_iff_inner_sub_lt (c := c), h, sub_self, zero_div]

/-- The open half-space `{x | 0 < ⟪e, x⟫}`, as an open set. For `e = 0` it is empty. -/
def openHalfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E) :
    TopologicalSpace.Opens E :=
  ⟨{x | 0 < ⟪e, x⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩

/-- Membership in the open half-space. -/
@[simp]
theorem mem_openHalfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e x : E} : x ∈ openHalfSpace e ↔ 0 < ⟪e, x⟫_ℝ := by
  simp [openHalfSpace, TopologicalSpace.Opens.mem_mk]

/-- The open half-space as a set. -/
theorem coe_openHalfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E) :
    (openHalfSpace e : Set E) = {x | 0 < ⟪e, x⟫_ℝ} :=
  Set.ext fun _ ↦ mem_openHalfSpace

/-- The open half-space `{x | 0 < ⟪e, x⟫}` is convex. -/
theorem convex_openHalfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) : Convex ℝ (openHalfSpace e : Set E) :=
  convex_of_halfSpace (ν := e) (c := 0) fun x ↦ by
    rw [SetLike.mem_coe, mem_openHalfSpace, real_inner_comm]

/-- The distance from `x` to the complement of the open half-space `{x | 0 < ⟪e, x⟫}` is
`⟪e, x⟫ / ‖e‖`, or `0` if this is negative. For `e = 0` both sides are `0`. -/
@[simp]
theorem infEDist_compl_openHalfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e x : E) :
    Metric.infEDist x (openHalfSpace e : Set E)ᶜ = ENNReal.ofReal (⟪e, x⟫_ℝ / ‖e‖) := by
  by_cases hx : x ∈ openHalfSpace e
  · have hx' := mem_openHalfSpace.1 hx
    have he : e ≠ 0 := by
      rintro rfl
      simp at hx'
    refine le_antisymm ?_ (Metric.le_infEDist.2 fun y hy ↦ ?_)
    · obtain ⟨z, hz, hd⟩ := exists_inner_eq_and_dist_eq he x 0
      rw [real_inner_comm] at hz
      rw [sub_zero, real_inner_comm, abs_of_pos hx'] at hd
      rw [← hd, ← edist_dist]
      exact Metric.infEDist_le_edist_of_mem (by simp [hz])
    · rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (div_norm_le_dist_of_inner_eq (ν := e) rfl))
      have hy' : ⟪y, e⟫_ℝ ≤ 0 := by simpa [real_inner_comm] using hy
      rw [real_inner_comm]
      gcongr
      linarith
  · rw [Metric.infEDist_zero_of_mem hx, eq_comm, ENNReal.ofReal_eq_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by simpa using hx) (norm_nonneg e)

/-- The closure of the open half-space `{x | 0 < ⟪e, x⟫}` lies in the closed half-space. -/
theorem closure_openHalfSpace_subset {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : E) :
    closure (openHalfSpace e : Set E) ⊆ {x | 0 ≤ ⟪e, x⟫_ℝ} := by
  rw [coe_openHalfSpace]
  exact closure_lt_subset_le continuous_const (by fun_prop)

/-- The frontier of the open half-space `{x | 0 < ⟪e, x⟫}` lies in its bounding hyperplane. -/
theorem frontier_openHalfSpace_subset {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : E) :
    frontier (openHalfSpace e : Set E) ⊆ {x | ⟪e, x⟫_ℝ = 0} := by
  rw [coe_openHalfSpace]
  exact fun x hx ↦ (frontier_lt_subset_eq continuous_const (by fun_prop) hx).symm

/-- For `e ≠ 0`, the closure of the open half-space `{x | 0 < ⟪e, x⟫}` is the closed half-space. -/
theorem closure_openHalfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E}
    (he : e ≠ 0) : closure (openHalfSpace e : Set E) = {x | 0 ≤ ⟪e, x⟫_ℝ} := by
  rw [coe_openHalfSpace]
  exact (innerSL ℝ e).closure_setOfPred_lt (fun h ↦ he (by simpa using congr($h e))) 0

/-- For `e ≠ 0`, the frontier of the open half-space `{x | 0 < ⟪e, x⟫}` is its bounding
hyperplane. -/
theorem frontier_openHalfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E}
    (he : e ≠ 0) : frontier (openHalfSpace e : Set E) = {x | ⟪e, x⟫_ℝ = 0} := by
  rw [(openHalfSpace e).isOpen.frontier_eq, closure_openHalfSpace he, coe_openHalfSpace]
  ext x
  simp [le_antisymm_iff, and_comm]

/-- The open half-space of the zero vector is empty. -/
@[simp]
theorem openHalfSpace_zero {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    openHalfSpace (0 : E) = ⊥ := by
  ext x
  simp

/-- A positive multiple of `e` defines the same open half-space as `e`. -/
theorem openHalfSpace_smul {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (e : E) : openHalfSpace (c • e) = openHalfSpace e := by
  ext x
  simp [real_inner_smul_left, hc]

/-- The open half-space `{x | r < ⟪e, x - c⟫}`, as an open set. -/
def affineOpenHalfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (c e : E)
    (r : ℝ) : TopologicalSpace.Opens E :=
  ⟨{x | r < ⟪e, x - c⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩

/-- Membership in the open half-space `{x | r < ⟪e, x - c⟫}`. -/
@[simp]
theorem mem_affineOpenHalfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c e x : E} {r : ℝ} : x ∈ affineOpenHalfSpace c e r ↔ r < ⟪e, x - c⟫_ℝ := by
  simp [affineOpenHalfSpace, TopologicalSpace.Opens.mem_mk]

/-- The open half-space `{x | r < ⟪e, x - c⟫}` as a set. -/
theorem coe_affineOpenHalfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c e : E) (r : ℝ) : (affineOpenHalfSpace c e r : Set E) = {x | r < ⟪e, x - c⟫_ℝ} :=
  Set.ext fun _ ↦ mem_affineOpenHalfSpace

/-- Membership in the opposite half-space `{x | ⟪e, x - c⟫ < r}`. -/
theorem mem_affineOpenHalfSpace_neg_neg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c e x : E} {r : ℝ} :
    x ∈ affineOpenHalfSpace c (-e) (-r) ↔ ⟪e, x - c⟫_ℝ < r := by
  rw [mem_affineOpenHalfSpace, inner_neg_left, neg_lt_neg_iff]

/-- The half-space `{x | 0 < ⟪e, x⟫}` bounded by a hyperplane through the origin is the case
`c = 0`, `r = 0`. -/
@[simp]
theorem affineOpenHalfSpace_zero_zero {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : E) : affineOpenHalfSpace 0 e 0 = openHalfSpace e := by
  ext x
  simp

/-- The open half-space `{x | r < ⟪e, x - c⟫}` is convex. -/
theorem convex_affineOpenHalfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c e : E) (r : ℝ) : Convex ℝ (affineOpenHalfSpace c e r : Set E) :=
  convex_of_halfSpace (ν := e) (c := r + ⟪e, c⟫_ℝ) fun x ↦ by
    rw [SetLike.mem_coe, mem_affineOpenHalfSpace, inner_sub_right, real_inner_comm,
      lt_sub_iff_add_lt]

open Filter Topology in
/-- A point `z` of the hyperplane `⟪z, ν⟫ = c₀` inside `ball y₀ r` is a limit of points outside
`closure Ω`, when `ν ≠ 0` and `Ω ∩ ball y₀ r` is the half-ball `{c₀ < ⟪x, ν⟫} ∩ ball y₀ r`: the
points `z - tν`, `t > 0` small, lie below the hyperplane in a region disjoint from `Ω`. -/
theorem mem_closure_compl_closure_of_inter_ball_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H Ω : Set E} {ν : E} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) {y₀ : E} {r : ℝ}
    (hΩ : Ω ∩ Metric.ball y₀ r = H ∩ Metric.ball y₀ r) {z : E} (hzr : z ∈ Metric.ball y₀ r)
    (hzν : ⟪z, ν⟫_ℝ = c₀) : z ∈ closure (closure Ω)ᶜ := by
  have hW : {x | ⟪x, ν⟫_ℝ < c₀} ∩ Metric.ball y₀ r ⊆ (closure Ω)ᶜ := fun x hx =>
    Set.disjoint_left.1 (Disjoint.closure_right (Set.disjoint_left.2 fun y hy hyΩ => by
      have h1 : y ∈ Ω ∩ Metric.ball y₀ r := ⟨hyΩ, hy.2⟩
      rw [hΩ] at h1
      exact lt_asymm hy.1 ((hH y).1 h1.1))
      ((isOpen_lt (by fun_prop) continuous_const).inter Metric.isOpen_ball)) hx
  have hline : Tendsto (fun t : ℝ => z - t • ν) (𝓝[>] 0) (𝓝 z) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ => z - t • ν).tendsto 0).mono_left
      nhdsWithin_le_nhds
  exact closure_mono hW <| mem_closure_of_tendsto hline
    (by
      filter_upwards [hline.eventually (Metric.isOpen_ball.mem_nhds hzr), self_mem_nhdsWithin]
        with t ht ht0
      refine ⟨(?_ : ⟪z - t • ν, ν⟫_ℝ < c₀), ht⟩
      have hν2 : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.2 hν) 2
      rw [inner_sub_left, real_inner_smul_left, hzν, real_inner_self_eq_norm_sq]
      nlinarith [Set.mem_Ioi.1 ht0])

end TauCeti

namespace AffineIsometryEquiv

open scoped InnerProductSpace

/-- **The normal coordinate of rigid coordinates is affine.** For an affine isometry equivalence
`e : F ≃ᵃⁱ ℝ × E`, the first coordinate `(e x).fst` is `⟪x, ν⟫ + (e 0).fst`, where `ν` is the
preimage of the unit normal `(1, 0)` under the linear part of `e`. -/
theorem fst_apply_eq_inner_add {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (x : F) :
    (e x).fst = ⟪x, e.linearIsometryEquiv.symm (WithLp.toLp 2 (1, 0))⟫_ℝ + (e 0).fst := by
  have hx : e.linearIsometryEquiv x = e x - e 0 := by
    simpa only [vsub_eq_sub, sub_zero] using e.map_vsub x 0
  rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    WithLp.prod_inner_apply, hx]
  simp

end AffineIsometryEquiv
