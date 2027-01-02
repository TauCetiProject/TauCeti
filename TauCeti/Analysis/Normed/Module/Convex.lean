/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Convex.Topology

/-!
# Closed convex hulls, balls and coordinate bounds in convex sets

In a product of real seminormed spaces, suppose a convex set is closed under replacing a
coordinate by a vector of the same norm. Then it also allows replacements of smaller norm
(`Convex.update_mem_of_norm_le`). For a finite product, all coordinates can be replaced at once
by vectors of no larger norm (`Convex.mem_of_forall_norm_le`).

Taking the closed convex hull of a set in a real seminormed space preserves both boundedness and
diameter. These are the closed-hull counterparts of `isBounded_convexHull` and `convexHull_diam`.
A norm bound `‖T x‖ ≤ r` for a continuous linear map on a set extends to its closed real convex
hull (`ContinuousLinearMap.norm_le_of_mem_closure_convexHull`).
If a point `p` is within `δ` of a point `q` of a set `s`, the segment from `p` to `q` lies in the
closed `δ`-thickening of `s` (`TauCeti.add_smul_sub_mem_cthickening`). A weighted Minkowski
combination `(1 - θ) • A + θ • B`, `θ ∈ [0, 1]`, of open or closed `δ`-thickenings of two sets
lies in the corresponding thickening of `(1 - θ) • A + θ • B`
(`Set.smul_thickening_add_smul_thickening_subset`,
`Set.smul_cthickening_add_smul_cthickening_subset`). For `C` star-convex at `z` and `θ * R < r`,
the combination `(1 - θ) • C + θ • closedBall z R` lies in the open `r`-thickening of `C`
(`StarConvex.smul_add_smul_closedBall_subset_thickening`). For `|ρ| ≤ 1` the norm of
`x + ρ • y` is at most the convex combination `(1 + ρ) / 2 * ‖x + y‖ + (1 - ρ) / 2 * ‖x - y‖`
(`TauCeti.norm_add_smul_le_of_abs_le`).

The image of a subset of a ball under a homothety centred in the same ball has a radius bound
in terms of the original radius and the ratio (`AffineMap.image_homothety_subset_ball`).

A set that is star-convex with respect to every point of `ball x r` sends every point `y` of its
closure into its interior along the segment toward `x`: the ball of radius `(1 - t) * r` about
`x + t • (y - x)` lies in `interior s` for every `0 ≤ t ≤ 1`
(`TauCeti.ball_add_smul_sub_subset_interior_of_forall_starConvex`), and for `z` within `r / 2` of
`y` the translated closed ball `closedBall (y + t • (x - z)) (t * (r / 2))` lies in `interior s`
for `0 < t ≤ 1` (`TauCeti.closedBall_add_smul_sub_subset_interior_of_forall_starConvex`); when a
set `K` has its closed `δ`-thickening inside `ball z (r / 2)` and `t * (dist x z + r / 2) ≤ δ`,
that translated closed ball either lies in `interior s` or is disjoint from `K`
(`TauCeti.closedBall_add_smul_sub_subset_interior_or_disjoint_of_forall_starConvex`). For a
convex set containing `ball x r`, this yields `Convex.ball_add_smul_sub_subset`. A set star-convex
at a single point `x` and containing `ball c r` contains the image of that ball under every
homothety with centre `x` and ratio `0 ≤ t ≤ 1` (`StarConvex.ball_add_smul_sub_subset`). For a
convex set `s` containing `ball z ρ` and a point `x ∈ closure s`, the homothety with centre `x`
and ratio `r / R`, for `‖z - x‖ + ρ ≤ R` and `0 ≤ r ≤ R`, sends `ball z ρ` into
`interior s ∩ ball x r` (`Convex.ball_add_smul_sub_subset_interior_inter_ball`), and when `x` is
not interior the homothety with the opposite ratio sends it into `sᶜ ∩ ball x r`
(`Convex.ball_sub_smul_sub_subset_compl_inter_ball`).

For a convex set `C` containing `ball 0 w`, `w > 0`, its open `h`-thickening is contained in
`(1 + h / w) • C` (`Convex.thickening_subset_smul`). Its closed `h`-thickening is contained in
`(1 + h' / w) • C` whenever `h' > max h 0` (`Convex.cthickening_subset_smul`).

Similarly, in a proper real normed space, if a set `Ω` is star-convex about every point of
`Metric.ball x₀ ρ`, then for every strictly smaller radius `r < ρ` and every `x ∈ Ω`, the closed
convex hull `closure (convexHull ℝ (insert x (Metric.closedBall x₀ r)))` is contained in `Ω`
(`TauCeti.closure_convexHull_insert_closedBall_subset_of_forall_starConvex`).

A function compared at nearby points of a closed ball is compared at any two of its points: if
`φ w ≤ C * φ w'` for `w, w' ∈ closedBall x₀ r` at distance at most `2 r / m`, then
`φ z ≤ C ^ m * φ z'` for all `z, z' ∈ closedBall x₀ r`, by convexity of the ball
(`TauCeti.le_pow_mul_of_forall_mem_closedBall`).

The convex hull of a nonempty finite family is compact, so it has a point nearest to the origin
(`TauCeti.exists_mem_convexHull_norm_eq_infDist`).

In a nontrivial real seminormed space a punctured ball `ball c r \ {c}`, `r > 0`, is not convex
(`TauCeti.not_convex_ball_sdiff_singleton`), so it is neither an open nor a closed ball
(`TauCeti.ball_sdiff_singleton_ne_ball`, `TauCeti.ball_sdiff_singleton_ne_closedBall`), although it
agrees with `ball c r` up to a null set for every measure without atoms.
-/

public section

namespace TauCeti

open Bornology Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- A closed convex hull is bounded exactly when the original set is. -/
@[simp]
theorem isBounded_closedConvexHull : IsBounded (closedConvexHull ℝ K) ↔ IsBounded K := by
  rw [closedConvexHull_eq_closure_convexHull, isBounded_closure_iff, isBounded_convexHull]

/-- Taking the closed convex hull preserves the diameter. -/
@[simp]
theorem diam_closedConvexHull : diam (closedConvexHull ℝ K) = diam K := by
  rw [closedConvexHull_eq_closure_convexHull, diam_closure, convexHull_diam]

/-- A point of the segment from `p` towards a point `q` of `s` lies in the closed `δ`-thickening
of `s` if `p` is within `δ` of `q`. -/
theorem add_smul_sub_mem_cthickening {s : Set E} {p q : E} {δ c : ℝ} (hq : q ∈ s)
    (hp : ‖p - q‖ ≤ δ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : p + c • (q - p) ∈ cthickening δ s := by
  refine mem_cthickening_of_dist_le _ q _ _ hq ?_
  have : p + c • (q - p) - q = (1 - c) • (p - q) := by module
  rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (p - q)]

open scoped Pointwise in
/-- A weighted Minkowski combination of open thickenings of two sets lies in the open thickening
of the combination. -/
theorem _root_.Set.smul_thickening_add_smul_thickening_subset (A B : Set E) (δ : ℝ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) • thickening δ A + θ • thickening δ B ⊆ thickening δ ((1 - θ) • A + θ • B) := by
  rw [← add_ball_zero, ← add_ball_zero, ← add_ball_zero, smul_add, smul_add, add_add_add_comm,
    ← (convex_ball (0 : E) δ).add_smul (sub_nonneg.2 hθ₁) hθ₀, sub_add_cancel, one_smul]

open scoped Pointwise in
/-- A weighted Minkowski combination of closed thickenings of two sets lies in the closed
thickening of the combination. -/
theorem _root_.Set.smul_cthickening_add_smul_cthickening_subset (A B : Set E) (δ : ℝ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) • cthickening δ A + θ • cthickening δ B ⊆ cthickening δ ((1 - θ) • A + θ • B) := by
  simp only [cthickening_eq_iInter_thickening'' δ]
  refine subset_iInter₂ fun ε hε ↦ .trans ?_ (smul_thickening_add_smul_thickening_subset A B ε
    hθ₀ hθ₁)
  gcongr <;> exact iInter₂_subset ε hε

open scoped Pointwise in
/-- Let `C` be star-convex at `z` and `0 ≤ θ ≤ 1`. If `θ * R < r`, the weighted Minkowski
combination of `C` and the closed ball of radius `R` about `z` lies in the open `r`-thickening
of `C`. -/
theorem _root_.StarConvex.smul_add_smul_closedBall_subset_thickening {C : Set E} {z : E}
    (hC : StarConvex ℝ z C) {θ R r : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hR : θ * R < r) :
    (1 - θ) • C + θ • closedBall z R ⊆ thickening r C := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  -- Replacing `y` by the center `z` gives a point of `C` at distance `θ * dist y z`.
  refine mem_thickening_iff.2 ⟨θ • z + (1 - θ) • x,
    hC hx hθ₀ (sub_nonneg.2 hθ₁) (add_sub_cancel _ _), ?_⟩
  calc dist ((1 - θ) • x + θ • y) (θ • z + (1 - θ) • x) = θ * dist y z := by
        rw [add_comm (θ • z), dist_add_left, dist_smul₀, Real.norm_of_nonneg hθ₀]
    _ ≤ θ * R := mul_le_mul_of_nonneg_left (mem_closedBall.1 hy) hθ₀
    _ < r := hR

/-- For `|ρ| ≤ 1` the vector `x + ρ • y` is the convex combination of `x + y` and `x - y` with
weights `(1 + ρ) / 2` and `(1 - ρ) / 2`, so its norm is at most the same convex combination of
their norms. Applied to `-ρ`, it bounds `‖x - ρ • y‖`. -/
theorem norm_add_smul_le_of_abs_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : E) :
    ‖x + ρ • y‖ ≤ (1 + ρ) / 2 * ‖x + y‖ + (1 - ρ) / 2 * ‖x - y‖ := by
  obtain ⟨hρ₁, hρ₂⟩ := abs_le.1 hρ
  have h : x + ρ • y = ((1 + ρ) / 2) • (x + y) + ((1 - ρ) / 2) • (x - y) := by module
  rw [h]
  exact convexOn_univ_norm.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by linarith)
    (by ring)

/-- If `s` is star-convex with respect to every point of `ball x r`, then for every
`y ∈ closure s` and `0 ≤ t ≤ 1` the ball of radius `(1 - t) * r` about `x + t • (y - x)` lies in
`interior s`. -/
theorem ball_add_smul_sub_subset_interior_of_forall_starConvex {s : Set E} {x y : E} {r t : ℝ}
    (hs : ∀ w ∈ ball x r, StarConvex ℝ w s) (hy : y ∈ closure s) (ht₀ : 0 ≤ t) (ht : t ≤ 1) :
    ball (x + t • (y - x)) ((1 - t) * r) ⊆ interior s := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  intro p hp
  rw [mem_ball] at hp
  have h1t : 0 < 1 - t := sub_pos.2 ht
  set d := dist p (x + t • (y - x))
  set ε := ((1 - t) * r - d) / (2 * (1 + t))
  have hε : 0 < ε := div_pos (sub_pos.2 hp) (by linarith)
  obtain ⟨y', hy's, hyy'⟩ := Metric.mem_closure_iff.1 hy ε hε
  refine mem_interior.2 ⟨ball p ε, fun q hq => ?_, isOpen_ball, mem_ball_self hε⟩
  rw [mem_ball] at hq
  -- Express `q` as `(1 - t) • z + t • y'` with `z ∈ ball x r`.
  let z := x + (1 - t)⁻¹ • ((q - p) + (p - (x + t • (y - x))) + t • (y - y'))
  have hz : z ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_of_nonneg h1t.le, inv_mul_lt_iff₀ h1t]
    have hle : ‖(q - p) + (p - (x + t • (y - x))) + t • (y - y')‖ ≤
        dist q p + d + t * dist y y' := by
      refine norm_add₃_le.trans (le_of_eq ?_)
      rw [← dist_eq_norm, ← dist_eq_norm, norm_smul, Real.norm_of_nonneg ht₀, ← dist_eq_norm]
    have hε_eq : (1 + t) * ε = ((1 - t) * r - d) / 2 := by
      simp only [ε]
      field_simp
    linarith [mul_le_mul_of_nonneg_left hyy'.le ht₀]
  convert hs z hz hy's h1t.le ht₀ (by ring) using 1
  rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
  module

/-- If `s` is star-convex with respect to every point of `ball x r`, then for every
`y ∈ closure s`, every `z` with `dist y z < r / 2`, and every `0 < t ≤ 1`, the translated closed
ball `closedBall (y + t • (x - z)) (t * (r / 2))` lies in `interior s`. -/
theorem closedBall_add_smul_sub_subset_interior_of_forall_starConvex {s : Set E} {x y z : E}
    {r t : ℝ} (hs : ∀ w ∈ ball x r, StarConvex ℝ w s) (hy : y ∈ closure s)
    (hz : dist y z < r / 2) (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    closedBall (y + t • (x - z)) (t * (r / 2)) ⊆ interior s := by
  refine Subset.trans (fun q hq => ?_)
    (ball_add_smul_sub_subset_interior_of_forall_starConvex hs hy (sub_nonneg.2 ht₁) (by linarith))
  rw [mem_closedBall] at hq
  rw [mem_ball]
  have hcenter : dist (y + t • (x - z)) (x + (1 - t) • (y - x)) = t * dist y z := by
    have hsub : (y + t • (x - z)) - (x + (1 - t) • (y - x)) = t • (y - z) := by module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀.le, ← dist_eq_norm]
  calc dist q (x + (1 - t) • (y - x))
      ≤ dist q (y + t • (x - z)) + dist (y + t • (x - z)) (x + (1 - t) • (y - x)) :=
        dist_triangle _ _ _
    _ < t * (r / 2) + t * (r / 2) := by
        linarith [mul_lt_mul_of_pos_left hz ht₀]
    _ = (1 - (1 - t)) * r := by ring

/-- If `s` is star-convex with respect to every point of `ball x r` and `cthickening δ K` lies in
`ball z (r / 2)`, then for every `y ∈ closure s` and every `0 < t ≤ 1` with
`t * (dist x z + r / 2) ≤ δ`, the translated closed ball
`closedBall (y + t • (x - z)) (t * (r / 2))` either lies in `interior s` or is disjoint from `K`. -/
theorem closedBall_add_smul_sub_subset_interior_or_disjoint_of_forall_starConvex {s : Set E}
    {x y z : E} {r δ t : ℝ} (hs : ∀ w ∈ ball x r, StarConvex ℝ w s)
    (hKB : cthickening δ K ⊆ ball z (r / 2)) (ht₀ : 0 < t) (ht₁ : t ≤ 1)
    (htδ : t * (dist x z + r / 2) ≤ δ) (hy : y ∈ closure s) :
    closedBall (y + t • (x - z)) (t * (r / 2)) ⊆ interior s ∨
      Disjoint (closedBall (y + t • (x - z)) (t * (r / 2))) K := by
  by_cases hdis : Disjoint (closedBall (y + t • (x - z)) (t * (r / 2))) K
  · exact Or.inr hdis
  left
  obtain ⟨q, hqB, hqK⟩ := not_disjoint_iff.1 hdis
  rw [mem_closedBall] at hqB
  have hshift : dist y (y + t • (x - z)) = t * dist x z := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht₀.le,
      ← dist_eq_norm]
  have hyq : dist y q ≤ δ :=
    calc dist y q
        ≤ dist y (y + t • (x - z)) + dist (y + t • (x - z)) q := dist_triangle _ _ _
      _ ≤ t * dist x z + t * (r / 2) := by
          rw [dist_comm _ q]
          exact add_le_add hshift.le hqB
      _ = t * (dist x z + r / 2) := (mul_add _ _ _).symm
      _ ≤ δ := htδ
  have hyz : dist y z < r / 2 := mem_ball.1 (hKB (mem_cthickening_of_dist_le y q δ K hqK hyq))
  exact closedBall_add_smul_sub_subset_interior_of_forall_starConvex hs hy hyz ht₀ ht₁

/-- In a proper real normed space, if `Ω` is star-convex about every point of `Metric.ball x₀ ρ`,
then for every `x ∈ Ω` and `r < ρ` the closed convex hull of
`insert x (Metric.closedBall x₀ r)` is contained in `Ω`. -/
theorem closure_convexHull_insert_closedBall_subset_of_forall_starConvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {Ω : Set E} {x x₀ : E} {r ρ : ℝ} (hr : r < ρ) (hx : x ∈ Ω)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω) :
    closure (convexHull ℝ (insert x (closedBall x₀ r))) ⊆ Ω :=
  ((convex_closedBall x₀ r).convexHull_eq.symm ▸ isCompact_closedBall x₀ r)
    |>.closure_convexHull_insert_subset_of_forall_starConvex (subset_convexHull ℝ _) hx
      fun y hy ↦ hstar y (closedBall_subset_ball hr hy)

/-- **Chains of points in a ball.** In a real seminormed space, let `C ≥ 0` and `m > 0`, and
suppose that `φ w ≤ C * φ w'` for all `w, w' ∈ closedBall x₀ r` at distance at most `2 r / m`.
Then `φ z ≤ C ^ m * φ z'` for all `z, z' ∈ closedBall x₀ r`: the segment from `z` to `z'` is a
chain of `m` steps of length at most `2 r / m`. -/
theorem le_pow_mul_of_forall_mem_closedBall {φ : E → ℝ} {x₀ : E} {r C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hm : 0 < m)
    (h : ∀ w ∈ closedBall x₀ r, ∀ w' ∈ closedBall x₀ r, dist w w' ≤ 2 * r / m → φ w ≤ C * φ w')
    {z z' : E} (hz : z ∈ closedBall x₀ r) (hz' : z' ∈ closedBall x₀ r) :
    φ z ≤ C ^ m * φ z' := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmem : ∀ j : ℕ, j ≤ m → AffineMap.lineMap z z' ((j : ℝ) / m) ∈ closedBall x₀ r :=
    fun j hj => (convex_closedBall x₀ r).lineMap_mem hz hz'
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hm'.le⟩
  have hzz : dist z z' ≤ 2 * r := (dist_triangle_right z z' x₀).trans
    (by linarith [mem_closedBall.1 hz, mem_closedBall.1 hz'])
  -- Along the segment, `φ z ≤ C ^ j * φ (lineMap z z' (j / m))` for `j ≤ m`.
  have key : ∀ j : ℕ, j ≤ m → φ z ≤ C ^ j * φ (AffineMap.lineMap z z' ((j : ℝ) / m)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hstep : (j : ℝ) / m - (j + 1) / m = -(1 / m) := by field_simp; ring
      have hdist : dist (AffineMap.lineMap z z' ((j : ℝ) / m))
          (AffineMap.lineMap z z' (((j + 1 : ℕ) : ℝ) / m)) ≤ 2 * r / m := by
        rw [dist_lineMap_lineMap, Real.dist_eq, Nat.cast_succ, hstep, abs_neg,
          abs_of_pos (by positivity)]
        calc 1 / m * dist z z' ≤ 1 / m * (2 * r) := by gcongr
          _ = 2 * r / m := by ring
      calc φ z ≤ C ^ j * φ (AffineMap.lineMap z z' ((j : ℝ) / m)) := ih (by omega)
        _ ≤ C ^ j * (C * φ (AffineMap.lineMap z z' (((j + 1 : ℕ) : ℝ) / m))) :=
            mul_le_mul_of_nonneg_left (h _ (hmem j (by omega)) _ (hmem (j + 1) hj) hdist)
              (pow_nonneg hC j)
        _ = C ^ (j + 1) * φ (AffineMap.lineMap z z' (((j + 1 : ℕ) : ℝ) / m)) := by ring
  have := key m le_rfl
  rwa [div_self hm'.ne', AffineMap.lineMap_apply_one] at this

/-- The convex hull of a nonempty finite family has a point `c` nearest to the origin:
`‖c‖ = infDist 0 (convexHull ℝ (range a))`. -/
theorem exists_mem_convexHull_norm_eq_infDist {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → E) :
    ∃ c ∈ convexHull ℝ (range a), ‖c‖ = infDist 0 (convexHull ℝ (range a)) := by
  obtain ⟨c, hc, hdist⟩ :=
    ((finite_range a).isCompact_convexHull (𝕜 := ℝ)).exists_infDist_eq_dist
      (range_nonempty a).convexHull 0
  exact ⟨c, hc, by rw [hdist, dist_zero_left]⟩

end TauCeti

/-- A norm bound `‖T x‖ ≤ r` for a continuous linear map on a set `s` extends to the closed real
convex hull `closure (convexHull ℝ s)`. -/
theorem ContinuousLinearMap.norm_le_of_mem_closure_convexHull
    {𝕜 E F : Type*} [Semiring 𝕜] [SMul ℝ 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E] [Module 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Module 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (T : E →L[𝕜] F) {s : Set E} {r : ℝ} (hs : ∀ x ∈ s, ‖T x‖ ≤ r)
    {x : E} (hx : x ∈ closure (convexHull ℝ s)) : ‖T x‖ ≤ r := by
  have hsub : closure (convexHull ℝ s) ⊆
      (T.toLinearMap.restrictScalars ℝ) ⁻¹' Metric.closedBall 0 r :=
    closure_minimal
      (convexHull_min (fun y hy ↦ by simpa using hs y hy)
        ((convex_closedBall (0 : F) r).linear_preimage _))
      (Metric.isClosed_closedBall.preimage T.continuous)
  simpa using hsub hx

/-- If `S` and `z` lie in a ball of radius `ρ`, the homothetic image of `S` about `z` lies in any
ball about `z` of radius greater than `‖t‖ * (2 * ρ)`, where `t` is the ratio. -/
theorem _root_.AffineMap.image_homothety_subset_ball {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {ξ z : E} {ρ δ t : ℝ} (hS : S ⊆ Metric.ball ξ ρ)
    (hz : z ∈ Metric.ball ξ ρ) (hr : ‖t‖ * (2 * ρ) < δ) :
    AffineMap.homothety z t '' S ⊆ Metric.ball z δ := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_ball, dist_homothety_center]
  have hdist : dist z y ≤ 2 * ρ := by
    have h := dist_triangle z ξ y
    rw [dist_comm ξ y] at h
    linarith [Metric.mem_ball.1 (hS hy), Metric.mem_ball.1 hz]
  exact (mul_le_mul_of_nonneg_left hdist (norm_nonneg t)).trans_lt hr

/-- A convex set containing the ball `ball x r` and a point `y` contains the ball of radius
`(1 - t) * r` about `x + t • (y - x)` for every `0 ≤ t ≤ 1`. -/
theorem Convex.ball_add_smul_sub_subset {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {x y : E} {r t : ℝ} (hball : Metric.ball x r ⊆ s) (hy : y ∈ s)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1) : Metric.ball (x + t • (y - x)) ((1 - t) * r) ⊆ s :=
  (TauCeti.ball_add_smul_sub_subset_interior_of_forall_starConvex
    (fun _ hz => hs.starConvex (hball hz)) (subset_closure hy) ht₀ ht).trans interior_subset

/-- A set star-convex at `x` and containing the ball `ball c r` contains the ball of radius
`t * r` about `x + t • (c - x)` for every `0 ≤ t ≤ 1`, the image of `ball c r` under the homothety
with centre `x` and ratio `t`. -/
theorem StarConvex.ball_add_smul_sub_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {x c : E} {r t : ℝ} (hs : StarConvex ℝ x s)
    (hball : Metric.ball c r ⊆ s) (ht₀ : 0 ≤ t) (ht : t ≤ 1) :
    Metric.ball (x + t • (c - x)) (t * r) ⊆ s := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · simp
  -- The ball is the image of `ball c r` under the homothety with centre `x` and ratio `t`.
  have h := Metric.image_homothety_ball c x r ht₀.ne'
  simp only [Real.norm_of_nonneg ht₀.le, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
    add_comm _ x] at h
  rw [← h]
  rintro _ ⟨z, hz, rfl⟩
  simpa only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm _ x] using
    hs.add_smul_sub_mem (hball hz) ht₀.le ht

/-- A convex combination stays in the set when the weighted displacement of one
point fits inside the weighted ball around the other point. -/
theorem Convex.smul_add_smul_mem_of_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {f x z : E} {a r : ℝ}
    (hf : f ∈ S) (hball : Metric.ball z r ⊆ S) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (herror : (1 - a) * ‖x - f‖ < a * r) :
    (1 - a) • x + a • z ∈ S := by
  apply hS.ball_add_smul_sub_subset hball hf (sub_nonneg.mpr ha₁) (sub_le_self _ ha)
  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel]
  have heq : (1 - a) • x + a • z - (z + (1 - a) • (f - z)) =
      (1 - a) • (x - f) := by
    rw [smul_sub]
    module
  rwa [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha₁)]

/-- Let `s` be a convex set containing `ball z ρ`, and let `x ∈ closure s`. For
`‖z - x‖ + ρ ≤ R` and `0 ≤ r ≤ R`, the image of `ball z ρ` under the homothety with centre `x` and
ratio `r / R` is a ball in `interior s ∩ ball x r`. -/
theorem Convex.ball_add_smul_sub_subset_interior_inter_ball {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {x z : E}
    {ρ r R : ℝ} (hz : Metric.ball z ρ ⊆ s) (hx : x ∈ closure s)
    (hR : ‖z - x‖ + ρ ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R) :
    Metric.ball (x + (r / R) • (z - x)) (r / R * ρ) ⊆ interior s ∩ Metric.ball x r := by
  have hl : 0 ≤ r / R := div_nonneg hr (hr.trans hrR)
  -- For `ρ ≤ 0` the homothetic ball is empty.
  rcases le_or_gt ρ 0 with hρ | hρ
  · simp [Metric.ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos hl hρ)]
  have hR₀ : 0 < R := by have := norm_nonneg (z - x); linarith
  have hl1 : r / R ≤ 1 := (div_le_one hR₀).2 hrR
  refine Set.subset_inter ?_ (Metric.ball_subset_ball' ?_)
  · convert TauCeti.ball_add_smul_sub_subset_interior_of_forall_starConvex
      (fun w hw => hs.starConvex (hz hw)) hx (t := 1 - r / R) (by linarith)
      (by linarith) using 2
    · module
    · ring
  · have hc : dist (x + (r / R) • (z - x)) x = r / R * ‖z - x‖ := by
      simp [dist_eq_norm, norm_smul, abs_of_nonneg hr, abs_of_pos hR₀]
    calc r / R * ρ + dist (x + (r / R) • (z - x)) x = r / R * (‖z - x‖ + ρ) := by
          rw [hc]; ring
      _ ≤ r / R * R := by gcongr
      _ = r := div_mul_cancel₀ r hR₀.ne'

/-- Let `s` be a convex set containing `ball z ρ`, and let `x ∈ closure s` not be an
interior point. For `‖z - x‖ + ρ ≤ R` and `0 ≤ r ≤ R`, the image of `ball z ρ` under the homothety
with centre `x` and ratio `-r / R` is a ball in `sᶜ ∩ ball x r`: the midpoint of a point of `s` and
an interior point is interior. -/
theorem Convex.ball_sub_smul_sub_subset_compl_inter_ball {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {x z : E}
    {ρ r R : ℝ} (hz : Metric.ball z ρ ⊆ s) (hx : x ∈ closure s)
    (hxs : x ∉ interior s) (hR : ‖z - x‖ + ρ ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R) :
    Metric.ball (x - (r / R) • (z - x)) (r / R * ρ) ⊆ sᶜ ∩ Metric.ball x r := by
  intro y hy
  -- The reflection `2 • x - y` of `y` through `x` lies in the homothetic ball inside `s`.
  have hy' : (2 : ℝ) • x - y ∈ Metric.ball (x + (r / R) • (z - x)) (r / R * ρ) := by
    rw [mem_ball_iff_norm] at hy ⊢
    rw [← norm_neg]
    convert hy using 2
    module
  obtain ⟨hyi, hyr⟩ := hs.ball_add_smul_sub_subset_interior_inter_ball hz hx hR hr hrR hy'
  refine ⟨fun hys => hxs ?_, ?_⟩
  · convert hs.add_smul_sub_mem_interior' (subset_closure hys) hyi
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩ using 1
    module
  · rw [mem_ball_iff_norm] at hyr ⊢
    rw [← norm_neg]
    convert hyr using 2
    module

namespace TauCeti

open Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {r : ℝ}

/-- **A punctured ball is not convex.** In a nontrivial real seminormed space, a ball of positive
radius with its centre removed is not convex: the centre is the midpoint of two of its points. -/
theorem not_convex_ball_sdiff_singleton (c : E) (hr : 0 < r) : ¬Convex ℝ (ball c r \ {c}) := by
  -- For a small multiple `w ≠ 0` of a nonzero vector, the points `c ± w` lie in the punctured
  -- ball, and their midpoint `c` does not.
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set t := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := by positivity
  have hw : ‖t • v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hw0 : t • v ≠ 0 := smul_ne_zero ht.ne' hv
  have hmem {w : E} (hw : ‖w‖ < r) (hw0 : w ≠ 0) : c + w ∈ ball c r \ {c} :=
    ⟨by rwa [mem_ball, dist_self_add_left], by simpa using hw0⟩
  intro hconv
  refine (hconv (hmem hw hw0) (hmem (by rwa [norm_neg]) (neg_ne_zero.2 hw0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).2 ?_
  rw [mem_singleton_iff]
  module

/-- In a nontrivial real seminormed space, a punctured ball of positive radius is not a ball. -/
theorem ball_sdiff_singleton_ne_ball (c : E) (hr : 0 < r) (c' : E) (r' : ℝ) :
    ball c r \ {c} ≠ ball c' r' :=
  fun h => not_convex_ball_sdiff_singleton c hr (h ▸ convex_ball c' r')

/-- In a nontrivial real seminormed space, a punctured ball of positive radius is not a closed
ball. -/
theorem ball_sdiff_singleton_ne_closedBall (c : E) (hr : 0 < r) (c' : E) (r' : ℝ) :
    ball c r \ {c} ≠ closedBall c' r' :=
  fun h => not_convex_ball_sdiff_singleton c hr (h ▸ convex_closedBall c' r')

end TauCeti

open Metric Set in
open scoped Pointwise in
/-- A convex set containing the ball of radius `w > 0` about the origin contains its open
`h`-thickening after dilation by `1 + h / w`. -/
theorem Convex.thickening_subset_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {w : ℝ} (hC : Convex ℝ C) (hw : 0 < w) (hball : ball (0 : E) w ⊆ C)
    (h : ℝ) : Metric.thickening h C ⊆ (1 + h / w) • C := by
  rcases le_or_gt h 0 with hh | hh
  · simp [thickening_of_nonpos hh]
  rw [← add_ball_zero, hC.add_smul zero_le_one (div_nonneg hh.le hw.le), one_smul]
  have hball_eq : (h / w) • ball (0 : E) w = ball 0 h := by
    rw [smul_ball (div_pos hh hw).ne', smul_zero, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hw.ne']
  rw [← hball_eq]
  exact add_subset_add Subset.rfl (smul_set_mono hball)

open Metric Set in
open scoped Pointwise in
/-- A convex set containing the ball of radius `w > 0` about the origin contains its closed
`h`-thickening after dilation by `1 + h' / w`, whenever `h' > 0` and `h' > h`. -/
theorem Convex.cthickening_subset_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {w : ℝ} (hC : Convex ℝ C) (hw : 0 < w) (hball : ball (0 : E) w ⊆ C)
    {h h' : ℝ} (hh'pos : 0 < h') (hh' : h < h') : Metric.cthickening h C ⊆ (1 + h' / w) • C :=
  (cthickening_subset_thickening' hh'pos hh' C).trans
    (hC.thickening_subset_smul hw hball h')

/-! ### Shrinking the coordinates in a convex set -/

-- These lemmas generalize the proofs of TauCeti.IsSymmetricConvex.update_mem and
-- TauCeti.IsSymmetricConvex.isSolid in TauCeti.Analysis.Convex.Majorization at addc90d2418.
-- Both results now follow from the lemmas below.
namespace Convex

open Function

variable {ι : Type*} {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]

variable [∀ i, NormedSpace ℝ (E i)] {K : Set (∀ i, E i)}

/-- If a convex set `K` of tuples contains every tuple obtained from `x` by replacing the
coordinate `x i` by a vector of the same norm, then it contains every tuple obtained by replacing
`x i` by a vector of no larger norm. -/
theorem update_mem_of_norm_le [DecidableEq ι] (hK : Convex ℝ K) {x : ∀ i, E i} {i : ι}
    (h : ∀ a : E i, ‖a‖ = ‖x i‖ → update x i a ∈ K) {a : E i} (ha : ‖a‖ ≤ ‖x i‖) :
    update x i a ∈ K := by
  -- The vectors `u` with `update x i u ∈ K` form a convex set.
  have hconv : Convex ℝ {u : E i | update x i u ∈ K} := fun u hu v hv s t hs ht hst ↦ by
    have hmem := hK hu hv hs ht hst
    rwa [← update_smul, ← update_smul, ← update_add, ← add_smul, hst, one_smul] at hmem
  -- It remains to write `a` as a convex combination of two vectors of norm `‖x i‖`.
  rcases eq_or_ne ‖a‖ 0 with ha₀ | ha₀
  · have hadd : ‖a + x i‖ = ‖x i‖ := norm_add_eq_norm_right _ ha₀
    have hsub : ‖a - x i‖ = ‖x i‖ := norm_sub_eq_norm_right _ ha₀
    simpa only [midpoint_add_sub, Set.mem_ofPred_eq] using hconv.midpoint_mem (h _ hadd) (h _ hsub)
  · have hx₀ : 0 < ‖x i‖ := (lt_of_le_of_ne (norm_nonneg a) ha₀.symm).trans_le ha
    have hb : ‖(‖x i‖ / ‖a‖) • a‖ = ‖x i‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ ha₀]
    have hle : ‖a‖ / ‖x i‖ ≤ 1 := (div_le_one hx₀).2 ha
    have hzero := hconv.midpoint_mem (h _ hb) (h _ ((norm_neg _).trans hb))
    rw [midpoint_self_neg] at hzero
    have hmem := hconv.smul_mem_of_zero_mem hzero (h _ hb) ⟨by positivity, hle⟩
    rwa [smul_smul, div_mul_div_cancel₀ hx₀.ne', div_self ha₀, one_smul] at hmem

/-- Let `K` be a convex set of tuples over a finite index type that is closed under replacing one
coordinate of a tuple by a vector of the same norm. Then `K` contains every tuple whose coordinates
are bounded in norm by those of a member. -/
theorem mem_of_forall_norm_le [Finite ι] [DecidableEq ι] (hK : Convex ℝ K)
    (h : ∀ x ∈ K, ∀ (i : ι) (a : E i), ‖a‖ = ‖x i‖ → update x i a ∈ K) {x y : ∀ i, E i}
    (hx : x ∈ K) (hy : ∀ i, ‖y i‖ ≤ ‖x i‖) : y ∈ K := by
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, s.piecewise y x ∈ K by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert i s hi ih =>
    rw [Finset.piecewise_insert]
    refine hK.update_mem_of_norm_le (h _ ih i) ?_
    rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact hy i

end Convex
