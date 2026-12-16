/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.KreinMilman

/-!
# Straszewicz's theorem

In a real Hilbert space, a point of a set `A` at maximal distance from some point `x` is an
exposed point of `A`: the functional `⟪ξ - x, ·⟫` attains its maximum on `A` only at `ξ`. Pushing
the centre `x` to infinity in a direction `v`, the farthest points of a compact set `K` come
arbitrarily close to maximizing `⟪v, ·⟫` on `K`. Separating a point of `K` from the closed convex
hull of the exposed points therefore gives a contradiction: every point of a compact set lies in
the closed convex hull of its exposed points. With Milman's converse to the Krein–Milman theorem
(`TauCeti.extremePoints_closure_convexHull_subset_closure`) this gives Straszewicz's theorem: every
extreme point of a compact convex set is a limit of exposed points.

## Main statements

* `TauCeti.mem_exposedPoints_of_isMaxOn_dist` — farthest points are exposed points;
* `TauCeti.subset_closure_convexHull_exposedPoints` — a compact set lies in the closed convex hull
  of its exposed points;
* `TauCeti.extremePoints_subset_closure_exposedPoints` — **Straszewicz's theorem**;
* `TauCeti.exposedPoints_nonempty_of_isBounded_inter` — a closed convex set with a bounded cap
  `{y | -1 ≤ ⟪e₀, y - x₀⟫}` has an exposed point.

## References

* S. Straszewicz, *Über exponierte Punkte abgeschlossener Punktmengen*, Fund. Math. 24 (1935),
  139–143.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 18.6.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Farthest points are exposed.** A point `ξ` of a set `A` at maximal distance from a point `x`
is an exposed point of `A`, exposed by the functional `⟪ξ - x, ·⟫`. -/
theorem mem_exposedPoints_of_isMaxOn_dist {A : Set E} {x ξ : E} (hξ : ξ ∈ A)
    (hmax : IsMaxOn (fun y => dist y x) A ξ) : ξ ∈ A.exposedPoints ℝ := by
  refine ⟨hξ, innerSL ℝ (ξ - x), fun y hy => ?_⟩
  -- `‖y - x‖² = ‖y - ξ‖² + 2 ⟪ξ - x, y - ξ⟫ + ‖ξ - x‖² ≤ ‖ξ - x‖²`.
  have h1 : ‖y - x‖ ^ 2 ≤ ‖ξ - x‖ ^ 2 := by
    have h := isMaxOn_iff.1 hmax y hy
    simp only [dist_eq_norm] at h
    gcongr
  rw [show y - x = (y - ξ) + (ξ - x) by abel, norm_add_sq_real, real_inner_comm] at h1
  have hlin : innerSL ℝ (ξ - x) y - innerSL ℝ (ξ - x) ξ = ⟪ξ - x, y - ξ⟫ := by
    rw [innerSL_apply_apply, innerSL_apply_apply, inner_sub_right]
  refine ⟨by nlinarith [sq_nonneg ‖y - ξ‖], fun hle => ?_⟩
  have h0 : ‖y - ξ‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h0 (sq_nonneg _))))

variable [CompleteSpace E]

/-- **A compact set lies in the closed convex hull of its exposed points.** In a real Hilbert
space, separate a point `x` of a compact set `K` from the closed convex hull of the exposed points
by a functional `⟪v, ·⟫`; a farthest point of `K` from `x - t v`, for `t` large, is exposed and
nearly maximizes `⟪v, ·⟫` on `K`, which contradicts the separation. -/
theorem subset_closure_convexHull_exposedPoints {K : Set E} (hK : IsCompact K) :
    K ⊆ closure (convexHull ℝ (K.exposedPoints ℝ)) := by
  intro x hx
  by_contra hxC
  obtain ⟨f, s, hfs, hsx⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (K.exposedPoints ℝ)).closure isClosed_closure hxC
  set v := (InnerProductSpace.toDual ℝ E).symm f
  have hv (y : E) : f y = ⟪v, y⟫ := InnerProductSpace.toDual_symm_apply.symm
  obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall x
  -- The centre `c = x - t v` with `t (f x - s) = D² + 1`.
  set t := (D ^ 2 + 1) / (f x - s)
  have hts : t * (f x - s) = D ^ 2 + 1 := div_mul_cancel₀ _ (sub_pos.2 hsx).ne'
  set c := x - t • v
  obtain ⟨ξ, hξK, hξmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
    (continuous_id.dist (continuous_const (y := c))).continuousOn
  have hfξ : f ξ < s :=
    hfs ξ (subset_closure (subset_convexHull ℝ _ (mem_exposedPoints_of_isMaxOn_dist hξK hξmax)))
  -- `‖x - c‖ ≤ ‖ξ - c‖` expands to `0 ≤ ‖ξ - x‖² + 2 t (f ξ - f x)`.
  have h1 : ‖x - c‖ ^ 2 ≤ ‖ξ - c‖ ^ 2 := by
    have h := isMaxOn_iff.1 hξmax x hx
    simp only [dist_eq_norm, id] at h
    gcongr
  rw [show ξ - c = (ξ - x) + t • v by simp only [c]; abel, show x - c = t • v by simp [c],
    norm_add_sq_real, inner_smul_right, real_inner_comm, ← hv, map_sub] at h1
  have hξD : ‖ξ - x‖ ≤ D := by simpa [dist_eq_norm] using hD hξK
  have hD2 : ‖ξ - x‖ ^ 2 ≤ D ^ 2 := by gcongr
  nlinarith

/-- **Straszewicz's theorem.** In a real Hilbert space, every extreme point of a compact convex set
is a limit of exposed points. -/
theorem extremePoints_subset_closure_exposedPoints {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) : K.extremePoints ℝ ⊆ closure (K.exposedPoints ℝ) := by
  have heq : closure (convexHull ℝ (K.exposedPoints ℝ)) = K :=
    (closure_minimal (convexHull_min exposedPoints_subset hKc) hK.isClosed).antisymm
      (subset_closure_convexHull_exposedPoints hK)
  have h := extremePoints_closure_convexHull_subset_closure (F := K.exposedPoints ℝ)
    (by rw [heq]; exact hK)
  rwa [heq] at h

omit [CompleteSpace E] in
/-- **A closed convex set with a bounded cap has an exposed point.** Let `Γ` be a closed convex set
in a proper (for instance finite-dimensional) real inner product space, `x₀ ∈ Γ`, and let the cap
`{y ∈ Γ | -1 ≤ ⟪e₀, y - x₀⟫}` be bounded. Then `Γ` has an exposed point: the point of the cap
farthest from `x₀ - L e₀`, for `L` large, lies above the level `-1/2`, so every point of `Γ` can be
pulled into the cap along the segment from it, and is then no farther. -/
theorem exposedPoints_nonempty_of_isBounded_inter [ProperSpace E] {Γ : Set E}
    (hΓc : Convex ℝ Γ) (hΓcl : IsClosed Γ) {x₀ e₀ : E} (hx₀ : x₀ ∈ Γ)
    (hcap : Bornology.IsBounded (Γ ∩ {y | -1 ≤ ⟪e₀, y - x₀⟫})) :
    (Γ.exposedPoints ℝ).Nonempty := by
  set K := Γ ∩ {y | -1 ≤ ⟪e₀, y - x₀⟫}
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (hΓcl.inter (isClosed_le continuous_const (by fun_prop))) hcap
  have hx₀K : x₀ ∈ K := ⟨hx₀, by simp⟩
  obtain ⟨R₀, hR₀⟩ := hcap.subset_closedBall x₀
  set c := x₀ - (R₀ ^ 2 + 1) • e₀ with hc_def
  obtain ⟨ξ, hξK, hξmax⟩ := hKc.exists_isMaxOn ⟨x₀, hx₀K⟩
    (continuous_id.dist (continuous_const (y := c))).continuousOn
  have hmax (y : E) (hy : y ∈ K) : ‖y - c‖ ^ 2 ≤ ‖ξ - c‖ ^ 2 := by
    have h := isMaxOn_iff.1 hξmax y hy
    simp only [dist_eq_norm, id] at h
    gcongr
  -- `ξ` lies above the level `-1/2`.
  have hξlev : -1 / 2 ≤ ⟪e₀, ξ - x₀⟫ := by
    have h := hmax x₀ hx₀K
    rw [show ξ - c = (ξ - x₀) + (x₀ - c) by abel, norm_add_sq_real, hc_def, sub_sub_cancel,
      real_inner_smul_right, real_inner_comm] at h
    have hξR : ‖ξ - x₀‖ ≤ R₀ := by simpa [dist_eq_norm] using hR₀ hξK
    by_contra hlt
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hlt) (by positivity : (0 : ℝ) < R₀ ^ 2 + 1),
      pow_le_pow_left₀ (norm_nonneg _) hξR 2]
  refine ⟨ξ, hξK.1, innerSL ℝ (ξ - c), fun x hx => ?_⟩
  rcases eq_or_ne x ξ with rfl | hxξ
  · exact ⟨le_rfl, fun _ => rfl⟩
  -- Pull `x` into the cap along `[ξ, x]`: `y = ξ + s (x - ξ)` with `s |⟪e₀, x - ξ⟫| ≤ 1/2`.
  set s := 1 / (2 * (|⟪e₀, x - ξ⟫| + 1))
  have hs0 : 0 < s := by positivity
  have hs : s * |⟪e₀, x - ξ⟫| ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith [abs_nonneg ⟪e₀, x - ξ⟫]
  have hs1 : s ≤ 1 := by rw [div_le_one (by positivity)]; linarith [abs_nonneg ⟪e₀, x - ξ⟫]
  have hyK : ξ + s • (x - ξ) ∈ K := by
    refine ⟨hΓc.add_smul_sub_mem hξK.1 hx ⟨hs0.le, hs1⟩, ?_⟩
    change -1 ≤ ⟪e₀, ξ + s • (x - ξ) - x₀⟫
    rw [show ξ + s • (x - ξ) - x₀ = (ξ - x₀) + s • (x - ξ) by abel, inner_add_right,
      real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left (neg_abs_le ⟪e₀, x - ξ⟫) hs0.le]
  -- Farthest point: `s² ‖x - ξ‖² + 2 s ⟪ξ - c, x - ξ⟫ ≤ 0`.
  have h := hmax _ hyK
  rw [show ξ + s • (x - ξ) - c = s • (x - ξ) + (ξ - c) by abel, norm_add_sq_real, norm_smul,
    real_inner_smul_left, Real.norm_of_nonneg hs0.le, real_inner_comm] at h
  have h3 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxξ)) 2
  have hlt : ⟪ξ - c, x - ξ⟫ < 0 := by nlinarith [mul_pos (pow_pos hs0 2) h3]
  rw [innerSL_apply_apply, innerSL_apply_apply]
  rw [inner_sub_right] at hlt
  exact ⟨by linarith, fun hle => absurd hle (by linarith)⟩

end TauCeti
