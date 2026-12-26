/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Convex hulls equal to the whole space, and perturbed convex hulls

The convex hull of the integers in an archimedean linearly ordered field is the whole field:
every scalar `y` lies on the segment between an integer below `y` and an integer above it.

In a nontrivial finite-dimensional real normed space, the convex hull of a set `A` is the whole
space exactly when every nonzero continuous linear functional is unbounded above on `A`. One
direction holds since a closed half-space `{f ≤ c}` containing `A` contains its hull. For the
other, by compactness of the unit sphere of the dual, finitely many points of `A` already leave
no unit functional bounded above on them by its value at a given point `x`; then `x` lies in the
convex hull of these finitely many points, since otherwise a functional strictly separates it from
that compact hull. This is the criterion by which the points of a random point process are shown
to have the whole space as convex hull, as Voronoi tessellations require.

A convex hull containing a ball keeps containing a smaller ball when its generators move a
little: in a real seminormed space, if `convexHull ℝ s` contains the closed ball of radius `r + ε`
about `x` and every point of `s` lies within `ε` of a point of `t`, then the closed convex hull of
`t` contains the closed ball of radius `r` about `x`.

## Main results

* `TauCeti.convexHull_range_intCast`: the convex hull of the integers is the whole field.
* `TauCeti.convexHull_eq_univ_iff`: in a nontrivial finite-dimensional real normed space, the
  convex hull of `A` is the whole space exactly when no nonzero continuous linear functional is
  bounded above on `A`.
* `TauCeti.closedBall_subset_closure_convexHull_of_forall_exists_dist_le`: moving the
  generators of a convex hull by at most `ε` shrinks a closed ball inside it by at most `ε`.
-/

public section

open Set Metric

namespace TauCeti

/-- In an archimedean linearly ordered field, for instance `ℝ`, the convex hull of the integers is
the whole field. -/
theorem convexHull_range_intCast {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Archimedean 𝕜] : convexHull 𝕜 (range ((↑) : ℤ → 𝕜)) = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  -- `y` lies on the segment between integers `m < y` and `n > y`
  obtain ⟨m, hm⟩ := exists_int_lt y
  obtain ⟨n, hn⟩ := exists_int_gt y
  refine segment_subset_convexHull (mem_range_self m) (mem_range_self n) ?_
  rw [segment_eq_Icc (hm.trans hn).le]
  exact ⟨hm.le, hn.le⟩

/-- In a nontrivial finite-dimensional real normed space, the convex hull of a set `A` is the whole
space exactly when every nonzero continuous linear functional is unbounded above on `A`. -/
theorem convexHull_eq_univ_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {A : Set E} :
    convexHull ℝ A = univ ↔ ∀ f : StrongDual ℝ E, f ≠ 0 → ∀ c : ℝ, ∃ a ∈ A, c < f a := by
  refine ⟨fun h f hf c ↦ ?_, fun h ↦ eq_univ_of_forall fun x ↦ ?_⟩
  · -- A half-space `{f ≤ c}` containing `A` contains its hull, but `f` takes the value `c + 1`.
    by_contra! hA
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hf
    have hle : f (((c + 1) / f v) • v) ≤ c :=
      convexHull_min (t := {y | f y ≤ c}) (fun a ha ↦ hA a ha) (convex_halfSpace_le f.isLinear c)
        (h ▸ mem_univ (((c + 1) / f v) • v))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv] at hle
    linarith
  · -- By compactness of the unit sphere of the dual, finitely many points of `A` already leave
    -- no unit functional bounded above on them by its value at `x`.
    obtain ⟨t, ht⟩ := (isCompact_sphere (0 : StrongDual ℝ E) 1).elim_finite_subfamily_closed
      (fun a : A ↦ {f : StrongDual ℝ E | f a ≤ f x})
      (fun a ↦ isClosed_le (continuous_eval_const _) (continuous_eval_const _)) <| by
        refine Set.disjoint_left.2 fun f hf hfA ↦ ?_
        obtain ⟨a, ha, hlt⟩ := h f (ne_zero_of_mem_sphere one_ne_zero ⟨f, hf⟩) (f x)
        exact (mem_iInter.1 hfA ⟨a, ha⟩).not_gt hlt
    -- The point `x` lies in the hull of these finitely many points, since otherwise a functional
    -- `g` strictly separates it from that compact hull, and `-g / ‖g‖` is such a unit functional.
    refine convexHull_mono (Subtype.coe_image_subset A (t : Set A)) ?_
    by_contra hx
    obtain ⟨g, u, hgx, hg⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((t.finite_toSet.image _).isCompact_convexHull (𝕜 := ℝ)).isClosed hx
    have hgt (a : A) (ha : a ∈ t) : g x < g a :=
      hgx.trans (hg a (subset_convexHull ℝ _ (mem_image_of_mem _ ha)))
    obtain ⟨f, hf, hft⟩ : ∃ f ∈ sphere (0 : StrongDual ℝ E) 1, ∀ a ∈ t, f a ≤ f x := by
      rcases eq_or_ne g 0 with rfl | hg0
      · obtain ⟨f, hf⟩ := (NormedSpace.sphere_nonempty (E := StrongDual ℝ E) (x := 0)).2
          zero_le_one
        exact ⟨f, hf, fun a ha ↦ by simpa using hgt a ha⟩
      · refine ⟨-‖g‖⁻¹ • g, ?_, fun a ha ↦ ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_neg, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hg0)]
        · simpa using mul_le_mul_of_nonneg_left (hgt a ha).le (inv_nonneg.2 (norm_nonneg g))
    exact Set.disjoint_left.1 ht hf (mem_iInter₂.2 hft)

/-- If every point of `s` lies within `ε ≥ 0` of a point of `t` and the convex hull of `s`
contains the closed ball of radius `r + ε` about `x`, then the closed convex hull of `t` contains
the closed ball of radius `r` about `x`. -/
theorem closedBall_subset_closure_convexHull_of_forall_exists_dist_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s t : Set E} {x : E} {r ε : ℝ} (hε : 0 ≤ ε)
    (hs : closedBall x (r + ε) ⊆ convexHull ℝ s) (hst : ∀ a ∈ s, ∃ b ∈ t, dist b a ≤ ε) :
    closedBall x r ⊆ closure (convexHull ℝ t) := by
  intro y hy
  by_contra hyt
  -- A functional `φ` separates `y` from the closed convex hull of `t`; it nearly attains its
  -- norm at some `v` of norm at most one.
  obtain ⟨φ, u, hφy, hφt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ t).closure isClosed_closure hyt
  set δ := (u - φ y) / (ε + 1) with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hφy) (by linarith)
  have hδε : (ε + 1) * δ = u - φ y := by rw [hδ]; field_simp
  obtain ⟨v, hv, hφv⟩ : ∃ v : E, ‖v‖ ≤ 1 ∧ ‖φ‖ - δ < φ v := by
    rcases lt_or_ge (‖φ‖ - δ) 0 with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    obtain ⟨w, hw⟩ := φ.exists_mul_lt_of_lt_opNorm h (by linarith)
    have hw0 : 0 < ‖w‖ := (norm_nonneg w).lt_of_ne fun h0 ↦ by
      have := φ.le_opNorm w
      rw [← h0, mul_zero] at this hw
      linarith
    have hφw : ‖φ‖ - δ < |φ (‖w‖⁻¹ • w)| := by
      rwa [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, ← Real.norm_eq_abs,
        lt_inv_mul_iff₀ hw0, mul_comm]
    have hv : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
    rcases le_or_gt 0 (φ (‖w‖⁻¹ • w)) with h | h
    · exact ⟨_, hv.le, by rwa [abs_of_nonneg h] at hφw⟩
    · exact ⟨-(‖w‖⁻¹ • w), by rw [norm_neg, hv], by rw [abs_of_neg h] at hφw; simpa using hφw⟩
  -- The half-space `{φ > u - ‖φ‖ * ε}` contains `s`, hence the ball of radius `r + ε`.
  have hsub : s ⊆ {z | u - ‖φ‖ * ε < φ z} := fun a ha ↦ by
    obtain ⟨b, hb, hba⟩ := hst a ha
    have h1 := hφt b (subset_closure (subset_convexHull ℝ t hb))
    have h2 : φ b - φ a ≤ ‖φ‖ * ε := by
      rw [← map_sub]
      refine (le_abs_self _).trans ((φ.le_opNorm _).trans ?_)
      gcongr
      rwa [← dist_eq_norm]
    simp only [mem_ofPred_eq]
    linarith
  have hz : y - ε • v ∈ closedBall x (r + ε) := by
    rw [mem_closedBall] at hy ⊢
    calc dist (y - ε • v) x ≤ dist (y - ε • v) y + dist y x := dist_triangle _ _ _
      _ ≤ ε + r := by
        gcongr
        rw [dist_self_sub_left, norm_smul, Real.norm_of_nonneg hε]
        exact mul_le_of_le_one_right hε hv
      _ = r + ε := add_comm _ _
  have h := convexHull_min hsub (convex_halfSpace_gt φ.isLinear _) (hs hz)
  simp only [mem_ofPred_eq, map_sub, map_smul, smul_eq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left hφv.le hε]

end TauCeti
