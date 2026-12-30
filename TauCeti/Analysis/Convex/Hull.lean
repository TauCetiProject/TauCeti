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
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Convex hulls of subsets, integers and natural numbers, whole spaces and perturbations

If `s ⊆ A`, then the points of `A` in the convex hull of `s` have the same convex hull as `s`. For
example, a lattice polytope is the convex hull of its lattice points.

The convex hull of the integers in an archimedean linearly ordered field is the whole field:
every scalar `y` lies on the segment between an integer below `y` and an integer above it.
Likewise the convex hull of the natural numbers is the ray of nonnegative elements: every `y ≥ 0`
lies on the segment between `0` and a natural number above it. Taken in each coordinate, this shows
that the exponents of all monomials in finitely many variables have the nonnegative orthant as
convex hull, which is the Newton polyhedron of the unit ideal of a polynomial ring.

In a nontrivial finite-dimensional real normed space, the convex hull of a set `A` is the whole
space exactly when every nonzero continuous linear functional is unbounded above on `A`. One
direction holds since a closed half-space `{f ≤ c}` containing `A` contains its hull. For the
other, by compactness of the unit sphere of the dual, finitely many points of `A` already leave
no unit functional bounded above on them by its value at a given point `x`; then `x` lies in the
convex hull of these finitely many points, since otherwise a functional strictly separates it from
that compact hull. This is the criterion by which the points of a random point process are shown
to have the whole space as convex hull, as Voronoi tessellations require.

In a real seminormed space, if `convexHull ℝ s` contains the closed ball of radius `r + ε`
about `x` and every point of `s` lies within `ε` of a point of `t`, then the closed convex hull of
`t` contains the closed ball of radius `r` about `x`.

## Main results

* `TauCeti.convexHull_inter_convexHull_of_subset`: if `s ⊆ A`, the convex hull of the points of `A`
  in the convex hull of `s` is the convex hull of `s`.
* `TauCeti.convexHull_range_intCast`: the convex hull of the integers is the whole field.
* `TauCeti.convexHull_range_natCast`: the convex hull of the natural numbers is the set of
  nonnegative elements.
* `TauCeti.convexHull_eq_univ_iff`: in a nontrivial finite-dimensional real normed space, the
  convex hull of `A` is the whole space exactly when no nonzero continuous linear functional is
  bounded above on `A`.
* `TauCeti.closedBall_subset_closure_convexHull_of_forall_exists_dist_le`: moving the
  generators by at most `ε` leaves the ball of radius `r` in the closed convex hull if the
  original convex hull contained the concentric ball of radius `r + ε`.
-/

public section

open Set Metric

namespace TauCeti

/-- If `s ⊆ A`, then the convex hull of the points of `A` in the convex hull of `s` is the convex
hull of `s`. -/
theorem convexHull_inter_convexHull_of_subset {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {s A : Set E} (h : s ⊆ A) :
    convexHull 𝕜 (A ∩ convexHull 𝕜 s) = convexHull 𝕜 s :=
  (convexHull_min inter_subset_right (convex_convexHull 𝕜 s)).antisymm <|
    convexHull_mono (subset_inter h (subset_convexHull 𝕜 s))

/-- In an archimedean linearly ordered field, for instance `ℝ`, the convex hull of the integers is
the whole field. -/
@[simp]
theorem convexHull_range_intCast {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Archimedean 𝕜] : convexHull 𝕜 (range ((↑) : ℤ → 𝕜)) = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  -- `y` lies on the segment between integers `m < y` and `n > y`
  obtain ⟨m, hm⟩ := exists_int_lt y
  obtain ⟨n, hn⟩ := exists_int_gt y
  refine segment_subset_convexHull (mem_range_self m) (mem_range_self n) ?_
  rw [segment_eq_Icc (hm.trans hn).le]
  exact ⟨hm.le, hn.le⟩

/-- In an archimedean linearly ordered field, for instance `ℝ`, the convex hull of the natural
numbers is the set of nonnegative elements. -/
@[simp]
theorem convexHull_range_natCast {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Archimedean 𝕜] : convexHull 𝕜 (range ((↑) : ℕ → 𝕜)) = Ici 0 := by
  refine (convexHull_min (range_subset_iff.2 fun n ↦ n.cast_nonneg) (convex_Ici 0)).antisymm
    fun y hy ↦ ?_
  -- `y` lies on the segment between `0` and a natural number `n ≥ y`
  obtain ⟨n, hn⟩ := exists_nat_ge y
  refine segment_subset_convexHull (mem_range.2 ⟨0, Nat.cast_zero⟩) (mem_range_self n) ?_
  rw [segment_eq_Icc n.cast_nonneg]
  exact ⟨hy, hn⟩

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
  -- A functional `φ` separates `y` from the closed convex hull of `t`.
  obtain ⟨φ, u, hφy, hφt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ t).closure isClosed_closure hyt
  -- The half-space `{φ > u - ‖φ‖ * ε}` contains `s`, hence the ball of radius `r + ε`.
  have hsub : s ⊆ {z | u - ‖φ‖ * ε < φ z} := fun a ha ↦ by
    obtain ⟨b, hb, hba⟩ := hst a ha
    have h1 := hφt b (subset_closure (subset_convexHull ℝ t hb))
    have h2 : φ b - φ a ≤ ‖φ‖ * ε :=
      (Real.sub_le_dist _ _).trans (φ.lipschitzWith.dist_le_mul_of_le hba)
    simp only [mem_ofPred_eq]
    linarith
  have hball : ∀ z ∈ closedBall y ε, RCLike.re ((-φ) z) ≤ ‖φ‖ * ε - u := by
    intro z hz
    have hz' : z ∈ closedBall x (r + ε) :=
      Metric.closedBall_subset_closedBall' (by rw [mem_closedBall] at hy; linarith) hz
    have h : u - ‖φ‖ * ε < φ z :=
      convexHull_min hsub (convex_halfSpace_gt φ.isLinear _) (hs hz')
    simp only [RCLike.re_to_real, neg_apply]
    linarith
  have h := (StrongDual.re_apply_add_mul_norm_le_iff (f := -φ) hε).2 hball
  simp only [norm_neg, RCLike.re_to_real, neg_apply] at h
  linarith

end TauCeti
