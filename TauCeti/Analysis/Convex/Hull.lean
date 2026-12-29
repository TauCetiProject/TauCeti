/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Dilates of convex hulls, and convex hulls equal to the whole space

A combination of points of `s` with nonnegative weights of total `c` lies in the dilate
`c • convexHull 𝕜 s`.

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

## Main results

* `Finset.sum_smul_mem_smul_convexHull`: a nonnegative combination of points of `s` lies in the
  dilate of the convex hull of `s` by the total weight.
* `TauCeti.convexHull_range_intCast`: the convex hull of the integers is the whole field.
* `TauCeti.convexHull_eq_univ_iff`: in a nontrivial finite-dimensional real normed space, the
  convex hull of `A` is the whole space exactly when no nonzero continuous linear functional is
  bounded above on `A`.
-/

public section

open Set Metric
open scoped Pointwise

/-- A combination of points of a nonempty set `s` with nonnegative weights lies in the dilate of the
convex hull of `s` by the total weight. Points of weight zero need not lie in `s`. -/
theorem Finset.sum_smul_mem_smul_convexHull {ι 𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {t : Finset ι} {x : ι → 𝕜} {z : ι → E}
    {s : Set E} (hs : s.Nonempty) (hx : ∀ i ∈ t, 0 ≤ x i) (hxs : ∀ i ∈ t, x i ≠ 0 → z i ∈ s) :
    ∑ i ∈ t, x i • z i ∈ (∑ i ∈ t, x i) • convexHull 𝕜 s := by
  classical
  obtain h | h := (Finset.sum_nonneg hx).eq_or_lt'
  · rw [h, zero_smul_set (convexHull_nonempty_iff.2 hs), Set.mem_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [(Finset.sum_eq_zero_iff_of_nonneg hx).1 h i hi, zero_smul]
  · refine ⟨t.centerMass x z, ?_, ?_⟩
    · rw [← Finset.centerMass_filter_ne_zero]
      refine Finset.centerMass_mem_convexHull _ (fun i hi ↦ hx i (Finset.mem_filter.1 hi).1) ?_
        fun i hi ↦ hxs i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
      rwa [Finset.sum_filter_ne_zero]
    · simp only [Finset.centerMass, smul_inv_smul₀ h.ne']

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

end TauCeti
