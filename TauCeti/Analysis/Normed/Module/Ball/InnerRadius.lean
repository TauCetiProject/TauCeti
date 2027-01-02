/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The inner radius of a map on a sphere

For a map `k` and `a : ℝ`, `innerRadius k a` is the distance (`Metric.infDist`) from the origin to
the image under `k` of `a • sphere 0 1`, that is, the infimum of `‖k (a • u)‖` over the unit vectors
`u`. For a nontrivial source and `a ≥ 0` this is the distance from the origin to the image of the
sphere of radius `a`. When `k` is a map between spaces of the same finite dimension, the source
nontrivial, injective and continuous on the closed ball of radius `a ≥ 0`, and fixes `0`, it is the
radius of the largest centred closed ball inside the image of that ball
(`TauCeti.closedBall_subset_image_iff_le_innerRadius`).

## Main definitions

* `TauCeti.innerRadius`: the distance from the origin to the image of `a • sphere 0 1`.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised to maps between real normed spaces.
-/

public section

noncomputable section

open Set Metric
open scoped Pointwise

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  {k : E → F} {a : ℝ}

/-- The distance from the origin to the image under `k` of the sphere `a • sphere 0 1`. For
nontrivial `E` and `a ≥ 0` this is the infimum of `‖k x‖` over `‖x‖ = a`; for `E = 0` it is `0`. -/
def innerRadius (k : E → F) (a : ℝ) : ℝ :=
  infDist 0 (k '' (a • sphere (0 : E) 1))

theorem innerRadius_def (k : E → F) (a : ℝ) :
    innerRadius k a = infDist 0 (k '' (a • sphere (0 : E) 1)) := (rfl)

/-- The inner radius is the infimum of `‖k (a • u)‖` over the unit vectors `u`. -/
theorem innerRadius_eq_sInf (k : E → F) (a : ℝ) :
    innerRadius k a = sInf ((fun u => ‖k (a • u)‖) '' sphere (0 : E) 1) := by
  rw [innerRadius_def, infDist_eq_iInf, ← sInf_image', ← image_smul, image_image, image_image]
  simp only [dist_zero_left]

private theorem smul_sphere_zero_one [Nontrivial E] {a : ℝ} (ha : 0 ≤ a) :
    a • sphere (0 : E) 1 = sphere 0 a := by
  rw [smul_sphere a (0 : E) zero_le_one, smul_zero, Real.norm_of_nonneg ha, mul_one]

/-- On a trivial space every inner radius is `0`. -/
@[simp]
theorem innerRadius_of_subsingleton [Subsingleton E] (k : E → F) (a : ℝ) : innerRadius k a = 0 := by
  rw [innerRadius_def, sphere_eq_empty_of_subsingleton one_ne_zero, smul_set_empty, image_empty,
    infDist_empty]

/-- The inner radius is nonnegative. -/
theorem innerRadius_nonneg (k : E → F) (a : ℝ) : 0 ≤ innerRadius k a :=
  infDist_nonneg

/-- The inner radius bounds from below the norms of the values on the sphere. -/
theorem innerRadius_le {x : E} (hx : ‖x‖ = a) : innerRadius k a ≤ ‖k x‖ := by
  have ha : 0 ≤ a := hx ▸ norm_nonneg x
  cases subsingleton_or_nontrivial E
  · rw [innerRadius_of_subsingleton]
    exact norm_nonneg _
  have h : x ∈ a • sphere (0 : E) 1 := by
    rw [smul_sphere_zero_one ha]
    exact mem_sphere_zero_iff_norm.mpr hx
  exact (infDist_le_dist_of_mem (mem_image_of_mem k h)).trans_eq (dist_zero_left _)

/-- The inner radius at radius `0` of a map fixing `0` is `0`. -/
@[simp]
theorem innerRadius_zero (h0 : k 0 = 0) : innerRadius k 0 = 0 :=
  le_antisymm (by simpa [h0] using innerRadius_le (k := k) (x := (0 : E)) norm_zero)
    (innerRadius_nonneg _ _)

/-- On a nontrivial space and for `a ≥ 0`, the inner radius is the greatest lower bound of the norms
of the values on the sphere. -/
theorem le_innerRadius_iff [Nontrivial E] (ha : 0 ≤ a) {r : ℝ} :
    r ≤ innerRadius k a ↔ ∀ x : E, ‖x‖ = a → r ≤ ‖k x‖ := by
  rw [innerRadius_def, smul_sphere_zero_one ha,
    le_infDist ((NormedSpace.sphere_nonempty.mpr ha).image k), forall_mem_image]
  simp only [mem_sphere_zero_iff_norm, dist_zero_left]

/-- On a nontrivial space, if the image under `k` of the sphere of radius `a ≥ 0` is compact, then
`k` attains its inner radius on that sphere. -/
theorem exists_innerRadius_eq [Nontrivial E] (ha : 0 ≤ a) (hk : IsCompact (k '' sphere 0 a)) :
    ∃ x : E, ‖x‖ = a ∧ ‖k x‖ = innerRadius k a := by
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
    hk.exists_infDist_eq_dist ((NormedSpace.sphere_nonempty.mpr ha).image k) 0
  refine ⟨x, mem_sphere_zero_iff_norm.mp hx, ?_⟩
  rw [innerRadius_def, smul_sphere_zero_one ha, h, dist_zero_left]

/-- On a nontrivial space the inner radius is positive if the image of the sphere of radius `a ≥ 0`
is closed and `k` does not vanish on that sphere. -/
theorem innerRadius_pos [Nontrivial E] (ha : 0 ≤ a) (hk : IsClosed (k '' sphere 0 a))
    (h0 : ∀ x ∈ sphere (0 : E) a, k x ≠ 0) : 0 < innerRadius k a := by
  rw [innerRadius_def, smul_sphere_zero_one ha,
    ← hk.notMem_iff_infDist_pos ((NormedSpace.sphere_nonempty.mpr ha).image k)]
  rintro ⟨x, hx, hkx⟩
  exact h0 x hx hkx

/-- On a nontrivial space, let the image under `k` of the sphere of radius `a` be closed and let `k`
be injective on the closed ball of that radius. If `k` takes the value `0` on the open ball, its
inner radius is positive. -/
theorem innerRadius_pos_of_injOn [Nontrivial E] (hk : IsClosed (k '' sphere 0 a))
    (hi : InjOn k (closedBall 0 a)) (h0 : (0 : F) ∈ k '' ball 0 a) : 0 < innerRadius k a := by
  obtain ⟨z, hz, hkz⟩ := h0
  have ha : 0 ≤ a := (norm_nonneg z).trans (mem_ball_zero_iff.mp hz).le
  refine innerRadius_pos ha hk fun x hx hkx => ?_
  have : x = z :=
    hi (sphere_subset_closedBall hx) (ball_subset_closedBall hz) (hkx.trans hkz.symm)
  rw [this, mem_sphere_zero_iff_norm] at hx
  exact (mem_ball_zero_iff.mp hz).ne hx

end TauCeti

/-- On a proper space the inner radius depends continuously on a parameter, if the radius `a p` is a
continuous nonnegative function and the maps are jointly continuous on the spheres of these
radii. -/
theorem Continuous.innerRadius {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [TopologicalSpace P] {k : P → E → F} {a : P → ℝ}
    (ha : Continuous a) (ha0 : ∀ p, 0 ≤ a p)
    (hk : ContinuousOn (fun w : P × E => k w.1 w.2) {w | ‖w.2‖ = a w.1}) :
    Continuous fun p => TauCeti.innerRadius (k p) (a p) := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have e : (fun p => TauCeti.innerRadius (k p) (a p)) = fun p =>
      sInf ((fun u : sphere (0 : E) 1 => ‖k p (a p • u.val)‖) '' univ) := by
    funext p
    rw [image_univ, TauCeti.innerRadius_eq_sInf]
    exact congrArg sInf (image_eq_range _ _)
  rw [e]
  refine isCompact_univ.continuous_sInf
    (f := fun p (u : sphere (0 : E) 1) => ‖k p (a p • u.val)‖) ?_
  have hm : Continuous fun w : P × sphere (0 : E) 1 => (w.1, a w.1 • w.2.val) :=
    continuous_fst.prodMk ((ha.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd))
  refine (hk.comp_continuous hm fun w => ?_).norm
  rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (ha0 _),
    mem_sphere_zero_iff_norm.mp w.2.property, mul_one]
