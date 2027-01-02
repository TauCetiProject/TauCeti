/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Basic

/-!
# The inner radius of a map on a sphere

For a map `k` and `a : ℝ`, `innerRadius k a` is the infimum of `‖k (a • u)‖` over the unit vectors
`u`. For a nontrivial source and `a ≥ 0` this is the distance from the origin to the image of the
sphere of radius `a`. When `k` is a map between spaces of the same finite dimension, the source
nontrivial, injective and continuous on the closed ball of radius `a ≥ 0`, and fixes `0`, it is the
radius of the largest centred closed ball inside the image of that ball
(`TauCeti.closedBall_subset_image_iff_le_innerRadius`).

## Main definitions

* `TauCeti.innerRadius`: the infimum of `‖k (a • u)‖` over the unit vectors `u`.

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

/-- The infimum of `‖k (a • u)‖` over the unit sphere. For nontrivial `E` and `a ≥ 0` this is the
infimum of `‖k x‖` over `‖x‖ = a`; for `E = 0` it is `0`. -/
def innerRadius (k : E → F) (a : ℝ) : ℝ :=
  sInf ((fun u => ‖k (a • u)‖) '' sphere (0 : E) 1)

theorem innerRadius_def (k : E → F) (a : ℝ) :
    innerRadius k a = sInf ((fun u => ‖k (a • u)‖) '' sphere (0 : E) 1) := (rfl)

/-- On a trivial space every inner radius is `0`. -/
@[simp]
theorem innerRadius_of_subsingleton [Subsingleton E] (k : E → F) (a : ℝ) : innerRadius k a = 0 := by
  rw [innerRadius_def, sphere_eq_empty_of_subsingleton one_ne_zero, image_empty, Real.sInf_empty]

/-- The inner radius is nonnegative. -/
theorem innerRadius_nonneg (k : E → F) (a : ℝ) : 0 ≤ innerRadius k a :=
  Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _)

/-- The inner radius bounds from below the norms of the values on the sphere. -/
theorem innerRadius_le {x : E} (hx : ‖x‖ = a) : innerRadius k a ≤ ‖k x‖ := by
  have ha : 0 ≤ a := hx ▸ norm_nonneg x
  cases subsingleton_or_nontrivial E
  · rw [innerRadius_of_subsingleton]
    exact norm_nonneg _
  have hbdd : BddBelow ((fun u => ‖k (a • u)‖) '' sphere (0 : E) 1) :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _⟩
  have h : x ∈ a • sphere (0 : E) 1 := by
    rw [smul_sphere a (0 : E) zero_le_one, smul_zero, Real.norm_of_nonneg ha, mul_one]
    exact mem_sphere_zero_iff_norm.mpr hx
  obtain ⟨u, hu, rfl⟩ := mem_smul_set.mp h
  exact csInf_le hbdd ⟨u, hu, rfl⟩

/-- The inner radius at radius `0` of a map fixing `0` is `0`. -/
@[simp]
theorem innerRadius_zero (h0 : k 0 = 0) : innerRadius k 0 = 0 := by
  cases subsingleton_or_nontrivial E
  · exact innerRadius_of_subsingleton k 0
  refine le_antisymm ?_ (innerRadius_nonneg _ _)
  simpa [h0] using innerRadius_le (k := k) (x := (0 : E)) norm_zero

/-- On a nontrivial space and for `a ≥ 0`, the inner radius is the greatest lower bound of the norms
of the values on the sphere. -/
theorem le_innerRadius_iff [Nontrivial E] (ha : 0 ≤ a) {r : ℝ} :
    r ≤ innerRadius k a ↔ ∀ x : E, ‖x‖ = a → r ≤ ‖k x‖ := by
  refine ⟨fun h x hx => h.trans (innerRadius_le hx), fun h => ?_⟩
  rw [innerRadius_def]
  refine le_csInf ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h _ (mem_sphere_zero_iff_norm.mp
    (by simpa using add_smul_mem_sphere_one (c := (0 : E)) ha hu))

/-- On a nontrivial proper space, a map continuous on the sphere of radius `a ≥ 0` attains its inner
radius there. -/
theorem exists_innerRadius_eq [Nontrivial E] [ProperSpace E] (ha : 0 ≤ a)
    (hk : ContinuousOn k (sphere 0 a)) : ∃ x : E, ‖x‖ = a ∧ ‖k x‖ = innerRadius k a := by
  have hm : MapsTo (fun u : E => a • u) (sphere 0 1) (sphere 0 a) := fun u hu => by
    simpa using add_smul_mem_sphere_one (c := (0 : E)) ha hu
  have hc : IsCompact ((fun u => ‖k (a • u)‖) '' sphere (0 : E) 1) :=
    (isCompact_sphere _ _).image_of_continuousOn
      (hk.comp (continuous_const_smul a).continuousOn hm).norm
  obtain ⟨u, hu, h⟩ := hc.sInf_mem ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _)
  exact ⟨a • u, mem_sphere_zero_iff_norm.mp (hm hu), h⟩

/-- On a nontrivial proper space the inner radius is positive if the map is continuous and does not
vanish on the sphere of radius `a ≥ 0`. -/
theorem innerRadius_pos [Nontrivial E] [ProperSpace E] (ha : 0 ≤ a)
    (hk : ContinuousOn k (sphere 0 a)) (h0 : ∀ x ∈ sphere (0 : E) a, k x ≠ 0) :
    0 < innerRadius k a := by
  obtain ⟨x, hx, h⟩ := exists_innerRadius_eq ha hk
  rw [← h, norm_pos_iff]
  exact h0 x (mem_sphere_zero_iff_norm.mpr hx)

/-- On a nontrivial proper space, a continuous injection of the closed ball of positive radius `a`
fixing `0` has positive inner radius. -/
theorem innerRadius_pos_of_injOn [Nontrivial E] [ProperSpace E] (ha : 0 < a)
    (hk : ContinuousOn k (closedBall 0 a)) (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) :
    0 < innerRadius k a := by
  refine innerRadius_pos ha.le (hk.mono sphere_subset_closedBall) fun x hx hkx => ?_
  have : x = 0 :=
    hi (sphere_subset_closedBall hx) (mem_closedBall_self ha.le) (hkx.trans h0.symm)
  rw [this, mem_sphere_zero_iff_norm, norm_zero] at hx
  exact ha.ne hx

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
    rw [image_univ, TauCeti.innerRadius_def]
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
