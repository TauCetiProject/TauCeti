/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Normed.Module.Ball.Radial.Extension
import TauCeti.Data.Set.InjOnUnion
import TauCeti.Order.Interval.Set.ProjIcc
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings

/-!
# Closed hemispheres of a unit sphere

For a unit vector `p` of a real inner product space `E`, the closed hemisphere
`{x ∈ S | 0 ≤ ⟪x, p⟫}` of the unit sphere `S` of `E` is homeomorphic to the closed unit ball of
the hyperplane `(ℝ ∙ p)ᗮ`. The homeomorphism removes the component of `x` along `p`; its inverse
lifts a point `y` of the ball to `y + √(1 - ‖y‖²) • p`.

The closed hemispheres around `p` and `-p` cover the sphere and meet in the equator, the unit
sphere of `(ℝ ∙ p)ᗮ`, included in `S` by `TauCeti.equatorInclusion (p : E)`. Closed hemispheres
are the discs out of which the sphere is built in the inductive computations of the homology
of the complement of an embedded sphere.

Conversely, a space covered by two closed discs which meet exactly along their boundary spheres is
a sphere, whatever the homeomorphism by which the boundary spheres are matched: the first disc is
sent onto the closed hemisphere around `p`, and the second onto the closed hemisphere around `-p`
after the radial extension of the matching homeomorphism (`Homeomorph.radialExtension`). This is
how a manifold built from two discs, such as one carrying a Morse function with exactly two
critical points, is recognized as a sphere.

When the equator is nonempty, every point of the unit sphere is `√(1 - t²) • u + t • p` for a
point `u` of the equator and a height `t ∈ [-1, 1]`, and this latitude parametrization is injective
off the poles `p` and `-p` (`TauCeti.latitude`). The equator is empty when `E` has dimension one,
and then the latitude map reaches no point.

More generally, for `-1 < c < 1` the closed cap `{x | c ≤ ⟪x, p⟫}` is a disc
(`TauCeti.sphericalCapHomeomorph`), by a homeomorphism adapted to the latitude parametrization: the
point at height `t` over `u` goes to `√((1 - t) / (1 - c)) • u`, so the meridian arcs of the cap
become the radii of the ball. Below the equator the orthogonal projection is not injective on the
cap, so this rescaling replaces it. Such caps are the compactified descending sets of the poles of
functions of the height on the sphere.

## Main definitions

* `TauCeti.hemisphereHomeomorph p`: the closed hemisphere around `p` is homeomorphic to the closed
  unit ball of `(ℝ ∙ p)ᗮ`.
* `TauCeti.equatorInclusion p`: for any vector `p` and radius `r`, the inclusion of the sphere
  of radius `r` in `(ℝ ∙ p)ᗮ` into the sphere of radius `r` in `E`.
* `TauCeti.latitude p u t`: the point `√(1 - t²) • u + t • p` of the unit sphere at height `t`
  over the point `u` of the equator, with `t` clamped to `[-1, 1]`.
* `TauCeti.latitudeHomeomorphComplPair p`: `TauCeti.latitude p` as a homeomorphism from
  `S((ℝ ∙ p)ᗮ) × (-1, 1)` onto the complement of `{p, -p}` in `S(E)`.
* `TauCeti.latitudeHomeomorphParallel p ht`: for `t ∈ (-1, 1)`, `TauCeti.latitude p · t` as a
  homeomorphism from `S((ℝ ∙ p)ᗮ)` onto the parallel `{z | ⟪z, p⟫ = t}` of `S(E)`.
* `TauCeti.sphericalCapHomeomorph p hc`: for `c ∈ (-1, 1)`, the closed cap `{x | c ≤ ⟪x, p⟫}` is
  homeomorphic to the closed unit ball of `(ℝ ∙ p)ᗮ`, by a homeomorphism carrying the meridian
  arcs of the cap onto the radii of the ball.

## Main results

* `TauCeti.coe_hemisphereHomeomorph_apply` and `TauCeti.coe_hemisphereHomeomorph_symm_apply`:
  the formulas for the homeomorphism and its inverse.
* `TauCeti.norm_hemisphereHomeomorph_apply_eq_one_iff`: the homeomorphism carries exactly the
  equator onto the boundary sphere of the ball.
* `TauCeti.frontier_setOf_inner_nonneg`: the equator is the frontier of each closed hemisphere.
* `TauCeti.range_equatorInclusion`: the equator is the intersection of the closed hemispheres
  around `p` and `-p`.
* `TauCeti.isometry_equatorInclusion`: the equator inclusion preserves distances.
* `TauCeti.nonempty_homeomorph_sphere_of_union_closedBall`: two closed discs glued along their
  boundary spheres form a sphere.
* `TauCeti.exists_homeomorph_sphere_of_union_closedBall_orthogonal`: the gluing homeomorphism
  identifies both discs with the standard closed hemispheres, preserving the first disc's
  coordinates.
* `TauCeti.exists_latitude_eq` and `TauCeti.eq_and_eq_of_latitude_eq`: the latitude map is
  surjective when the equator is nonempty, and injective off the poles.
* `TauCeti.sphericalCapHomeomorph_apply_of_eq_latitude`: `TauCeti.sphericalCapHomeomorph p hc`
  sends the point at height `t` of the meridian through `u` to `√((1 - t) / (1 - c)) • u`.
* `TauCeti.norm_sphericalCapHomeomorph_apply_eq_one_iff`,
  `TauCeti.norm_sphericalCapHomeomorph_apply_lt_one_iff`: it carries the boundary parallel onto
  the boundary sphere and the open cap onto the open ball.
* `TauCeti.closure_setOf_lt_inner`, `TauCeti.frontier_setOf_lt_inner`: the closure of an open cap
  is the closed cap, and its frontier is the boundary parallel.
* `TauCeti.coe_latitudeHomeomorphComplPair_apply`,
  `TauCeti.coe_fst_latitudeHomeomorphComplPair_symm_apply`, and
  `TauCeti.coe_snd_latitudeHomeomorphComplPair_symm_apply`: the formulas for
  `TauCeti.latitudeHomeomorphComplPair` and its inverse.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  proof of Theorem 4.1, for the gluing of two discs along their boundary spheres.
-/

public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*}

section Hemisphere

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)

/-- Removing from a point of the unit sphere its component along a unit vector `p` gives a vector
orthogonal to `p` of norm at most one. -/
private lemma sub_inner_smul_mem_closedBall (x : sphere (0 : E) 1) :
    (x : E) - ⟪(x : E), (p : E)⟫ • (p : E) ∈ (ℝ ∙ (p : E))ᗮ ∧
      ‖(x : E) - ⟪(x : E), (p : E)⟫ • (p : E)‖ ^ 2 = 1 - ⟪(x : E), (p : E)⟫ ^ 2 := by
  refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_, ?_⟩
  · simp [inner_sub_left, real_inner_smul_left]
  · simp [norm_sub_sq_real, real_inner_smul_right, norm_smul]
    ring

/-- A vector `y` orthogonal to `p`, lifted by `t` in the direction of `p`, lands on the unit
sphere when `‖y‖² + t² = 1`. -/
private lemma norm_add_smul_eq_one {y : E} (hy : y ∈ (ℝ ∙ (p : E))ᗮ) {t : ℝ}
    (h : ‖y‖ ^ 2 + t ^ 2 = 1) : ‖y + t • (p : E)‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  exact (norm_add_smul_sq (p : E) (norm_eq_of_mem_sphere p) ⟨y, hy⟩ t).trans h

/-- Lifting a point `y` of the closed unit ball of `(ℝ ∙ p)ᗮ` by `√(1 - ‖y‖²)` in the direction
of `p` lands on the unit sphere, with inner product `√(1 - ‖y‖²)` against `p`. -/
private lemma add_sqrt_smul_mem_sphere (y : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    ‖((y : (ℝ ∙ (p : E))ᗮ) : E) + √(1 - ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) • (p : E)‖ = 1 ∧
      ⟪((y : (ℝ ∙ (p : E))ᗮ) : E) + √(1 - ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) • (p : E), (p : E)⟫ =
        √(1 - ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) := by
  have hyp : ⟪((y : (ℝ ∙ (p : E))ᗮ) : E), (p : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (y : (ℝ ∙ (p : E))ᗮ).property
  have hy : ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 y.property)
  refine ⟨norm_add_smul_eq_one p (y : (ℝ ∙ (p : E))ᗮ).property ?_,
    by simp [inner_add_left, real_inner_smul_left, hyp]⟩
  rw [Submodule.norm_coe, Real.sq_sqrt (by linarith)]
  ring

/-- **The closed hemisphere around `p` is a disc.** For a point `p` of the unit sphere of a real
inner product space `E`, the closed hemisphere `{x | 0 ≤ ⟪x, p⟫}` of the unit sphere is
homeomorphic to the closed unit ball of the orthogonal complement `(ℝ ∙ p)ᗮ`. The homeomorphism
sends `x` to `x - ⟪x, p⟫ • p` (`TauCeti.coe_hemisphereHomeomorph_apply`), and its inverse sends `y`
to `y + √(1 - ‖y‖²) • p` (`TauCeti.coe_hemisphereHomeomorph_symm_apply`). -/
def hemisphereHomeomorph :
    {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (p : E)⟫} ≃ₜ closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1 where
  toFun x := ⟨⟨_, (sub_inner_smul_mem_closedBall p x).1⟩, mem_closedBall_zero_iff.2 <|
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
      simp only [← Submodule.norm_coe, (sub_inner_smul_mem_closedBall p x).2]
      linarith [sq_nonneg ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫]⟩
  invFun y := ⟨⟨_, mem_sphere_zero_iff_norm.2 (add_sqrt_smul_mem_sphere p y).1⟩,
    (add_sqrt_smul_mem_sphere p y).2.symm ▸ Real.sqrt_nonneg _⟩
  left_inv x := by
    obtain ⟨⟨x, hx⟩, hxp⟩ := x
    refine Subtype.ext (Subtype.ext ?_)
    have h := (sub_inner_smul_mem_closedBall p ⟨x, hx⟩).2
    simp only [← Submodule.norm_coe, h, sub_sub_cancel, Real.sqrt_sq hxp, sub_add_cancel]
  right_inv y := by
    refine Subtype.ext (Subtype.ext ?_)
    simp only [(add_sqrt_smul_mem_sphere p y).2, add_sub_cancel_right]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `TauCeti.hemisphereHomeomorph p` removes the component along `p`. -/
@[simp]
theorem coe_hemisphereHomeomorph_apply (x : {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (p : E)⟫}) :
    ((hemisphereHomeomorph p x : (ℝ ∙ (p : E))ᗮ) : E) =
      ((x : sphere (0 : E) 1) : E) - ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫ • (p : E) :=
  (rfl)

/-- The inverse of `TauCeti.hemisphereHomeomorph p` lifts a point `y` of the closed unit ball of
`(ℝ ∙ p)ᗮ` to `y + √(1 - ‖y‖²) • p`. -/
@[simp]
theorem coe_hemisphereHomeomorph_symm_apply (y : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    (((hemisphereHomeomorph p).symm y : sphere (0 : E) 1) : E) =
      ((y : (ℝ ∙ (p : E))ᗮ) : E) + √(1 - ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) • (p : E) :=
  (rfl)

/-- `TauCeti.hemisphereHomeomorph p` sends a point of the closed hemisphere to the boundary sphere
of the ball exactly when the point lies on the equator, that is, is orthogonal to `p`. -/
theorem norm_hemisphereHomeomorph_apply_eq_one_iff
    (x : {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (p : E)⟫}) :
    ‖(hemisphereHomeomorph p x : (ℝ ∙ (p : E))ᗮ)‖ = 1 ↔
      ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫ = 0 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Submodule.norm_coe,
    coe_hemisphereHomeomorph_apply, (sub_inner_smul_mem_closedBall p x).2, sub_eq_self,
    pow_eq_zero_iff two_ne_zero]

end Hemisphere

section Equator

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) {r : ℝ}

/-- The inclusion of the equator, the sphere of radius `r` in `(ℝ ∙ p)ᗮ`, into the sphere of
radius `r` in `E`. The vector `p` need not be a unit vector. -/
def equatorInclusion : sphere (0 : (ℝ ∙ p)ᗮ) r → sphere (0 : E) r :=
  fun y ↦ ⟨((y : (ℝ ∙ p)ᗮ) : E), mem_sphere_zero_iff_norm.2
    ((Submodule.norm_coe _).trans (norm_eq_of_mem_sphere y))⟩

/-- `TauCeti.equatorInclusion p` is the inclusion of `(ℝ ∙ p)ᗮ` into `E`. -/
@[simp]
theorem coe_equatorInclusion_apply (y : sphere (0 : (ℝ ∙ p)ᗮ) r) :
    (equatorInclusion p y : E) = ((y : (ℝ ∙ p)ᗮ) : E) :=
  (rfl)

/-- The inclusion of the equator preserves distances. -/
theorem isometry_equatorInclusion : Isometry (equatorInclusion (r := r) p) :=
  Isometry.of_dist_eq fun x y ↦ by simp [Subtype.dist_eq]

/-- The inclusion of the equator is continuous. -/
@[fun_prop]
theorem continuous_equatorInclusion : Continuous (equatorInclusion (r := r) p) :=
  (isometry_equatorInclusion p).continuous

/-- The equator is the set of points of the sphere orthogonal to `p`, the intersection of the two
closed hemispheres around `p` and `-p`. -/
theorem range_equatorInclusion :
    range (equatorInclusion p) = {x : sphere (0 : E) r | 0 ≤ ⟪(x : E), p⟫} ∩
      {x : sphere (0 : E) r | 0 ≤ ⟪(x : E), -p⟫} := by
  refine Set.ext fun x ↦ ?_
  simp only [mem_inter_iff, mem_ofPred_eq, inner_neg_right, neg_nonneg,
    ← le_antisymm_iff, eq_comm (a := (0 : ℝ))]
  constructor
  · rintro ⟨y, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (y : (ℝ ∙ p)ᗮ).property
  · intro hx
    exact ⟨⟨⟨x, Submodule.mem_orthogonal_singleton_iff_inner_left.2 hx⟩,
      mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere x)⟩, rfl⟩

end Equator

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)

/-! ### The latitude map -/

section Latitude

/-- The point of the unit sphere at height `t` over a point `u` of the equator orthogonal to `p`,
`√(1 - t²) • u + t • p`, with `t` clamped to `[-1, 1]`: the pole `p` for `t ≥ 1` and `-p` for
`t ≤ -1`. -/
def latitude (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (t : ℝ) : sphere (0 : E) 1 :=
  ⟨√(1 - (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ) ^ 2) • ((u : (ℝ ∙ (p : E))ᗮ) : E) +
      (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ) • (p : E), by
    set s : ℝ := (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ)
    have hs : s ∈ Icc (-1 : ℝ) 1 := (projIcc (-1 : ℝ) 1 (by norm_num) t).property
    refine mem_sphere_zero_iff_norm.2 (norm_add_smul_eq_one p
      (Submodule.smul_mem _ _ (u : (ℝ ∙ (p : E))ᗮ).property) ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Submodule.norm_coe,
      norm_eq_of_mem_sphere u, mul_one, Real.sq_sqrt (by nlinarith [hs.1, hs.2])]
    ring⟩

/-- The latitude map is continuous. -/
theorem continuous_latitude {X : Type*} [TopologicalSpace X]
    {u : X → sphere (0 : (ℝ ∙ (p : E))ᗮ) 1} {t : X → ℝ} (hu : Continuous u) (ht : Continuous t) :
    Continuous fun x ↦ latitude p (u x) (t x) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- For `t ∈ [-1, 1]`, the latitude map is `√(1 - t²) • u + t • p`. -/
theorem coe_latitude_of_mem (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    (latitude p u t : E) = √(1 - t ^ 2) • ((u : (ℝ ∙ (p : E))ᗮ) : E) + t • (p : E) := by
  simp [latitude, projIcc_of_mem _ ht]

/-- For `t ≥ 1`, the latitude map is the pole `p`. -/
theorem latitude_of_one_le (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) {t : ℝ} (ht : 1 ≤ t) :
    latitude p u t = p := by
  ext1
  simp [latitude, projIcc_of_right_le _ ht]

/-- For `t ≤ -1`, the latitude map is the pole `-p`. -/
theorem latitude_of_le_neg_one (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) {t : ℝ}
    (ht : t ≤ -1) : latitude p u t = -p := by
  ext1
  simp [latitude, projIcc_of_le_left _ ht]

/-- The height of a point of the latitude map is the clamped parameter. -/
@[simp]
theorem inner_latitude (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (t : ℝ) :
    ⟪(latitude p u t : E), (p : E)⟫ = projIcc (-1 : ℝ) 1 (by norm_num) t := by
  have hu : ⟪((u : (ℝ ∙ (p : E))ᗮ) : E), (p : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (u : (ℝ ∙ (p : E))ᗮ).property
  simp [latitude, inner_add_left, inner_smul_left, hu]

/-- The latitude map hits the equator exactly at height `0`. -/
theorem inner_latitude_eq_zero_iff (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (t : ℝ) :
    ⟪(latitude p u t : E), (p : E)⟫ = 0 ↔ t = 0 := by
  rw [inner_latitude]
  refine ⟨fun h ↦ eq_of_coe_projIcc_eq h ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro rfl
  rw [projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]

/-- The latitude map hits a pole exactly when the parameter lies outside `(-1, 1)`. -/
theorem latitude_mem_pair_iff (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (t : ℝ) :
    latitude p u t ∈ ({p, -p} : Set (sphere (0 : E) 1)) ↔ t ∉ Ioo (-1 : ℝ) 1 := by
  refine ⟨fun h ht ↦ ?_, fun ht ↦ ?_⟩
  · -- The heights of the poles `p` and `-p` are `1` and `-1`.
    have hinner := inner_latitude p u t
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at hinner
    rcases h with h | (h : _ = -p) <;> simp [h] at hinner <;> linarith [ht.1, ht.2]
  · rcases le_or_gt t (-1) with h | h
    · exact Or.inr (latitude_of_le_neg_one p u h)
    · exact Or.inl (latitude_of_one_le p u (not_lt.1 fun h' ↦ ht ⟨h, h'⟩))

/-- Off the poles, the latitude map is injective. -/
theorem eq_and_eq_of_latitude_eq {u u' : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1} {t t' : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (h : latitude p u t = latitude p u' t') : u = u' ∧ t = t' := by
  have htt : t = t' := by
    have h₁ := inner_latitude p u t
    rw [h, inner_latitude, projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at h₁
    exact (eq_of_coe_projIcc_eq h₁ ht).symm
  subst htt
  refine ⟨?_, rfl⟩
  have hpos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])
  have h₂ := congrArg Subtype.val h
  rw [coe_latitude_of_mem p u (Ioo_subset_Icc_self ht),
    coe_latitude_of_mem p u' (Ioo_subset_Icc_self ht), add_left_inj] at h₂
  exact Subtype.ext (Subtype.ext (smul_right_injective E hpos.ne' h₂))

/-- If the equator is nonempty, every point of the unit sphere is a point of the latitude map with
parameter in `[-1, 1]`; the poles are reached over the given point `u₀` of the equator. -/
theorem exists_latitude_eq (u₀ : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (z : sphere (0 : E) 1) :
    ∃ u t, t ∈ Icc (-1 : ℝ) 1 ∧ latitude p u t = z := by
  classical
  set s := ⟪(z : E), (p : E)⟫
  have hs : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by simpa using abs_real_inner_le_norm (z : E) (p : E))
  -- `z` is `w + s • p` with `w ⟂ p` of norm `√(1 - s²)`, so it lies over `‖w‖⁻¹ • w`, or over
  -- `u₀` when `w = 0`, that is, at the poles.
  obtain ⟨hw, hwn⟩ := sub_inner_smul_mem_closedBall p z
  set w : (ℝ ∙ (p : E))ᗮ := ⟨(z : E) - s • (p : E), hw⟩
  have hwn' : ‖w‖ = √(1 - s ^ 2) := by
    rw [← Submodule.norm_coe, ← hwn, Real.sqrt_sq (norm_nonneg _)]
  let u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 :=
    if hw0 : w = 0 then u₀ else ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw0)⟩
  have hu : ‖w‖ • (u : (ℝ ∙ (p : E))ᗮ) = w := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · simp [u, hw0]
  refine ⟨u, s, hs, Subtype.ext ?_⟩
  rw [coe_latitude_of_mem p u hs, ← hwn', ← Submodule.coe_smul, hu, Submodule.coe_mk,
    sub_add_cancel]

/-- The frontier of the closed hemisphere around `p` in the unit sphere is the equator. -/
theorem frontier_setOf_inner_nonneg :
    frontier {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), (p : E)⟫} =
      range (equatorInclusion (p : E)) := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · rw [range_equatorInclusion, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, inner_neg_right,
      neg_nonneg]
    have hx := frontier_le_subset_eq continuous_const (by fun_prop) hx
    exact ⟨hx.le, hx.ge⟩
  · rintro _ ⟨u, rfl⟩
    -- The latitude over `u` crosses the equator at `u` and leaves the hemisphere for `t < 0`.
    have h₀ : latitude p u 0 = equatorInclusion (p : E) u := by
      ext1
      simp [coe_latitude_of_mem p u (t := 0) ⟨by norm_num, by norm_num⟩]
    rw [frontier_eq_closure_inter_closure, ← h₀]
    refine ⟨subset_closure (by simp [coe_projIcc]), map_mem_closure (s := Iio 0)
      (continuous_latitude p continuous_const continuous_id) (by simp) fun t (ht : t < 0) ↦ ?_⟩
    simp [coe_projIcc, ht]

/-- The inner product of `z : S(E)` against `p : S(E)` lies strictly between `-1` and `1` if and
only if `z` is neither `p` nor `-p`. -/
theorem inner_mem_Ioo_iff_notMem_pair {z : sphere (0 : E) 1} :
    ⟪(z : E), (p : E)⟫ ∈ Ioo (-1 : ℝ) 1 ↔ z ∉ ({p, -p} : Set (sphere (0 : E) 1)) := by
  have h1 :=
    inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere z) (norm_eq_of_mem_sphere p)
  have h2 :=
    inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere z) (norm_eq_of_mem_sphere (-p))
  simp only [mem_Ioo, mem_insert_iff, mem_singleton_iff, not_or, ne_eq, Subtype.ext_iff,
    coe_neg_sphere, inner_neg_right, neg_lt] at h2 ⊢
  rw [h1, ← h2]
  exact and_comm

/-- Inverse of `TauCeti.latitudeHomeomorphComplPair`: recovers the equatorial direction and height
from a non-polar point of the unit sphere. -/
private def latitudeComplPairInv
    (z : (({p, -p} : Set (sphere (0 : E) 1))ᶜ : Set (sphere (0 : E) 1))) :
    sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × Ioo (-1 : ℝ) 1 :=
  let s := ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫
  let hs := (inner_mem_Ioo_iff_notMem_pair p).2 z.property
  let w : (ℝ ∙ (p : E))ᗮ := ⟨(z : E) - s • (p : E), (sub_inner_smul_mem_closedBall p z).1⟩
  ⟨⟨(√(1 - s ^ 2))⁻¹ • w, mem_sphere_zero_iff_norm.2 <| by
      have hpos : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])
      have hwn : ‖w‖ = √(1 - s ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg w), ← Submodule.norm_coe,
          (sub_inner_smul_mem_closedBall p z).2]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hwn,
        inv_mul_cancel₀ hpos.ne']⟩,
    ⟨s, hs⟩⟩

private lemma continuous_latitudeComplPairInv : Continuous (latitudeComplPairInv p) := by
  let P : Set (sphere (0 : E) 1) := ({p, -p} : Set (sphere (0 : E) 1))ᶜ
  have hs_cont : Continuous fun z : P ↦ ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫ := by fun_prop
  have hw_cont : Continuous fun z : P ↦
      (⟨(z : E) - ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫ • (p : E),
        (sub_inner_smul_mem_closedBall p z).1⟩ : (ℝ ∙ (p : E))ᗮ) :=
    Continuous.subtype_mk (by fun_prop) _
  have hinv_cont : Continuous fun z : P ↦
      (√(1 - ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫ ^ 2))⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun z ↦ ?_
    have hs := (inner_mem_Ioo_iff_notMem_pair p).2 z.property
    exact (Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])).ne'
  exact ((hinv_cont.smul hw_cont).subtype_mk _).prodMk (hs_cont.subtype_mk _)

/-- **The latitude map is a homeomorphism off the poles.** `TauCeti.latitude p` identifies
`S((ℝ ∙ p)ᗮ) × (-1, 1)` with the complement of `{p, -p}` in `S(E)`. -/
def latitudeHomeomorphComplPair :
    (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × Ioo (-1 : ℝ) 1) ≃ₜ
      (({p, -p} : Set (sphere (0 : E) 1))ᶜ : Set (sphere (0 : E) 1)) where
  toFun q := ⟨latitude p q.1 q.2, fun h ↦ (latitude_mem_pair_iff p q.1 q.2).1 h q.2.property⟩
  invFun := latitudeComplPairInv p
  left_inv q := by
    obtain ⟨u, ⟨t, ht⟩⟩ := q
    have hlat : ⟪(latitude p u t : E), (p : E)⟫ = t := by
      rw [inner_latitude, projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    have hpos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext hlat)
    dsimp only [latitudeComplPairInv]
    simp only [Submodule.coe_smul]
    rw [hlat, coe_latitude_of_mem p u (Ioo_subset_Icc_self ht), add_sub_cancel_right,
      inv_smul_smul₀ hpos.ne']
  right_inv z := by
    have hs := (inner_mem_Ioo_iff_notMem_pair p).2 z.property
    have hpos : 0 < √(1 - ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫ ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])
    refine Subtype.ext (Subtype.ext ?_)
    dsimp only [latitudeComplPairInv]
    rw [coe_latitude_of_mem p _ (Ioo_subset_Icc_self hs), Submodule.coe_smul]
    simp only [smul_inv_smul₀ hpos.ne', sub_add_cancel]
  continuous_toFun :=
    (continuous_latitude p continuous_fst (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  continuous_invFun := continuous_latitudeComplPairInv p

/-- `TauCeti.latitudeHomeomorphComplPair p` evaluates `TauCeti.latitude p`. -/
@[simp]
theorem coe_latitudeHomeomorphComplPair_apply
    (q : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × Ioo (-1 : ℝ) 1) :
    (latitudeHomeomorphComplPair p q : sphere (0 : E) 1) = latitude p q.1 q.2 :=
  (rfl)

/-- The equatorial component of `(TauCeti.latitudeHomeomorphComplPair p).symm z` rescales the
orthogonal projection of `z` onto `(ℝ ∙ p)ᗮ` to unit length. -/
@[simp]
theorem coe_fst_latitudeHomeomorphComplPair_symm_apply
    (z : (({p, -p} : Set (sphere (0 : E) 1))ᶜ : Set (sphere (0 : E) 1))) :
    ((((latitudeHomeomorphComplPair p).symm z).1 : (ℝ ∙ (p : E))ᗮ) : E) =
      (√(1 - ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫ ^ 2))⁻¹ •
        (((z : sphere (0 : E) 1) : E) - ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫ • (p : E)) :=
  (rfl)

/-- The height component of `(TauCeti.latitudeHomeomorphComplPair p).symm z` is the inner product
with `p`. -/
@[simp]
theorem coe_snd_latitudeHomeomorphComplPair_symm_apply
    (z : (({p, -p} : Set (sphere (0 : E) 1))ᶜ : Set (sphere (0 : E) 1))) :
    (((latitudeHomeomorphComplPair p).symm z).2 : ℝ) =
      ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫ :=
  (rfl)

/-- A point of the parallel `{⟪z, p⟫ = t}`, for `t ∈ (-1, 1)`, is not a pole. -/
private theorem notMem_pair_of_inner_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) {z : sphere (0 : E) 1}
    (hz : ⟪(z : E), (p : E)⟫ = t) : z ∉ ({p, -p} : Set (sphere (0 : E) 1)) :=
  (inner_mem_Ioo_iff_notMem_pair p).1 (hz ▸ ht)

/-- **The parallels of the unit sphere are copies of the equator.** For `t ∈ (-1, 1)`, the latitude
map at height `t`, `u ↦ √(1 - t²) • u + t • p`, is a homeomorphism from the unit sphere of
`(ℝ ∙ p)ᗮ` onto the parallel `{z | ⟪z, p⟫ = t}` of `S(E)`. -/
def latitudeHomeomorphParallel {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 ≃ₜ {z : sphere (0 : E) 1 | ⟪(z : E), (p : E)⟫ = t} where
  toFun u := ⟨latitude p u t, by
    rw [mem_ofPred_eq, inner_latitude, projIcc_of_mem _ (Ioo_subset_Icc_self ht)]⟩
  invFun z :=
    ((latitudeHomeomorphComplPair p).symm ⟨z, notMem_pair_of_inner_eq p ht z.property⟩).1
  left_inv u := by
    -- The point `latitude p u t` is `latitudeHomeomorphComplPair p (u, t)`, so its preimage is
    -- `(u, t)`.
    refine congrArg Prod.fst (((latitudeHomeomorphComplPair p).symm_apply_eq
      (x := (u, ⟨t, ht⟩))).2 ?_)
    exact Subtype.ext (coe_latitudeHomeomorphComplPair_apply p (u, ⟨t, ht⟩)).symm
  right_inv z := by
    -- The inverse of `latitudeHomeomorphComplPair p` recovers the height `t` of `z`.
    have hz : ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫ = t := z.property
    have h := congrArg Subtype.val ((latitudeHomeomorphComplPair p).apply_symm_apply
      ⟨z, notMem_pair_of_inner_eq p ht z.property⟩)
    simp only [coe_latitudeHomeomorphComplPair_apply,
      coe_snd_latitudeHomeomorphComplPair_symm_apply, hz] at h
    exact Subtype.ext h
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_latitude p continuous_id continuous_const
  continuous_invFun := by
    refine continuous_fst.comp ((latitudeHomeomorphComplPair p).symm.continuous.comp ?_)
    exact continuous_subtypeVal.subtype_mk _

/-- `TauCeti.latitudeHomeomorphParallel p ht` evaluates the latitude map at height `t`. -/
@[simp]
theorem coe_latitudeHomeomorphParallel_apply {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    (latitudeHomeomorphParallel p ht u : sphere (0 : E) 1) = latitude p u t :=
  (rfl)

/-- The inverse of `TauCeti.latitudeHomeomorphParallel p ht` rescales the orthogonal projection of
`z` onto `(ℝ ∙ p)ᗮ` to unit length. -/
@[simp]
theorem coe_latitudeHomeomorphParallel_symm_apply {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (z : {z : sphere (0 : E) 1 | ⟪(z : E), (p : E)⟫ = t}) :
    (((latitudeHomeomorphParallel p ht).symm z : (ℝ ∙ (p : E))ᗮ) : E) =
      (√(1 - t ^ 2))⁻¹ • (((z : sphere (0 : E) 1) : E) - t • (p : E)) := by
  have hz : ⟪((z : sphere (0 : E) 1) : E), (p : E)⟫ = t := z.property
  exact (coe_fst_latitudeHomeomorphComplPair_symm_apply p _).trans (by simp only [hz])

end Latitude

/-! ### Spherical caps -/

section SphericalCap

variable {c : ℝ}

/-- On the cap `{c ≤ ⟪x, p⟫}` with `-1 < c < 1`, the factor `(1 - c) (1 + ⟪x, p⟫)` is positive. -/
private lemma one_sub_mul_one_add_inner_pos (hc : c ∈ Ioo (-1 : ℝ) 1) {x : sphere (0 : E) 1}
    (hx : c ≤ ⟪(x : E), (p : E)⟫) : 0 < (1 - c) * (1 + ⟪(x : E), (p : E)⟫) :=
  mul_pos (by linarith [hc.2]) (by linarith [hc.1])

/-- The point of `(ℝ ∙ p)ᗮ` assigned to a point `x` of the cap `{c ≤ ⟪x, p⟫}`: the component of `x`
orthogonal to `p`, divided by `√((1 - c) (1 + ⟪x, p⟫))`. Its squared norm is
`(1 - ⟪x, p⟫) / (1 - c)`. -/
private def sphericalCapToBall (x : sphere (0 : E) 1) : (ℝ ∙ (p : E))ᗮ :=
  (√((1 - c) * (1 + ⟪(x : E), (p : E)⟫)))⁻¹ • ⟨_, (sub_inner_smul_mem_closedBall p x).1⟩

private lemma norm_sphericalCapToBall_sq (hc : c ∈ Ioo (-1 : ℝ) 1) {x : sphere (0 : E) 1}
    (hx : c ≤ ⟪(x : E), (p : E)⟫) :
    ‖sphericalCapToBall (c := c) p x‖ ^ 2 = (1 - ⟪(x : E), (p : E)⟫) / (1 - c) := by
  have hpos := one_sub_mul_one_add_inner_pos p hc hx
  have hc₁ : 0 < 1 - c := by linarith [hc.2]
  have hx₁ : 0 < 1 + ⟪(x : E), (p : E)⟫ := by linarith [hc.1]
  rw [sphericalCapToBall, norm_smul, mul_pow, ← Submodule.norm_coe,
    (sub_inner_smul_mem_closedBall p x).2, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt hpos.le]
  field_simp
  ring

/-- The point of the unit sphere assigned to a point `y` of `(ℝ ∙ p)ᗮ`:
`√((1 - c) (2 - (1 - c) ‖y‖²)) • y + (1 - (1 - c) ‖y‖²) • p`. For `‖y‖ ≤ 1` and `c < 1` it has
norm one and inner product `1 - (1 - c) ‖y‖²` with `p`. -/
private def sphericalCapOfBall (c : ℝ) (y : (ℝ ∙ (p : E))ᗮ) : E :=
  √((1 - c) * (2 - (1 - c) * ‖y‖ ^ 2)) • (y : E) + (1 - (1 - c) * ‖y‖ ^ 2) • (p : E)

private lemma inner_sphericalCapOfBall (y : (ℝ ∙ (p : E))ᗮ) :
    ⟪sphericalCapOfBall p c y, (p : E)⟫ = 1 - (1 - c) * ‖y‖ ^ 2 := by
  have hyp : ⟪(y : E), (p : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.property
  simp [sphericalCapOfBall, inner_add_left, real_inner_smul_left, hyp]

private lemma norm_sphericalCapOfBall (hc : c ∈ Ioo (-1 : ℝ) 1) {y : (ℝ ∙ (p : E))ᗮ}
    (hy : ‖y‖ ≤ 1) : ‖sphericalCapOfBall p c y‖ = 1 := by
  have hy₂ : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have hc₁ : 0 < 1 - c := by linarith [hc.2]
  have hb : (1 - c) * ‖y‖ ^ 2 ≤ 1 - c := mul_le_of_le_one_right hc₁.le hy₂
  refine norm_add_smul_eq_one p (Submodule.smul_mem _ _ y.property) ?_
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Submodule.norm_coe,
    Real.sq_sqrt (mul_nonneg hc₁.le (by linarith [hc.1]))]
  ring

/-- **A spherical cap is a disc.** For a point `p` of the unit sphere of a real inner product space
`E` and `-1 < c < 1`, the cap `{x | c ≤ ⟪x, p⟫}` of the unit sphere is homeomorphic to the closed
unit ball of `(ℝ ∙ p)ᗮ`. The homeomorphism sends `x` to the component of `x` orthogonal to `p`,
divided by `√((1 - c) (1 + ⟪x, p⟫))` (`TauCeti.coe_sphericalCapHomeomorph_apply`); its inverse
lifts `y` to `√((1 - c) (2 - (1 - c) ‖y‖²)) • y + (1 - (1 - c) ‖y‖²) • p`
(`TauCeti.coe_sphericalCapHomeomorph_symm_apply`), at height `1 - (1 - c) ‖y‖²`.

The homeomorphism is radial: it sends the point at height `t` of the meridian through `u` to
`√((1 - t) / (1 - c)) • u` (`TauCeti.sphericalCapHomeomorph_apply_of_eq_latitude`), so each
meridian arc of the cap, from `p` down to the boundary parallel `{⟪x, p⟫ = c}`, becomes the
radius of the ball through `u`. For `c = 0` the orthogonal projection
`TauCeti.hemisphereHomeomorph p` is another radial homeomorphism of the closed hemisphere; for
`c < 0` the orthogonal projection is not injective on the cap. -/
def sphericalCapHomeomorph (hc : c ∈ Ioo (-1 : ℝ) 1) :
    {x : sphere (0 : E) 1 // c ≤ ⟪(x : E), (p : E)⟫} ≃ₜ closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1 where
  toFun x := ⟨sphericalCapToBall (c := c) p x, mem_closedBall_zero_iff.2 <|
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
      rw [norm_sphericalCapToBall_sq p hc x.property,
        div_le_one (by linarith [hc.2] : (0 : ℝ) < 1 - c)]
      linarith [x.property]⟩
  invFun y := ⟨⟨sphericalCapOfBall p c y, mem_sphere_zero_iff_norm.2 <|
      norm_sphericalCapOfBall p hc (mem_closedBall_zero_iff.1 y.property)⟩, by
    have hy₂ : ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 y.property)
    rw [inner_sphericalCapOfBall]
    nlinarith [hc.2]⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    have hpos := Real.sqrt_pos.2 (one_sub_mul_one_add_inner_pos p hc hx)
    have hc₁ : (1 - c) ≠ 0 := by linarith [hc.2]
    refine Subtype.ext (Subtype.ext ?_)
    -- The lift of `y = k⁻¹ • (x - ⟪x, p⟫ • p)` has height `⟪x, p⟫` and scales `y` back by `k`.
    have hb : (1 - c) * ‖sphericalCapToBall (c := c) p x‖ ^ 2 = 1 - ⟪(x : E), (p : E)⟫ := by
      rw [norm_sphericalCapToBall_sq p hc hx]
      field_simp
    have h₂ : 2 - (1 - ⟪(x : E), (p : E)⟫) = 1 + ⟪(x : E), (p : E)⟫ := by ring
    simp only [sphericalCapOfBall, hb, h₂]
    simp [sphericalCapToBall, hpos.ne']
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    have hy₂ : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hy)
    have hc₁ : 0 < 1 - c := by linarith [hc.2]
    have hb : (1 - c) * ‖y‖ ^ 2 ≤ 1 - c := mul_le_of_le_one_right hc₁.le hy₂
    have hpos : 0 < √((1 - c) * (2 - (1 - c) * ‖y‖ ^ 2)) :=
      Real.sqrt_pos.2 (mul_pos hc₁ (by linarith [hc.1]))
    refine Subtype.ext (Subtype.ext ?_)
    -- The lift has height `1 - (1 - c) ‖y‖²`, so its rescaling factor is `√((1 - c) (2 - …))`.
    have h₂ : 1 + (1 - (1 - c) * ‖y‖ ^ 2) = 2 - (1 - c) * ‖y‖ ^ 2 := by ring
    simp only [sphericalCapToBall, Submodule.coe_smul, inner_sphericalCapOfBall, h₂]
    simp only [sphericalCapOfBall, add_sub_cancel_right]
    exact inv_smul_smul₀ hpos.ne' _
  continuous_toFun := by
    refine (Continuous.smul (Continuous.inv₀ (by fun_prop) fun x ↦ (Real.sqrt_pos.2
      (one_sub_mul_one_add_inner_pos p hc x.property)).ne') ?_).subtype_mk _
    exact Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    unfold sphericalCapOfBall
    fun_prop

variable (hc : c ∈ Ioo (-1 : ℝ) 1)

/-- `TauCeti.sphericalCapHomeomorph p hc` divides the component orthogonal to `p` by
`√((1 - c) (1 + ⟪x, p⟫))`. -/
@[simp]
theorem coe_sphericalCapHomeomorph_apply (x : {x : sphere (0 : E) 1 // c ≤ ⟪(x : E), (p : E)⟫}) :
    ((sphericalCapHomeomorph p hc x : (ℝ ∙ (p : E))ᗮ) : E) =
      (√((1 - c) * (1 + ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫)))⁻¹ •
        (((x : sphere (0 : E) 1) : E) - ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫ • (p : E)) :=
  (rfl)

/-- The inverse of `TauCeti.sphericalCapHomeomorph p hc` lifts `y` to
`√((1 - c) (2 - (1 - c) ‖y‖²)) • y + (1 - (1 - c) ‖y‖²) • p`. -/
@[simp]
theorem coe_sphericalCapHomeomorph_symm_apply (y : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    (((sphericalCapHomeomorph p hc).symm y : sphere (0 : E) 1) : E) =
      √((1 - c) * (2 - (1 - c) * ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2)) • ((y : (ℝ ∙ (p : E))ᗮ) : E) +
        (1 - (1 - c) * ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) • (p : E) :=
  (rfl)

/-- The inverse of `TauCeti.sphericalCapHomeomorph p hc` lifts `y` to height `1 - (1 - c) ‖y‖²`
along `p`. -/
theorem inner_sphericalCapHomeomorph_symm_apply (y : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    ⟪(((sphericalCapHomeomorph p hc).symm y : sphere (0 : E) 1) : E), (p : E)⟫ =
      1 - (1 - c) * ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2 :=
  inner_sphericalCapOfBall p _

/-- The squared norm of the image of `x` under `TauCeti.sphericalCapHomeomorph p hc` is
`(1 - ⟪x, p⟫) / (1 - c)`. -/
theorem norm_sphericalCapHomeomorph_apply_sq
    (x : {x : sphere (0 : E) 1 // c ≤ ⟪(x : E), (p : E)⟫}) :
    ‖(sphericalCapHomeomorph p hc x : (ℝ ∙ (p : E))ᗮ)‖ ^ 2 =
      (1 - ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫) / (1 - c) :=
  norm_sphericalCapToBall_sq p hc x.property

/-- `TauCeti.sphericalCapHomeomorph p hc` sends a point of the cap to the boundary sphere of the
ball exactly when the point lies on the boundary parallel `{⟪x, p⟫ = c}`. -/
theorem norm_sphericalCapHomeomorph_apply_eq_one_iff
    (x : {x : sphere (0 : E) 1 // c ≤ ⟪(x : E), (p : E)⟫}) :
    ‖(sphericalCapHomeomorph p hc x : (ℝ ∙ (p : E))ᗮ)‖ = 1 ↔
      ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫ = c := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    norm_sphericalCapHomeomorph_apply_sq, div_eq_one_iff_eq (by linarith [hc.2])]
  constructor <;> intro h <;> linarith

/-- `TauCeti.sphericalCapHomeomorph p hc` sends exactly the open cap `{c < ⟪x, p⟫}` into the open
ball. -/
theorem norm_sphericalCapHomeomorph_apply_lt_one_iff
    (x : {x : sphere (0 : E) 1 // c ≤ ⟪(x : E), (p : E)⟫}) :
    ‖(sphericalCapHomeomorph p hc x : (ℝ ∙ (p : E))ᗮ)‖ < 1 ↔
      c < ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫ := by
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    norm_sphericalCapHomeomorph_apply_sq, div_lt_one (by linarith [hc.2])]
  constructor <;> intro h <;> linarith

/-- `TauCeti.sphericalCapHomeomorph p hc` sends exactly the pole `p` to the centre of the ball. -/
theorem sphericalCapHomeomorph_apply_eq_zero_iff
    (x : {x : sphere (0 : E) 1 // c ≤ ⟪(x : E), (p : E)⟫}) :
    (sphericalCapHomeomorph p hc x : (ℝ ∙ (p : E))ᗮ) = 0 ↔ (x : sphere (0 : E) 1) = p := by
  have hc₁ : 1 - c ≠ 0 := (sub_pos.2 hc.2).ne'
  -- The image is the centre exactly when its squared norm `(1 - ⟪x, p⟫) / (1 - c)` vanishes.
  have h : (sphericalCapHomeomorph p hc x : (ℝ ∙ (p : E))ᗮ) = 0 ↔
      ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫ = 1 := by
    rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, norm_sphericalCapHomeomorph_apply_sq]
    field_simp
    constructor <;> intro h <;> linarith
  rw [h, inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere p),
    Subtype.ext_iff]

/-- **`TauCeti.sphericalCapHomeomorph p hc` is radial.** It sends the point `latitude p u t` of
the meridian through `u` to `√((1 - t) / (1 - c)) • u`: the meridian arc of the cap through `u`
becomes the radius of the ball through `u`, from the centre at the pole `p` to `u` on the
boundary parallel. -/
theorem sphericalCapHomeomorph_apply_of_eq_latitude
    (x : {x : sphere (0 : E) 1 // c ≤ ⟪(x : E), (p : E)⟫}) {u : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1}
    {t : ℝ} (hx : (x : sphere (0 : E) 1) = latitude p u t) :
    (sphericalCapHomeomorph p hc x : (ℝ ∙ (p : E))ᗮ) =
      √((1 - t) / (1 - c)) • (u : (ℝ ∙ (p : E))ᗮ) := by
  have hc₁ : 0 < 1 - c := by linarith [hc.2]
  rcases le_or_gt 1 t with ht | ht
  · -- Beyond the pole the latitude is `p`, sent to the centre.
    rw [(sphericalCapHomeomorph_apply_eq_zero_iff p hc x).2 (hx.trans (latitude_of_one_le p u ht)),
      Real.sqrt_eq_zero'.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hc₁.le), zero_smul]
  -- Otherwise `t` is the height `⟪x, p⟫ ≥ c > -1` of `x`.
  have hxp := x.property
  have htx : ⟪((x : sphere (0 : E) 1) : E), (p : E)⟫ = projIcc (-1 : ℝ) 1 (by norm_num) t := by
    rw [hx, inner_latitude]
  have hmem : t ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨not_lt.1 fun h ↦ ?_, ht.le⟩
    rw [htx, projIcc_of_le_left _ h.le] at hxp
    linarith [hc.1]
  rw [projIcc_of_mem _ hmem] at htx
  have ht₁ : 0 < 1 + t := by linarith [hc.1]
  -- The orthogonal component `√(1 - t²) • u` of `latitude p u t` is `k • √((1 - t) / (1 - c)) • u`
  -- for the rescaling factor `k = √((1 - c) (1 + t))`.
  have hk : 0 < √((1 - c) * (1 + t)) := Real.sqrt_pos.2 (mul_pos hc₁ ht₁)
  have hsq : √(1 - t ^ 2) = √((1 - c) * (1 + t)) * √((1 - t) / (1 - c)) := by
    rw [← Real.sqrt_mul (mul_pos hc₁ ht₁).le]
    congr 1
    field_simp
    ring
  refine Subtype.ext ?_
  rw [coe_sphericalCapHomeomorph_apply, htx, hx, coe_latitude_of_mem p u hmem, hsq]
  simp [smul_smul, hk.ne']

include hc in
/-- **The closure of an open cap is the closed cap.** For `-1 < c < 1`, the closure of
`{x | c < ⟪x, p⟫}` in the unit sphere is `{x | c ≤ ⟪x, p⟫}`: every point of the boundary
parallel is the limit of the points above it on its meridian. -/
theorem closure_setOf_lt_inner :
    closure {x : sphere (0 : E) 1 | c < ⟪(x : E), (p : E)⟫} =
      {x : sphere (0 : E) 1 | c ≤ ⟪(x : E), (p : E)⟫} := by
  refine (closure_lt_subset_le continuous_const (by fun_prop)).antisymm fun x (hx : c ≤ _) ↦ ?_
  rcases hx.lt_or_eq with hlt | heq
  · exact subset_closure hlt
  -- The point `x` is `latitude p u c`, and `latitude p u t` lies in the open cap for `t > c`.
  obtain ⟨u, hu⟩ := (latitudeHomeomorphParallel p hc).surjective ⟨x, heq.symm⟩
  have hux : latitude p u c = x := congrArg Subtype.val hu
  rw [← hux]
  refine map_mem_closure (s := Ioi c) (continuous_latitude p continuous_const continuous_id)
    (by simp) fun t (ht : c < t) ↦ ?_
  simp only [mem_ofPred_eq, inner_latitude, coe_projIcc]
  exact lt_max_of_lt_right (lt_min hc.2 ht)

include hc in
/-- **The frontier of an open cap is its boundary parallel.** For `-1 < c < 1`, the frontier of
`{x | c < ⟪x, p⟫}` in the unit sphere is the parallel `{x | ⟪x, p⟫ = c}`. -/
theorem frontier_setOf_lt_inner :
    frontier {x : sphere (0 : E) 1 | c < ⟪(x : E), (p : E)⟫} =
      {x : sphere (0 : E) 1 | ⟪(x : E), (p : E)⟫ = c} := by
  rw [(isOpen_lt continuous_const (by fun_prop)).frontier_eq, closure_setOf_lt_inner p hc]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

end SphericalCap

/-! ### Two discs glued along their boundary spheres -/

section Gluing

/-- The inverse of `TauCeti.hemisphereHomeomorph p` lifts `y` to height `√(1 - ‖y‖²)` along
`p`. -/
private theorem inner_coe_hemisphereHomeomorph_symm_apply (y : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    ⟪(((hemisphereHomeomorph p).symm y : sphere (0 : E) 1) : E), (p : E)⟫ =
      √(1 - ‖(y : (ℝ ∙ (p : E))ᗮ)‖ ^ 2) := by
  rw [coe_hemisphereHomeomorph_symm_apply]
  exact (add_sqrt_smul_mem_sphere p y).2

/-- Every point of the sphere lies in the image of the closed ball under the inverse of
`TauCeti.hemisphereHomeomorph p`, or under that map composed with the antipode. -/
private theorem exists_eq_hemisphereHomeomorph_symm_or_neg (y : sphere (0 : E) 1) :
    ∃ v : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1,
      y = (hemisphereHomeomorph p).symm v ∨ y = -(hemisphereHomeomorph p).symm v := by
  by_cases hy : 0 ≤ ⟪(y : E), (p : E)⟫
  · exact ⟨hemisphereHomeomorph p ⟨y, hy⟩, Or.inl (by simp)⟩
  · have hy' : 0 ≤ ⟪((-y : sphere (0 : E) 1) : E), (p : E)⟫ := by
      rw [coe_neg_sphere, inner_neg_left]
      linarith
    exact ⟨hemisphereHomeomorph p ⟨-y, hy'⟩, Or.inr (by simp)⟩

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- **Two discs form the standard hemisphere pair.** Let `A` and `B` be closed subsets
covering `X`, each identified with the closed unit ball of the orthogonal complement of a
unit vector `p`, and meeting exactly along their boundary spheres. There is a homeomorphism
onto the sphere carrying exactly `A` to the closed positive hemisphere and exactly `B` to
the closed negative hemisphere. On `A` it agrees with the prescribed coordinates followed
by the inverse of `TauCeti.hemisphereHomeomorph p`. -/
theorem exists_homeomorph_sphere_of_union_closedBall_orthogonal
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (eA : A ≃ₜ closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1) (eB : B ≃ₜ closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1)
    (hAe : ∀ x : A, (x : X) ∈ B ↔ ‖(eA x : (ℝ ∙ (p : E))ᗮ)‖ = 1)
    (hBe : ∀ x : B, (x : X) ∈ A ↔ ‖(eB x : (ℝ ∙ (p : E))ᗮ)‖ = 1) :
    ∃ h : X ≃ₜ sphere (0 : E) 1,
      (∀ x : A, h x = (hemisphereHomeomorph p).symm (eA x)) ∧
      (∀ x, 0 ≤ ⟪(h x : E), (p : E)⟫ ↔ x ∈ A) ∧
      (∀ x, ⟪(h x : E), (p : E)⟫ ≤ 0 ↔ x ∈ B) := by
  classical
  set e := hemisphereHomeomorph p
  obtain ⟨H, hHn, hHB⟩ := Homeomorph.exists_norm_eq_of_closedBall_glue eA eB hAe hBe
  -- The two hemisphere maps, which agree on `A ∩ B`.
  let gA (x : A) : sphere (0 : E) 1 := e.symm (eA x)
  have hmemB (x : B) : -H (eB x) ∈ closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1 := by
    rw [mem_closedBall_zero_iff, norm_neg, hHn]
    exact mem_closedBall_zero_iff.1 (eB x).property
  let gB (x : B) : sphere (0 : E) 1 := -(e.symm ⟨_, hmemB x⟩ : sphere (0 : E) 1)
  have hgAB (x : X) (hxA : x ∈ A) (hxB : x ∈ B) : gA ⟨x, hxA⟩ = gB ⟨x, hxB⟩ := by
    ext1
    simp [gA, gB, e, hHB x hxA hxB, (hAe ⟨x, hxA⟩).1 hxB]
  let g : C(X, sphere (0 : E) 1) := ContinuousMap.glueClosedEmbeddings
    (i := (Subtype.val : A → X)) (j := (Subtype.val : B → X)) ⟨gA, by fun_prop⟩
    ⟨gB, by fun_prop⟩ hA.isClosedEmbedding_subtypeVal hB.isClosedEmbedding_subtypeVal
    (by simpa [Subtype.range_coe] using hAB) fun x y h ↦ by
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      cases h
      exact hgAB x hx hy
  have hg_A (x : A) : g x = gA x := ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ _ _ x
  have hg_B (x : B) : g x = gB x := ContinuousMap.glueClosedEmbeddings_apply_right _ _ _ _ _ _ x
  -- `g` sends exactly the points of `A` into the closed hemisphere around `p`.
  have hupper (x : X) : 0 ≤ ⟪(g x : E), (p : E)⟫ ↔ x ∈ A := by
    refine ⟨fun h ↦ ?_, fun hx ↦ hg_A ⟨x, hx⟩ ▸ (e.symm (eA ⟨x, hx⟩)).property⟩
    by_contra hx
    have hxB := Set.compl_subset_iff_union.mpr hAB hx
    rw [hg_B ⟨x, hxB⟩] at h
    simp only [gB, e, coe_neg_sphere, inner_neg_left, inner_coe_hemisphereHomeomorph_symm_apply,
      norm_neg, hHn, neg_nonneg] at h
    have h₀ := Real.sqrt_eq_zero'.1 (le_antisymm h (Real.sqrt_nonneg _))
    refine hx ((hBe ⟨x, hxB⟩).2 (le_antisymm (mem_closedBall_zero_iff.1 (eB _).property) ?_))
    nlinarith [norm_nonneg (eB ⟨x, hxB⟩ : (ℝ ∙ (p : E))ᗮ)]
  -- Injectivity: `g` is injective on `A` and on `B`, whose images lie in opposite hemispheres.
  have hinjA : Function.Injective gA := fun x y h ↦
    eA.injective (e.symm.injective (Subtype.val_injective h))
  have hinjB : Function.Injective gB := fun x y h ↦ by
    have h' : (e.symm ⟨_, hmemB x⟩ : sphere (0 : E) 1) = e.symm ⟨_, hmemB y⟩ :=
      neg_injective h
    exact eB.injective (Subtype.ext (H.injective (neg_injective
      (congrArg Subtype.val (e.symm.injective (Subtype.val_injective h'))))))
  have hinj : Function.Injective g :=
    injective_of_injOn_of_union_eq_univ
      (P := fun y : sphere (0 : E) 1 ↦ 0 ≤ ⟪(y : E), (p : E)⟫) hAB hupper
      (fun x hx y hy h ↦ congrArg Subtype.val
        (hinjA ((hg_A ⟨x, hx⟩).symm.trans (h.trans (hg_A ⟨y, hy⟩)))))
      (fun x hx y hy h ↦ congrArg Subtype.val
        (hinjB ((hg_B ⟨x, hx⟩).symm.trans (h.trans (hg_B ⟨y, hy⟩)))))
  -- Surjectivity: the closed hemispheres around `p` and `-p` cover the sphere.
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨v, rfl | rfl⟩ := exists_eq_hemisphereHomeomorph_symm_or_neg p y
    · exact ⟨eA.symm v, by rw [hg_A]; simp [gA, e]⟩
    · have hz : H.symm (-(v : (ℝ ∙ (p : E))ᗮ)) ∈ closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1 := by
        rw [mem_closedBall_zero_iff, ← hHn (H.symm _), H.apply_symm_apply, norm_neg]
        exact mem_closedBall_zero_iff.1 v.property
      refine ⟨eB.symm ⟨_, hz⟩, ?_⟩
      rw [hg_B]
      have hw : (⟨_, hmemB (eB.symm ⟨_, hz⟩)⟩ : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1) = v :=
        Subtype.ext (by simp)
      simp only [gB, hw, e]
  have hlower (x : X) : ⟪(g x : E), (p : E)⟫ ≤ 0 ↔ x ∈ B := by
    constructor
    · intro hx
      by_contra hxB
      have hxA : x ∈ A := by simpa [hxB] using hAB.ge (mem_univ x)
      have hzero : ⟪(g x : E), (p : E)⟫ = 0 := le_antisymm hx ((hupper x).2 hxA)
      have hnorm := (norm_hemisphereHomeomorph_apply_eq_one_iff p
        (e.symm (eA ⟨x, hxA⟩))).2 (by simpa [← hg_A ⟨x, hxA⟩, gA] using hzero)
      exact hxB ((hAe ⟨x, hxA⟩).2 (by simpa [e] using hnorm))
    · intro hx
      rw [hg_B ⟨x, hx⟩]
      simpa only [gB, coe_neg_sphere, inner_neg_left] using
        neg_nonpos.2 (e.symm ⟨_, hmemB ⟨x, hx⟩⟩).property
  -- Each disc maps by a homeomorphism onto a closed hemisphere, so the glued map is closed.
  have hclosedHem : IsClosed {y : sphere (0 : E) 1 | 0 ≤ ⟪(y : E), (p : E)⟫} :=
    isClosed_le continuous_const (by fun_prop)
  have hclosedA : IsClosedMap gA :=
    (hclosedHem.isClosedMap_subtypeVal.comp e.symm.isClosedMap).comp eA.isClosedMap
  let T : closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1 ≃ₜ
      closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1 :=
    (H.trans (Homeomorph.neg _)).subtype fun v ↦ by simp [hHn]
  have hclosedB : IsClosedMap gB := by
    convert (Homeomorph.neg (sphere (0 : E) 1)).isClosedMap.comp
      (hclosedHem.isClosedMap_subtypeVal.comp
        (eB.trans T |>.trans e.symm).isClosedMap) using 1
    have hT (x : B) : T (eB x) = ⟨-H (eB x), hmemB x⟩ :=
      Subtype.ext (by simp [T])
    ext x
    simp [gB, hT]
  have hclosed : IsClosedMap g := by
    intro s hs
    have himage : g '' s = gA '' ((↑) ⁻¹' s) ∪ gB '' ((↑) ⁻¹' s) := by
      simpa only [image_id] using image_of_range_union_range_eq_univ
        (f₁ := gA) (f₂ := id) (g₁ := gB) (g₂ := id) (funext hg_A) (funext hg_B)
        (by simpa only [Subtype.range_coe] using hAB) s
    rw [himage]
    exact (hclosedA _ (hs.preimage continuous_subtypeVal)).union
      (hclosedB _ (hs.preimage continuous_subtypeVal))
  obtain ⟨h, hh⟩ := isHomeomorph_iff_exists_homeomorph.1
    (isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨g.continuous, hclosed, hinj, hsurj⟩)
  refine ⟨h, ?_⟩
  simpa only [hh] using And.intro hg_A (And.intro hupper hlower)

/-- **Two discs glued along their boundary spheres form a sphere.** Let `X` be covered by two
closed sets `A` and `B`, each homeomorphic to the closed unit ball of a real inner product space
`F` of dimension `n`, such that `A ∩ B` corresponds to the unit sphere under both
homeomorphisms. Then `X` is homeomorphic to the unit sphere of any real inner product space of
dimension `n + 1`. The gluing homeomorphism of the boundary spheres is arbitrary: it extends
radially over the disc (`Homeomorph.radialExtension`). For `n = 0`, `A` and `B` are points and
`X` is the two-point sphere `S⁰`. -/
theorem nonempty_homeomorph_sphere_of_union_closedBall {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (eA : A ≃ₜ closedBall (0 : F) 1) (eB : B ≃ₜ closedBall (0 : F) 1)
    (hAe : ∀ x : A, (x : X) ∈ B ↔ ‖(eA x : F)‖ = 1)
    (hBe : ∀ x : B, (x : X) ∈ A ↔ ‖(eB x : F)‖ = 1) :
    Nonempty (X ≃ₜ sphere (0 : E) 1) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : Fact (Module.finrank ℝ E = Module.finrank ℝ F + 1) := ⟨hF⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hF
  obtain ⟨p⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  -- Identify `F` isometrically with the orthogonal complement of `p`.
  have hdim : Module.finrank ℝ (ℝ ∙ (p : E))ᗮ = Module.finrank ℝ F :=
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)
  let L : F ≃ₗᵢ[ℝ] (ℝ ∙ (p : E))ᗮ :=
    (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ _) (finCongr hdim.symm)
  let S : closedBall (0 : F) 1 ≃ₜ closedBall (0 : (ℝ ∙ (p : E))ᗮ) 1 :=
    L.toHomeomorph.subtype fun v ↦ by simp
  obtain ⟨h, -⟩ := exists_homeomorph_sphere_of_union_closedBall_orthogonal p hA hB hAB
    (eA.trans S) (eB.trans S) (fun x ↦ by simpa [S] using hAe x)
    (fun x ↦ by simpa [S] using hBe x)
  exact ⟨h⟩

end Gluing

end TauCeti
