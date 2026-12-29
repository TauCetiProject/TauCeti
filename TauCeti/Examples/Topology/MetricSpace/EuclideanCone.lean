/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Topology.MetricSpace.EuclideanCone.AngleSphere
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Normed.Group.AddCircle.Trigonometric
import TauCeti.Analysis.Normed.Module.Sphere
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Examples of Euclidean cones

* The cone over a point is the half-line `[0, ∞)`.
* The cone over two points at distance at least `π` is the line. Without the truncation of the
  distance at `π`, two points at distance `4` would put `[1, a]` and `[1, b]` at a distance less
  than `2`.
* If the unit sphere with its chordal metric contains a point `u`, the points `[1, u]` and
  `[1, -u]` of the cone are at distance `2 sin 1 < 2`. Thus `[r, u] ↦ r • u` fails to be an
  isometry from this cone.
* The unit sphere of `ℝ` is the two-point space of diameter `π` for the angle metric, while no path
  joins its two points: the dimension hypothesis of `TauCeti.AngleSphere.intrinsicEDist_val_val`
  is necessary.
* For a positive integer `k`, the cone over the circle of length `2π / k` is the quotient of the
  plane by the group of rotations by multiples of `2π / k`.
-/

public section

noncomputable section

open Metric Real Set

namespace TauCeti.Examples.EuclideanCone

open TauCeti.EuclideanCone

/-! ### The cone over a point and over two points -/

/-- The cone over a point is the half-line `[0, ∞)`, by the radius. -/
def isometryEquivIci (Z : Type*) [PseudoMetricSpace Z] [Unique Z] :
    EuclideanCone Z ≃ᵢ Ici (0 : ℝ) where
  toFun x := ⟨radius x, radius_nonneg x⟩
  invFun r := mk r default
  left_inv x := by
    obtain ⟨r, hr, z, rfl⟩ := exists_eq_mk x
    simp [hr, Unique.eq_default z]
  right_inv r := Subtype.ext (by simp [mem_Ici.1 r.property])
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    obtain ⟨r, hr, z, rfl⟩ := exists_eq_mk x
    obtain ⟨s, hs, w, rfl⟩ := exists_eq_mk y
    rw [Unique.eq_default z, Unique.eq_default w, dist_mk_mk_same hr hs, Subtype.dist_eq]
    simp [hr, hs, Real.dist_eq]

@[simp]
theorem coe_isometryEquivIci_apply {Z : Type*} [PseudoMetricSpace Z] [Unique Z]
    (x : EuclideanCone Z) : (isometryEquivIci Z x : ℝ) = radius x :=
  (rfl)

@[simp]
theorem isometryEquivIci_symm_apply {Z : Type*} [PseudoMetricSpace Z] [Unique Z] (r : Ici (0 : ℝ)) :
    (isometryEquivIci Z).symm r = mk (r : ℝ) default :=
  (rfl)

/-- The cone over two points at distance at least `π` is the line: the two rays over the points
are the two half-lines. -/
theorem nonempty_isometryEquiv_real {Z : Type*} [PseudoMetricSpace Z] {a b : Z} (hab : π ≤ dist a b)
    (h : ∀ z, z = a ∨ z = b) : Nonempty (ℝ ≃ᵢ EuclideanCone Z) := by
  classical
  let f (t : ℝ) : EuclideanCone Z := if 0 ≤ t then mk t a else mk (-t) b
  have hf : Isometry f := Isometry.of_dist_eq fun s t ↦ by
    rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
    · simp only [f, ite_eq_left hs, ite_eq_left ht, dist_mk_mk_same hs ht, Real.dist_eq]
    · simp only [f, ite_eq_left hs, ite_eq_right ht.not_ge,
        dist_mk_mk_of_pi_le hs (neg_nonneg.2 ht.le) hab, Real.dist_eq,
        abs_of_nonneg (show 0 ≤ s - t by linarith)]
      ring
    · rw [dist_comm] at hab
      simp only [f, ite_eq_right hs.not_ge, ite_eq_left ht,
        dist_mk_mk_of_pi_le (neg_nonneg.2 hs.le) ht hab, Real.dist_eq,
        abs_of_nonpos (show s - t ≤ 0 by linarith)]
      ring
    · simp only [f, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge, Real.dist_eq,
        dist_mk_mk_same (neg_nonneg.2 hs.le) (neg_nonneg.2 ht.le), neg_sub_neg, abs_sub_comm t s]
  have hsurj : Function.Surjective f := fun x ↦ by
    cases x with
    | vertex => exact ⟨0, by simp [f]⟩
    | mk r z hr =>
      rcases h z with rfl | rfl
      · exact ⟨r, ite_eq_left hr.le⟩
      · exact ⟨-r, by simp [f, hr]⟩
  exact ⟨⟨.ofBijective f ⟨hf.injective, hsurj⟩, hf⟩⟩

/-- Without the truncation at `π`, the law of cosines would put the points at radius `1` over two
points at distance `4` at distance less than `2`; the cone distance is `2`
(`TauCeti.EuclideanCone.dist_mk_mk_of_pi_le`). -/
example : √(1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * cos 4) < 2 := by
  have h : -1 < cos 4 := by
    rw [← cos_pi, ← cos_two_pi_sub 4]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_gt_three]) le_rfl
      (by linarith [pi_lt_four])
  rw [sqrt_lt' two_pos]
  linarith

/-! ### The chordal sphere -/

section Chordal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Over antipodal points of the chordal unit sphere, the points of the cone at radius `1` are at
distance `2 sin 1`. -/
theorem dist_mk_one_mk_one_neg (u : sphere (0 : V) 1) :
    dist (mk 1 u) (mk 1 (-u)) = 2 * sin 1 := by
  rw [dist_mk_mk_eq_two_mul_sin zero_le_one, dist_self_neg_sphere, mul_one,
    min_eq_right two_le_pi]
  norm_num

/-- The map `[r, u] ↦ r • u` from the cone over the chordal unit sphere is not an isometry when the
sphere is nonempty. -/
theorem not_isometry_chordal (u : sphere (0 : V) 1) (f : EuclideanCone (sphere (0 : V) 1) → V)
    (hf : ∀ (r : ℝ) (v : sphere (0 : V) 1), 0 < r → f (mk r v) = r • (v : V)) : ¬ Isometry f := by
  intro h
  have h2 := h.dist_eq (mk 1 u) (mk 1 (-u))
  rw [hf 1 _ one_pos, hf 1 _ one_pos, dist_mk_one_mk_one_neg, one_smul, one_smul,
    ← Subtype.dist_eq, dist_self_neg_sphere, mul_one] at h2
  linarith [sin_lt (x := 1) one_pos]

end Chordal

/-! ### The zero-dimensional sphere -/

/-- The two unit vectors of the line are at angle `π`. -/
theorem dist_angleSphere_real {u v : AngleSphere ℝ} (h : u ≠ v) : dist u v = π := by
  have huv := eq_or_eq_neg_of_norm_eq_of_finrank_eq_one (Module.finrank_self ℝ)
    ((norm_eq_of_mem_sphere v.val).trans (norm_eq_of_mem_sphere u.val).symm)
  have hv : (v.val : ℝ) = -(u.val : ℝ) :=
    huv.resolve_left fun heq ↦ h (AngleSphere.ext (Subtype.ext heq.symm))
  rw [AngleSphere.dist_def, hv,
    InnerProductGeometry.angle_self_neg_of_ne_zero (ne_zero_of_mem_unit_sphere u.val)]

/-- No path joins the two unit vectors of the line, so their intrinsic distance is infinite. -/
theorem intrinsicEDist_sphere_real {u v : sphere (0 : ℝ) 1} (h : u ≠ v) :
    intrinsicEDist u v = ⊤ := by
  have huv := eq_or_eq_neg_of_norm_eq_of_finrank_eq_one (Module.finrank_self ℝ)
    ((norm_eq_of_mem_sphere v).trans (norm_eq_of_mem_sphere u).symm)
  have hv : (v : ℝ) = -(u : ℝ) :=
    huv.resolve_left fun heq ↦ h (Subtype.ext heq.symm)
  rw [intrinsicEDist_def, iInf_eq_top]
  intro γ
  -- A path from `u` to `-u` would pass through `0`.
  have hγ : Continuous fun t ↦ (u : ℝ) * (γ t : ℝ) := by fun_prop
  have hu : (u : ℝ) * u = 1 := by
    rw [← abs_mul_abs_self, ← Real.norm_eq_abs, norm_eq_of_mem_sphere, one_mul]
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hγ (c := 0)
    ⟨1, by simp [hv, hu]⟩ ⟨0, by simp [hu]⟩
  exact absurd ht (mul_ne_zero (ne_zero_of_mem_unit_sphere u) (ne_zero_of_mem_unit_sphere (γ t)))

/-! ### The cone over a short circle -/

section Circle

variable (k : ℕ)

/-- The group of rotations of the plane generated by the rotation by `2π / k`. -/
abbrev rotations : Subgroup Circle :=
  .zpowers (Circle.exp (2 * π / k))

variable [NeZero k]

instance : Finite (rotations k) :=
  IsOfFinOrder.finite_zpowers (Circle.isOfFinOrder_exp_iff.2 ⟨2 / k, by push_cast; ring⟩)

private theorem norm_le_pi (θ : AddCircle (2 * π / k)) : ‖θ‖ ≤ π := by
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (NeZero.pos k)
  refine (AddCircle.norm_le_half_period _ (by positivity)).trans ?_
  rw [abs_of_nonneg (by positivity), div_div, mul_comm (k : ℝ), ← div_div,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  exact div_le_self pi_nonneg hk

omit [NeZero k] in
/-- Every rotation in the group moves the angular coordinate by a multiple of `2π / k`. -/
private theorem zpow_smul_circleMap (n : ℤ) (s β : ℝ) :
    Circle.exp (2 * π / k) ^ n • circleMap 0 s β = circleMap 0 s (β + n * (2 * π / k)) := by
  rw [← Circle.exp_zsmul, Circle.smul_def, Circle.coe_exp, circleMap_zero, circleMap_zero,
    smul_eq_mul, mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The distance of two orbits of rotations, in polar coordinates, is the cone distance. -/
private theorem dist_mk_circleMap {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (α β : ℝ) :
    dist (⟦circleMap 0 r α⟧ : MulAction.orbitRel.Quotient (rotations k) ℂ) ⟦circleMap 0 s β⟧ =
      dist (mk r (α : AddCircle (2 * π / k))) (mk s (β : AddCircle (2 * π / k))) := by
  have hsq (g : rotations k) (n : ℤ) (hg : (g : Circle) = Circle.exp (2 * π / k) ^ n) :
      dist (circleMap 0 r α) (g • circleMap 0 s β) ^ 2 =
        r ^ 2 + s ^ 2 - 2 * r * s * cos (α - β - n * (2 * π / k)) := by
    rw [Subgroup.smul_def, hg, zpow_smul_circleMap, dist_eq_norm,
      norm_circleMap_sub_circleMap_sq, sub_add_eq_sub_sub]
  have hcone : dist (mk r (α : AddCircle (2 * π / k))) (mk s (β : AddCircle (2 * π / k))) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * cos ‖((α - β : ℝ) : AddCircle (2 * π / k))‖ := by
    rw [dist_mk_mk_sq hr hs, min_eq_right (dist_eq_norm (α : AddCircle (2 * π / k)) β ▸
      norm_le_pi k _), dist_eq_norm, AddCircle.coe_sub]
  rw [MulAction.orbitRel.Quotient.dist_mk_mk]
  refine le_antisymm ?_ (le_ciInf ?_)
  · -- The rotation that brings the two angles closest together attains the cone distance.
    refine (ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
      ⟨_, round ((2 * π / k)⁻¹ * (α - β)), rfl⟩).trans ?_
    refine le_of_eq ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_)
    rw [hcone, AddCircle.norm_eq, cos_abs]
    exact hsq _ _ rfl
  · rintro ⟨_, n, rfl⟩
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    have hn : ((α - β : ℝ) : AddCircle (2 * π / k)) =
        ((α - β - n * (2 * π / k) : ℝ) : AddCircle (2 * π / k)) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨n, by simp⟩
    rw [hcone, hn]
    refine le_trans ?_ (hsq _ n rfl).ge
    gcongr
    exact cos_le_cos_norm_addCircle _ k

/-- For a positive integer `k`, the cone over the circle of length `2π / k` is the quotient of
the plane by rotations by multiples of `2π / k`, with the distance between orbits. The point
`[r, θ]` corresponds to the orbit of `r e^{iθ}`. -/
theorem exists_isometryEquiv_orbitRel_quotient :
    ∃ e : EuclideanCone (AddCircle (2 * π / k)) ≃ᵢ MulAction.orbitRel.Quotient (rotations k) ℂ,
      e vertex = ⟦0⟧ ∧ ∀ r θ : ℝ, 0 ≤ r → e (mk r θ) = ⟦circleMap 0 r θ⟧ := by
  have hrep (θ : AddCircle (2 * π / k)) : ((Quotient.out θ : ℝ) : AddCircle (2 * π / k)) = θ :=
    QuotientAddGroup.out_eq' θ
  let f : EuclideanCone (AddCircle (2 * π / k)) → MulAction.orbitRel.Quotient (rotations k) ℂ :=
    lift ⟦0⟧ fun r θ ↦ ⟦circleMap 0 r (Quotient.out θ : ℝ)⟧
  have hf (r : ℝ) (hr : 0 ≤ r) (θ : AddCircle (2 * π / k)) :
      f (mk r θ) = ⟦circleMap 0 r (Quotient.out θ : ℝ)⟧ := by
    rcases hr.eq_or_lt with rfl | hr
    · simp [f]
    · exact lift_mk _ _ hr θ
  have hiso : Isometry f := Isometry.of_dist_eq fun x y ↦ by
    obtain ⟨r, hr, θ, rfl⟩ := exists_eq_mk x
    obtain ⟨s, hs, φ, rfl⟩ := exists_eq_mk y
    rw [hf r hr, hf s hs, dist_mk_circleMap k hr hs, hrep, hrep]
  have hval (r θ : ℝ) (hr : 0 ≤ r) : f (mk r θ) = ⟦circleMap 0 r θ⟧ := by
    rw [hf r hr, ← dist_eq_zero, dist_mk_circleMap k hr hr, hrep, dist_self]
  have hsurj : Function.Surjective f := fun p ↦ by
    induction p using Quotient.inductionOn with | h z => ?_
    exact ⟨EuclideanCone.mk ‖z‖ (z.arg : AddCircle (2 * π / k)), by
      rw [hval _ _ (norm_nonneg z), circleMap_zero, Complex.norm_mul_exp_arg_mul_I]⟩
  exact ⟨⟨.ofBijective f ⟨hiso.injective, hsurj⟩, hiso⟩, lift_vertex _ _, fun r θ ↦ hval r θ⟩

end Circle

end TauCeti.Examples.EuclideanCone
