/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Sphere.Trigonometric
import TauCeti.Topology.Instances.ENNReal

/-!
# The unit sphere with its angle metric

The unit sphere of a real inner product space `V` carries two natural metrics: the chordal one,
`‖u - v‖`, which is Mathlib's metric on `Metric.sphere (0 : V) 1`, and the angle
`InnerProductGeometry.angle u v`. This file makes the angle a metric on a copy
`TauCeti.AngleSphere V` of the sphere and compares the two: the chord is `2 sin (θ / 2)` for the
angle `θ`, and as soon as `V` has dimension at least two the angle is the intrinsic metric of the
chordal sphere, the infimum of the lengths of the paths on it.

For `V` of dimension one the angle metric makes the sphere the two-point space of diameter `π`,
while no path joins the two points, so the dimension hypothesis is needed there. The Riemannian
counterpart, for the round metric of a finite-dimensional sphere, is
`TauCeti.riemannianEDist_sphere`.

## Main definitions

* `TauCeti.AngleSphere V`: the unit sphere of `V` with the metric `angle u v`.

## Main statements

* `TauCeti.AngleSphere.dist_val_val`: the chord is `2 sin (θ / 2)`.
* `TauCeti.AngleSphere.edist_le_intrinsicEDist_val`: a path on the sphere is at least as long as
  the angle between its endpoints.
* `TauCeti.AngleSphere.intrinsicEDist_val_val`: in dimension at least two the angle is the
  intrinsic metric of the chordal sphere.
-/

public section

open InnerProductGeometry Metric Real Set
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The unit sphere of a real inner product space with its angle metric: a copy of
`Metric.sphere (0 : V) 1`, on which the distance is the angle instead of the chord. -/
@[ext]
structure AngleSphere where
  /-- The unit vector that a point of the angle sphere stands for. -/
  val : sphere (0 : V) 1

namespace AngleSphere

/-- The unit sphere is a metric space for the angle. -/
noncomputable instance : MetricSpace (AngleSphere V) where
  dist u v := angle (u.val : V) v.val
  dist_self u := angle_self (ne_zero_of_mem_unit_sphere u.val)
  dist_comm u v := angle_comm _ _
  dist_triangle u v w := angle_le_angle_add_angle _ _ _
  eq_of_dist_eq_zero {u v} h :=
    AngleSphere.ext <| Subtype.ext <| eq_of_angle_eq_zero_of_norm_eq h (by simp)

/-- The distance of the angle sphere is the angle. -/
theorem dist_def (u v : AngleSphere V) : dist u v = angle (u.val : V) v.val :=
  (rfl)

theorem dist_le_pi (u v : AngleSphere V) : dist u v ≤ π :=
  angle_le_pi _ _

/-- The inner product of two unit vectors is the cosine of their distance. -/
theorem cos_dist (u v : AngleSphere V) : cos (dist u v) = inner ℝ (u.val : V) v.val := by
  rw [dist_def, inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere _)
    (norm_eq_of_mem_sphere _)]

/-- The chord of the angle `θ` is `2 sin (θ / 2)`. -/
theorem dist_val_val (u v : AngleSphere V) : dist u.val v.val = 2 * sin (dist u v / 2) := by
  have hsin : 0 ≤ sin (dist u v / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [dist_le_pi u v, pi_nonneg])
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
    norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, ← cos_dist, mul_pow, sin_sq_eq_half_sub,
    mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  ring

/-- The chord is at most the angle. -/
theorem dist_val_le_dist (u v : AngleSphere V) : dist u.val v.val ≤ dist u v := by
  rw [dist_val_val]
  linarith [sin_le (x := dist u v / 2) (by positivity)]

/-- The angle is at most `π / 2` times the chord. -/
theorem dist_le_pi_div_two_mul_dist_val (u v : AngleSphere V) :
    dist u v ≤ π / 2 * dist u.val v.val := by
  have h := mul_le_sin (x := dist u v / 2) (by positivity) (by linarith [dist_le_pi u v])
  rw [dist_val_val]
  calc dist u v = π * (2 / π * (dist u v / 2)) := by field_simp
    _ ≤ π * sin (dist u v / 2) := by gcongr
    _ = π / 2 * (2 * sin (dist u v / 2)) := by ring

/-- For small angles the ratio of angle to chord is close to one. -/
private theorem dist_le_mul_dist_val {c : ℝ} (hc : 1 < c) {u v : AngleSphere V}
    (h₁ : dist u v ≤ 1) (h : dist u v ≤ (c - 1) / c) : dist u v ≤ c * dist u.val v.val := by
  rcases (dist_nonneg (x := u) (y := v)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have hsin := sin_gt_sub_cube (x := dist u v / 2) (by positivity)
  rw [le_div_iff₀ (by positivity)] at h
  rw [dist_val_val]
  have hsq : dist u v ^ 2 ≤ dist u v := by nlinarith
  have hfac : 1 ≤ c * (1 - dist u v ^ 2 / 24) := by nlinarith
  calc dist u v ≤ dist u v * (c * (1 - dist u v ^ 2 / 24)) := le_mul_of_one_le_right h0.le hfac
    _ = c * (2 * (dist u v / 2 - (dist u v / 2) ^ 3 / 6)) := by ring
    _ ≤ c * (2 * sin (dist u v / 2)) := by gcongr

/-- A path on the chordal unit sphere is at least as long as the angle between its endpoints. -/
theorem edist_le_intrinsicEDist_val (u v : AngleSphere V) :
    edist u v ≤ intrinsicEDist u.val v.val := by
  refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul 1 fun c hc ↦ ?_
  rw [pow_one]
  refine le_mul_intrinsicEDist_of_locally_le
    (d := fun a b : sphere (0 : V) 1 ↦ edist (⟨a⟩ : AngleSphere V) ⟨b⟩)
    (fun _ _ _ ↦ edist_triangle _ _ _) (by positivity) (fun z ↦ ?_) u.val v.val
  -- On a small ball the angle is at most `c` times the chord.
  have hδ : 0 < min 1 ((c - 1) / c) := lt_min one_pos (div_pos (sub_pos.2 hc) (by positivity))
  refine ⟨ball z (min 1 ((c - 1) / c) / π), isOpen_ball, mem_ball_self (div_pos hδ pi_pos),
    fun a ha b hb ↦ ?_⟩
  have hab : dist a b ≤ 2 * (min 1 ((c - 1) / c) / π) :=
    (dist_triangle_right a b z).trans (by linarith [mem_ball.1 ha, mem_ball.1 hb])
  have hsmall : dist (⟨a⟩ : AngleSphere V) ⟨b⟩ ≤ min 1 ((c - 1) / c) :=
    calc dist (⟨a⟩ : AngleSphere V) ⟨b⟩ ≤ π / 2 * dist a b := dist_le_pi_div_two_mul_dist_val _ _
      _ ≤ π / 2 * (2 * (min 1 ((c - 1) / c) / π)) := by gcongr
      _ = min 1 ((c - 1) / c) := by field_simp
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (dist_le_mul_dist_val hc (hsmall.trans (min_le_left _ _)) (hsmall.trans (min_le_right _ _)))

/-- In dimension at least two every unit vector `v` lies on a great circle through `u`, at the
angle between them. -/
private theorem exists_eq_cos_smul_add_sin_smul (h : 1 < Module.rank ℝ V)
    (u v : sphere (0 : V) 1) : ∃ w : sphere (0 : V) 1, inner ℝ (u : V) (w : V) = 0 ∧
      (v : V) = cos (angle (u : V) v) • (u : V) + sin (angle (u : V) v) • (w : V) := by
  have hu : ‖(u : V)‖ = 1 := norm_eq_of_mem_sphere u
  have hv : ‖(v : V)‖ = 1 := norm_eq_of_mem_sphere v
  have hcos : inner ℝ (u : V) (v : V) = cos (angle (u : V) v) :=
    inner_eq_cos_angle_of_norm_eq_one hu hv
  have hnorm : ‖(v : V) - inner ℝ (u : V) v • (u : V)‖ = sin (angle (u : V) v) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg _ _), norm_sub_sq_real, norm_smul, hu, hv,
      real_inner_smul_right, real_inner_comm (u : V) (v : V), sin_sq, ← hcos, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  by_cases hv0 : (v : V) - inner ℝ (u : V) v • (u : V) = 0
  · -- `v = ± u`: any unit vector orthogonal to `u` will do.
    obtain ⟨w, hw, huw⟩ := exists_norm_eq_one_inner_eq_zero_of_one_lt_rank h (u : V)
    refine ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, huw, ?_⟩
    rw [← hnorm, hv0, norm_zero, zero_smul, add_zero, ← hcos]
    exact sub_eq_zero.1 hv0
  · -- Otherwise normalize the part of `v` orthogonal to `u`.
    refine ⟨⟨‖(v : V) - inner ℝ (u : V) v • (u : V)‖⁻¹ • ((v : V) - inner ℝ (u : V) v • (u : V)),
      by simp [norm_smul, norm_ne_zero_iff.2 hv0]⟩, ?_, ?_⟩
    · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu]
      ring
    · rw [← hnorm, smul_inv_smul₀ (norm_ne_zero_iff.2 hv0), ← hcos, add_sub_cancel]

/-- **The angle is the intrinsic metric of the sphere.** In a real inner product space of dimension
at least two, the infimum of the lengths of the paths on the chordal unit sphere from `u` to `v` is
the angle between them. -/
theorem intrinsicEDist_val_val (h : 1 < Module.rank ℝ V) (u v : AngleSphere V) :
    intrinsicEDist u.val v.val = edist u v := by
  refine le_antisymm ?_ (edist_le_intrinsicEDist_val u v)
  obtain ⟨w, hw, hv⟩ := exists_eq_cos_smul_add_sin_smul h u.val v.val
  -- The arc of the great circle from `u` to `v` is parametrized by the angle.
  let γ (t : ℝ) : sphere (0 : V) 1 :=
    ⟨cos t • (u.val : V) + sin t • (w : V),
      mem_sphere_zero_iff_norm.2 (norm_cos_smul_add_sin_smul u.val w hw t)⟩
  have hγ : LipschitzWith 1 γ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    have hin : inner ℝ (γ s : V) (γ t : V) = cos (s - t) := by
      have hw' : inner ℝ (w : V) (u.val : V) = 0 := by rwa [real_inner_comm]
      simp only [γ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, hw, hw', cos_sub]
      ring
    have hsq : dist (γ s) (γ t) ^ 2 ≤ dist s t ^ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hin, norm_eq_of_mem_sphere,
        norm_eq_of_mem_sphere, Real.dist_eq, sq_abs]
      linarith [one_sub_sq_div_two_le_cos (x := s - t)]
    simpa using abs_le_of_sq_le_sq' hsq dist_nonneg |>.2
  have h0 : γ 0 = u.val := Subtype.ext (by simp [γ])
  have h1 : γ (dist u v) = v.val := Subtype.ext hv.symm
  have hle := intrinsicEDist_le_eVariationOn_Icc (dist_nonneg (x := u) (y := v))
    hγ.continuous.continuousOn
  rw [h0, h1] at hle
  calc intrinsicEDist u.val v.val ≤ eVariationOn (γ ∘ id) (Icc 0 (dist u v)) := hle
    _ ≤ (1 : NNReal) * eVariationOn (id : ℝ → ℝ) (Icc 0 (dist u v)) :=
      hγ.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
    _ ≤ (1 : NNReal) * ENNReal.ofReal (dist u v - 0) := by
      gcongr
      simp
    _ = edist u v := by rw [sub_zero, ENNReal.coe_one, one_mul, edist_dist]

end AngleSphere

end TauCeti
