/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.Complex.Ball.Curvature
import TauCeti.Geometry.Manifold.Complex.Ball.Distance

/-!
# Distances and curvatures in the complex unit ball

These examples check the normalization of the complex hyperbolic metric of the ball on explicit
values.

* The point `tanh t • v`, for a unit vector `v`, has distance `√2 |t|` from the origin, and a point
  of norm `1/2` has distance `(√2 / 2) log 3`.
* In the unit disc the pairs `(0, 1/2)` and `(1/2, 4/5)`, which correspond under a boost, have the
  same distance, although their Euclidean distances `1/2` and `3/10` are different.
* In complex dimension one the sectional curvature is `-2` and the Ricci tensor is `-2 g`. In
  dimension two both `-2` and `-1/2` are sectional curvatures.
-/

open Bundle CovariantDerivative Manifold TauCeti TauCeti.ComplexUnitBall
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped InnerProductSpace

noncomputable section

section Distance

variable {q : Type*} [Fintype q]

/-- The point `tanh t • v` has distance `√2 |t|` from the origin. -/
example (v : Metric.sphere (0 : EuclideanSpace ℂ q) 1) (t : ℝ) :
    dist 0 (radialLine v (√2 * t)) = √2 * |t| := by
  rw [← radialLine_zero v, (isometry_radialLine v).dist_eq, Real.dist_eq, zero_sub, abs_neg,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- A point of norm `1/2` has distance `(√2 / 2) log 3` from the origin. -/
example (x : ComplexUnitBall (EuclideanSpace ℂ q)) (hx : ‖(x : EuclideanSpace ℂ q)‖ = 1 / 2) :
    dist 0 x = √2 / 2 * Real.log 3 := by
  rw [ComplexUnitBall.dist_zero_left, hx, Real.artanh_eq_half_log (by norm_num)]
  norm_num
  ring

/-- The boost `w ↦ (w + 1/2) / (1 + w/2)` of the disc sends `0` and `1/2` to `1/2` and `4/5`. The
two pairs have the same distance. -/
example {x y : ComplexUnitBall (EuclideanSpace ℂ (Fin 1))}
    (hx : (x : EuclideanSpace ℂ (Fin 1)) = EuclideanSpace.single 0 (1 / 2))
    (hy : (y : EuclideanSpace ℂ (Fin 1)) = EuclideanSpace.single 0 (4 / 5)) :
    dist x y = dist 0 x := by
  have h : Real.cosh (dist x y / √2) ^ 2 = Real.cosh (dist 0 x / √2) ^ 2 := by
    have hxy : 1 - inner ℂ (x : EuclideanSpace ℂ (Fin 1)) y = ((3 / 5 : ℝ) : ℂ) := by
      rw [hx, hy, EuclideanSpace.inner_single_left]
      simp only [map_div₀, map_one, map_ofNat, PiLp.single_apply, ite_true]
      push_cast
      norm_num
    rw [cosh_dist_div_sq, cosh_dist_div_sq, hxy, Complex.norm_real, hx, hy, coe_zero]
    norm_num
  rw [sq_eq_sq₀ (Real.cosh_pos _).le (Real.cosh_pos _).le] at h
  refine (div_left_inj₀ (by positivity : √2 ≠ 0)).1 (Real.cosh_strictMonoOn.injOn ?_ ?_ h) <;>
    exact Set.mem_Ici.2 (by positivity)

end Distance

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- In complex dimension one every sectional curvature is `-2`. -/
example (hE : Module.finrank ℂ E = 1) (x : ComplexUnitBall E) {u v : TangentSpace 𝓘(ℝ, E) x}
    (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection 𝓘(ℝ, E) (ComplexUnitBall E)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v = -2 :=
  (((hasConstantSectionalCurvature_iff _ _ _).1
    (hasConstantSectionalCurvature_of_finrank_eq_one hE)) x).sectionalCurvature_eq u v huv

/-- In complex dimension one the Ricci tensor is `-2 g`. -/
example (hE : Module.finrank ℂ E = 1) (x : ComplexUnitBall E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (leviCivitaConnection 𝓘(ℝ, E) (ComplexUnitBall E)).ricciTensor x u v = -2 * ⟪u, v⟫_ℝ := by
  rw [ricciTensor_eq, hE]
  norm_num

/-- In complex dimension two every nonzero tangent vector lies in a plane of sectional curvature
`-2` and in a plane of sectional curvature `-1/2`. -/
example (hE : Module.finrank ℂ E = 2) (x : ComplexUnitBall E) {u : TangentSpace 𝓘(ℝ, E) x}
    (hu : u ≠ 0) :
    (∃ v, (leviCivitaConnection 𝓘(ℝ, E) (ComplexUnitBall E)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v = -2) ∧
    ∃ v, (leviCivitaConnection 𝓘(ℝ, E) (ComplexUnitBall E)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v = -(1 / 2) :=
  ⟨⟨_, sectionalCurvature_ofComplexManifold x hu⟩,
    (exists_sectionalCurvature_eq_neg_half hE.ge x hu).imp fun _ ↦ And.right⟩

end Curvature
