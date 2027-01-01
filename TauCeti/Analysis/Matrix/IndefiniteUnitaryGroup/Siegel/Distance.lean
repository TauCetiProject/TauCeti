/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain.Kernel
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.GeodesicRay
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Siegel
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Horoball

/-!
# The invariant distance in the coordinates of the Siegel domain

Let `e` be a unitary splitting of the coordinates of the complex unit ball, so that
`w ↦ siegelCayley (e w)` maps the ball onto the Siegel domain. In these coordinates the invariant
distance `d` of the ball (`TauCeti.HyperbolicBall`) is

`cosh (d(x, y) / √2) ^ 2 = ‖K(x, y)‖ ^ 2 / (ρ(x) * ρ(y))`,

where `ρ` is the height `TauCeti.siegelHeight` and `K` is the kernel `TauCeti.siegelKernel`.

## Main results

* `TauCeti.cosh_dist_div_sq_eq_siegelKernel` and `TauCeti.sinh_dist_div_sq_eq_siegelKernel`: the
  distance in terms of the kernel and the heights.
* `TauCeti.exists_siegelCayley_toBall_eq` and `TauCeti.siegelCayley_toBall_injective`: every point
  of the Siegel domain comes from exactly one point of the ball.
* `TauCeti.siegelCayley_toBall_radialLine_siegelPole`: the geodesic line from the centre of the ball
  to the pole of `e` is `s ↦ (0, i * exp (√2 * s))`.
-/

public section

open Complex Metric TauCeti.Matrix.indefiniteUnitaryGroup

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-- Every point of the Siegel domain is the Cayley transform of a point of the ball. -/
theorem exists_siegelCayley_toBall_eq {z : E × ℂ} (hz : z ∈ siegelDomain E) :
    ∃ x : HyperbolicBall ℂ q, siegelCayley (e x.toBall) = z := by
  obtain ⟨w, hw, rfl⟩ := siegelCayley_image_ball.ge hz
  exact ⟨⟨⟨e.symm w, by simpa using hw⟩⟩, by simp⟩

/-- A point of the ball is determined by its Cayley transform. -/
theorem siegelCayley_toBall_injective :
    Function.Injective fun x : HyperbolicBall ℂ q ↦ siegelCayley (e x.toBall) := fun x y h ↦
  HyperbolicBall.ext (Subtype.ext (injOn_siegelCayley_comp e x.toBall.property y.toBall.property h))

/-- The radial geodesic line of the ball ending at the pole of `e` is the vertical line above `0` in
the coordinates of the Siegel domain, and has height `exp (√2 * s)` at the time `s`. -/
theorem siegelCayley_toBall_radialLine_siegelPole (s : ℝ) :
    siegelCayley (e (HyperbolicBall.radialLine (siegelPole e) s).toBall) =
      (0, (Real.exp (√2 * s) : ℂ) * I) := by
  have h1 : siegelCayley (e (HyperbolicBall.radialLine (siegelPole e) s).toBall) =
      (0, (((1 + Real.tanh (s / √2)) / (1 - Real.tanh (s / √2)) : ℝ) : ℂ) * I) := by
    rw [HyperbolicBall.coe_toBall_radialLine, map_smul, apply_siegelPole, siegelCayley_apply]
    refine Prod.ext (by simp) ?_
    simp
    ring
  -- Both sides are the horospherical height at the pole of the point at the time `s`.
  have h2 : (1 + Real.tanh (s / √2)) / (1 - Real.tanh (s / √2)) = Real.exp (√2 * s) := by
    rw [← horosphericalHeight_smul_self (𝕜 := ℂ) (norm_eq_of_mem_sphere (siegelPole e))
      (Real.tanh_lt_one _), horosphericalHeight_tanh_smul_self (norm_eq_of_mem_sphere _)]
  rw [h1, h2]

/-- **The invariant distance in the coordinates of the Siegel domain**, in terms of the kernel
`TauCeti.siegelKernel` and the heights. -/
theorem cosh_dist_div_sq_eq_siegelKernel (x y : HyperbolicBall ℂ q) :
    Real.cosh (dist x y / √2) ^ 2 =
      ‖siegelKernel (siegelCayley (e x.toBall)) (siegelCayley (e y.toBall))‖ ^ 2 /
        (siegelHeight (siegelCayley (e x.toBall)) * siegelHeight (siegelCayley (e y.toBall))) := by
  have hs (z : HyperbolicBall ℂ q) : e z.toBall ∈ siegelCayley.source :=
    apply_mem_siegelCayley_source e z.toBall.property
  have hn (z : HyperbolicBall ℂ q) : ‖1 - (e z.toBall).snd‖ ≠ 0 :=
    norm_ne_zero_iff.2 (sub_ne_zero_of_ne (mem_siegelCayley_source.1 (hs z)).symm)
  have hden : (‖1 - (e x.toBall).snd‖ * ‖1 - (e y.toBall).snd‖) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (hn x) (hn y))
  rw [HyperbolicBall.dist_def, cosh_ballDist_div_sq x.norm_toBall_lt_one y.norm_toBall_lt_one,
    siegelKernel_siegelCayley (hs x) (hs y)]
  simp only [siegelHeight_siegelCayley, e.norm_map, e.inner_map_map, norm_div, norm_mul,
    RCLike.norm_conj]
  -- Both sides now have the common denominator of `hden`.
  rw [div_mul_div_comm, ← mul_pow, div_pow, div_div_div_cancel_right₀ hden]

/-- The invariant distance in the coordinates of the Siegel domain, in terms of the hyperbolic sine:
`sinh (d(x, y) / √2) ^ 2 = ‖K(x, y)‖ ^ 2 / (ρ(x) * ρ(y)) - 1`, where `K` is the kernel
`TauCeti.siegelKernel` and `ρ` is the height `TauCeti.siegelHeight`. -/
theorem sinh_dist_div_sq_eq_siegelKernel (x y : HyperbolicBall ℂ q) :
    Real.sinh (dist x y / √2) ^ 2 =
      ‖siegelKernel (siegelCayley (e x.toBall)) (siegelCayley (e y.toBall))‖ ^ 2 /
        (siegelHeight (siegelCayley (e x.toBall)) * siegelHeight (siegelCayley (e y.toBall))) -
          1 := by
  rw [← cosh_dist_div_sq_eq_siegelKernel, Real.cosh_sq]
  ring

end TauCeti
