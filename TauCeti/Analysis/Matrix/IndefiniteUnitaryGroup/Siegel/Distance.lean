/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain.Kernel
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HyperbolicBall
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Siegel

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
* `TauCeti.exists_siegelCayley_toBall_eq`: every point of the Siegel domain comes from the ball.
-/

public section

open Metric TauCeti.Matrix.indefiniteUnitaryGroup

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-- Every point of the Siegel domain is the Cayley transform of a point of the ball. -/
theorem exists_siegelCayley_toBall_eq {z : E × ℂ} (hz : z ∈ siegelDomain E) :
    ∃ x : HyperbolicBall ℂ q, siegelCayley (e x.toBall) = z := by
  obtain ⟨w, hw, rfl⟩ := siegelCayley_image_ball.ge hz
  exact ⟨⟨⟨e.symm w, by simpa using hw⟩⟩, by simp⟩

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
  have hx := hn x
  have hy := hn y
  rw [HyperbolicBall.dist_def, cosh_ballDist_div_sq x.norm_toBall_lt_one y.norm_toBall_lt_one,
    siegelKernel_siegelCayley (hs x) (hs y), siegelHeight_siegelCayley, siegelHeight_siegelCayley,
    e.norm_map, e.norm_map, e.inner_map_map, norm_div, norm_mul, RCLike.norm_conj,
    div_mul_div_comm, div_pow, mul_pow, div_div_div_cancel_right₀ (by positivity)]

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
