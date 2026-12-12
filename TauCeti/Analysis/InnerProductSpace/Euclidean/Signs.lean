/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sign changes of Euclidean coordinates

A family of signs `ε : ι → ℤˣ` acts on the coordinates of a real Euclidean vector, negating some
of them. This is an isometry: it preserves the Euclidean norm, and so the spheres centred at the
origin. These are the lifts to the sphere of the sign changes of homogeneous coordinates of real
projective space.

## Main results

* `EuclideanSpace.norm_toLp_signs_smul`: changing the signs of the coordinates preserves the norm.
* `EuclideanSpace.toLp_signs_smul_mem_sphere_zero_iff`: it preserves the spheres centred at the
  origin.
-/

public section

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- Changing the signs of the coordinates of a real Euclidean vector preserves its norm. -/
theorem norm_toLp_signs_smul (ε : ι → ℤˣ) (x : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 (ε • WithLp.ofLp x)‖ = ‖x‖ := by
  have hu (u : ℤˣ) (r : ℝ) : ‖u • r‖ = ‖r‖ := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [hu]

/-- Changing the signs of the coordinates of a real Euclidean vector preserves the spheres centred
at the origin. -/
theorem toLp_signs_smul_mem_sphere_zero_iff {ε : ι → ℤˣ} {x : EuclideanSpace ℝ ι} {r : ℝ} :
    WithLp.toLp 2 (ε • WithLp.ofLp x) ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) r ↔
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) r := by
  rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_toLp_signs_smul]

end EuclideanSpace
