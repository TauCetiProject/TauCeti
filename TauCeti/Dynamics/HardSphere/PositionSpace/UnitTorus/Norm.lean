/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.UnitTorus.Coordinates
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Norms on the unit flat torus

The unit flat torus `𝕋^d = ℝ^d / ℤ^d` (`TauCeti.HardSphere.UnitFlatTorus d`) carries the Euclidean
quotient norm, the distance of a lift to the lattice `ℤ^d`, while Mathlib's
`UnitAddTorus (Fin d)` carries the supremum of the circle norms. This file computes the first on
the cube `[-1/2, 1/2]^d` and both at the point `(1/2, …, 1/2)`, the centre of the unit cube
`[0, 1]^d` and a corner of `[-1/2, 1/2]^d`:

* `‖[x]‖ = ‖x‖` on `𝕋^d` for every `x ∈ [-1/2, 1/2]^d`
  (`TauCeti.HardSphere.UnitFlatTorus.norm_mk_of_abs_le_half`): every coordinate of `x` is at least
  as close to `0` as to any integer, so `0` is a nearest lattice vector;
* in particular `‖[(1/2, …, 1/2)]‖ = √d / 2` on `𝕋^d`
  (`TauCeti.HardSphere.UnitFlatTorus.norm_mk_half`);
* its image in `UnitAddTorus (Fin d)` has norm `1/2` for `d ≥ 1`
  (`TauCeti.HardSphere.UnitFlatTorus.norm_coordEquiv_mk_half`).

Hence the coordinate identification `TauCeti.HardSphere.UnitFlatTorus.coordEquiv`, a measure
preserving isomorphism of topological groups, is not an isometry in dimension at least two
(`TauCeti.HardSphere.UnitFlatTorus.not_isometry_coordEquiv`).
-/

public noncomputable section

open Metric Module Set

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

namespace UnitFlatTorus

/-- In the unit flat torus `𝕋^d`, the class of a point of `[-1/2, 1/2]^d` has the Euclidean norm of
the point. -/
theorem norm_mk_of_abs_le_half {x : E[d]} (hx : ∀ i, |x i| ≤ 1 / 2) :
    ‖LatticeTorus.mk (FlatTorus.lattice d) x‖ = ‖x‖ := by
  rw [LatticeTorus.coe_mk]
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm ?_
  rw [QuotientAddGroup.norm_mk]
  refine (le_infDist ⟨0, zero_mem _⟩).2 fun y hy ↦ ?_
  obtain ⟨k, hk⟩ := Classical.axiomOfChoice (FlatTorus.mem_lattice_iff.1 hy)
  rw [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  -- `|x i|` is the circle norm of `x i`, which is at most the norm `|x i - k i|` of a lift.
  rw [Real.dist_eq, Real.norm_eq_abs, hk i,
    ← (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using hx i)]
  have h : ((x i - k i : ℝ) : UnitAddCircle) = x i := by
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨k i, by simp⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (h ▸ QuotientAddGroup.norm_mk_le_norm) 2

/-- **The centre of the unit cube.** In the unit flat torus `𝕋^d`, the class of
`(1/2, …, 1/2)`, the centre of the unit cube `[0, 1]^d`, has norm `√d / 2`. -/
theorem norm_mk_half :
    ‖LatticeTorus.mk (FlatTorus.lattice d) (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))‖ = √d / 2 := by
  rw [norm_mk_of_abs_le_half fun _ ↦ by norm_num, Function.const_def (y := (1 / 2 : ℝ)),
    PiLp.norm_toLp_const (by simp), Fintype.card_fin]
  norm_num [← Real.sqrt_eq_rpow, NNReal.sqrt_eq_rpow, mul_one_div]

/-- In `UnitAddTorus (Fin d)`, with the supremum of the circle norms, the image of the centre
`(1/2, …, 1/2)` of the unit cube `[0, 1]^d` has norm `1/2` in positive dimension. -/
theorem norm_coordEquiv_mk_half (hd : 0 < d) :
    ‖coordEquiv d (LatticeTorus.mk (FlatTorus.lattice d) (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)))‖ =
      1 / 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [coordEquiv_mk, WithLp.ofLp_toLp]
  exact (pi_norm_const (ι := Fin d) ((1 / 2 : ℝ) : UnitAddCircle)).trans
    (by rw [AddCircle.norm_half_period_eq, abs_one])

/-- **The coordinate identification is not an isometry.** In dimension at least two, the
identification of `𝕋^d` with `UnitAddTorus (Fin d)` does not preserve distances: at the centre
`(1/2, …, 1/2)` of the unit cube `[0, 1]^d` the Euclidean quotient norm is `√d / 2` and the
supremum norm is `1/2`. -/
theorem not_isometry_coordEquiv (hd : 2 ≤ d) : ¬Isometry (coordEquiv d) := by
  intro h
  set a := LatticeTorus.mk (FlatTorus.lattice d) (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))
  have hnorm : ‖coordEquiv d a‖ = ‖a‖ := h.norm_map_of_map_zero (map_zero _) a
  rw [norm_coordEquiv_mk_half (by omega), norm_mk_half] at hnorm
  have h1 : √(d : ℝ) = 1 := by linarith
  have h2 : (d : ℝ) = 1 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg d), h1, one_pow]
  have : d = 1 := by exact_mod_cast h2
  omega

end UnitFlatTorus

end TauCeti.HardSphere
