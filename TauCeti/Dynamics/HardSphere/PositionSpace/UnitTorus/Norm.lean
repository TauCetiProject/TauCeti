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
`UnitAddTorus (Fin d)` carries the supremum of the circle norms. This file computes both at the
centre `(1/2, …, 1/2)` of the unit cube:

* `‖[(1/2, …, 1/2)]‖ = √d / 2` on `𝕋^d`
  (`TauCeti.HardSphere.UnitFlatTorus.norm_mk_half`): every coordinate of a lift differs from an
  integer by at least `1/2`, with equality for the lift itself;
* its image in `UnitAddTorus (Fin d)` has norm `1/2` for `d ≥ 1`
  (`TauCeti.HardSphere.UnitFlatTorus.norm_coordEquiv_mk_half`).

Hence the coordinate identification `TauCeti.HardSphere.UnitFlatTorus.coordEquiv`, a measure
preserving isomorphism of topological groups, is not an isometry in dimension at least two
(`TauCeti.HardSphere.UnitFlatTorus.not_isometry_coordEquiv`). The standard basis vectors are
lattice vectors, so their classes vanish (`TauCeti.HardSphere.UnitFlatTorus.mk_single_one`).
-/

public noncomputable section

open Metric Module Set

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

namespace UnitFlatTorus

/-- The class of a standard basis vector in the unit flat torus is zero. -/
@[simp]
theorem mk_single_one (i : Fin d) :
    LatticeTorus.mk (FlatTorus.lattice d) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  rw [LatticeTorus.mk_eq_zero_iff]
  exact_mod_cast FlatTorus.single_mem_lattice i 1

/-- An integer differs from `1/2` by at least `1/2`. -/
private theorem one_div_four_le_sq_sub (k : ℤ) : 1 / 4 ≤ (1 / 2 - (k : ℝ)) ^ 2 := by
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    nlinarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

/-- **The centre of the unit cube.** In the unit flat torus `𝕋^d`, the class of
`(1/2, …, 1/2)` has norm `√d / 2`. -/
theorem norm_mk_half :
    ‖LatticeTorus.mk (FlatTorus.lattice d) (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ))‖ = √d / 2 := by
  set x : E[d] := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hsq : √(∑ _ : Fin d, (1 / 2 : ℝ) ^ 2) = √d / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (d : ℝ) * (1 / 2) ^ 2 = (√d / 2) ^ 2 by
      rw [div_pow √(d : ℝ), Real.sq_sqrt (Nat.cast_nonneg d)]; ring, Real.sqrt_sq (by positivity)]
  rw [LatticeTorus.coe_mk, QuotientAddGroup.norm_mk]
  refine le_antisymm ?_ ?_
  · refine (infDist_le_dist_of_mem (zero_mem (FlatTorus.lattice d).toAddSubgroup)).trans_eq ?_
    rw [dist_zero_right, EuclideanSpace.norm_eq, ← hsq]
    simp [x]
  · refine (le_infDist ⟨0, zero_mem _⟩).2 fun y hy ↦ ?_
    obtain ⟨k, hk⟩ := Classical.axiomOfChoice (FlatTorus.mem_lattice_iff.1 hy)
    rw [EuclideanSpace.dist_eq, ← hsq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Real.dist_eq, sq_abs, hk i]
    have h := one_div_four_le_sq_sub (k i)
    simp only [x]
    norm_num at h ⊢
    linarith

/-- In `UnitAddTorus (Fin d)`, with the supremum of the circle norms, the image of the centre of
the unit cube has norm `1/2` in positive dimension. -/
theorem norm_coordEquiv_mk_half (hd : 0 < d) :
    ‖coordEquiv d (LatticeTorus.mk (FlatTorus.lattice d) (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)))‖ =
      1 / 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [coordEquiv_mk, WithLp.ofLp_toLp]
  exact (pi_norm_const (ι := Fin d) ((1 / 2 : ℝ) : UnitAddCircle)).trans
    (by rw [AddCircle.norm_half_period_eq, abs_one])

/-- **The coordinate identification is not an isometry.** In dimension at least two, the
identification of `𝕋^d` with `UnitAddTorus (Fin d)` does not preserve distances: at the centre of
the unit cube the Euclidean quotient norm is `√d / 2` and the supremum norm is `1/2`. -/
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
