/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.Packing
public import TauCeti.Dynamics.HardSphere.Configurations.ContactNormal
public import TauCeti.Dynamics.HardSphere.PositionSpace.UnitTorus.Norm
import TauCeti.Geometry.Euclidean.Volume.UnitBall

/-!
# Examples: hard-core sets, contacts and packing on the unit torus

Distances on the unit flat torus `𝕋^d = ℝ^d / ℤ^d` are distances of classes, not of chosen
representatives.

* **Hard-core set.** In `𝕋²` with `ε = 0.4`, the positions `π(0.05, 0)` and `π(0.95, 0)` are at
  torus distance `0.1`, so the configuration is not in `hardCoreSet 0.4 2`
  (`TauCeti.Examples.HardSphere.UnitTorus.dist_pos₀₅_pos₉₅`,
  `TauCeti.Examples.HardSphere.UnitTorus.pairConfig_notMem_hardCoreSet`); the representatives
  are at distance `0.9` and would wrongly be accepted
  (`TauCeti.Examples.HardSphere.UnitTorus.norm_sub_representatives₉₅`).
* **Contact normal.** In `𝕋²` with `ε = 0.3`, the positions `π(0.1, 0)` and `π(0.8, 0)` are in
  contact with contact normal `(1, 0)`
  (`TauCeti.Examples.HardSphere.UnitTorus.dist_pos₁_pos₈`,
  `TauCeti.Examples.HardSphere.UnitTorus.contactNormal_pos₁_pos₈`); the difference of the
  representatives is `(−0.7, 0)`, of length `0.7`
  (`TauCeti.Examples.HardSphere.UnitTorus.norm_sub_representatives₈`).
* **Packing needs `ε ≤ 2ρ`.** On the unit circle `𝕋¹` (`ρ = 1/2`, `ω_1 = 2`), with `ε = 3/2`
  the packing threshold is `1/(2 · 3/4) = 2/3 < 1`, yet `hardCoreSet (3/2) 1` is everything
  (`TauCeti.Examples.HardSphere.UnitTorus.packing_threshold_three_halves`); with
  `ε = 1 = 2ρ` the threshold is `1 < 2` and `hardCoreSet 1 2` is empty
  (`TauCeti.Examples.HardSphere.UnitTorus.hardCoreSet_one_two_eq_empty`).
-/

public section

noncomputable section

open Set MeasureTheory TauCeti TauCeti.HardSphere TauCeti.HardSphere.FlatPositionSpace
open scoped ENNReal

namespace TauCeti.Examples.HardSphere.UnitTorus

/-- The class in `𝕋²` of the point `(a, 0)`. -/
abbrev pos (a : ℝ) : UnitFlatTorus 2 :=
  LatticeTorus.mk (FlatTorus.lattice 2) !₂[a, 0]

/-- `π(a, 0) − π(b, 0) = π(a − b + k, 0)` for every integer `k`. -/
theorem pos_sub_pos (a b : ℝ) (k : ℤ) : pos a - pos b = pos (a - b + k) := by
  rw [← map_sub, LatticeTorus.mk_eq_mk_iff]
  have h : !₂[a, 0] - !₂[b, 0] - !₂[a - b + k, (0 : ℝ)] =
      (-k : ℤ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [h]
  exact Submodule.smul_mem _ _ (by exact_mod_cast FlatTorus.single_mem_lattice 0 1)

/-- For `|c| ≤ 1/2`, the class of `(c, 0)` has norm `|c|`. -/
theorem norm_pos {c : ℝ} (hc : |c| ≤ 1 / 2) : ‖pos c‖ = |c| := by
  rw [UnitFlatTorus.norm_mk_of_abs_le_half fun i ↦ by
    fin_cases i
    · simpa using hc
    · simp]
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- **Check: torus distance.** `π(0.05, 0)` and `π(0.95, 0)` are at distance `0.1` in `𝕋²`. -/
theorem dist_pos₀₅_pos₉₅ : dist (pos (1 / 20)) (pos (19 / 20)) = 1 / 10 := by
  rw [dist_eq_norm, pos_sub_pos _ _ 1, norm_pos (by norm_num [abs_of_pos])]
  norm_num [abs_of_pos]

/-- **Check: representatives give the wrong distance.** `‖(0.05, 0) − (0.95, 0)‖ = 0.9`. -/
theorem norm_sub_representatives₉₅ :
    ‖(!₂[1 / 20, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[19 / 20, 0]‖ = 9 / 10 := by
  rw [show (!₂[1 / 20, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[19 / 20, 0] = !₂[-(9 / 10), 0] by
    ext i; fin_cases i <;> norm_num]
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  norm_num [abs_of_pos]

/-- The configuration with positions `π(0.05, 0)` and `π(0.95, 0)` and zero velocities. -/
def pairConfig : Fin 2 → UnitFlatTorus 2 × EuclideanSpace ℝ (Fin 2) :=
  ![(pos (1 / 20), 0), (pos (19 / 20), 0)]

/-- **Check: not in the hard-core set.** With `ε = 0.4`, the configuration with positions
`π(0.05, 0)` and `π(0.95, 0)` is not in `hardCoreSet 0.4 2`. -/
theorem pairConfig_notMem_hardCoreSet : pairConfig ∉ _root_.HardSphere.hardCoreSet (2 / 5) 2 := by
  intro h
  have := _root_.HardSphere.mem_hardCoreSet_iff.1 h (show (0 : Fin 2) ≠ 1 by decide)
  simp only [pairConfig, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [dist_pos₀₅_pos₉₅] at this
  norm_num at this

/-- **Check: contact on the torus.** `π(0.1, 0)` and `π(0.8, 0)` are at distance `0.3` in
`𝕋²`. -/
theorem dist_pos₁_pos₈ : dist (pos (1 / 10)) (pos (4 / 5)) = 3 / 10 := by
  rw [dist_eq_norm, pos_sub_pos _ _ 1, norm_pos (by norm_num [abs_of_pos])]
  norm_num [abs_of_pos]

/-- **Check: the contact normal on the torus.** With `ε = 0.3`, the contact normal of
`π(0.1, 0)` and `π(0.8, 0)` is `(1, 0)`. -/
theorem contactNormal_pos₁_pos₈ :
    contactNormal 2 (3 / 10) (pos (1 / 10)) (pos (4 / 5)) = !₂[1, 0] := by
  have hρ : ‖(!₂[3 / 10, 0] : EuclideanSpace ℝ (Fin 2))‖ₑ < radius 2 (UnitFlatTorus 2) := by
    rw [UnitFlatTorus.radius_eq (by norm_num), ← ofReal_norm]
    refine ENNReal.ofReal_lt_ofReal_iff'.2 ⟨?_, by norm_num⟩
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    norm_num [abs_of_pos]
  rw [contactNormal_def, pos_sub_pos _ _ 1, show (1 / 10 : ℝ) - 4 / 5 + (1 : ℤ) = 3 / 10 by
    norm_num, pos, ← LatticeTorus.cover_eq, shortLift_cover hρ]
  ext i; fin_cases i <;> norm_num

/-- **Check: representatives give the wrong normal.** `(0.1, 0) − (0.8, 0) = (−0.7, 0)`, of
length `0.7`, not `ε = 0.3`. -/
theorem norm_sub_representatives₈ :
    (!₂[1 / 10, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[4 / 5, 0] = !₂[-(7 / 10), 0] ∧
      ‖(!₂[-(7 / 10), 0] : EuclideanSpace ℝ (Fin 2))‖ = 7 / 10 := by
  refine ⟨by ext i; fin_cases i <;> norm_num, ?_⟩
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  norm_num [abs_of_pos]

/-- **Check: packing needs `ε ≤ 2ρ`.** On the unit circle with `ε = 3/2 > 2ρ = 1`, the packing
threshold `vol / (ω_1 (ε/2))` is `2/3 < 1`, yet `hardCoreSet (3/2) 1` is everything. -/
theorem packing_threshold_three_halves :
    2 * radius 1 (UnitFlatTorus 1) < ENNReal.ofReal (3 / 2) ∧
      volume (univ : Set (UnitFlatTorus 1)) /
          (unitBallVolume 1 * ENNReal.ofReal ((3 / 2) / 2) ^ 1) = ENNReal.ofReal (2 / 3) ∧
      _root_.HardSphere.hardCoreSet (X := UnitFlatTorus 1) (V := EuclideanSpace ℝ (Fin 1))
        (3 / 2) 1 = univ := by
  refine ⟨?_, ?_, _root_.HardSphere.hardCoreSet_eq_univ_of_le_one le_rfl⟩
  · rw [UnitFlatTorus.radius_eq one_pos, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by norm_num, by norm_num⟩
  · rw [UnitFlatTorus.volume_univ, unitBallVolume_one, pow_one, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num), one_div, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

/-- **Check: packing at `ε = 2ρ`.** On the unit circle with `ε = 1 = 2ρ`, the threshold is `1`,
and no two positions are at distance at least `1`: `hardCoreSet 1 2` is empty. -/
theorem hardCoreSet_one_two_eq_empty :
    _root_.HardSphere.hardCoreSet (X := UnitFlatTorus 1) (V := EuclideanSpace ℝ (Fin 1)) 1 2 =
      ∅ := by
  refine _root_.HardSphere.hardCoreSet_eq_empty_of_volume_div_lt (d := 1) one_pos
    ?_ ?_
  · rw [UnitFlatTorus.radius_eq one_pos, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [UnitFlatTorus.volume_univ, unitBallVolume_one, pow_one, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

end TauCeti.Examples.HardSphere.UnitTorus
