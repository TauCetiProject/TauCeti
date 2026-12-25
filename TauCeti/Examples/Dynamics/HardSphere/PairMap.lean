/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PairMap.Basic
public import TauCeti.Examples.Dynamics.HardSphere.UnitTorusContacts
import TauCeti.Examples.Dynamics.HardSphere.CollisionMap.Basic

/-!
# Examples: pair maps

* **A head-on collision.** In `ℝᵈ` with diameter `ε = 1` and a unit vector `e`, the pair map
  `P^{01}_3` sends `x₀ = 2e`, `x₁ = 0`, `v₀ = −e`, `v₁ = 0` to `x₀ = e`, `x₁ = −2e`, `v₀ = 0`,
  `v₁ = −e` (`TauCeti.Examples.HardSphere.pairMap_headOn`). The spheres collide at time `1`.
* **Other particles are not moved.** On the line with `ε = 1`, the pair map `P^{01}_1` sends the
  positions `0, 2, 20` with all velocities `1/10` to `1/10, 21/10, 20`
  (`TauCeti.Examples.HardSphere.pairMap_threeParticles`): the third particle stays at `20`.
* **A collision through the short lift.** On the unit torus with `ε = 3/10`, the particles at
  `π(1/10, 0)` and `π(4/5, 0)` are at contact across the boundary of the unit square. With
  velocities `(−1, 0)` and `0` they collide at once
  (`TauCeti.Examples.HardSphere.pairMap_unitTorus`): for every `s ≥ 0` the pair map `P^{01}_s` stops
  the first particle and moves the second one to `π(4/5 − s, 0)` with velocity `(−1, 0)`. The
  difference `(−7/10, 0)` of the representatives would describe the pair as separating.
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere FlatPositionSpace

section Euclidean

variable {d : ℕ} {e : EuclideanSpace ℝ (Fin d)}

/-- **Check: the pair map of a head-on collision.** -/
theorem pairMap_headOn (he : ‖e‖ = 1) :
    pairMap d 1 3 0 1 ![((2 : ℝ) • e, -e), (0, 0)] = ![(e, 0), ((-2 : ℝ) • e, -e)] := by
  have hrel : relativeMotion d 1 3 0 1 ![((2 : ℝ) • e, -e), (0, 0)] = ((3 : ℝ) • e, e) := by
    simp [relativeMotion_def, twoBodyMap_headOn he]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [pairMap_apply_left, hrel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shortLift_euclidean, cover_euclidean]
    refine Prod.ext ?_ ?_ <;> simp only <;> module
  · rw [pairMap_apply_right, hrel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shortLift_euclidean, cover_euclidean]
    refine Prod.ext ?_ ?_ <;> simp only <;> module

/-- The point of the line with coordinate `c`. -/
abbrev linePoint (c : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 c

/-- The points of the line add by coordinates. -/
theorem linePoint_add (a b : ℝ) : linePoint a + linePoint b = linePoint (a + b) := by
  ext k
  simp [Subsingleton.elim k 0]

/-- The points of the line subtract by coordinates. -/
theorem linePoint_sub (a b : ℝ) : linePoint a - linePoint b = linePoint (a - b) := by
  ext k
  simp [Subsingleton.elim k 0]

/-- The points of the line scale by coordinates. -/
theorem linePoint_smul (c a : ℝ) : c • linePoint a = linePoint (c * a) := by
  ext k
  simp [Subsingleton.elim k 0]

/-- The distance of two points of the line is that of their coordinates. -/
theorem dist_linePoint (a b : ℝ) : dist (linePoint a) (linePoint b) = |a - b| := by
  rw [dist_eq_norm, linePoint_sub]
  simp [linePoint]

/-- **Check: the pair map does not move the other particles.** -/
theorem pairMap_threeParticles :
    pairMap 1 1 1 0 1 ![(linePoint 0, linePoint (1 / 10)), (linePoint 2, linePoint (1 / 10)),
        (linePoint 20, linePoint (1 / 10))] =
      ![(linePoint (1 / 10), linePoint (1 / 10)), (linePoint (21 / 10), linePoint (1 / 10)),
        (linePoint 20, linePoint (1 / 10))] := by
  set Z : Fin 3 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    ![(linePoint 0, linePoint (1 / 10)), (linePoint 2, linePoint (1 / 10)),
      (linePoint 20, linePoint (1 / 10))]
  have hn : ¬ HasCollisionBy 1 1 (shortLift ((Z 0).1 - (Z 1).1)) ((Z 0).2 - (Z 1).2) := fun h ↦
    h.ne_zero (by simp [Z])
  funext k
  fin_cases k
  · refine (pairMap_apply_left_of_not_hasCollisionBy hn).trans ?_
    simp [Z, linePoint_add]
  · refine (pairMap_apply_right_of_not_hasCollisionBy hn).trans ?_
    have h : linePoint 2 + linePoint (1 / 10) = linePoint (21 / 10) := by
      rw [linePoint_add]
      norm_num
    simpa [Z] using h
  · exact pairMap_apply_of_ne _ _ (by decide) (by decide) _

end Euclidean

section Torus

open UnitTorus

/-- The short lift of `π(1/10, 0) − π(4/5, 0)` is `(3/10) e`, with `e = (1, 0)`. -/
theorem shortLift_pt₁_sub_pt₈ :
    shortLift (pt (1 / 10) - pt (4 / 5)) =
      (3 / 10 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) := by
  have h := contactNormal_pt₁_pt₈
  rw [contactNormal_def, inv_smul_eq_iff₀ (by norm_num)] at h
  rw [h]
  ext k
  fin_cases k <;> simp

/-- The relative motion of the particles at `π(1/10, 0)` and `π(4/5, 0)` with velocities `−e` and
`0`, where `e = (1, 0)`: the pair collides at time `0` and separates with relative velocity `e`. -/
theorem relativeMotion_unitTorus {s : ℝ} (hs : 0 ≤ s) :
    relativeMotion 2 (3 / 10) s 0 1
        ![(pt (1 / 10), -EuclideanSpace.single 0 1), (pt (4 / 5), 0)] =
      ((3 / 10 + s) • EuclideanSpace.single 0 1, EuclideanSpace.single 0 1) := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he'
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖(3 / 10 : ℝ) • e‖ = 3 / 10 := by
    rw [norm_smul, he]
    norm_num
  have hin : inner ℝ ((3 / 10 : ℝ) • e) (-e) < 0 := by
    rw [inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    norm_num
  have hc : HasCollisionBy (3 / 10) s ((3 / 10 : ℝ) • e) (-e) :=
    ((hasCollisionBy_zero_iff (by norm_num) hn.ge).2 ⟨hn, hin⟩).mono hs
  have ht := collisionTime_eq_zero_of_norm_eq hn hin
  have hR : (ℝ ∙ (3 / 10 : ℝ) • e)ᗮ.reflection (-e) = e := by
    simp only [Submodule.span_singleton_smul_eq (show IsUnit (3 / 10 : ℝ) by norm_num), map_neg,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg, neg_neg]
  simp only [relativeMotion_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    shortLift_pt₁_sub_pt₈, ← he', sub_zero]
  rw [twoBodyMap_of_hasCollisionBy hc, collisionPoint_eq_self_of_collisionTime_eq_zero ht, ht,
    hR, sub_zero, add_smul]

/-- **Check: a collision through the short lift.** On the unit torus with `ε = 3/10`, the
particles at `π(1/10, 0)` and `π(4/5, 0)` with velocities `(−1, 0)` and `0` collide at time `0`. -/
theorem pairMap_unitTorus {s : ℝ} (hs : 0 ≤ s) :
    pairMap 2 (3 / 10) s 0 1 ![(pt (1 / 10), -EuclideanSpace.single 0 1), (pt (4 / 5), 0)] =
      ![(pt (1 / 10), 0), (pt (4 / 5 - s), -EuclideanSpace.single 0 1)] := by
  have hrel := relativeMotion_unitTorus hs
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [pairMap_apply_left, hrel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shortLift_pt₁_sub_pt₈, ← he]
    refine Prod.ext ?_ ?_
    · simp only
      rw [show (2 : ℝ)⁻¹ • (s • (-e + 0) + ((3 / 10 + s) • e - (3 / 10 : ℝ) • e)) = 0 by module,
        map_zero, add_zero]
    · simp only
      module
  · rw [pairMap_apply_right, hrel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shortLift_pt₁_sub_pt₈, ← he]
    refine Prod.ext ?_ ?_
    · simp only
      rw [show (2 : ℝ)⁻¹ • (s • (-e + 0) - ((3 / 10 + s) • e - (3 / 10 : ℝ) • e)) = -(s • e) by
        module, LatticeTorus.cover_eq, ← map_add]
      congr 1
      ext k
      fin_cases k <;> simp [e, sub_eq_add_neg]
    · simp only
      module

end Torus

end TauCeti.Examples.HardSphere
