/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Alexander.ShortTime

/-!
# Examples: configurations whose motion is pairwise for a short time

Checks of the set `S_{δ,R}` (`TauCeti.HardSphere.shortTimeSet`) for two spheres of diameter `ε = 1`
in the plane, with velocities in the ball of radius `R = 1`.

The spheres at `(2, 1)` and `0` with velocities `(−1, 0)` and `0` graze at time `2`: at that time
the relative position is `(0, 1)`, orthogonal to the relative velocity. So this state is in
`S_{1,1}`, since the grazing contact comes after the time `δ = 1`, and not in `S_{2,1}`
(`TauCeti.Examples.HardSphere.grazingState_mem_shortTimeSet_iff`).
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere FlatPositionSpace _root_.HardSphere

/-- Two spheres at `(2, 1)` and `0` with velocities `(−1, 0)` and `0`. -/
def grazingState : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ![(!₂[2, 1], !₂[-1, 0]), (0, 0)]

/-- The relative motion of the two spheres grazes by time `δ` exactly when `2 ≤ δ`. -/
theorem hasGrazingBy_grazingState_iff {δ : ℝ} :
    HasGrazingBy 1 δ (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 0] ↔ 2 ≤ δ := by
  have hinner (t : ℝ) : inner ℝ ((!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) + t • !₂[-1, 0]) !₂[-1, 0] =
      t - 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, sub_eq_add_neg]
  rw [hasGrazingBy_iff]
  constructor
  · rintro ⟨-, t, ht, -, hi⟩
    rw [hinner] at hi
    linarith [ht.2]
  · intro h
    refine ⟨fun h0 ↦ ?_, 2, ⟨by norm_num, h⟩, ?_, ?_⟩
    · simpa using congrFun (congrArg WithLp.ofLp h0) 0
    · rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    · rw [hinner, sub_self]

/-- **Check: a grazing collision after the time step is allowed, one within it is not.** The
state with positions `(2, 1)`, `0` and velocities `(−1, 0)`, `0` is in `S_{δ,1}` at the diameter `1`
exactly when `δ < 2`. -/
theorem grazingState_mem_shortTimeSet_iff {δ : ℝ} :
    grazingState ∈ shortTimeSet (X := EuclideanSpace ℝ (Fin 2)) 2 1 δ 1 2 ↔ δ < 2 := by
  have hn : ‖(!₂[2, 1] : EuclideanSpace ℝ (Fin 2))‖ = √5 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_two]
  have h5 : (1 : ℝ) < √5 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have h5' : √5 ≤ 3 := Real.sqrt_le_iff.2 (by norm_num)
  have hdist {i j : Fin 2} (hij : i ≠ j) : dist (grazingState i).1 (grazingState j).1 = √5 := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, by simp [grazingState, dist_eq_norm, hn],
      by simp [grazingState, dist_eq_norm, hn], absurd rfl hij]
  rw [mem_shortTimeSet_iff]
  constructor
  · rintro ⟨-, -, -, -, h⟩
    by_contra! h2
    refine h 0 1 (by decide) ?_ ?_
    · rw [hdist (by decide)]
      linarith
    · simpa [grazingState] using hasGrazingBy_grazingState_iff.2 h2
  · intro h
    refine ⟨mem_hardCoreSet_iff.2 fun i j hij ↦ h5.le.trans_eq (hdist hij).symm, ?_, ?_, ?_, ?_⟩
    · simp [grazingState, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · intro i j k hij hik hjk
      omega
    · intro i j hij
      obtain ⟨hij, hc⟩ := mk_mem_contactPairs.1 hij
      exact absurd ((hdist hij).symm.trans hc) h5.ne'
    · intro i j hij _
      have key := hasGrazingBy_grazingState_iff.not.2 (not_le.2 h)
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [grazingState] using key
      · rw [← hasGrazingBy_neg_neg]
        simpa [grazingState] using key
      · exact absurd rfl hij

end TauCeti.Examples.HardSphere
