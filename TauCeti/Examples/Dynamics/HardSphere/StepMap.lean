/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Alexander.StepMap.Basic
public import TauCeti.Examples.Dynamics.HardSphere.PairMap
public import TauCeti.Examples.Dynamics.HardSphere.Trajectory
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Dynamics.HardSphere.Trajectory.Invariants
import TauCeti.Examples.Dynamics.HardSphere.CollisionMap.Basic

/-!
# Examples: the step map

* **A head-on collision.** In `ℝᵈ` with `ε = 1`, `R = 1` and `δ = 3`, the state `x₀ = 2e`, `x₁ = 0`,
  `v₀ = −e`, `v₁ = 0`, for a unit vector `e`, is in `S_{3,1}`, and the step map sends it to
  `x₀ = e`, `x₁ = −2e`, `v₀ = 0`, `v₁ = −e` (`TauCeti.Examples.HardSphere.stepMap_headOn`).
* **Every particle is moved once.** On the line with `ε = R = δ = 1`, the positions `0, 2, 20, 22`
  with all velocities `1/10` are in `S_{1,1}`, with the near pairs `{0, 1}` and `{2, 3}`, and the
  step map moves every particle by `1/10` (`TauCeti.Examples.HardSphere.stepMap_twoPairs`).
* **Non-example: a particle near to two others.** On the line with `ε = 10`, `R = 1` and `δ = 3`,
  the first of three spheres at `0, 11, 22` has velocity `1` and the others are at rest. The first
  one hits the second at time `1`, which then hits the third at time `2`. The step map does not give
  the trajectory (`TauCeti.Examples.HardSphere.not_isTrajectory_stepMap_chain`), whichever of its
  two neighbours is taken as the near partner of the second sphere.
* **Non-example: `ε + 2 R δ` below the injectivity radius is not enough.** On the unit torus, of
  injectivity radius `1/2`, with `ε = 3/10`, `R = 1` and `δ = 9/100`, the range `ε + 2 R δ` is
  `12/25`. Two particles at the distance `47/100` with opposite velocities of norm `1` are a near
  pair and not in the domain of their pair map
  (`TauCeti.Examples.HardSphere.UnitTorus.nearPair_notMem_pairMapDomain`).
-/

public section

noncomputable section

open Set

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere FlatPositionSpace _root_.HardSphere

section HeadOn

variable {d : ℕ} {e : EuclideanSpace ℝ (Fin d)}

private theorem headOn_zero : headOn e 0 = ![((2 : ℝ) • e, -e), (0, 0)] := by
  rw [headOn_of_lt zero_lt_one, sub_zero]

/-- The initial state of the head-on collision is in `S_{3,1}` at the diameter `1`. -/
theorem headOn_zero_mem_shortTimeSet (he : ‖e‖ = 1) :
    headOn e 0 ∈ shortTimeSet d 1 3 1 2 := by
  have hdist {i j : Fin 2} (hij : i ≠ j) : dist (headOn e 0 i).1 (headOn e 0 j).1 = 2 := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, by simp [headOn_zero, norm_smul, he],
      by simp [headOn_zero, norm_smul, he], absurd rfl hij]
  have hg : ¬ HasGrazingBy 1 3 ((2 : ℝ) • e) (-e) := fun h ↦ by
    simpa [collisionDiscriminant_headOn he] using
      ((hasGrazingBy_iff_collisionTime zero_le_one).1 h).2.1
  refine mem_shortTimeSet_iff.2 ⟨mem_hardCoreSet_iff.2 fun i j hij ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact one_le_two.trans_eq (hdist hij).symm
  · simp [headOn_zero, he]
  · intro i j k hij hik hjk
    omega
  · intro i j hij
    obtain ⟨hij, hc⟩ := mk_mem_contactPairs.1 hij
    rw [hdist hij] at hc
    norm_num at hc
  · intro i j hij _
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [headOn_zero] using hg
    · rw [← hasGrazingBy_neg_neg]
      simpa [headOn_zero] using hg
    · exact absurd rfl hij

/-- **Check: the step map of a head-on collision** is the two-body motion. -/
theorem stepMap_headOn (he : ‖e‖ = 1) :
    stepMap d 1 (1 + 2 * 1 * 3) 3 (headOn e 0) = headOn e 3 := by
  have h := stepMap_apply_of_dist_le
    (pairwise_nearPairs_of_mem_shortTimeSet (headOn_zero_mem_shortTimeSet he)) (i := 0) (j := 1)
    (by decide) (by simp [headOn_zero, norm_smul, he]; norm_num) 1 3
  rw [headOn_zero, pairMap_headOn he, ← headOn_zero] at h
  have h3 : headOn e 3 = ![(e, 0), ((-2 : ℝ) • e, -e)] := by
    rw [headOn_of_ge (by norm_num)]
    norm_num
  rw [h3]
  exact funext (Fin.forall_fin_two.2 h)

end HeadOn

section Line

/-- The coordinates `0, 2, 20, 22` of four particles. -/
def pairCoord : Fin 4 → ℝ := ![0, 2, 20, 22]

theorem pairCoord_def : pairCoord = ![0, 2, 20, 22] :=
  (rfl)

/-- Four particles on the line at `0, 2, 20, 22` with velocity `1/10`. -/
def twoPairs : Fin 4 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ (linePoint (pairCoord i), linePoint (1 / 10))

theorem twoPairs_apply (i : Fin 4) :
    twoPairs i = (linePoint (pairCoord i), linePoint (1 / 10)) :=
  (rfl)

/-- The four particles are in `S_{1,1}` at the diameter `1`. -/
theorem twoPairs_mem_shortTimeSet :
    twoPairs ∈ shortTimeSet (X := EuclideanSpace ℝ (Fin 1)) 1 1 1 1 4 := by
  have hfar {i j : Fin 4} (hij : i ≠ j) : 2 ≤ dist (twoPairs i).1 (twoPairs j).1 := by
    simp only [twoPairs, PiLp.dist_single_same, Real.dist_eq, pairCoord]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [abs_of_pos, abs_of_neg]
  refine mem_shortTimeSet_iff.2 ⟨mem_hardCoreSet_iff.2 fun i j hij ↦ ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hfar hij]
  · simp [twoPairs, linePoint]
    norm_num
  · intro i j k hij hik hjk
    simp only [twoPairs, PiLp.dist_single_same, Real.dist_eq, pairCoord]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | norm_num [abs_of_pos, abs_of_neg]
  · intro i j hij
    obtain ⟨hij, hc⟩ := mk_mem_contactPairs.1 hij
    linarith [hfar hij]
  · intro i j _ _ h
    exact (hasGrazingBy_iff.1 h).1 (by simp [twoPairs])

/-- **Check: the step map moves every particle once.** In both near pairs the two particles have the
same velocity, and every particle moves by `1/10`. -/
theorem stepMap_twoPairs :
    stepMap 1 1 (1 + 2 * 1 * 1) 1 twoPairs =
      fun i ↦ (linePoint (pairCoord i + 1 / 10), linePoint (1 / 10)) := by
  have hn (i j : Fin 4) : ¬ HasCollisionBy 1 1 (shortLift ((twoPairs i).1 - (twoPairs j).1))
      ((twoPairs i).2 - (twoPairs j).2) := fun h ↦ h.ne_zero (by simp [twoPairs])
  have hfree (i : Fin 4) : stepMap 1 1 (1 + 2 * 1 * 1) 1 twoPairs i =
      freeFlow 1 (EuclideanSpace ℝ (Fin 1)) 4 1 twoPairs i := by
    by_cases h : nearPartner (1 + 2 * 1 * 1) twoPairs i = i
    · exact stepMap_apply_of_nearPartner_eq_self h 1 1
    · rw [stepMap_apply_of_nearPartner_ne_self h, pairMap_apply_left_of_not_hasCollisionBy (hn _ _)]
  funext i
  rw [hfree, freeFlow_apply]
  simp [twoPairs, ← PiLp.single_add]

/-- Three particles on the line at `0, 11, 22`, the first one with velocity `1` and the others at
rest. -/
def chain : Fin 3 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  ![(linePoint 0, linePoint 1), (linePoint 11, 0), (linePoint 22, 0)]

theorem chain_def : chain = ![(linePoint 0, linePoint 1), (linePoint 11, 0), (linePoint 22, 0)] :=
  (rfl)

private theorem collisionDiscriminant_chain :
    collisionDiscriminant 10 (linePoint (-11)) (linePoint 1) = 100 := by
  rw [collisionDiscriminant_def]
  norm_num [linePoint, PiLp.inner_apply]

private theorem collisionTime_chain : collisionTime 10 (linePoint (-11)) (linePoint 1) = 1 := by
  rw [collisionTime_def, collisionDiscriminant_chain, show (100 : ℝ) = 10 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num [linePoint, PiLp.inner_apply]

/-- The relative motion of the first two particles at the time `3`. -/
private theorem relativeMotion_chain :
    relativeMotion 1 10 3 0 1 chain = (linePoint (-12), linePoint (-1)) := by
  have hc : HasCollisionBy 10 3 (linePoint (-11)) (linePoint 1) := by
    refine (hasCollisionBy_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · norm_num [linePoint, PiLp.inner_apply]
    · rw [collisionDiscriminant_chain]
      norm_num
    · rw [collisionTime_chain]
      norm_num
  have hq : collisionPoint 10 (linePoint (-11)) (linePoint 1) = (10 : ℝ) • linePoint (-1) := by
    rw [collisionPoint_def, collisionTime_chain, one_smul, ← PiLp.single_add,
      ← PiLp.single_smul, smul_eq_mul]
    norm_num
  have hR : (ℝ ∙ (10 : ℝ) • linePoint (-1))ᗮ.reflection (linePoint 1) = linePoint (-1) := by
    have h : linePoint 1 = -linePoint (-1) := by rw [← PiLp.single_neg, neg_neg]
    simp only [Submodule.span_singleton_smul_eq (show IsUnit (10 : ℝ) by norm_num), h, map_neg,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg, neg_neg]
  rw [relativeMotion_def]
  simp only [chain, Matrix.cons_val_zero, Matrix.cons_val_one, shortLift_euclidean,
    ← PiLp.single_sub, sub_zero, zero_sub]
  rw [twoBodyMap_of_hasCollisionBy hc, hq, hR, collisionTime_chain, ← PiLp.single_smul,
    ← PiLp.single_smul, ← PiLp.single_add]
  norm_num

/-- The first two particles after their pair motion for the time `3`. -/
private theorem pairMap_chain : pairMap 1 10 3 0 1 chain 0 = (linePoint 1, 0) ∧
    pairMap 1 10 3 0 1 chain 1 = (linePoint 13, linePoint 1) := by
  constructor
  · rw [pairMap_apply_left, relativeMotion_chain]
    simp only [chain, Matrix.cons_val_zero, Matrix.cons_val_one, shortLift_euclidean,
      cover_euclidean, add_zero, ← PiLp.single_sub, ← PiLp.single_add,
      ← PiLp.single_smul, smul_eq_mul]
    norm_num
  · rw [pairMap_apply_right, relativeMotion_chain]
    simp only [chain, Matrix.cons_val_zero, Matrix.cons_val_one, shortLift_euclidean,
      cover_euclidean, add_zero, ← PiLp.single_sub, ← PiLp.single_add,
      ← PiLp.single_smul, smul_eq_mul]
    norm_num

/-- The two particles at rest do not move in their pair motion. -/
private theorem pairMap_chain_rest (s : ℝ) : pairMap 1 10 s 1 2 chain 1 = (linePoint 11, 0) ∧
    pairMap 1 10 s 1 2 chain 2 = (linePoint 22, 0) := by
  have hn : ¬ HasCollisionBy 10 s (shortLift ((chain 1).1 - (chain 2).1))
      ((chain 1).2 - (chain 2).2) := fun h ↦ h.ne_zero (by simp [chain])
  rw [pairMap_apply_left_of_not_hasCollisionBy hn, pairMap_apply_right_of_not_hasCollisionBy hn]
  simp [freeFlow_apply, chain]

/-- The distances of the three particles. -/
private theorem dist_chain : dist (chain 0).1 (chain 1).1 = 11 ∧ dist (chain 1).1 (chain 2).1 = 11 ∧
    dist (chain 0).1 (chain 2).1 = 22 := by
  simp only [chain, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.dist_single_same, Real.dist_eq]
  norm_num

/-- The outer particles have the middle one as near partner. -/
private theorem nearPartner_chain : nearPartner (10 + 2 * 1 * 3) chain 0 = 1 ∧
    nearPartner (10 + 2 * 1 * 3) chain 2 = 1 := by
  obtain ⟨hd01, hd12, hd02⟩ := dist_chain
  constructor
  · have hne := nearPartner_ne_self_of_dist_le (r := 10 + 2 * 1 * 3) (Z := chain) (i := 0)
      (j := 1) (by decide) (by rw [hd01]; norm_num)
    have hle := dist_nearPartner_le hne
    generalize nearPartner (10 + 2 * 1 * 3) chain 0 = k at hne hle ⊢
    fin_cases k
    · exact absurd rfl hne
    · rfl
    · exact absurd (hd02.symm.trans_le hle) (by norm_num)
  · have hne := nearPartner_ne_self_of_dist_le (r := 10 + 2 * 1 * 3) (Z := chain) (i := 2)
      (j := 1) (by decide) (by rw [dist_comm, hd12]; norm_num)
    have hle := dist_nearPartner_le hne
    generalize nearPartner (10 + 2 * 1 * 3) chain 2 = k at hne hle ⊢
    fin_cases k
    · exact absurd ((hd02.symm.trans (dist_comm _ _)).trans_le hle) (by norm_num)
    · rfl
    · exact absurd rfl hne

/-- **Non-example: with a particle near to two others the step map is not the dynamics.** The three
spheres of diameter `10` at `0, 11, 22` collide one after the other within the time `3`. If the
second sphere moves with the first one, it overlaps with the third one at the time `3`, and if it
moves with the third one, the kinetic energy is lost. -/
theorem not_isTrajectory_stepMap_chain :
    ¬ IsTrajectory 1 10 (Icc 0 3) fun t ↦ stepMap 1 10 (10 + 2 * 1 * 3) t chain := by
  intro h
  obtain ⟨hp0, hp2⟩ := nearPartner_chain
  have h0 (t : ℝ) : stepMap 1 10 (10 + 2 * 1 * 3) t chain 0 = pairMap 1 10 t 0 1 chain 0 := by
    rw [stepMap_apply_of_nearPartner_ne_self (by rw [hp0]; decide), hp0]
  have h2 (t : ℝ) : stepMap 1 10 (10 + 2 * 1 * 3) t chain 2 = (linePoint 22, 0) := by
    rw [stepMap_apply_of_nearPartner_ne_self (by rw [hp2]; decide), hp2, pairMap_swap,
      (pairMap_chain_rest t).2]
  have hne1 := nearPartner_ne_self_of_dist_le (r := 10 + 2 * 1 * 3) (Z := chain) (i := 1)
    (j := 2) (by decide) (by rw [dist_chain.2.1]; norm_num)
  have hcases : nearPartner (10 + 2 * 1 * 3) chain 1 = 0 ∨
      nearPartner (10 + 2 * 1 * 3) chain 1 = 2 := by
    generalize nearPartner (10 + 2 * 1 * 3) chain 1 = k at hne1 ⊢
    fin_cases k
    exacts [.inl rfl, absurd rfl hne1, .inr rfl]
  rcases hcases with hp1 | hp1
  · -- The second sphere ends at `13`, at the distance `9` of the third one.
    have h1 : stepMap 1 10 (10 + 2 * 1 * 3) 3 chain 1 = (linePoint 13, linePoint 1) := by
      rw [stepMap_apply_of_nearPartner_ne_self hne1, hp1, pairMap_swap, pairMap_chain.2]
    have : 10 ≤ dist (stepMap 1 10 (10 + 2 * 1 * 3) 3 chain 1).1
        (stepMap 1 10 (10 + 2 * 1 * 3) 3 chain 2).1 :=
      mem_hardCoreSet_iff.1 (h.mem_hardCoreSet 3 ⟨by norm_num, le_rfl⟩)
        (show (1 : Fin 3) ≠ 2 by decide)
    rw [h1, h2, PiLp.dist_single_same, Real.dist_eq] at this
    norm_num at this
  · -- At the end all spheres are at rest.
    have h1 : stepMap 1 10 (10 + 2 * 1 * 3) 3 chain 1 = (linePoint 11, 0) := by
      rw [stepMap_apply_of_nearPartner_ne_self hne1, hp1, (pairMap_chain_rest 3).1]
    have hE := h.kineticEnergy_eq ordConnected_Icc (s := 0) (t := 3) ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, le_rfl⟩
    have hstart : (stepMap 1 10 (10 + 2 * 1 * 3) 0 chain 0).2 = linePoint 1 := by
      have hn : ¬ HasCollisionBy 10 0 (shortLift ((chain 0).1 - (chain 1).1))
          ((chain 0).2 - (chain 1).2) := fun hc ↦ by
        have := ((hasCollisionBy_iff _ _ _ _).1 hc).2.2
        simp only [chain, Matrix.cons_val_zero, Matrix.cons_val_one, shortLift_euclidean,
          ← PiLp.single_sub, sub_zero, zero_sub] at this
        rw [collisionTime_chain] at this
        norm_num at this
      rw [h0, pairMap_zero_of_not_hasCollisionBy hn]
      simp [chain]
    rw [kineticEnergy_def, kineticEnergy_def, Fin.sum_univ_three, Fin.sum_univ_three, h0 3,
      pairMap_chain.1, h1, h2, h2, hstart] at hE
    have hone : ‖linePoint 1‖ = 1 := by simp [linePoint]
    rw [hone] at hE
    generalize ‖(stepMap 1 10 (10 + 2 * 1 * 3) 0 chain 1).2‖ = y at hE
    norm_num at hE
    nlinarith [sq_nonneg y]

end Line

namespace UnitTorus

/-- Two particles on the unit torus at the distance `47/100` with opposite velocities of
norm `1`. -/
def nearPair : Fin 2 → UnitFlatTorus 2 × EuclideanSpace ℝ (Fin 2) :=
  ![(pt (47 / 100), -EuclideanSpace.single 0 1), (pt 0, EuclideanSpace.single 0 1)]

theorem nearPair_def : nearPair =
    ![(pt (47 / 100), -EuclideanSpace.single 0 1), (pt 0, EuclideanSpace.single 0 1)] :=
  (rfl)

theorem dist_nearPair : dist (nearPair 0).1 (nearPair 1).1 = 47 / 100 := by
  simp only [nearPair, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [dist_eq_norm, pt_sub_pt _ _ 0, norm_pt (by norm_num [abs_of_pos])]
  norm_num [abs_of_pos]

/-- **Non-example: `ε + 2 R δ` below the injectivity radius is not enough.** For `ε = 3/10`, `R = 1`
and `δ = 9/100` the range `ε + 2 R δ` is below the injectivity radius `1/2` of the unit torus, but a
near pair with speeds `R` is not in the domain of its pair map. -/
theorem nearPair_notMem_pairMapDomain :
    ENNReal.ofReal (3 / 10 + 2 * 1 * (9 / 100)) < radius 2 (UnitFlatTorus 2) ∧
      dist (nearPair 0).1 (nearPair 1).1 ≤ 3 / 10 + 2 * 1 * (9 / 100) ∧
      ‖(nearPair 0).2‖ = 1 ∧ ‖(nearPair 1).2‖ = 1 ∧
      nearPair ∉ pairMapDomain 2 (3 / 10) (9 / 100) 0 1 := by
  have hv : ‖(nearPair 0).2 - (nearPair 1).2‖ = 2 := by
    simp only [nearPair, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) - EuclideanSpace.single 0 1 =
      (-2 : ℝ) • EuclideanSpace.single 0 1 by module, norm_smul]
    simp
  refine ⟨?_, ?_, by simp [nearPair], by simp [nearPair], fun h ↦ ?_⟩
  · rw [UnitFlatTorus.radius_eq (by norm_num)]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by norm_num, by norm_num⟩
  · rw [dist_nearPair]
    norm_num
  · have := (mem_pairMapDomain_iff.1 h).2
    rw [dist_nearPair, hv, UnitFlatTorus.radius_eq (by norm_num)] at this
    have := (ENNReal.ofReal_lt_ofReal_iff'.1 this).1
    norm_num at this

end UnitTorus

end TauCeti.Examples.HardSphere
