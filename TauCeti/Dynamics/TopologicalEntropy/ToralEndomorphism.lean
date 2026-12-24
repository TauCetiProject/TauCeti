/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.AddCircle.Basic
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import TauCeti.Dynamics.TopologicalEntropy.AdditiveBowen
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Toral Bowen covering estimates in real coordinates

The coordinate quotient carries Lebesgue measure in a unit fundamental box to torus volume
by `TauCeti.UnitAddTorus.map_coe_restrict_pi_Ioc`. It intertwines the real matrix action with
the toral endomorphism by `TauCeti.toralEndomorphism_coe_pi`. The quotient does not
increase any coordinate norm. Hence the Lebesgue volume of a small real Bowen ball bounds the
toral Bowen-ball volume from below. The packing estimate for additive endomorphisms then bounds
spanning numbers. No determinant or invertibility assumption is needed.

For small radii the real and toral Bowen balls have the same volume
(`TauCeti.exists_forall_volume_bowenBall_toralEndomorphism_eq_mulVec`).
-/

public section

namespace TauCeti

open Dynamics ExpGrowth Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Function SetRel

variable {ι : Type*} [Fintype ι]

variable (A : Matrix ι ι ℤ)

/-- The coordinate quotient `ℝ^ι → (ℝ / ℤ)^ι` carries Lebesgue measure on the centered fundamental
box to the volume of the torus. -/
private theorem measurePreserving_coe_centeredBox :
    MeasurePreserving (fun (x : ι → ℝ) i ↦ (x i : UnitAddCircle) : (ι → ℝ) → UnitAddTorus ι)
      (volume.restrict (univ.pi fun _ ↦ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1))) volume := by
  refine ⟨measurable_pi_iff.2 fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i), ?_⟩
  rw [UnitAddTorus.volume_eq_pi_haarAddCircle]
  simpa only [Nat.cast_one, one_pow, one_smul] using
    UnitAddTorus.map_coe_restrict_pi_Ioc (fun _ : ι ↦ -(1 / 2)) 1

/-- The coordinate quotient intertwines the real matrix action with the toral endomorphism. -/
private theorem semiconj_coe_mulVec_toralEndomorphism :
    Function.Semiconj (fun (x : ι → ℝ) i ↦ (x i : UnitAddCircle) : (ι → ℝ) → UnitAddTorus ι)
      (fun x ↦ (A.map (Int.castRingHom ℝ)).mulVec x) (toralEndomorphism A) :=
  fun x ↦ (toralEndomorphism_coe_pi A x).symm

/-- Bowen balls of a toral endomorphism are measurable. -/
private theorem measurableSet_dynEntourage_ball_toralEndomorphism (r : ℝ) (n : ℕ)
    (x : UnitAddTorus ι) :
    MeasurableSet ((dynEntourage (toralEndomorphism A) {p | dist p.1 p.2 < r} n).ball x) := by
  have h := isOpen.dynEntourage (toralEndomorphism A).continuous
    (isOpen_lt continuous_dist continuous_const : IsOpen {p : UnitAddTorus ι × UnitAddTorus ι |
      dist p.1 p.2 < r}) n
  exact (h.preimage (continuous_id.prodMk continuous_const)).measurableSet

/-- A real Bowen ball centered at zero with radius at most half a period fits inside the
centered fundamental box and has volume at most the toral Bowen-ball volume. -/
theorem volume_bowenBall_mulVec_le_toralEndomorphism {r : ℝ} (hr : r ≤ 1 / 2)
    {n : ℕ} (hn : 0 < n) :
    volume ((dynEntourage (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
      {p | dist p.1 p.2 < r} n).ball 0) ≤
    volume ((dynEntourage (toralEndomorphism A) {p | dist p.1 p.2 < r} n).ball 0) := by
  have hq := measurePreserving_coe_centeredBox (ι := ι)
  rw [← hq.map_eq,
    Measure.map_apply hq.measurable (measurableSet_dynEntourage_ball_toralEndomorphism A r n 0),
    Measure.restrict_apply' (.univ_pi fun _ ↦ measurableSet_Ioc)]
  refine measure_mono fun x hx ↦ ?_
  have hnorm : ∀ k < n, ‖(fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)^[k] x‖ < r :=
    (dynEntourage_dist_lt_ball_zero (Matrix.mulVec_zero _) r n).le hx
  refine ⟨(dynEntourage_dist_lt_ball_zero (map_zero (toralEndomorphism A)) r n).ge
    fun k hk ↦ ?_, fun i _ ↦ ?_⟩
  · rw [← (semiconj_coe_mulVec_toralEndomorphism A).iterate_right k x]
    exact norm_coe_unitAddTorus_lt (hnorm k hk)
  · have h := hnorm 0 hn
    rw [Function.iterate_zero_apply] at h
    have hi := (pi_norm_lt_iff ((norm_nonneg x).trans_lt h)).1 h i
    rw [Real.norm_eq_abs] at hi
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hi
    exact ⟨by linarith, by linarith⟩

/-- If the real matrix action maps the ball of radius `r` into the ball of radius half a period,
then the toral Bowen ball of radius `r` centered at zero has volume at most that of the real Bowen
ball: as long as the orbit of a small lift stays small, its norms are those of the orbit in the
torus. -/
theorem volume_bowenBall_toralEndomorphism_le_mulVec {r : ℝ}
    (hA : ∀ x : ι → ℝ, ‖x‖ < r → ‖(A.map (Int.castRingHom ℝ)).mulVec x‖ ≤ 1 / 2) (n : ℕ) :
    volume ((dynEntourage (toralEndomorphism A) {p | dist p.1 p.2 < r} n).ball 0) ≤
    volume ((dynEntourage (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
      {p | dist p.1 p.2 < r} n).ball 0) := by
  have hq := measurePreserving_coe_centeredBox (ι := ι)
  rw [← hq.map_eq,
    Measure.map_apply hq.measurable (measurableSet_dynEntourage_ball_toralEndomorphism A r n 0),
    Measure.restrict_apply' (.univ_pi fun _ ↦ measurableSet_Ioc)]
  refine measure_mono fun x hx ↦ ?_
  obtain ⟨hxC, hxQ⟩ := hx
  set L := fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x
  -- The iterates have the norm of the toral iterates once they are at most `1 / 2`.
  have hlt (k : ℕ) (hk : k < n) (h : ‖L^[k] x‖ ≤ 1 / 2) : ‖L^[k] x‖ < r := by
    have hT : ‖(toralEndomorphism A)^[k] (fun i ↦ (x i : UnitAddCircle))‖ < r :=
      (dynEntourage_dist_lt_ball_zero (map_zero (toralEndomorphism A)) r n).le hxC k hk
    rw [← (semiconj_coe_mulVec_toralEndomorphism A).iterate_right k x] at hT
    rwa [← UnitAddTorus.norm_coe_pi_of_abs_le fun i ↦ (norm_le_pi_norm _ i).trans h]
  refine (dynEntourage_dist_lt_ball_zero (T := L) (Matrix.mulVec_zero _) r n).ge fun k hk ↦ ?_
  induction k with
  | zero =>
    refine hlt 0 hk ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_)
    obtain ⟨hlo, hhi⟩ := hxQ i (mem_univ i)
    rw [Function.iterate_zero_apply, Real.norm_eq_abs]
    exact abs_le.2 ⟨hlo.le, by linarith⟩
  | succ k ih =>
    refine hlt (k + 1) hk ?_
    rw [Function.iterate_succ_apply']
    exact hA _ (ih (Nat.lt_of_succ_lt hk))

/-- For all small radii, the toral Bowen balls centered at zero have the volume of the real Bowen
balls, at every positive horizon. -/
theorem exists_forall_volume_bowenBall_toralEndomorphism_eq_mulVec :
    ∃ r₀ > 0, ∀ r ≤ r₀, ∀ n > 0,
      volume ((dynEntourage (toralEndomorphism A) {p | dist p.1 p.2 < r} n).ball 0) =
        volume ((dynEntourage (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
          {p | dist p.1 p.2 < r} n).ball 0) := by
  have hcont : Continuous fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x :=
    (A.map (Int.castRingHom ℝ)).mulVecLin.continuous_of_finiteDimensional
  obtain ⟨r₁, hr₁, h⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := 0)) (1 / 2)
    (by norm_num)
  simp only [dist_zero_right, Matrix.mulVec_zero] at h
  refine ⟨min r₁ (1 / 2), lt_min hr₁ (by norm_num), fun r hr n hn ↦ le_antisymm ?_ ?_⟩
  · exact volume_bowenBall_toralEndomorphism_le_mulVec A
      (fun x hx ↦ (h (hx.trans_le (hr.trans (min_le_left _ _)))).le) n
  · exact volume_bowenBall_mulVec_le_toralEndomorphism A (hr.trans (min_le_right _ _)) hn

/-- The toral spanning number at twice the radius is bounded by reciprocal Lebesgue volume
of the corresponding small real Bowen ball. -/
theorem coverMincard_toralEndomorphism_le_inv_volume_bowenBall_mulVec {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 2) {n : ℕ} (hn : 0 < n) :
    (coverMincard (toralEndomorphism A) univ {p | dist p.1 p.2 < 2 * r} n).toENNReal ≤
      (volume ((dynEntourage (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
        {p | dist p.1 p.2 < r} n).ball 0))⁻¹ := by
  refine (coverMincard_dist_lt_two_mul_toENNReal_le_inv_measure_dynEntourage_ball
    volume (toralEndomorphism A).toAddMonoidHom (toralEndomorphism A).continuous hr n).trans ?_
  exact ENNReal.inv_le_inv.2 (volume_bowenBall_mulVec_le_toralEndomorphism A hr' hn)

/-- A lower bound on the volume growth of small real Bowen balls bounds the topological
entropy of the toral endomorphism from above. -/
theorem coverEntropy_toralEndomorphism_le_of_expGrowthInf_volume_bowenBall_mulVec
    {h : EReal}
    (hV : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      -h ≤ expGrowthInf fun n ↦ volume ((dynEntourage
        (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
        {p | dist p.1 p.2 < r} n).ball 0)) :
    coverEntropy (toralEndomorphism A) univ ≤ h := by
  refine (coverEntropy_le_iSup_expGrowthSup_inv_measure_dynEntourage_ball
    volume (toralEndomorphism A).toAddMonoidHom (toralEndomorphism A).continuous).trans ?_
  refine iSup₂_le fun r hr ↦ ?_
  let s := min r (1 / 2 : ℝ)
  have hs : 0 < s := lt_min hr (by norm_num)
  have hsr : s ≤ r := min_le_left _ _
  have hs' : s ≤ 1 / 2 := min_le_right _ _
  let b (n : ℕ) := volume ((dynEntourage
    (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
    {p | dist p.1 p.2 < s} n).ball 0)
  have he : expGrowthSup b⁻¹ ≤ h := by
    rw [expGrowthSup_inv]
    simpa only [neg_neg] using EReal.neg_le_neg_iff.2 (hV s hs hs')
  refine (expGrowthSup_eventually_monotone ?_).trans he
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply ENNReal.inv_le_inv.2
  refine (volume_bowenBall_mulVec_le_toralEndomorphism A hs' hn).trans (measure_mono ?_)
  exact SetRel.ball_mono (dynEntourage_monotone _ n
    (fun _ hp ↦ lt_of_lt_of_le hp hsr)) 0

end TauCeti
