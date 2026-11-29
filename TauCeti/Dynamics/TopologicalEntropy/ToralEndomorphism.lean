/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import TauCeti.Dynamics.TopologicalEntropy.AdditiveBowen
import Mathlib.Analysis.Normed.Group.Constructions
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Toral Bowen covering estimates in real coordinates

The coordinate quotient carries Lebesgue measure in a unit fundamental box to torus volume
by `TauCeti.UnitAddTorus.map_coe_restrict_pi_Ioc`. It intertwines the real matrix action with
the toral endomorphism by `TauCeti.toralEndomorphism_coe_pi`. The quotient does not
increase any coordinate norm. Hence the Lebesgue volume of a small real Bowen ball bounds the
toral Bowen-ball volume from below. The packing estimate for additive endomorphisms then bounds
spanning numbers. No determinant or invertibility assumption is needed.
-/

public section

namespace TauCeti

open Dynamics ExpGrowth Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Function SetRel

variable {ι : Type*} [Fintype ι]

private theorem norm_coe_unitAddTorus_lt {x : ι → ℝ} {r : ℝ} (h : ‖x‖ < r) :
    ‖fun i ↦ (x i : UnitAddCircle)‖ < r := by
  have hr := (norm_nonneg x).trans_lt h
  refine (pi_norm_lt_iff hr).2 fun i ↦ ?_
  exact QuotientAddGroup.norm_mk_le_norm.trans_lt ((pi_norm_lt_iff hr).1 h i)

variable (A : Matrix ι ι ℤ)

/-- A real Bowen ball centered at zero with radius at most half a period fits inside the
centered fundamental box and has volume at most the toral Bowen-ball volume. -/
theorem volume_bowenBall_mulVec_le_toralEndomorphism {r : ℝ} (hr : r ≤ 1 / 2)
    {n : ℕ} (hn : 0 < n) :
    volume ((dynEntourage (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
      {p | dist p.1 p.2 < r} n).ball 0) ≤
    volume ((dynEntourage (toralEndomorphism A) {p | dist p.1 p.2 < r} n).ball 0) := by
  let L (x : ι → ℝ) := (A.map (Int.castRingHom ℝ)).mulVec x
  let q (x : ι → ℝ) : UnitAddTorus ι := fun i ↦ (x i : UnitAddCircle)
  let B := (dynEntourage L {p | dist p.1 p.2 < r} n).ball 0
  let C := (dynEntourage (toralEndomorphism A) {p | dist p.1 p.2 < r} n).ball 0
  let Q : Set (ι → ℝ) := univ.pi fun _ ↦ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1)
  have hq : MeasurePreserving q (volume.restrict Q) volume := by
    refine ⟨measurable_pi_iff.2 fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i), ?_⟩
    rw [UnitAddTorus.volume_eq_pi_haarAddCircle]
    simpa only [Q, q, Nat.cast_one, one_pow, one_smul] using
      UnitAddTorus.map_coe_restrict_pi_Ioc (fun _ : ι ↦ -(1 / 2)) 1
  have hsem : Function.Semiconj q L (toralEndomorphism A) :=
    fun x ↦ (toralEndomorphism_coe_pi A x).symm
  have hL (k : ℕ) : L^[k] 0 = 0 := iterate_map_zero ((A.map (Int.castRingHom ℝ)).mulVecLin) k
  have htor (k : ℕ) : (toralEndomorphism A)^[k] 0 = 0 :=
    iterate_map_zero (toralEndomorphism A).toAddMonoidHom k
  have hnorm {x : ι → ℝ} (hx : x ∈ B) (k : ℕ) (hk : k < n) : ‖L^[k] x‖ < r := by
    have h := mem_ball_dynEntourage.1 hx k hk
    change dist (L^[k] x) (L^[k] 0) < r at h
    rwa [hL k, dist_zero_right] at h
  have hBC : B ⊆ q ⁻¹' C := by
    intro x hx
    refine mem_ball_dynEntourage.2 fun k hk ↦ ?_
    change dist ((toralEndomorphism A)^[k] (q x)) ((toralEndomorphism A)^[k] 0) < r
    rw [← hsem.iterate_right k x, htor k, dist_zero_right]
    exact norm_coe_unitAddTorus_lt (hnorm hx k hk)
  have hBQ : B ⊆ Q := by
    intro x hx i _
    have h := hnorm hx 0 hn
    rw [Function.iterate_zero_apply] at h
    have hi := (pi_norm_lt_iff ((norm_nonneg x).trans_lt h)).1 h i
    rw [Real.norm_eq_abs] at hi
    change -(1 / 2 : ℝ) < x i ∧ x i ≤ -(1 / 2 : ℝ) + 1
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hi
    exact ⟨by linarith, by linarith⟩
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hC : MeasurableSet C := by
    have h := isOpen.dynEntourage (toralEndomorphism A).continuous
      (isOpen_lt continuous_dist continuous_const : IsOpen {p : UnitAddTorus ι × UnitAddTorus ι |
        dist p.1 p.2 < r}) n
    exact (h.preimage (continuous_id.prodMk continuous_const)).measurableSet
  change volume B ≤ volume C
  rw [← hq.map_eq, Measure.map_apply hq.measurable hC, Measure.restrict_apply' hQ]
  exact measure_mono (subset_inter hBC hBQ)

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
  have he : expGrowthSup (fun n ↦ (b n)⁻¹) ≤ h := by
    change expGrowthSup b⁻¹ ≤ h
    rw [expGrowthSup_inv]
    simpa only [neg_neg] using EReal.neg_le_neg_iff.2 (hV s hs hs')
  refine (expGrowthSup_eventually_monotone ?_).trans he
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply ENNReal.inv_le_inv.2
  refine (volume_bowenBall_mulVec_le_toralEndomorphism A hs' hn).trans (measure_mono ?_)
  exact SetRel.ball_mono (dynEntourage_monotone _ n
    (fun _ hp ↦ lt_of_lt_of_le hp hsr)) 0

end TauCeti
