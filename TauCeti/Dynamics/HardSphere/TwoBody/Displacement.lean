/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.HardSphere.TwoBody.Map

/-!
# Displacement and exchange symmetry of the two-body map

For a diameter `0 ≤ ε`, an initial displacement with `ε ≤ ‖a‖` and a time `0 ≤ s`, the position of
the two-body map is the time integral of its velocity,
`B_s(a, u)₁ = a + ∫₀ˢ B_r(a, u)₂ dr` (`TauCeti.HardSphere.twoBodyMap_fst_eq_add_integral`). The
relative speed is conserved, so the displacement in time `s` is at most `s ‖u‖`
(`TauCeti.HardSphere.norm_twoBodyMap_fst_sub_le`). From a contact state the motion is free with the
final velocity (`TauCeti.HardSphere.twoBodyMap_fst_sub_smul_snd_of_norm_eq`).

Exchanging the two particles changes the sign of the relative position and velocity, and the
two-body map commutes with this change of sign (`TauCeti.HardSphere.twoBodyMap_neg_neg`).

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reduced discriminant does not change when the position changes sign. -/
@[simp]
theorem collisionDiscriminant_neg_position (ε : ℝ) (a u : E) :
    collisionDiscriminant ε (-a) u = collisionDiscriminant ε a u := by
  simp [collisionDiscriminant_def]

/-- The collision time does not change when position and velocity change sign. -/
@[simp]
theorem collisionTime_neg_neg (ε : ℝ) (a u : E) :
    collisionTime ε (-a) (-u) = collisionTime ε a u := by
  simp [collisionTime_def]

/-- The collision point changes sign with position and velocity. -/
@[simp]
theorem collisionPoint_neg_neg (ε : ℝ) (a u : E) :
    collisionPoint ε (-a) (-u) = -collisionPoint ε a u := by
  simp [collisionPoint_def, neg_add_rev, add_comm]

/-- The collision condition does not change when position and velocity change sign. -/
@[simp]
theorem hasCollisionBy_neg_neg {ε s : ℝ} {a u : E} :
    HasCollisionBy ε s (-a) (-u) ↔ HasCollisionBy ε s a u := by
  simp [hasCollisionBy_iff]

/-- **Exchange symmetry of the two-body map**: `B_s(−a, −u) = −B_s(a, u)`. -/
theorem twoBodyMap_neg_neg (ε s : ℝ) (a u : E) :
    twoBodyMap ε s (-a) (-u) = -twoBodyMap ε s a u := by
  by_cases h : HasCollisionBy ε s a u
  · rw [twoBodyMap_of_hasCollisionBy h, twoBodyMap_of_hasCollisionBy (hasCollisionBy_neg_neg.2 h)]
    have hspan : (ℝ ∙ -collisionPoint ε a u) = ℝ ∙ collisionPoint ε a u := by
      rw [← Set.neg_singleton, Submodule.span_neg]
    simp only [collisionPoint_neg_neg, collisionTime_neg_neg, hspan, map_neg, Prod.neg_mk]
    congr 1
    module
  · rw [twoBodyMap_of_not_hasCollisionBy h,
      twoBodyMap_of_not_hasCollisionBy (hasCollisionBy_neg_neg.not.2 h), Prod.neg_mk]
    congr 1
    module

/-- The velocity of the two-body map is constant before and after the collision, so it is integrable
in time, for an initial displacement with `0 ≤ ε ≤ ‖a‖` and a time `0 ≤ s`; its integral is the
displacement. -/
private theorem intervalIntegrable_and_integral_twoBodyMap_snd [CompleteSpace E] {ε s : ℝ} {a u : E}
    (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) :
    IntervalIntegrable (fun r ↦ (twoBodyMap ε r a u).2) volume 0 s ∧
      (twoBodyMap ε s a u).1 = a + ∫ r in (0 : ℝ)..s, (twoBodyMap ε r a u).2 := by
  by_cases h : HasCollisionBy ε s a u
  · obtain ⟨hi, hD, hts⟩ := (hasCollisionBy_iff ε s a u).1 h
    set t := collisionTime ε a u
    set w := (ℝ ∙ collisionPoint ε a u)ᗮ.reflection u
    have ht₀ : 0 ≤ t := collisionTime_nonneg hε ha hi.le
    -- The velocity is `u` before the collision time `t` and `w` from `t` on.
    have h₁ : EqOn (fun r ↦ (twoBodyMap ε r a u).2) (fun _ ↦ u) (Ioo 0 t) := fun r hr ↦ by
      simp only
      rw [twoBodyMap_of_not_hasCollisionBy fun hc ↦ ((hasCollisionBy_iff _ _ _ _).1 hc).2.2.not_gt
        hr.2]
    have h₂ : EqOn (fun r ↦ (twoBodyMap ε r a u).2) (fun _ ↦ w) (Ioo t s) := fun r hr ↦ by
      simp only
      rw [twoBodyMap_of_hasCollisionBy ((hasCollisionBy_iff _ _ _ _).2 ⟨hi, hD, hr.1.le⟩)]
    have hint₁ : IntervalIntegrable (fun r ↦ (twoBodyMap ε r a u).2) volume 0 t :=
      IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := u))
        (by rw [uIoo_of_le ht₀]; exact h₁.symm)
    have hint₂ : IntervalIntegrable (fun r ↦ (twoBodyMap ε r a u).2) volume t s :=
      IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := w))
        (by rw [uIoo_of_le hts]; exact h₂.symm)
    refine ⟨hint₁.trans hint₂, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
      intervalIntegral.integral_congr_Ioo_of_le ht₀ h₁,
      intervalIntegral.integral_congr_Ioo_of_le hts h₂, twoBodyMap_of_hasCollisionBy h,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    -- Name the collision time and the reflected velocity in the goal, for `module`.
    change collisionPoint ε a u + (s - t) • w = _
    rw [collisionPoint_def]
    dsimp only [t]
    module
  · have h' : EqOn (fun r ↦ (twoBodyMap ε r a u).2) (fun _ ↦ u) (Ioo 0 s) := fun r hr ↦ by
      simp only
      rw [twoBodyMap_of_not_hasCollisionBy fun hc ↦ h (hc.mono hr.2.le)]
    refine ⟨IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := u))
      (by rw [uIoo_of_le hs]; exact h'.symm), ?_⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le hs h', twoBodyMap_of_not_hasCollisionBy h,
      intervalIntegral.integral_const, sub_zero]

/-- The velocity of the two-body map is integrable in time, for an initial displacement with
`0 ≤ ε ≤ ‖a‖` and a time `0 ≤ s`. -/
theorem intervalIntegrable_twoBodyMap_snd [CompleteSpace E] {ε s : ℝ} {a u : E} (hε : 0 ≤ ε)
    (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) :
    IntervalIntegrable (fun r ↦ (twoBodyMap ε r a u).2) volume 0 s :=
  (intervalIntegrable_and_integral_twoBodyMap_snd hε ha hs).1

/-- **The displacement of the two-body map is the time integral of its velocity**, for an initial
displacement with `0 ≤ ε ≤ ‖a‖` and a time `0 ≤ s`. -/
theorem twoBodyMap_fst_eq_add_integral [CompleteSpace E] {ε s : ℝ} {a u : E} (hε : 0 ≤ ε)
    (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) :
    (twoBodyMap ε s a u).1 = a + ∫ r in (0 : ℝ)..s, (twoBodyMap ε r a u).2 :=
  (intervalIntegrable_and_integral_twoBodyMap_snd hε ha hs).2

/-- The two-body map moves the relative position by at most `s ‖u‖` in time `s`. -/
theorem norm_twoBodyMap_fst_sub_le {ε s : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) :
    ‖(twoBodyMap ε s a u).1 - a‖ ≤ s * ‖u‖ := by
  by_cases h : HasCollisionBy ε s a u
  · obtain ⟨hi, -, hts⟩ := (hasCollisionBy_iff ε s a u).1 h
    have ht₀ : 0 ≤ collisionTime ε a u := collisionTime_nonneg hε ha hi.le
    rw [twoBodyMap_of_hasCollisionBy h, collisionPoint_def]
    calc _ = ‖collisionTime ε a u • u + (s - collisionTime ε a u) •
          (ℝ ∙ (a + collisionTime ε a u • u))ᗮ.reflection u‖ := by congr 1; module
      _ ≤ collisionTime ε a u * ‖u‖ + (s - collisionTime ε a u) * ‖u‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg ht₀,
          Real.norm_of_nonneg (sub_nonneg.2 hts)]
      _ = s * ‖u‖ := by ring
  · rw [twoBodyMap_of_not_hasCollisionBy h, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs]

/-- From a contact state, `‖a‖ = ε`, the two-body map is free motion from `a` with the velocity it
ends with: a collision takes place at once. -/
theorem twoBodyMap_fst_sub_smul_snd_of_norm_eq {ε : ℝ} (s : ℝ) {a : E} (ha : ‖a‖ = ε) (u : E) :
    (twoBodyMap ε s a u).1 - s • (twoBodyMap ε s a u).2 = a := by
  by_cases h : HasCollisionBy ε s a u
  · have ht := collisionTime_eq_zero_of_norm_eq ha ((hasCollisionBy_iff ε s a u).1 h).1
    rw [twoBodyMap_of_hasCollisionBy h, collisionPoint_eq_self_of_collisionTime_eq_zero ht, ht,
      sub_zero, add_sub_cancel_right]
  · rw [twoBodyMap_of_not_hasCollisionBy h, add_sub_cancel_right]

end TauCeti.HardSphere
