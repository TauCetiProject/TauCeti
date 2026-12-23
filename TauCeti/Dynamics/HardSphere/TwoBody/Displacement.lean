/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.HardSphere.TwoBody.Map

/-!
# Displacement of the two-body map

For a diameter `0 ≤ ε`, an initial displacement with `ε ≤ ‖a‖` and a time `0 ≤ s`, the position of
the two-body map is the time integral of its velocity,
`B_s(a, u)₁ = a + ∫₀ˢ B_r(a, u)₂ dr` (`TauCeti.HardSphere.twoBodyMap_fst_eq_add_integral`). The
relative speed is conserved, so the displacement in time `s` is at most `s ‖u‖`
(`TauCeti.HardSphere.norm_twoBodyMap_fst_sub_le`), and the position has norm at most `‖a‖ + s ‖u‖`
(`TauCeti.HardSphere.norm_twoBodyMap_fst_le`). From a contact state the motion is free with the
final velocity (`TauCeti.HardSphere.twoBodyMap_fst_sub_smul_snd_of_norm_eq`).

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

/-- The velocity of the two-body map is piecewise constant, for an initial displacement with
`0 ≤ ε ≤ ‖a‖` and a time `0 ≤ s`: it is `u` before some time `t ∈ [0, s]` and some `w` after it,
and the position at time `s` is `a + t u + (s - t) w`. -/
private theorem exists_eqOn_twoBodyMap_snd {ε s : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖)
    (hs : 0 ≤ s) :
    ∃ t w, 0 ≤ t ∧ t ≤ s ∧ EqOn (fun r ↦ (twoBodyMap ε r a u).2) (fun _ ↦ u) (Ioo 0 t) ∧
      EqOn (fun r ↦ (twoBodyMap ε r a u).2) (fun _ ↦ w) (Ioo t s) ∧
      (twoBodyMap ε s a u).1 = a + t • u + (s - t) • w := by
  by_cases h : HasCollisionBy ε s a u
  · obtain ⟨hi, hD, hts⟩ := (hasCollisionBy_iff ε s a u).1 h
    refine ⟨collisionTime ε a u, (ℝ ∙ collisionPoint ε a u)ᗮ.reflection u,
      collisionTime_nonneg hε ha hi.le, hts, fun r hr ↦ ?_, fun r hr ↦ ?_, ?_⟩
    -- The velocity is `u` before the collision time and the reflected velocity from it on.
    · simp only
      rw [twoBodyMap_of_not_hasCollisionBy fun hc ↦ ((hasCollisionBy_iff _ _ _ _).1 hc).2.2.not_gt
        hr.2]
    · simp only
      rw [twoBodyMap_of_hasCollisionBy ((hasCollisionBy_iff _ _ _ _).2 ⟨hi, hD, hr.1.le⟩)]
    · rw [twoBodyMap_of_hasCollisionBy h, collisionPoint_def]
  · refine ⟨s, u, hs, le_rfl, fun r hr ↦ ?_, by simp, ?_⟩
    · simp only
      rw [twoBodyMap_of_not_hasCollisionBy fun hc ↦ h (hc.mono hr.2.le)]
    · rw [twoBodyMap_of_not_hasCollisionBy h, sub_self, zero_smul, add_zero]

/-- The velocity of the two-body map is integrable in time, for an initial displacement with
`0 ≤ ε ≤ ‖a‖` and a time `0 ≤ s`. -/
theorem intervalIntegrable_twoBodyMap_snd {ε s : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖)
    (hs : 0 ≤ s) :
    IntervalIntegrable (fun r ↦ (twoBodyMap ε r a u).2) volume 0 s := by
  obtain ⟨t, w, ht₀, hts, h₁, h₂, -⟩ := exists_eqOn_twoBodyMap_snd hε ha hs
  exact (IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := u))
    (by rw [uIoo_of_le ht₀]; exact h₁.symm)).trans
    (IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := w))
      (by rw [uIoo_of_le hts]; exact h₂.symm))

/-- **The displacement of the two-body map is the time integral of its velocity**, for an initial
displacement with `0 ≤ ε ≤ ‖a‖` and a time `0 ≤ s`. -/
theorem twoBodyMap_fst_eq_add_integral [CompleteSpace E] {ε s : ℝ} {a u : E} (hε : 0 ≤ ε)
    (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) :
    (twoBodyMap ε s a u).1 = a + ∫ r in (0 : ℝ)..s, (twoBodyMap ε r a u).2 := by
  obtain ⟨t, w, ht₀, hts, h₁, h₂, hpos⟩ := exists_eqOn_twoBodyMap_snd hε ha hs
  have hint₁ : IntervalIntegrable (fun r ↦ (twoBodyMap ε r a u).2) volume 0 t :=
    IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := u))
      (by rw [uIoo_of_le ht₀]; exact h₁.symm)
  have hint₂ : IntervalIntegrable (fun r ↦ (twoBodyMap ε r a u).2) volume t s :=
    IntervalIntegrable.congr_uIoo (intervalIntegrable_const (c := w))
      (by rw [uIoo_of_le hts]; exact h₂.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
    intervalIntegral.integral_congr_Ioo_of_le ht₀ h₁,
    intervalIntegral.integral_congr_Ioo_of_le hts h₂,
    intervalIntegral.integral_const, intervalIntegral.integral_const, hpos, sub_zero, add_assoc]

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

/-- The relative position of the two-body map at time `s` has norm at most `‖a‖ + s ‖u‖`. -/
theorem norm_twoBodyMap_fst_le {ε s : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) :
    ‖(twoBodyMap ε s a u).1‖ ≤ ‖a‖ + s * ‖u‖ :=
  (norm_le_norm_add_norm_sub' _ a).trans (add_le_add_right (norm_twoBodyMap_fst_sub_le hε ha hs) _)

/-- From a contact state, `‖a‖ = ε`, the two-body map is free motion from `a` with the velocity it
ends with: a collision, if there is one, happens at time `0`. -/
theorem twoBodyMap_fst_sub_smul_snd_of_norm_eq {ε : ℝ} (s : ℝ) {a : E} (ha : ‖a‖ = ε) (u : E) :
    (twoBodyMap ε s a u).1 - s • (twoBodyMap ε s a u).2 = a := by
  by_cases h : HasCollisionBy ε s a u
  · have ht := collisionTime_eq_zero_of_norm_eq ha ((hasCollisionBy_iff ε s a u).1 h).1
    rw [twoBodyMap_of_hasCollisionBy h, collisionPoint_eq_self_of_collisionTime_eq_zero ht, ht,
      sub_zero, add_sub_cancel_right]
  · rw [twoBodyMap_of_not_hasCollisionBy h, add_sub_cancel_right]

end TauCeti.HardSphere
