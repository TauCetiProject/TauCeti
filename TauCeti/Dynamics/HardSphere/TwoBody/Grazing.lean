/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Dynamics.HardSphere.TwoBody.Map
import TauCeti.Dynamics.HardSphere.TwoBody.ExceptionalNull

/-!
# Grazing collisions of two spheres within a time interval

The free relative motion `t ↦ a + t u` of two spheres of diameter `ε` grazes by time `s` if its line
is tangent to the sphere of radius `ε` at a point reached at some time in `[0, s]`
(`TauCeti.HardSphere.HasGrazingBy`). For `ε ≥ 0` this means that `u ≠ 0`, that the reduced
discriminant vanishes and that the collision time lies in `[0, s]`
(`TauCeti.HardSphere.hasGrazingBy_iff_collisionTime`). The pairs `(a, u)` whose motion grazes by
time `s` form a Borel set (`TauCeti.HardSphere.measurableSet_hasGrazingBy`), which is null when
`ε ≠ 0` (`TauCeti.HardSphere.addHaar_hasGrazingBy_eq_zero`).

A two-body motion that starts at distance at least `ε`, with any initial contact outgoing, and does
not graze by time `δ` has only outgoing contacts in `[0, δ]`, and a contact at a positive time is
its collision
(`TauCeti.HardSphere.inner_twoBodyMap_pos_of_norm_eq`).
Grazing collisions are excluded from the dynamics of hard spheres, for which the reflection law is
not a deflection at a grazing contact.
-/

public section

open MeasureTheory Set

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The free relative motion `t ↦ a + t u` with `u ≠ 0` is **grazing by time `s`** for the diameter
`ε`: at some time `t ∈ [0, s]` it is on the sphere of radius `ε` with velocity tangent to the
sphere. -/
def HasGrazingBy (ε s : ℝ) (a u : E) : Prop :=
  u ≠ 0 ∧ ∃ t ∈ Icc 0 s, ‖a + t • u‖ = ε ∧ inner ℝ (a + t • u) u = 0

theorem hasGrazingBy_iff {ε s : ℝ} {a u : E} : HasGrazingBy ε s a u ↔
    u ≠ 0 ∧ ∃ t ∈ Icc 0 s, ‖a + t • u‖ = ε ∧ inner ℝ (a + t • u) u = 0 :=
  Iff.rfl

/-- A motion that grazes by time `s` grazes by every later time. -/
theorem HasGrazingBy.mono {ε s r : ℝ} {a u : E} (h : HasGrazingBy ε s a u) (hsr : s ≤ r) :
    HasGrazingBy ε r a u :=
  let ⟨hu, t, ht, h'⟩ := h
  ⟨hu, t, ⟨ht.1, ht.2.trans hsr⟩, h'⟩

/-- Exchanging the two particles does not change whether their motion grazes. -/
@[simp]
theorem hasGrazingBy_neg_neg {ε s : ℝ} {a u : E} :
    HasGrazingBy ε s (-a) (-u) ↔ HasGrazingBy ε s a u := by
  simp only [hasGrazingBy_iff, ne_eq, neg_eq_zero, smul_neg, ← neg_add, norm_neg, inner_neg_neg]

/-- The reduced discriminant of a grazing motion vanishes. -/
theorem HasGrazingBy.collisionDiscriminant_eq_zero {ε s : ℝ} {a u : E}
    (h : HasGrazingBy ε s a u) : collisionDiscriminant ε a u = 0 := by
  obtain ⟨-, t, -, hn, hi⟩ := h
  have := norm_sq_sub_radius_sq_mul_velocity_sq ε a u t
  rw [hn, hi] at this
  linarith

/-- The time of a grazing contact is the collision time. -/
theorem hasGrazingBy_iff_collisionTime {ε s : ℝ} {a u : E} (hε : 0 ≤ ε) :
    HasGrazingBy ε s a u ↔
      u ≠ 0 ∧ collisionDiscriminant ε a u = 0 ∧ collisionTime ε a u ∈ Icc 0 s := by
  refine ⟨fun h ↦ ⟨h.1, h.collisionDiscriminant_eq_zero, ?_⟩, fun ⟨hu, hD, ht⟩ ↦
    ⟨hu, _, ht, ?_, ?_⟩⟩
  · have hD := h.collisionDiscriminant_eq_zero
    obtain ⟨hu, t, ht, -, hi⟩ := h
    have hi' := inner_collisionPoint_velocity ε a hu
    rw [hD, Real.sqrt_zero, neg_zero, collisionPoint_def, ← hi] at hi'
    rwa [(strictMono_inner_add_smul_self_right a (norm_ne_zero_iff.2 hu)).injective hi']
  · rw [← collisionPoint_def, norm_collisionPoint hε hu hD.ge]
  · rw [← collisionPoint_def, inner_collisionPoint_velocity ε a hu, hD, Real.sqrt_zero, neg_zero]

/-- **Contacts of a motion that does not graze are outgoing**, when an initial contact is, and a
contact at a positive time is a collision at this time. -/
theorem inner_twoBodyMap_pos_of_norm_eq {ε δ t : ℝ} {a u : E} (ha : ε ≤ ‖a‖)
    (ha' : ‖a‖ = ε → 0 < inner ℝ a u) (hg : ¬ HasGrazingBy ε δ a u) (ht : t ∈ Icc 0 δ)
    (h : ‖(twoBodyMap ε t a u).1‖ = ε) :
    0 < inner ℝ (twoBodyMap ε t a u).1 (twoBodyMap ε t a u).2 ∧
      (0 < t → HasCollisionBy ε t a u ∧ collisionTime ε a u = t) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans_eq h
  by_cases hc : HasCollisionBy ε t a u
  · obtain ⟨-, hD, hτ⟩ := (hasCollisionBy_iff ε t a u).1 hc
    have hpos := inner_collisionPoint_reflection_pos hD
    have hq := norm_collisionPoint hε hc.ne_zero hD.le
    have hτt : collisionTime ε a u = t := by
      refine hτ.eq_of_not_lt fun hlt ↦ ?_
      rw [twoBodyMap_of_hasCollisionBy hc] at h
      have hsq := norm_add_smul_sq_real_inner (collisionPoint ε a u)
        ((ℝ ∙ collisionPoint ε a u)ᗮ.reflection u) (t - collisionTime ε a u)
      simp only at h
      rw [h, hq] at hsq
      nlinarith [mul_pos (sub_pos.2 hlt) hpos, sq_nonneg (t - collisionTime ε a u),
        sq_nonneg ‖(ℝ ∙ collisionPoint ε a u)ᗮ.reflection u‖,
        mul_nonneg (sq_nonneg (t - collisionTime ε a u))
          (sq_nonneg ‖(ℝ ∙ collisionPoint ε a u)ᗮ.reflection u‖)]
    refine ⟨?_, fun _ ↦ ⟨hc, hτt⟩⟩
    rw [← hτt, twoBodyMap_collisionTime (hτt.symm ▸ hc)]
    exact hpos
  · rw [twoBodyMap_of_not_hasCollisionBy hc] at h ⊢
    simp only at h ⊢
    have hu : u ≠ 0 := by
      rintro rfl
      simpa using ha' (by simpa using h)
    have hu2 : 0 < ‖u‖ ^ 2 := by positivity
    rcases lt_trichotomy (inner ℝ (a + t • u) u) 0 with hi | hi | hi
    · -- An incoming contact would be a collision by time `t`.
      refine absurd ((hasCollisionBy_iff ε t a u).2 ⟨?_, ?_, collisionTime_le_of_norm_eq hu h⟩) hc
      · rw [inner_add_smul_self_right] at hi
        nlinarith [mul_nonneg ht.1 hu2.le]
      · rw [← collisionDiscriminant_add_smul ε t]
        exact collisionDiscriminant_pos_of_norm_eq h hi.ne
    · exact absurd (hasGrazingBy_iff.2 ⟨hu, t, ht, h, hi⟩) hg
    · refine ⟨hi, fun ht0 ↦ ?_⟩
      -- An outgoing contact at a positive time would be preceded by an overlap.
      exfalso
      set b := a + t • u with hb
      obtain ⟨η, hη0, hηt, hη⟩ : ∃ η, 0 < η ∧ η ≤ t ∧ η * ‖u‖ ^ 2 ≤ inner ℝ b u :=
        ⟨min t (inner ℝ b u / ‖u‖ ^ 2), lt_min ht0 (by positivity), min_le_left _ _,
          (le_div_iff₀ hu2).1 (min_le_right _ _)⟩
      have hle : ε ≤ ‖a + (t - η) • u‖ := by
        have := le_norm_twoBodyMap_fst (u := u) ha (sub_nonneg.2 hηt)
        rwa [twoBodyMap_of_not_hasCollisionBy fun h' ↦ hc (h'.mono (by linarith))] at this
      have hsq := norm_add_smul_sq_real_inner b u (-η)
      rw [show b + (-η) • u = a + (t - η) • u by rw [hb]; module, h] at hsq
      nlinarith [mul_pos hη0 hi, mul_le_mul_of_nonneg_left hη hη0.le]

variable [MeasurableSpace E] [BorelSpace E]

/-- The relative states whose motion grazes by time `s` form a Borel set. -/
theorem measurableSet_hasGrazingBy [SecondCountableTopology E] (ε s : ℝ) :
    MeasurableSet {p : E × E | HasGrazingBy ε s p.1 p.2} := by
  obtain hε | hε := lt_or_ge ε 0
  · -- No motion reaches a sphere of negative radius.
    have hempty : {p : E × E | HasGrazingBy ε s p.1 p.2} = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp ↦ ?_
      obtain ⟨-, t, -, h, -⟩ := hasGrazingBy_iff.1 hp
      exact hε.not_ge ((norm_nonneg (p.1 + t • p.2)).trans_eq h)
    rw [hempty]
    exact .empty
  have hD : Measurable fun p : E × E ↦ collisionDiscriminant ε p.1 p.2 :=
    (contDiff_collisionDiscriminant (n := 0) ε).continuous.measurable
  have ht : Measurable fun p : E × E ↦ collisionTime ε p.1 p.2 := by
    simp only [collisionTime_def]
    fun_prop
  simp only [hasGrazingBy_iff_collisionTime hε]
  exact ((measurableSet_singleton 0).compl.preimage measurable_snd).inter
    (((measurableSet_singleton 0).preimage hD).inter (measurableSet_Icc.preimage ht))

/-- For `ε ≠ 0` the relative states whose motion grazes by time `s` are null for every additive
Haar measure. -/
theorem addHaar_hasGrazingBy_eq_zero [FiniteDimensional ℝ E] (μ : Measure (E × E))
    [μ.IsAddHaarMeasure] {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    μ {p : E × E | HasGrazingBy ε s p.1 p.2} = 0 := by
  refine measure_mono_null (fun p hp ↦ ?_) (addHaar_grazing_nonzeroVelocity_eq_zero μ hε)
  exact ⟨hp.1, hp.collisionDiscriminant_eq_zero⟩

end TauCeti.HardSphere
