/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Collision time for Euclidean relative motion

A hard-sphere pair in free motion meets when its relative displacement meets the sphere of the
collision radius. For an approaching pair initially outside or on the sphere, the smaller
quadratic root is the first contact. At that instant the normal component of relative motion
is the negative square root of the discriminant. These formulas are valid for relative motion in
a real inner product space.
-/

public section

open Set

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The discriminant for the contact equation, after removing the common factor four. -/
noncomputable def collisionDiscriminant (ε : ℝ) (a u : E) : ℝ :=
  inner ℝ a u ^ 2 - ‖u‖ ^ 2 * (‖a‖ ^ 2 - ε ^ 2)

/-- The quadratic discriminant of the squared distance equation. -/
theorem collisionDiscriminant_def (ε : ℝ) (a u : E) :
    collisionDiscriminant ε a u = inner ℝ a u ^ 2 - ‖u‖ ^ 2 * (‖a‖ ^ 2 - ε ^ 2) := (rfl)

/-- The smaller root of the squared distance equation. -/
noncomputable def collisionTime (ε : ℝ) (a u : E) : ℝ :=
  (-inner ℝ a u - Real.sqrt (collisionDiscriminant ε a u)) / ‖u‖ ^ 2

/-- The explicit smaller-root formula for collision time. -/
theorem collisionTime_def (ε : ℝ) (a u : E) :
    collisionTime ε a u =
      (-inner ℝ a u - Real.sqrt (collisionDiscriminant ε a u)) / ‖u‖ ^ 2 := (rfl)

/-- The radial inner product along a relative free trajectory. -/
theorem inner_add_smul_velocity (a u : E) (t : ℝ) :
    inner ℝ (a + t • u) u = inner ℝ a u + t * ‖u‖ ^ 2 := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

private theorem norm_add_smul_sq (a u : E) (t : ℝ) :
    ‖a + t • u‖ ^ 2 = ‖a‖ ^ 2 + 2 * t * inner ℝ a u + t ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Completing the square for the relative free trajectory. -/
theorem norm_sq_sub_radius_sq_mul_velocity_sq (ε : ℝ) (a u : E) (t : ℝ) :
    ‖u‖ ^ 2 * (‖a + t • u‖ ^ 2 - ε ^ 2) =
      inner ℝ (a + t • u) u ^ 2 - collisionDiscriminant ε a u := by
  rw [norm_add_smul_sq, inner_add_smul_velocity, collisionDiscriminant_def]
  ring

/-- The radial inner product at the smaller root. -/
theorem inner_collisionTime_velocity (ε : ℝ) (a : E) {u : E} (hu : u ≠ 0) :
    inner ℝ (a + collisionTime ε a u • u) u = -Real.sqrt (collisionDiscriminant ε a u) := by
  rw [inner_add_smul_velocity, collisionTime_def,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 hu))]
  ring

/-- For an approaching pair with nonnegative discriminant, the smaller root is nonnegative
when the initial displacement has norm at least the collision radius. -/
theorem collisionTime_nonneg {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖)
    (happ : inner ℝ a u < 0) (hD : 0 ≤ collisionDiscriminant ε a u) :
    0 ≤ collisionTime ε a u := by
  have hc : 0 ≤ ‖a‖ ^ 2 - ε ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hε ha 2)
  have hDb : collisionDiscriminant ε a u ≤ inner ℝ a u ^ 2 := by
    rw [collisionDiscriminant_def]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) hc)
  have hroot : Real.sqrt (collisionDiscriminant ε a u) ≤ -inner ℝ a u := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (neg_nonneg.mpr happ.le)).mp
    rw [Real.sq_sqrt hD, neg_sq]
    exact hDb
  rw [collisionTime_def]
  exact div_nonneg (sub_nonneg.mpr hroot) (sq_nonneg _)

/-- The distance at the smaller root is the collision radius. -/
theorem norm_collisionTime {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (hu : u ≠ 0)
    (hD : 0 ≤ collisionDiscriminant ε a u) :
    ‖a + collisionTime ε a u • u‖ = ε := by
  have h := norm_sq_sub_radius_sq_mul_velocity_sq ε a u (collisionTime ε a u)
  rw [inner_collisionTime_velocity ε a hu, neg_sq, Real.sq_sqrt hD, sub_self] at h
  have hn := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.2 hu))
  exact (sq_eq_sq₀ (norm_nonneg _) hε).mp (sub_eq_zero.mp hn)

/-- Among times satisfying the contact equation, the smaller root is the least. -/
theorem collisionTime_le_of_norm_eq {ε : ℝ} {a u : E} (hu : u ≠ 0)
    (hD : 0 ≤ collisionDiscriminant ε a u) {t : ℝ} (ht : ‖a + t • u‖ = ε) :
    collisionTime ε a u ≤ t := by
  have h := norm_sq_sub_radius_sq_mul_velocity_sq ε a u t
  rw [ht, sub_self, mul_zero, eq_comm, sub_eq_zero, ← Real.sq_sqrt hD] at h
  have hlow : -Real.sqrt (collisionDiscriminant ε a u) ≤ inner ℝ (a + t • u) u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hpos | hneg
    · rw [hpos]
      linarith only [Real.sqrt_nonneg (collisionDiscriminant ε a u)]
    · exact hneg.ge
  rw [← inner_collisionTime_velocity ε a hu, inner_add_smul_velocity,
    inner_add_smul_velocity] at hlow
  exact le_of_mul_le_mul_right (le_of_add_le_add_left hlow)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hu))

/-- For an initially separated approaching pair, the smaller root is the first future contact. -/
theorem isLeast_collisionTimes {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖)
    (happ : inner ℝ a u < 0) (hD : 0 ≤ collisionDiscriminant ε a u) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ‖a + t • u‖ = ε} (collisionTime ε a u) := by
  have hu : u ≠ 0 := fun he ↦ by simp [he] at happ
  exact ⟨⟨collisionTime_nonneg hε ha happ hD, norm_collisionTime hε hu hD⟩,
    fun _ ht ↦ collisionTime_le_of_norm_eq hu hD ht.2⟩

/-- A negative discriminant rules out contacts at all times. -/
theorem norm_ne_radius_of_collisionDiscriminant_neg {ε : ℝ} {a u : E}
    (hD : collisionDiscriminant ε a u < 0) (t : ℝ) : ‖a + t • u‖ ≠ ε := by
  intro h
  have he := norm_sq_sub_radius_sq_mul_velocity_sq ε a u t
  rw [h, sub_self, mul_zero] at he
  nlinarith only [he, hD, sq_nonneg (inner ℝ (a + t • u) u)]

/-- An outgoing relative free trajectory has nondecreasing distance at nonnegative times. -/
theorem monotoneOn_norm_add_smul_velocity {a u : E} (hout : 0 ≤ inner ℝ a u) :
    MonotoneOn (fun t : ℝ ↦ ‖a + t • u‖) (Ici 0) := by
  intro s hs t _ hst
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_smul_sq, norm_add_smul_sq]
  have hlinear : 2 * s * inner ℝ a u ≤ 2 * t * inner ℝ a u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by norm_num)) hout
  have hquad : s ^ 2 * ‖u‖ ^ 2 ≤ t ^ 2 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2) (sq_nonneg _)
  exact add_le_add (add_le_add_right hlinear _) hquad

/-- A strictly separated pair moving outward has no later contact. -/
theorem norm_ne_radius_of_outgoing {ε : ℝ} {a u : E} (ha : ε < ‖a‖)
    (hout : 0 ≤ inner ℝ a u) {t : ℝ} (ht : 0 ≤ t) : ‖a + t • u‖ ≠ ε := by
  have hm := monotoneOn_norm_add_smul_velocity hout (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  dsimp only at hm
  rw [zero_smul, add_zero] at hm
  exact (ha.trans_le hm).ne'

/-- The smaller-root impact is nongrazing exactly when the discriminant is positive. -/
theorem inner_collisionTime_velocity_lt_zero_iff {ε : ℝ} {a u : E} (hu : u ≠ 0) :
    inner ℝ (a + collisionTime ε a u • u) u < 0 ↔ 0 < collisionDiscriminant ε a u := by
  rw [inner_collisionTime_velocity ε a hu, neg_lt_zero, Real.sqrt_pos]

/-- For positive discriminant the collision time depends smoothly on displacement and velocity. -/
theorem contDiffOn_collisionTime {n : WithTop ℕ∞} (ε : ℝ) :
    ContDiffOn ℝ n (fun p : E × E ↦ collisionTime ε p.1 p.2)
      {p | 0 < collisionDiscriminant ε p.1 p.2} := by
  have hi : ContDiff ℝ n (fun p : E × E ↦ inner ℝ p.1 p.2) :=
    contDiff_fst.inner ℝ contDiff_snd
  have hu : ContDiff ℝ n (fun p : E × E ↦ ‖p.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  have ha : ContDiff ℝ n (fun p : E × E ↦ ‖p.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have hD : ContDiff ℝ n (fun p : E × E ↦ collisionDiscriminant ε p.1 p.2) := by
    simp only [collisionDiscriminant_def]
    exact (hi.pow 2).sub (hu.mul (ha.sub contDiff_const))
  intro p hp
  have hp' : 0 < collisionDiscriminant ε p.1 p.2 := hp
  have hp2 : p.2 ≠ 0 := fun he ↦ by simp [collisionDiscriminant_def, he] at hp'
  have hs : ContDiffAt ℝ n (fun q : E × E ↦ Real.sqrt (collisionDiscriminant ε q.1 q.2)) p :=
    (Real.contDiffAt_sqrt hp'.ne').comp p hD.contDiffAt
  have h := (hi.neg.contDiffAt.sub hs).div hu.contDiffAt (pow_ne_zero _ (norm_ne_zero_iff.2 hp2))
  simp only [collisionTime_def]
  exact h.contDiffWithinAt

end TauCeti.HardSphere
