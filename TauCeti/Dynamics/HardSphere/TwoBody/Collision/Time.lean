/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Collision time for Euclidean relative motion

A hard-sphere pair in free motion meets when its relative displacement meets the sphere of the
collision radius. For an approaching pair initially outside or on the sphere with nonnegative
reduced discriminant, the smaller quadratic root is the first contact. The unnormalized radial
inner product there
is the negative square root of the reduced discriminant. The contact point, the displacement at
the smaller root, lies on the sphere and depends smoothly on the data at positive discriminant.
The formulas apply in any real inner product space.
-/

public section

open Set
open scoped Topology

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The discriminant for the contact equation, after removing the common factor four. -/
noncomputable def collisionDiscriminant (ε : ℝ) (a u : E) : ℝ :=
  inner ℝ a u ^ 2 - ‖u‖ ^ 2 * (‖a‖ ^ 2 - ε ^ 2)

/-- The reduced discriminant, one quarter of the quadratic discriminant. -/
theorem collisionDiscriminant_def (ε : ℝ) (a u : E) :
    collisionDiscriminant ε a u = inner ℝ a u ^ 2 - ‖u‖ ^ 2 * (‖a‖ ^ 2 - ε ^ 2) := (rfl)

/-- The formula for the smaller root of the squared distance equation when the velocity is nonzero
and the reduced discriminant is nonnegative. -/
noncomputable def collisionTime (ε : ℝ) (a u : E) : ℝ :=
  (-inner ℝ a u - Real.sqrt (collisionDiscriminant ε a u)) / ‖u‖ ^ 2

/-- The explicit smaller-root formula for collision time. -/
theorem collisionTime_def (ε : ℝ) (a u : E) :
    collisionTime ε a u =
      (-inner ℝ a u - Real.sqrt (collisionDiscriminant ε a u)) / ‖u‖ ^ 2 := (rfl)

/-- Completing the square for the relative free trajectory. -/
theorem norm_sq_sub_radius_sq_mul_velocity_sq (ε : ℝ) (a u : E) (t : ℝ) :
    ‖u‖ ^ 2 * (‖a + t • u‖ ^ 2 - ε ^ 2) =
      inner ℝ (a + t • u) u ^ 2 - collisionDiscriminant ε a u := by
  rw [norm_add_smul_sq_real_inner, inner_add_smul_self_right, collisionDiscriminant_def]
  ring

/-- The radial inner product evaluated at the smaller-root formula. -/
@[simp]
theorem inner_collisionTime_velocity (ε : ℝ) (a : E) {u : E} (hu : u ≠ 0) :
    inner ℝ (a + collisionTime ε a u • u) u = -Real.sqrt (collisionDiscriminant ε a u) := by
  rw [inner_add_smul_self_right, collisionTime_def,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 hu))]
  ring

/-- The smaller-root formula is nonnegative for a weakly approaching pair whose initial
displacement has norm at least the nonnegative collision radius. -/
theorem collisionTime_nonneg {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖)
    (happ : inner ℝ a u ≤ 0) :
    0 ≤ collisionTime ε a u := by
  have hc : 0 ≤ ‖a‖ ^ 2 - ε ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hε ha 2)
  have hDb : collisionDiscriminant ε a u ≤ inner ℝ a u ^ 2 := by
    rw [collisionDiscriminant_def]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) hc)
  have hroot : Real.sqrt (collisionDiscriminant ε a u) ≤ -inner ℝ a u := by
    apply (Real.sqrt_le_left (neg_nonneg.mpr happ)).2
    simpa only [neg_sq] using hDb
  rw [collisionTime_def]
  exact div_nonneg (sub_nonneg.mpr hroot) (sq_nonneg _)

/-- The squared distance at the smaller root is the squared collision radius. -/
theorem norm_sq_collisionTime {ε : ℝ} {a u : E} (hu : u ≠ 0)
    (hD : 0 ≤ collisionDiscriminant ε a u) :
    ‖a + collisionTime ε a u • u‖ ^ 2 = ε ^ 2 := by
  have h := norm_sq_sub_radius_sq_mul_velocity_sq ε a u (collisionTime ε a u)
  rw [inner_collisionTime_velocity ε a hu, neg_sq, Real.sq_sqrt hD, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.2 hu)))

/-- The distance at the smaller root is the collision radius. -/
@[simp]
theorem norm_collisionTime {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (hu : u ≠ 0)
    (hD : 0 ≤ collisionDiscriminant ε a u) :
    ‖a + collisionTime ε a u • u‖ = ε :=
  (sq_eq_sq₀ (norm_nonneg _) hε).mp (norm_sq_collisionTime hu hD)

/-- The smaller-root formula is a lower bound for every time satisfying the contact equation. -/
theorem collisionTime_le_of_norm_eq {ε : ℝ} {a u : E} (hu : u ≠ 0)
    {t : ℝ} (ht : ‖a + t • u‖ = ε) :
    collisionTime ε a u ≤ t := by
  have h := norm_sq_sub_radius_sq_mul_velocity_sq ε a u t
  rw [ht, sub_self, mul_zero, eq_comm, sub_eq_zero] at h
  have hlow : -Real.sqrt (collisionDiscriminant ε a u) ≤ inner ℝ (a + t • u) u :=
    Real.neg_sqrt_le_of_sq_le h.le
  rw [← inner_collisionTime_velocity ε a hu, inner_add_smul_self_right,
    inner_add_smul_self_right] at hlow
  exact le_of_mul_le_mul_right (le_of_add_le_add_left hlow)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hu))

/-- For an approaching pair initially outside or on the sphere of a nonnegative collision radius,
with nonnegative reduced discriminant, the smaller root is the least nonnegative contact time. -/
theorem isLeast_collisionTimes {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖)
    (happ : inner ℝ a u < 0) (hD : 0 ≤ collisionDiscriminant ε a u) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ‖a + t • u‖ = ε} (collisionTime ε a u) := by
  have hu : u ≠ 0 := fun he ↦ by simp [he] at happ
  exact ⟨⟨collisionTime_nonneg hε ha happ.le, norm_collisionTime hε hu hD⟩,
    fun _ ht ↦ collisionTime_le_of_norm_eq hu ht.2⟩

/-- A negative discriminant rules out contacts at all times. -/
theorem norm_ne_radius_of_collisionDiscriminant_neg {ε : ℝ} {a u : E}
    (hD : collisionDiscriminant ε a u < 0) (t : ℝ) : ‖a + t • u‖ ≠ ε := by
  intro h
  have he := norm_sq_sub_radius_sq_mul_velocity_sq ε a u t
  rw [h, sub_self, mul_zero] at he
  nlinarith only [he, hD, sq_nonneg (inner ℝ (a + t • u) u)]

/-- A strictly separated pair moving outward has no later contact. -/
theorem norm_ne_radius_of_outgoing {ε : ℝ} {a u : E} (ha : ε < ‖a‖)
    (hout : 0 ≤ inner ℝ a u) {t : ℝ} (ht : 0 ≤ t) : ‖a + t • u‖ ≠ ε := by
  have hzero : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  have hm := monotoneOn_norm_add_smul_of_inner_nonneg hout hzero ht ht
  dsimp only at hm
  rw [zero_smul, add_zero] at hm
  exact (ha.trans_le hm).ne'

/-- The radial inner product at the smaller-root formula is strictly negative exactly when
the reduced discriminant is positive. -/
theorem inner_collisionTime_velocity_lt_zero_iff {ε : ℝ} {a u : E} (hu : u ≠ 0) :
    inner ℝ (a + collisionTime ε a u • u) u < 0 ↔ 0 < collisionDiscriminant ε a u := by
  rw [inner_collisionTime_velocity ε a hu, neg_lt_zero, Real.sqrt_pos]

/-- A positive reduced discriminant forces a nonzero relative velocity. -/
theorem ne_zero_of_collisionDiscriminant_pos {ε : ℝ} {a u : E}
    (hD : 0 < collisionDiscriminant ε a u) : u ≠ 0 :=
  fun h ↦ by simp [collisionDiscriminant_def, h] at hD

/-- The relative displacement at the smaller contact root. -/
noncomputable def collisionPoint (ε : ℝ) (a u : E) : E :=
  a + collisionTime ε a u • u

/-- The contact point is the displacement at the smaller root of the contact equation. -/
theorem collisionPoint_def (ε : ℝ) (a u : E) :
    collisionPoint ε a u = a + collisionTime ε a u • u := (rfl)

/-- The contact point lies on the sphere of the collision radius. -/
theorem norm_sq_collisionPoint {ε : ℝ} {a u : E} (hu : u ≠ 0)
    (hD : 0 ≤ collisionDiscriminant ε a u) : ‖collisionPoint ε a u‖ ^ 2 = ε ^ 2 :=
  norm_sq_collisionTime hu hD

/-- The contact point has norm equal to a nonnegative collision radius. -/
@[simp]
theorem norm_collisionPoint {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (hu : u ≠ 0)
    (hD : 0 ≤ collisionDiscriminant ε a u) : ‖collisionPoint ε a u‖ = ε :=
  norm_collisionTime hε hu hD

/-- The radial inner product at the contact point is the negative square root of the reduced
discriminant. -/
@[simp]
theorem inner_collisionPoint_velocity (ε : ℝ) (a : E) {u : E} (hu : u ≠ 0) :
    inner ℝ (collisionPoint ε a u) u = -Real.sqrt (collisionDiscriminant ε a u) :=
  inner_collisionTime_velocity ε a hu

/-- The radial inner product at the contact point is strictly negative exactly when the reduced
discriminant is positive. -/
theorem inner_collisionPoint_velocity_lt_zero_iff {ε : ℝ} {a u : E} (hu : u ≠ 0) :
    inner ℝ (collisionPoint ε a u) u < 0 ↔ 0 < collisionDiscriminant ε a u :=
  inner_collisionTime_velocity_lt_zero_iff hu

/-- The reduced discriminant is a smooth function of the relative displacement and velocity. -/
theorem contDiff_collisionDiscriminant {n : WithTop ℕ∞} (ε : ℝ) :
    ContDiff ℝ n (fun p : E × E ↦ collisionDiscriminant ε p.fst p.snd) := by
  simp only [collisionDiscriminant_def]
  exact ((contDiff_fst.inner ℝ contDiff_snd).pow 2).sub
    ((contDiff_snd.norm_sq ℝ).mul ((contDiff_fst.norm_sq ℝ).sub contDiff_const))

/-- A positive reduced discriminant persists on a neighbourhood of displacement and velocity. -/
theorem eventually_collisionDiscriminant_pos {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) :
    ∀ᶠ z in 𝓝 p, 0 < collisionDiscriminant ε z.fst z.snd :=
  (isOpen_lt continuous_const (contDiff_collisionDiscriminant (n := 0) ε).continuous).mem_nhds hD

/-- For positive discriminant the collision time depends smoothly on displacement and velocity. -/
theorem contDiffOn_collisionTime {n : WithTop ℕ∞} (ε : ℝ) :
    ContDiffOn ℝ n (fun p : E × E ↦ collisionTime ε p.1 p.2)
      {p | 0 < collisionDiscriminant ε p.1 p.2} := by
  have hi : ContDiff ℝ n (fun p : E × E ↦ inner ℝ p.1 p.2) :=
    contDiff_fst.inner ℝ contDiff_snd
  have hu : ContDiff ℝ n (fun p : E × E ↦ ‖p.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  intro p hp
  have hp' : 0 < collisionDiscriminant ε p.1 p.2 := hp
  have hp2 : p.2 ≠ 0 := ne_zero_of_collisionDiscriminant_pos hp'
  have hs : ContDiffAt ℝ n (fun q : E × E ↦ Real.sqrt (collisionDiscriminant ε q.1 q.2)) p :=
    (Real.contDiffAt_sqrt hp'.ne').comp p (contDiff_collisionDiscriminant ε).contDiffAt
  have h := (hi.neg.contDiffAt.sub hs).div hu.contDiffAt (pow_ne_zero _ (norm_ne_zero_iff.2 hp2))
  simp only [collisionTime_def]
  exact h.contDiffWithinAt

/-- For positive discriminant the contact point depends smoothly on displacement and velocity. -/
theorem contDiffOn_collisionPoint {n : WithTop ℕ∞} (ε : ℝ) :
    ContDiffOn ℝ n (fun p : E × E ↦ collisionPoint ε p.1 p.2)
      {p | 0 < collisionDiscriminant ε p.1 p.2} := by
  simp only [collisionPoint_def]
  exact contDiffOn_fst.add ((contDiffOn_collisionTime ε).smul contDiffOn_snd)

end TauCeti.HardSphere
