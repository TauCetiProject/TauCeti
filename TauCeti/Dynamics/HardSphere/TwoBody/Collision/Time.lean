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

/-- The relative displacement at the smaller contact root. -/
noncomputable def collisionPoint (ε : ℝ) (a u : E) : E :=
  a + collisionTime ε a u • u

/-- The contact point is the displacement at the smaller root of the contact equation. -/
theorem collisionPoint_def (ε : ℝ) (a u : E) :
    collisionPoint ε a u = a + collisionTime ε a u • u := (rfl)

/-- Completing the square for the relative free trajectory. -/
theorem norm_sq_sub_radius_sq_mul_velocity_sq (ε : ℝ) (a u : E) (t : ℝ) :
    ‖u‖ ^ 2 * (‖a + t • u‖ ^ 2 - ε ^ 2) =
      inner ℝ (a + t • u) u ^ 2 - collisionDiscriminant ε a u := by
  rw [norm_add_smul_sq_real_inner, inner_add_smul_self_right, collisionDiscriminant_def]
  ring

/-- The radial inner product evaluated at the smaller-root formula. -/
@[simp]
theorem inner_collisionPoint_velocity (ε : ℝ) (a : E) {u : E} (hu : u ≠ 0) :
    inner ℝ (collisionPoint ε a u) u = -Real.sqrt (collisionDiscriminant ε a u) := by
  rw [collisionPoint_def, inner_add_smul_self_right, collisionTime_def,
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
theorem norm_sq_collisionPoint {ε : ℝ} {a u : E} (hu : u ≠ 0)
    (hD : 0 ≤ collisionDiscriminant ε a u) :
    ‖collisionPoint ε a u‖ ^ 2 = ε ^ 2 := by
  have h := norm_sq_sub_radius_sq_mul_velocity_sq ε a u (collisionTime ε a u)
  rw [← collisionPoint_def, inner_collisionPoint_velocity ε a hu, neg_sq, Real.sq_sqrt hD,
    sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.2 hu)))

/-- The distance at the smaller root is the collision radius. -/
@[simp]
theorem norm_collisionPoint {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (hu : u ≠ 0)
    (hD : 0 ≤ collisionDiscriminant ε a u) :
    ‖collisionPoint ε a u‖ = ε :=
  (sq_eq_sq₀ (norm_nonneg _) hε).mp (norm_sq_collisionPoint hu hD)

/-- The smaller-root formula is a lower bound for every time satisfying the contact equation. -/
theorem collisionTime_le_of_norm_eq {ε : ℝ} {a u : E} (hu : u ≠ 0)
    {t : ℝ} (ht : ‖a + t • u‖ = ε) :
    collisionTime ε a u ≤ t := by
  have h := norm_sq_sub_radius_sq_mul_velocity_sq ε a u t
  rw [ht, sub_self, mul_zero, eq_comm, sub_eq_zero] at h
  have hlow : -Real.sqrt (collisionDiscriminant ε a u) ≤ inner ℝ (a + t • u) u :=
    Real.neg_sqrt_le_of_sq_le h.le
  rw [← inner_collisionPoint_velocity ε a hu, collisionPoint_def] at hlow
  exact (strictMono_inner_add_smul_self_right a (norm_ne_zero_iff.2 hu)).le_iff_le.1 hlow

/-- For a nonzero velocity `u ≠ 0`, strictly inside the collision sphere the squared radial inner
product is smaller than the reduced discriminant. -/
theorem inner_add_smul_sq_lt_collisionDiscriminant {ε : ℝ} {a u : E} (hu : u ≠ 0)
    {s : ℝ} (hs : ‖a + s • u‖ < ε) :
    inner ℝ (a + s • u) u ^ 2 < collisionDiscriminant ε a u := by
  have hin : ‖u‖ ^ 2 * (‖a + s • u‖ ^ 2 - ε ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hu))
      (sub_neg.mpr (pow_lt_pow_left₀ hs (norm_nonneg _) two_ne_zero))
  rw [norm_sq_sub_radius_sq_mul_velocity_sq] at hin
  exact sub_neg.mp hin

/-- Where the squared radial inner product is larger than the reduced discriminant, the free flight
is strictly outside the collision sphere. -/
theorem lt_norm_add_smul_of_collisionDiscriminant_lt {ε : ℝ} {a u : E} {s : ℝ}
    (hs : collisionDiscriminant ε a u < inner ℝ (a + s • u) u ^ 2) : ε < ‖a + s • u‖ := by
  rw [← sub_pos, ← norm_sq_sub_radius_sq_mul_velocity_sq] at hs
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (sub_pos.1 (pos_of_mul_pos_right hs (sq_nonneg _)))

/-- A free flight with nonzero velocity `u ≠ 0` that is strictly inside the collision sphere at
some time has a positive reduced discriminant. -/
theorem collisionDiscriminant_pos_of_norm_add_smul_lt {ε : ℝ} {a u : E} (hu : u ≠ 0)
    {s : ℝ} (hs : ‖a + s • u‖ < ε) : 0 < collisionDiscriminant ε a u :=
  (sq_nonneg _).trans_lt (inner_add_smul_sq_lt_collisionDiscriminant hu hs)

/-- For a nonzero velocity `u ≠ 0`, a time at which the pair is strictly inside the collision
sphere comes strictly after the smaller-root formula. -/
theorem collisionTime_lt_of_norm_add_smul_lt {ε : ℝ} {a u : E} (hu : u ≠ 0)
    {s : ℝ} (hs : ‖a + s • u‖ < ε) :
    collisionTime ε a u < s := by
  -- At time `s` the radial inner product exceeds its value `-√D` at the smaller root.
  have hlow : -Real.sqrt (collisionDiscriminant ε a u) < inner ℝ (a + s • u) u :=
    Real.neg_sqrt_lt_of_sq_lt (inner_add_smul_sq_lt_collisionDiscriminant hu hs)
  rw [← inner_collisionPoint_velocity ε a hu, collisionPoint_def] at hlow
  exact (strictMono_inner_add_smul_self_right a (norm_ne_zero_iff.2 hu)).lt_iff_lt.1 hlow

/-- For an approaching pair initially outside or on the sphere of a nonnegative collision radius,
with nonnegative reduced discriminant, the smaller root is the least nonnegative contact time. -/
theorem isLeast_collisionTimes {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖)
    (happ : inner ℝ a u < 0) (hD : 0 ≤ collisionDiscriminant ε a u) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ‖a + t • u‖ = ε} (collisionTime ε a u) := by
  have hu : u ≠ 0 := fun he ↦ by simp [he] at happ
  refine ⟨⟨collisionTime_nonneg hε ha happ.le, ?_⟩,
    fun _ ht ↦ collisionTime_le_of_norm_eq hu ht.2⟩
  rw [← collisionPoint_def]
  exact norm_collisionPoint hε hu hD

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
  exact (ha.trans_le (norm_le_norm_add_smul_of_inner_nonneg hout ht)).ne'

/-- The radial inner product at the smaller-root formula is strictly negative exactly when
the reduced discriminant is positive. -/
theorem inner_collisionPoint_velocity_lt_zero_iff {ε : ℝ} {a u : E} (hu : u ≠ 0) :
    inner ℝ (collisionPoint ε a u) u < 0 ↔ 0 < collisionDiscriminant ε a u := by
  rw [inner_collisionPoint_velocity ε a hu, neg_lt_zero, Real.sqrt_pos]

/-- A positive reduced discriminant forces a nonzero relative velocity. -/
theorem ne_zero_of_collisionDiscriminant_pos {ε : ℝ} {a u : E}
    (hD : 0 < collisionDiscriminant ε a u) : u ≠ 0 :=
  fun h ↦ by simp [collisionDiscriminant_def, h] at hD

/-- The reduced discriminant is a smooth function of the relative displacement and velocity. -/
theorem contDiff_collisionDiscriminant {n : WithTop ℕ∞} (ε : ℝ) :
    ContDiff ℝ n (fun p : E × E ↦ collisionDiscriminant ε p.fst p.snd) := by
  simp only [collisionDiscriminant_def]
  exact ((contDiff_fst.inner ℝ contDiff_snd).pow 2).sub
    ((contDiff_snd.norm_sq ℝ).mul ((contDiff_fst.norm_sq ℝ).sub contDiff_const))

/-- The states of positive reduced discriminant form an open set. -/
theorem isOpen_collisionDiscriminant_pos (ε : ℝ) :
    IsOpen {p : E × E | 0 < collisionDiscriminant ε p.fst p.snd} :=
  isOpen_lt continuous_const (contDiff_collisionDiscriminant (n := 0) ε).continuous

/-- A positive reduced discriminant persists on a neighbourhood of displacement and velocity. -/
theorem eventually_collisionDiscriminant_pos {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) :
    ∀ᶠ z in 𝓝 p, 0 < collisionDiscriminant ε z.fst z.snd :=
  (isOpen_collisionDiscriminant_pos ε).mem_nhds hD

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

/-- At contact, the reduced discriminant is the square of the radial inner product. -/
theorem collisionDiscriminant_eq_inner_sq_of_norm_eq {ε : ℝ} {q u : E}
    (hq : ‖q‖ = ε) : collisionDiscriminant ε q u = inner ℝ q u ^ 2 := by
  rw [collisionDiscriminant_def, hq, sub_self, mul_zero, sub_zero]

/-- A contact with nonzero radial velocity has a positive reduced discriminant. -/
theorem collisionDiscriminant_pos_of_norm_eq {ε : ℝ} {q u : E}
    (hq : ‖q‖ = ε) (hi : inner ℝ q u ≠ 0) : 0 < collisionDiscriminant ε q u := by
  rw [collisionDiscriminant_eq_inner_sq_of_norm_eq hq]
  exact sq_pos_of_ne_zero hi

/-- An incoming pair on the collision sphere has smaller-root time zero. -/
theorem collisionTime_eq_zero_of_norm_eq {ε : ℝ} {q u : E}
    (hq : ‖q‖ = ε) (hi : inner ℝ q u < 0) : collisionTime ε q u = 0 := by
  rw [collisionTime_def, collisionDiscriminant_eq_inner_sq_of_norm_eq hq,
    Real.sqrt_sq_eq_abs, abs_of_neg hi, sub_self, zero_div]

/-- When the smaller-root formula vanishes, the contact point is the initial displacement. This
applies to an incoming pair on the collision sphere through `collisionTime_eq_zero_of_norm_eq`. -/
theorem collisionPoint_eq_self_of_collisionTime_eq_zero {ε : ℝ} {a u : E}
    (h : collisionTime ε a u = 0) : collisionPoint ε a u = a := by
  rw [collisionPoint_def, h, zero_smul, add_zero]

/-- The discriminant is unchanged by moving the time origin along a free flight. -/
@[simp]
theorem collisionDiscriminant_add_smul (ε t : ℝ) (a u : E) :
    collisionDiscriminant ε (a + t • u) u = collisionDiscriminant ε a u := by
  have h₀ := norm_sq_sub_radius_sq_mul_velocity_sq ε (a + t • u) u 0
  rw [zero_smul, add_zero] at h₀
  linarith [norm_sq_sub_radius_sq_mul_velocity_sq ε a u t]

/-- For a nonzero velocity `u ≠ 0`, changing the time origin along the free flight shifts its
smaller-root formula. -/
theorem collisionTime_add_smul (ε t : ℝ) (a : E) {u : E} (hu : u ≠ 0) :
    collisionTime ε (a + t • u) u = collisionTime ε a u - t := by
  rw [collisionTime_def, collisionTime_def, collisionDiscriminant_add_smul,
    inner_add_smul_self_right]
  field_simp [norm_ne_zero_iff.2 hu]
  ring

/-- The smaller-root point `collisionPoint` does not depend on the time origin along the free
line. This identity holds for all data. For a collision radius `0 ≤ ε`, a velocity `u ≠ 0` and
a nonnegative reduced discriminant it is a contact point, by `norm_collisionPoint`. For `u = 0`
both sides are the initial displacement. -/
@[simp]
theorem collisionPoint_add_smul (ε t : ℝ) (a u : E) :
    collisionPoint ε (a + t • u) u = collisionPoint ε a u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [collisionPoint_def]
  rw [collisionPoint_def, collisionTime_add_smul _ _ _ hu, collisionPoint_def]
  module

/-- Negating velocity does not change the reduced discriminant. -/
@[simp]
theorem collisionDiscriminant_neg_velocity (ε : ℝ) (a u : E) :
    collisionDiscriminant ε a (-u) = collisionDiscriminant ε a u := by
  rw [collisionDiscriminant_def, collisionDiscriminant_def, inner_neg_right, norm_neg, neg_sq]

/-- With negated velocity, the smaller-root formula is
`(inner ℝ a u - √D) / ‖u‖ ^ 2`, the negation of the larger-root formula for `u`. This identity
holds for all data. For a collision radius `0 ≤ ε`, a velocity `u ≠ 0` and a nonnegative reduced
discriminant `D`, the larger-root formula is the later contact time. -/
theorem collisionTime_neg_velocity (ε : ℝ) (a u : E) :
    collisionTime ε a (-u) =
      (inner ℝ a u - Real.sqrt (collisionDiscriminant ε a u)) / ‖u‖ ^ 2 := by
  rw [collisionTime_def, collisionDiscriminant_neg_velocity, inner_neg_right, neg_neg, norm_neg]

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

/-- The smaller-root formula is at most the larger-root formula `-collisionTime ε a (-u)`.
This holds for all data, since the square root is nonnegative. For a collision radius `0 ≤ ε`,
a velocity `u ≠ 0` and a nonnegative reduced discriminant, the two formulas are the contact
times of the quadratic contact equation. -/
theorem collisionTime_le_neg_collisionTime_neg_velocity (ε : ℝ) (a u : E) :
    collisionTime ε a u ≤ -collisionTime ε a (-u) := by
  rw [collisionTime_neg_velocity, collisionTime_def, ← neg_div]
  gcongr
  linarith [Real.sqrt_nonneg (collisionDiscriminant ε a u)]

/-- For a collision radius `0 ≤ ε` and a strictly separated pair `ε < ‖a‖` with positive reduced
discriminant, a nonnegative larger root (equivalently, a nonpositive smaller-root formula for the
negated velocity) forces the pair to be approaching. -/
theorem inner_neg_of_collisionTime_neg_velocity_nonpos {ε : ℝ} {a u : E} (hε : 0 ≤ ε)
    (ha : ε < ‖a‖) (hD : 0 < collisionDiscriminant ε a u)
    (h : collisionTime ε a (-u) ≤ 0) : inner ℝ a u < 0 := by
  have hu : -u ≠ 0 := neg_ne_zero.2 (ne_zero_of_collisionDiscriminant_pos hD)
  by_contra! hn
  -- An outward pair would have its reversed contact at time zero, so `a` itself is on the sphere.
  have hzero : collisionTime ε a (-u) = 0 :=
    le_antisymm h (collisionTime_nonneg hε ha.le (by rwa [inner_neg_right, neg_nonpos]))
  have hq := norm_collisionPoint hε hu (collisionDiscriminant_neg_velocity ε a u ▸ hD.le)
  rw [collisionPoint_eq_self_of_collisionTime_eq_zero hzero] at hq
  exact ha.ne' hq

end TauCeti.HardSphere
