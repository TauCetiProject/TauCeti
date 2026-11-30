/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.CollisionTime
public import TauCeti.Dynamics.HardSphere.Scattering
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# The right-continuous two-body map

A free relative trajectory that reaches a nongrazing collision is reflected at the first
contact. The velocity at the contact time is the outgoing velocity. The map retains a free
trajectory through a grazing contact.

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and
  Short-range Potentials*, §2.1, free flights and post-collisional velocity.
-/

public section

noncomputable section

open Function Set
open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflect a relative velocity in the hyperplane perpendicular to the contact displacement. -/
def relativeReflection (q : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ q)ᗮ.reflection

/-- Relative reflection is the orthogonal hyperplane reflection. -/
theorem relativeReflection_def (q : E) :
    relativeReflection q = (ℝ ∙ q)ᗮ.reflection := (rfl)

/-- Reflection reverses the radial component of relative velocity. -/
@[simp]
theorem inner_relativeReflection (q u : E) :
    inner ℝ q (relativeReflection q u) = -inner ℝ q u := by
  have h := (relativeReflection q).inner_map_map q u
  have hq : relativeReflection q q = -q :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg q
  rw [hq, inner_neg_left] at h
  exact neg_eq_iff_eq_neg.mp h

/-- At nonzero radius the reflection has the usual unit-normal impulse formula. -/
theorem relativeReflection_apply_of_norm {ε : ℝ} {q : E} (hε : 0 < ε) (hq : ‖q‖ = ε)
    (u : E) :
    relativeReflection q u = u - (2 * inner ℝ u (ε⁻¹ • q)) • (ε⁻¹ • q) := by
  rw [relativeReflection_def, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq, neg_sub, hq,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, real_inner_smul_right, smul_smul,
    real_inner_comm q u]
  congr 2
  push_cast
  field_simp

/-- Pair scattering induces the hyperplane reflection on the relative velocity. -/
theorem scatter_sub_eq_relativeReflection {ε : ℝ} {q : E} (hε : 0 < ε) (hq : ‖q‖ = ε)
    (v w : E) :
    (scatter (ε⁻¹ • q) (v, w)).1 - (scatter (ε⁻¹ • q) (v, w)).2 =
      relativeReflection q (v - w) := by
  rw [scatter_apply, relativeReflection_apply_of_norm hε hq]
  simp only [mul_smul, two_smul]
  abel

/-- The nongrazing first contact occurs by time `s`. -/
def HasCollisionBy (ε s : ℝ) (a u : E) : Prop :=
  inner ℝ a u < 0 ∧ 0 < collisionDiscriminant ε a u ∧ collisionTime ε a u ≤ s

/-- Characterize occurrence of a nongrazing first contact by time `s`. -/
theorem hasCollisionBy_iff (ε s : ℝ) (a u : E) :
    HasCollisionBy ε s a u ↔
      inner ℝ a u < 0 ∧ 0 < collisionDiscriminant ε a u ∧ collisionTime ε a u ≤ s := .rfl

/-- Evolve a relative position and velocity, reading the outgoing velocity at the collision. -/
def twoBodyMap (ε s : ℝ) (a u : E) : E × E := by
  classical
  exact if HasCollisionBy ε s a u then
    let t := collisionTime ε a u
    let q := a + t • u
    let w := relativeReflection q u
    (q + (s - t) • w, w)
  else (a + s • u, u)

/-- The two-body map follows the reflected trajectory from the first contact when it occurs. -/
theorem twoBodyMap_of_hasCollisionBy {ε s : ℝ} {a u : E} (h : HasCollisionBy ε s a u) :
    twoBodyMap ε s a u =
      (let t := collisionTime ε a u
       let q := a + t • u
       let w := relativeReflection q u
       (q + (s - t) • w, w)) := by
  simp [twoBodyMap, h]

/-- Without a nongrazing collision by the given time, the two-body map is free transport. -/
theorem twoBodyMap_of_not_hasCollisionBy {ε s : ℝ} {a u : E} (h : ¬ HasCollisionBy ε s a u) :
    twoBodyMap ε s a u = (a + s • u, u) := by
  simp [twoBodyMap, h]

/-- The two-body map preserves the relative speed. -/
@[simp]
theorem norm_twoBodyMap_snd (ε s : ℝ) (a u : E) : ‖(twoBodyMap ε s a u).2‖ = ‖u‖ := by
  by_cases h : HasCollisionBy ε s a u
  · rw [twoBodyMap_of_hasCollisionBy h]
    exact (relativeReflection _).norm_map _
  · rw [twoBodyMap_of_not_hasCollisionBy h]

/-- Being strictly inside the collision sphere at a nonnegative free-flight time forces a
nongrazing collision before that time. -/
theorem hasCollisionBy_of_norm_lt {ε s : ℝ} {a u : E} (ha : ε ≤ ‖a‖)
    (hs : 0 ≤ s) (h : ‖a + s • u‖ < ε) : HasCollisionBy ε s a u := by
  have happ : inner ℝ a u < 0 := by
    by_contra! hn
    have hz : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
    have hm := monotoneOn_norm_add_smul_of_inner_nonneg hn hz hs hs
    exact h.not_ge (ha.trans (by simpa only [zero_smul, add_zero] using hm))
  have hu : u ≠ 0 := fun hu ↦ by simp [hu] at happ
  have hsq : ‖a + s • u‖ ^ 2 - ε ^ 2 < 0 :=
    sub_neg.mpr (pow_lt_pow_left₀ h (norm_nonneg _) (by decide))
  have hneg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hu)) hsq
  rw [norm_sq_sub_radius_sq_mul_velocity_sq] at hneg
  have hrad := sub_neg.mp hneg
  have hD : 0 < collisionDiscriminant ε a u := (sq_nonneg _).trans_lt hrad
  have hsqrt := Real.neg_sqrt_lt_of_sq_lt hrad
  rw [← inner_collisionTime_velocity ε a hu, inner_add_smul_self_right,
    inner_add_smul_self_right] at hsqrt
  have htime := lt_of_mul_lt_mul_right (lt_of_add_lt_add_left hsqrt) (sq_nonneg ‖u‖)
  exact ⟨happ, hD, htime.le⟩

/-- The two-body map cannot take a separated initial pair inside the collision sphere. -/
theorem le_norm_twoBodyMap_fst {ε s : ℝ} {a u : E}
    (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) : ε ≤ ‖(twoBodyMap ε s a u).1‖ := by
  by_cases h : HasCollisionBy ε s a u
  · rw [twoBodyMap_of_hasCollisionBy h]
    obtain ⟨happ, hD, ht⟩ := (hasCollisionBy_iff ε s a u).1 h
    let q := a + collisionTime ε a u • u
    have hu : u ≠ 0 := fun hu ↦ by simp [hu] at happ
    have hq : ‖q‖ = ε := norm_collisionTime hε hu hD.le
    have hout : 0 ≤ inner ℝ q (relativeReflection q u) := by
      rw [inner_relativeReflection]
      exact neg_nonneg.mpr (inner_collisionTime_velocity_lt_zero_iff hu |>.2 hD).le
    have hzero : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
    have hmono := monotoneOn_norm_add_smul_of_inner_nonneg hout hzero
      (mem_Ici.mpr (sub_nonneg.mpr ht)) (sub_nonneg.mpr ht)
    simpa only [zero_smul, add_zero, hq] using hmono
  · rw [twoBodyMap_of_not_hasCollisionBy h]
    exact le_of_not_gt fun hn ↦ h (hasCollisionBy_of_norm_lt ha hs hn)

/-- An incoming pair on the collision sphere has smaller-root time zero. -/
theorem collisionTime_eq_zero_at_contact {ε : ℝ} {q u : E}
    (hq : ‖q‖ = ε) (hi : inner ℝ q u < 0) : collisionTime ε q u = 0 := by
  rw [collisionTime_def, collisionDiscriminant_def, hq, sub_self, mul_zero, sub_zero,
    Real.sqrt_sq_eq_abs, abs_of_neg hi, sub_self, zero_div]

/-- On the hard-core region the map scatters at time zero exactly at incoming contacts. -/
theorem hasCollisionBy_zero_iff {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) :
    HasCollisionBy ε 0 a u ↔ ‖a‖ = ε ∧ inner ℝ a u < 0 := by
  rw [hasCollisionBy_iff]
  constructor
  · rintro ⟨hi, hD, ht⟩
    have hu : u ≠ 0 := fun hu ↦ by simp [hu] at hi
    have hzero : collisionTime ε a u = 0 := le_antisymm ht (collisionTime_nonneg hε ha hi.le)
    have hnorm := norm_collisionTime hε hu hD.le
    simpa only [hzero, zero_smul, add_zero] using And.intro hnorm hi
  · rintro ⟨hn, hi⟩
    have hD : 0 < collisionDiscriminant ε a u := by
      rw [collisionDiscriminant_def, hn, sub_self, mul_zero, sub_zero]
      exact sq_pos_of_ne_zero hi.ne
    exact ⟨hi, hD, (collisionTime_eq_zero_at_contact hn hi).le⟩

/-- At time zero a separated, non-incoming state is unchanged. -/
theorem twoBodyMap_zero {ε : ℝ} {a u : E}
    (h : ¬ HasCollisionBy ε 0 a u) : twoBodyMap ε 0 a u = (a, u) := by
  rw [twoBodyMap_of_not_hasCollisionBy h, zero_smul, add_zero]

/-- The discriminant is unchanged by moving the time origin along a free flight. -/
theorem collisionDiscriminant_add_smul (ε t : ℝ) (a u : E) :
    collisionDiscriminant ε (a + t • u) u = collisionDiscriminant ε a u := by
  rw [collisionDiscriminant_def, collisionDiscriminant_def, inner_add_smul_self_right,
    norm_add_smul_sq_real_inner]
  ring

/-- Changing the time origin along the free flight shifts its smaller-root formula. -/
theorem collisionTime_add_smul (ε t : ℝ) (a : E) {u : E} (hu : u ≠ 0) :
    collisionTime ε (a + t • u) u = collisionTime ε a u - t := by
  rw [collisionTime_def, collisionTime_def, collisionDiscriminant_add_smul,
    inner_add_smul_self_right]
  field_simp [norm_ne_zero_iff.2 hu]
  ring

private theorem hasCollisionBy_shift_iff {ε s r : ℝ} {a u : E} (hs : 0 ≤ s)
    (h₀ : ¬ HasCollisionBy ε s a u) :
    HasCollisionBy ε r (a + s • u) u ↔ HasCollisionBy ε (s + r) a u := by
  by_cases hu : u = 0
  · simp [hasCollisionBy_iff, hu]
  rw [hasCollisionBy_iff, hasCollisionBy_iff, collisionDiscriminant_add_smul,
    collisionTime_add_smul _ _ _ hu]
  constructor
  · rintro ⟨hi, hD, ht⟩
    rw [inner_add_smul_self_right] at hi
    have hn : 0 ≤ s * ‖u‖ ^ 2 := mul_nonneg hs (sq_nonneg _)
    exact ⟨by linarith, hD, by linarith⟩
  · rintro ⟨hi, hD, ht⟩
    have hst : s < collisionTime ε a u := by
      by_contra! ht'
      exact h₀ ⟨hi, hD, ht'⟩
    have hAt := (inner_collisionTime_velocity_lt_zero_iff hu).2 hD
    rw [inner_add_smul_self_right] at hAt
    have hm := mul_le_mul_of_nonneg_right hst.le (sq_nonneg ‖u‖)
    rw [inner_add_smul_self_right]
    exact ⟨by linarith, hD, by linarith⟩

/-- The right-continuous two-body map satisfies the semigroup law at nonnegative times. -/
theorem twoBodyMap_add {ε s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (a u : E) :
    twoBodyMap ε (s + r) a u =
      twoBodyMap ε r (twoBodyMap ε s a u).1 (twoBodyMap ε s a u).2 := by
  by_cases h : HasCollisionBy ε s a u
  · obtain ⟨hi, hD, ht⟩ := (hasCollisionBy_iff ε s a u).1 h
    have h' : HasCollisionBy ε (s + r) a u := ⟨hi, hD, by linarith⟩
    rw [twoBodyMap_of_hasCollisionBy h, twoBodyMap_of_hasCollisionBy h']
    let t := collisionTime ε a u
    let q := a + t • u
    let w := relativeReflection q u
    have hu : u ≠ 0 := fun hu ↦ by simp [hu] at hi
    have hout : 0 ≤ inner ℝ q w := by
      dsimp only [w]
      rw [inner_relativeReflection]
      exact neg_nonneg.2 ((inner_collisionTime_velocity_lt_zero_iff hu).2 hD).le
    have hn : ¬ HasCollisionBy ε r (q + (s - t) • w) w := by
      intro hc
      have hh := hc.1
      rw [inner_add_smul_self_right] at hh
      exact hh.not_ge (add_nonneg hout (mul_nonneg (sub_nonneg.2 ht) (sq_nonneg _)))
    dsimp only
    rw [twoBodyMap_of_not_hasCollisionBy hn]
    congr 1
    module
  · rw [twoBodyMap_of_not_hasCollisionBy h]
    have he := hasCollisionBy_shift_iff (r := r) hs h
    by_cases h' : HasCollisionBy ε (s + r) a u
    · rw [twoBodyMap_of_hasCollisionBy h', twoBodyMap_of_hasCollisionBy (he.2 h')]
      have hu : u ≠ 0 := fun hu ↦ by
        have hc := h'.1
        simp [hu] at hc
      rw [collisionTime_add_smul _ _ _ hu]
      have hpos : a + s • u + (collisionTime ε a u - s) • u =
          a + collisionTime ε a u • u := by module
      dsimp only
      rw [hpos]
      congr 1
      module
    · rw [twoBodyMap_of_not_hasCollisionBy h',
        twoBodyMap_of_not_hasCollisionBy (fun h'' ↦ h' (he.1 h''))]
      congr 1
      module

end TauCeti.HardSphere
