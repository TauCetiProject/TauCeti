/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.CollisionTime
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# The right-continuous two-body map

A free relative trajectory that reaches a nongrazing collision is reflected at the first
contact. The velocity at the contact time is the outgoing velocity. The map retains a free
trajectory through a grazing contact.

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and
  Short-range Potentials*, §§2.2 and 4.1, post-collisional velocity and the right-continuous flow.
* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella,
  *Statistical dynamics of a hard sphere gas*, §1.1.
-/

public section

noncomputable section

open Function Set
open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nongrazing first contact occurs by time `s`. -/
def HasCollisionBy (ε s : ℝ) (a u : E) : Prop :=
  inner ℝ a u < 0 ∧ 0 < collisionDiscriminant ε a u ∧ collisionTime ε a u ≤ s

/-- Characterize occurrence of a nongrazing first contact by time `s`. -/
theorem hasCollisionBy_iff (ε s : ℝ) (a u : E) :
    HasCollisionBy ε s a u ↔
      inner ℝ a u < 0 ∧ 0 < collisionDiscriminant ε a u ∧ collisionTime ε a u ≤ s := .rfl

/-- The velocity of a nongrazing collision is nonzero. -/
theorem HasCollisionBy.ne_zero {ε s : ℝ} {a u : E} (h : HasCollisionBy ε s a u) : u ≠ 0 :=
  TauCeti.ne_zero_of_inner_lt_zero h.1

/-- Evolve a relative position and velocity, reading the outgoing velocity at the collision. -/
def twoBodyMap (ε s : ℝ) (a u : E) : E × E := by
  classical
  exact if HasCollisionBy ε s a u then
    let t := collisionTime ε a u
    let q := a + t • u
    let w := (ℝ ∙ q)ᗮ.reflection u
    (q + (s - t) • w, w)
  else (a + s • u, u)

/-- The two-body map follows the reflected trajectory from the first contact when it occurs. -/
theorem twoBodyMap_of_hasCollisionBy {ε s : ℝ} {a u : E} (h : HasCollisionBy ε s a u) :
    twoBodyMap ε s a u =
      (let t := collisionTime ε a u
       let q := a + t • u
       let w := (ℝ ∙ q)ᗮ.reflection u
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
    exact LinearIsometryEquiv.norm_map _ _
  · rw [twoBodyMap_of_not_hasCollisionBy h]

/-- Starting outside the collision sphere, being strictly inside it at a nonnegative free-flight
time `s` forces a nongrazing collision by time `s`. -/
theorem hasCollisionBy_of_norm_lt {ε s : ℝ} {a u : E} (ha : ε ≤ ‖a‖)
    (hs : 0 ≤ s) (h : ‖a + s • u‖ < ε) : HasCollisionBy ε s a u := by
  have happ : inner ℝ a u < 0 := by
    by_contra! hn
    have hz : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
    have hm := monotoneOn_norm_add_smul_of_inner_nonneg hn hz hs hs
    exact h.not_ge (ha.trans (by simpa only [zero_smul, add_zero] using hm))
  have hu : u ≠ 0 := TauCeti.ne_zero_of_inner_lt_zero happ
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

/-- Reflection of the incoming velocity at a nongrazing contact has positive radial component. -/
theorem inner_collisionTime_reflection_pos {ε : ℝ} {a u : E} (hu : u ≠ 0)
    (hD : 0 < collisionDiscriminant ε a u) :
    0 < inner ℝ (a + collisionTime ε a u • u)
      ((ℝ ∙ (a + collisionTime ε a u • u))ᗮ.reflection u) := by
  rw [TauCeti.inner_reflection_orthogonal_singleton]
  exact neg_pos.mpr ((inner_collisionTime_velocity_lt_zero_iff hu).2 hD)

/-- The two-body map cannot take a separated initial pair inside the collision sphere. -/
theorem le_norm_twoBodyMap_fst {ε s : ℝ} {a u : E}
    (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) : ε ≤ ‖(twoBodyMap ε s a u).1‖ := by
  by_cases hε : 0 ≤ ε
  swap
  · exact (le_of_not_ge hε).trans (norm_nonneg _)
  by_cases h : HasCollisionBy ε s a u
  · rw [twoBodyMap_of_hasCollisionBy h]
    obtain ⟨_, hD, ht⟩ := (hasCollisionBy_iff ε s a u).1 h
    let q := a + collisionTime ε a u • u
    have hu : u ≠ 0 := h.ne_zero
    have hq : ‖q‖ = ε := norm_collisionTime hε hu hD.le
    have hout : 0 ≤ inner ℝ q ((ℝ ∙ q)ᗮ.reflection u) :=
      (inner_collisionTime_reflection_pos hu hD).le
    have hzero : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
    have hmono := monotoneOn_norm_add_smul_of_inner_nonneg hout hzero
      (mem_Ici.mpr (sub_nonneg.mpr ht)) (sub_nonneg.mpr ht)
    simpa only [zero_smul, add_zero, hq] using hmono
  · rw [twoBodyMap_of_not_hasCollisionBy h]
    exact le_of_not_gt fun hn ↦ h (hasCollisionBy_of_norm_lt ha hs hn)

/-- On the hard-core region the map scatters at time zero exactly at incoming contacts. -/
theorem hasCollisionBy_zero_iff {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) :
    HasCollisionBy ε 0 a u ↔ ‖a‖ = ε ∧ inner ℝ a u < 0 := by
  rw [hasCollisionBy_iff]
  constructor
  · rintro ⟨hi, hD, ht⟩
    have hu : u ≠ 0 := TauCeti.ne_zero_of_inner_lt_zero hi
    have hzero : collisionTime ε a u = 0 := le_antisymm ht (collisionTime_nonneg hε ha hi.le)
    have hnorm := norm_collisionTime hε hu hD.le
    simpa only [hzero, zero_smul, add_zero] using And.intro hnorm hi
  · rintro ⟨hn, hi⟩
    exact ⟨hi, collisionDiscriminant_pos_of_norm_eq hn hi,
      (collisionTime_eq_zero_of_norm_eq hn hi).le⟩

/-- With no incoming contact by time zero, the two-body map leaves the state unchanged. -/
theorem twoBodyMap_zero {ε : ℝ} {a u : E}
    (h : ¬ HasCollisionBy ε 0 a u) : twoBodyMap ε 0 a u = (a, u) := by
  rw [twoBodyMap_of_not_hasCollisionBy h, zero_smul, add_zero]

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
    let w := (ℝ ∙ q)ᗮ.reflection u
    have hu : u ≠ 0 := h.ne_zero
    have hout : 0 ≤ inner ℝ q w := (inner_collisionTime_reflection_pos hu hD).le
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
      have hu : u ≠ 0 := h'.ne_zero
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
