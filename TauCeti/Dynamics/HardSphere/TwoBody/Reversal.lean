/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Map
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Reversal of the Euclidean two-body map

Negating the final velocity reverses the two-body trajectory from an initially strictly
separated state. An outgoing flight reverses to an incoming flight with the same contact point;
the orthogonal reflection then recovers the negated original velocity.

## References

* I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and
  Short-range Potentials*, §4.1.
* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella,
  *Statistical dynamics of a hard sphere gas*, §1.1.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem not_hasCollisionBy_reverse_free {ε s : ℝ} {a u : E}
    (hε : 0 ≤ ε) (ha : ε < ‖a‖) (hs : 0 ≤ s) (hf : ¬ HasCollisionBy ε s a u) :
    ¬ HasCollisionBy ε s (a + s • u) (-u) := by
  intro h
  obtain ⟨hi, hD, ht⟩ := (hasCollisionBy_iff ε s (a + s • u) (-u)).1 h
  have huNeg : -u ≠ 0 := h.ne_zero
  have hu : u ≠ 0 := neg_ne_zero.mp huNeg
  have hp : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hu)
  have hb : ε ≤ ‖a + s • u‖ :=
    le_of_not_gt fun h ↦ hf (hasCollisionBy_of_norm_lt ha.le hs h)
  have hnonneg := collisionTime_nonneg hε hb hi.le
  have hpos : (a + s • u) = a + (-s) • (-u) := by simp
  rw [hpos, collisionDiscriminant_add_smul, collisionDiscriminant_neg_velocity] at hD
  have htime :
      collisionTime ε (a + s • u) (-u) =
        (inner ℝ a u - Real.sqrt (collisionDiscriminant ε a u)) / ‖u‖ ^ 2 + s := by
    rw [hpos, collisionTime_add_smul _ _ _ huNeg, collisionTime_def,
      collisionDiscriminant_neg_velocity, inner_neg_right, neg_neg, norm_neg, sub_neg_eq_add]
  rw [htime] at ht hnonneg
  have hHi : inner ℝ a u < 0 := by
    have hle : (inner ℝ a u - Real.sqrt (collisionDiscriminant ε a u)) / ‖u‖ ^ 2 ≤ 0 := by
      linarith
    have hcomp := (div_le_iff₀ hp).1 hle
    rw [zero_mul] at hcomp
    by_contra! h
    have hsq : collisionDiscriminant ε a u < inner ℝ a u ^ 2 := by
      rw [collisionDiscriminant_def]
      exact sub_lt_self _ (mul_pos hp (sub_pos.2 (pow_lt_pow_left₀ ha hε (by decide))))
    have hsqrt := (Real.sqrt_lt hD.le h).2 hsq
    linarith
  have htime' : collisionTime ε a u ≤ s := by
    have hsqrt := Real.sqrt_nonneg (collisionDiscriminant ε a u)
    rw [collisionTime_def]
    have hdelay : -s ≤
        (inner ℝ a u - Real.sqrt (collisionDiscriminant ε a u)) / ‖u‖ ^ 2 := by linarith
    have hd := (le_div_iff₀ hp).1 hdelay
    apply (div_le_iff₀ hp).2
    nlinarith only [hd, hsqrt]
  exact hf ((hasCollisionBy_iff ε s a u).2 ⟨hHi, hD, htime'⟩)

/-- Retracing a free outgoing leg returns to the contact with the reversed incoming velocity. -/
private theorem reverse_to_contact {ε d : ℝ} {q u : E} (hq : ‖q‖ = ε)
    (hout : 0 < inner ℝ q ((ℝ ∙ q)ᗮ.reflection u)) (hd : 0 ≤ d) :
    let w := (ℝ ∙ q)ᗮ.reflection u
    twoBodyMap ε d (q + d • w) (-w) = (q, -u) := by
  let w := (ℝ ∙ q)ᗮ.reflection u
  let b := q + d • w
  have hqw : inner ℝ q (-w) < 0 := by
    rw [inner_neg_right]
    exact neg_lt_zero.mpr hout
  have hwn : -w ≠ 0 := TauCeti.ne_zero_of_inner_lt_zero hqw
  have hpr : b = q + (-d) • (-w) := by simp [b]
  have hrD := collisionDiscriminant_pos_of_norm_eq hq hqw
  have hrTime : collisionTime ε b (-w) = d := by
    rw [hpr, collisionTime_add_smul _ _ _ hwn, collisionTime_eq_zero_of_norm_eq hq hqw]
    exact zero_sub (-d) |>.trans (neg_neg d)
  have hhit : HasCollisionBy ε d b (-w) := (hasCollisionBy_iff ε d b (-w)).2 ⟨by
    rw [hpr, inner_add_smul_self_right]
    exact add_neg_of_neg_of_nonpos hqw (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hd)
      (sq_nonneg _)), by rw [hpr, collisionDiscriminant_add_smul]; exact hrD, hrTime.le⟩
  have hq' : b + d • (-w) = q := by
    dsimp only [b]
    module
  have hwd : (ℝ ∙ q)ᗮ.reflection (-w) = -u := by
    dsimp only [w]
    rw [map_neg, Submodule.reflection_reflection]
  -- The endpoint in the statement is the free outgoing position abbreviated by `b`.
  change twoBodyMap ε d b (-w) = (q, -u)
  rw [twoBodyMap_of_hasCollisionBy hhit, hrTime]
  dsimp only
  rw [hq', hwd, sub_self, zero_smul, add_zero]

private theorem reverse_from_collision {ε s : ℝ} {a u : E}
    (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) (h : HasCollisionBy ε s a u) :
    twoBodyMap ε s (twoBodyMap ε s a u).1 (-(twoBodyMap ε s a u).2) = (a, -u) := by
  obtain ⟨hi, hD, ht⟩ := (hasCollisionBy_iff ε s a u).1 h
  let t := collisionTime ε a u
  let q := a + t • u
  let w := (ℝ ∙ q)ᗮ.reflection u
  let d := s - t
  let b := q + d • w
  have ht₀ : 0 ≤ t := collisionTime_nonneg hε ha hi.le
  have hd : 0 ≤ d := sub_nonneg.2 ht
  have hu : u ≠ 0 := h.ne_zero
  have hq : ‖q‖ = ε := norm_collisionTime hε hu hD.le
  have hqu : inner ℝ q u < 0 := (inner_collisionTime_velocity_lt_zero_iff hu).2 hD
  have hout : 0 < inner ℝ q w := inner_collisionTime_reflection_pos hu hD
  have hreverse := reverse_to_contact hq hout hd
  have hfree : ¬ HasCollisionBy ε t q (-u) := by
    intro hh
    have hinner := ((hasCollisionBy_iff ε t q (-u)).1 hh).1
    rw [inner_neg_right] at hinner
    linarith
  have hsum : d + t = s := sub_add_cancel _ _
  -- The projections of the explicit outgoing pair fold to the local abbreviations `b` and `w`.
  rw [twoBodyMap_of_hasCollisionBy h]
  change twoBodyMap ε s b (-w) = (a, -u)
  rw [← hsum, twoBodyMap_add hd ht₀, hreverse]
  dsimp only
  rw [twoBodyMap_of_not_hasCollisionBy hfree]
  congr 1
  dsimp only [q]
  module

/-- Reversing the final velocity retraces the two-body trajectory from a strictly separated
initial pair, including when the final position lies on the collision sphere. -/
theorem twoBodyMap_reverse {ε s : ℝ} {a u : E}
    (hε : 0 ≤ ε) (ha : ε < ‖a‖) (hs : 0 ≤ s) :
    twoBodyMap ε s (twoBodyMap ε s a u).1 (-(twoBodyMap ε s a u).2) = (a, -u) := by
  by_cases h : HasCollisionBy ε s a u
  · exact reverse_from_collision hε ha.le h
  · rw [twoBodyMap_of_not_hasCollisionBy h]
    dsimp only
    rw [twoBodyMap_of_not_hasCollisionBy (not_hasCollisionBy_reverse_free hε ha hs h)]
    congr 1
    module

end TauCeti.HardSphere
