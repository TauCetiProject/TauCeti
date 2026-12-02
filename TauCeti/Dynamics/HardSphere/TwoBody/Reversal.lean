/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Map
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Reversal of the Euclidean two-body map

For a collision radius `0 ≤ ε`, an initially strictly separated displacement `ε < ‖a‖` and a
time `0 ≤ s`, running the two-body map for time `s` from the final position with negated final
velocity returns `(a, -u)`. An outgoing flight reverses to an incoming flight with the same
contact point. At that reverse impact the map records the outgoing reverse velocity: the
reflection of the negated forward outgoing velocity, which is the negated incoming forward
velocity `-u`.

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
  have hb : ε ≤ ‖a + s • u‖ := by
    simpa only [twoBodyMap_of_not_hasCollisionBy hf] using le_norm_twoBodyMap_fst (u := u) ha.le hs
  have hnonneg := collisionTime_nonneg hε hb hi.le
  have hpos : (a + s • u) = a + (-s) • (-u) := by simp
  rw [hpos, collisionDiscriminant_add_smul, collisionDiscriminant_neg_velocity] at hD
  rw [hpos, collisionTime_add_smul _ _ _ huNeg, sub_neg_eq_add] at ht hnonneg
  exact hf ((hasCollisionBy_iff ε s a u).2
    ⟨inner_neg_of_collisionTime_neg_velocity_nonpos hε ha hD (by linarith), hD,
      by linarith [collisionTime_le_neg_collisionTime_neg_velocity ε a u]⟩)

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
  have hrD := collisionDiscriminant_pos_of_norm_eq hq hqw.ne
  have hwn : -w ≠ 0 := ne_zero_of_collisionDiscriminant_pos hrD
  have hpr : b = q + (-d) • (-w) := by simp [b]
  have hrTime : collisionTime ε b (-w) = d := by
    rw [hpr, collisionTime_add_smul _ _ _ hwn, collisionTime_eq_zero_of_norm_eq hq hqw]
    exact zero_sub (-d) |>.trans (neg_neg d)
  have hmono := monotone_inner_add_smul_self_right q (-w) (neg_nonpos.2 hd)
  simp only [zero_smul, add_zero] at hmono
  have hhit : HasCollisionBy ε d b (-w) := (hasCollisionBy_iff ε d b (-w)).2
    ⟨hpr ▸ hmono.trans_lt hqw, by rw [hpr, collisionDiscriminant_add_smul]; exact hrD, hrTime.le⟩
  have hq' : collisionPoint ε b (-w) = q := by
    rw [hpr, collisionPoint_add_smul, collisionPoint_eq_self_of_collisionTime_eq_zero
      (collisionTime_eq_zero_of_norm_eq hq hqw)]
  have hwd : (ℝ ∙ q)ᗮ.reflection (-w) = -u := by
    dsimp only [w]
    rw [map_neg, Submodule.reflection_reflection]
  -- The endpoint in the statement is the free outgoing position abbreviated by `b`.
  change twoBodyMap ε d b (-w) = (q, -u)
  rw [twoBodyMap_of_hasCollisionBy hhit, hrTime]
  rw [hq', hwd, sub_self, zero_smul, add_zero]

private theorem reverse_from_collision {ε s : ℝ} {a u : E}
    (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) (h : HasCollisionBy ε s a u) :
    twoBodyMap ε s (twoBodyMap ε s a u).1 (-(twoBodyMap ε s a u).2) = (a, -u) := by
  obtain ⟨hi, hD, ht⟩ := (hasCollisionBy_iff ε s a u).1 h
  let t := collisionTime ε a u
  let q := collisionPoint ε a u
  let w := (ℝ ∙ q)ᗮ.reflection u
  let d := s - t
  let b := q + d • w
  have ht₀ : 0 ≤ t := collisionTime_nonneg hε ha hi.le
  have hd : 0 ≤ d := sub_nonneg.2 ht
  have hu : u ≠ 0 := h.ne_zero
  have hq : ‖q‖ = ε := norm_collisionPoint hε hu hD.le
  have hqu : inner ℝ q u < 0 := (inner_collisionPoint_velocity_lt_zero_iff hu).2 hD
  have hout : 0 < inner ℝ q w := inner_collisionPoint_reflection_pos hD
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
  rw [collisionPoint_def]
  module

/-- For `0 ≤ ε < ‖a‖` and `0 ≤ s`, running the two-body map for time `s` from the final
position with negated final velocity returns `(a, -u)`, including when the final position lies on
the collision sphere. At the reverse impact the recorded velocity is the outgoing reverse velocity,
the negation of the incoming forward velocity. -/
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
