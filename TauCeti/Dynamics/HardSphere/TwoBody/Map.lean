/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Time
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# The right-continuous two-body map

A free relative trajectory that reaches a nongrazing collision is reflected at the first
contact. The velocity at the contact time is the outgoing velocity. The map retains a free
trajectory through a grazing contact.

The map is total. Its contact condition `HasCollisionBy` and the reflection use the
smaller-root formulas `collisionTime` and `collisionPoint` for every input. These describe the
physical hard-sphere flow only on the hard-core region: collision radius `0 ≤ ε`, initial
displacement with `ε ≤ ‖a‖` and time `0 ≤ s`. The branch lemmas below are stated through
`HasCollisionBy`, and the physical statements carry these hypotheses explicitly.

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

/-- The pair is approaching, the reduced discriminant is positive and the smaller root
`collisionTime ε a u` is at most `s`. For a collision radius `0 ≤ ε` and an initial displacement
with `ε ≤ ‖a‖`, this says that the nongrazing first contact occurs by time `s`. Outside that
region the smaller root may be negative, so the condition can hold without any contact in
`[0, s]`. -/
def HasCollisionBy (ε s : ℝ) (a u : E) : Prop :=
  inner ℝ a u < 0 ∧ 0 < collisionDiscriminant ε a u ∧ collisionTime ε a u ≤ s

/-- Unfold `HasCollisionBy` into its approach, discriminant and smaller-root conditions. -/
theorem hasCollisionBy_iff (ε s : ℝ) (a u : E) :
    HasCollisionBy ε s a u ↔
      inner ℝ a u < 0 ∧ 0 < collisionDiscriminant ε a u ∧ collisionTime ε a u ≤ s := .rfl

/-- The velocity of a nongrazing collision is nonzero. -/
theorem HasCollisionBy.ne_zero {ε s : ℝ} {a u : E} (h : HasCollisionBy ε s a u) : u ≠ 0 :=
  ne_zero_of_collisionDiscriminant_pos h.2.1

/-- The condition `HasCollisionBy ε s a u` is monotone in the time `s`. -/
theorem HasCollisionBy.mono {ε s s' : ℝ} {a u : E} (h : HasCollisionBy ε s a u) (hss' : s ≤ s') :
    HasCollisionBy ε s' a u :=
  ⟨h.1, h.2.1, h.2.2.trans hss'⟩

/-- Evolve a relative position `a` and velocity `u` for time `s` with collision radius `ε`,
reflecting at the first nongrazing contact and reading the outgoing velocity at the collision.
This is the right-continuous hard-sphere flow for initial states with `0 ≤ ε ≤ ‖a‖` and times
`0 ≤ s`. Elsewhere it is a total extension with no physical meaning: it may reflect at a contact
point reached at a negative time. -/
def twoBodyMap (ε s : ℝ) (a u : E) : E × E := by
  classical
  exact if HasCollisionBy ε s a u then
    let t := collisionTime ε a u
    let q := collisionPoint ε a u
    let w := (ℝ ∙ q)ᗮ.reflection u
    (q + (s - t) • w, w)
  else (a + s • u, u)

/-- When `HasCollisionBy ε s a u` holds, the two-body map reflects the velocity at
`collisionPoint ε a u` and moves freely from there for the remaining time
`s - collisionTime ε a u`. -/
theorem twoBodyMap_of_hasCollisionBy {ε s : ℝ} {a u : E} (h : HasCollisionBy ε s a u) :
    twoBodyMap ε s a u =
      (collisionPoint ε a u +
          (s - collisionTime ε a u) • (ℝ ∙ collisionPoint ε a u)ᗮ.reflection u,
        (ℝ ∙ collisionPoint ε a u)ᗮ.reflection u) := by
  simp [twoBodyMap, h]

/-- When `HasCollisionBy ε s a u` fails, the two-body map is free transport. -/
theorem twoBodyMap_of_not_hasCollisionBy {ε s : ℝ} {a u : E} (h : ¬ HasCollisionBy ε s a u) :
    twoBodyMap ε s a u = (a + s • u, u) := by
  simp [twoBodyMap, h]

/-- A pair with `0 ≤ ⟪a, u⟫` is not approaching, so the two-body map is free transport. -/
theorem twoBodyMap_of_inner_nonneg {ε s : ℝ} {a u : E} (h : 0 ≤ inner ℝ a u) :
    twoBodyMap ε s a u = (a + s • u, u) :=
  twoBodyMap_of_not_hasCollisionBy fun hc ↦ hc.1.not_ge h

/-- For a collision radius `0 ≤ ε` and an initial displacement with `ε ≤ ‖a‖`, the two-body map
at a negative time `s < 0` is free transport: the smaller root `collisionTime ε a u` is
nonnegative there. -/
theorem twoBodyMap_of_neg {ε s : ℝ} {a u : E} (hε : 0 ≤ ε) (hs : s < 0) (ha : ε ≤ ‖a‖) :
    twoBodyMap ε s a u = (a + s • u, u) :=
  twoBodyMap_of_not_hasCollisionBy fun hc ↦
    (hc.2.2.trans_lt hs).not_ge (collisionTime_nonneg hε ha hc.1.le)

/-- The two-body map preserves the relative speed. -/
@[simp]
theorem norm_twoBodyMap_snd (ε s : ℝ) (a u : E) : ‖(twoBodyMap ε s a u).2‖ = ‖u‖ := by
  by_cases h : HasCollisionBy ε s a u
  · rw [twoBodyMap_of_hasCollisionBy h]
    exact LinearIsometryEquiv.norm_map _ _
  · rw [twoBodyMap_of_not_hasCollisionBy h]

/-- Exchanging the particle labels negates the two-body relative position and velocity. -/
theorem twoBodyMap_neg_neg (ε s : ℝ) (a u : E) :
    twoBodyMap ε s (-a) (-u) = -(twoBodyMap ε s a u) := by
  have hD : collisionDiscriminant ε (-a) (-u) = collisionDiscriminant ε a u := by
    rw [collisionDiscriminant_def, collisionDiscriminant_def, inner_neg_left, inner_neg_right,
      neg_neg, norm_neg, norm_neg]
  have ht : collisionTime ε (-a) (-u) = collisionTime ε a u := by
    rw [collisionTime_def, collisionTime_def, hD, inner_neg_left, inner_neg_right,
      neg_neg, norm_neg]
  have hc : HasCollisionBy ε s (-a) (-u) ↔ HasCollisionBy ε s a u := by
    simp [hasCollisionBy_iff, hD, ht]
  by_cases h : HasCollisionBy ε s a u
  · have hq : collisionPoint ε (-a) (-u) = -collisionPoint ε a u := by
      rw [collisionPoint_def, collisionPoint_def, ht, smul_neg, neg_add]
    simp only [twoBodyMap_of_hasCollisionBy (hc.2 h), twoBodyMap_of_hasCollisionBy h,
      ht, hq, reflection_orthogonal_singleton_apply_div_norm_sq, inner_neg_left, inner_neg_right,
      neg_neg, norm_neg, smul_neg, neg_sub_neg, Prod.neg_mk, neg_add, neg_sub]
    rw [← smul_neg, neg_sub]
  · rw [twoBodyMap_of_not_hasCollisionBy (mt hc.1 h), twoBodyMap_of_not_hasCollisionBy h,
      smul_neg, ← neg_add]
    rfl

/-- The relative displacement in a nonnegative two-body step is at most the step
duration times the relative speed. -/
theorem norm_twoBodyMap_fst_sub_le {ε s : ℝ} {a u : E}
    (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) :
    ‖(twoBodyMap ε s a u).1 - a‖ ≤ s * ‖u‖ := by
  by_cases hc : HasCollisionBy ε s a u
  · obtain ⟨hi, _, hts⟩ := (hasCollisionBy_iff ε s a u).1 hc
    have hτ := collisionTime_nonneg hε ha hi.le
    rw [twoBodyMap_of_hasCollisionBy hc]
    have heq : collisionPoint ε a u +
        (s - collisionTime ε a u) • (ℝ ∙ collisionPoint ε a u)ᗮ.reflection u - a =
        collisionTime ε a u • u +
          (s - collisionTime ε a u) • (ℝ ∙ collisionPoint ε a u)ᗮ.reflection u := by
      rw [collisionPoint_def]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ,
      abs_of_nonneg (sub_nonneg.mpr hts), LinearIsometryEquiv.norm_map]
    ring
  · rw [twoBodyMap_of_not_hasCollisionBy hc, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs]

/-- The distance to the origin after a two-body step is bounded by the initial
distance plus the maximum relative displacement. -/
theorem norm_twoBodyMap_fst_le {ε s : ℝ} {a u : E}
    (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) :
    ‖(twoBodyMap ε s a u).1‖ ≤ ‖a‖ + s * ‖u‖ := by
  let b := (twoBodyMap ε s a u).1
  calc
    ‖b‖ = ‖a + (b - a)‖ := by rw [add_comm a, sub_add_cancel]
    _ ≤ ‖a‖ + ‖b - a‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right (norm_twoBodyMap_fst_sub_le hε ha hs) _

/-- Starting outside the collision sphere, being strictly inside it at a nonnegative free-flight
time `s` forces a nongrazing collision by time `s`. -/
theorem hasCollisionBy_of_norm_lt {ε s : ℝ} {a u : E} (ha : ε ≤ ‖a‖)
    (hs : 0 ≤ s) (h : ‖a + s • u‖ < ε) : HasCollisionBy ε s a u := by
  have happ : inner ℝ a u < 0 := by
    by_contra! hn
    exact h.not_ge (ha.trans (norm_le_norm_add_smul_of_inner_nonneg hn hs))
  have hu : u ≠ 0 := ne_zero_of_map (f := innerₛₗ ℝ a) happ.ne
  exact ⟨happ, collisionDiscriminant_pos_of_norm_add_smul_lt hu h,
    (collisionTime_lt_of_norm_add_smul_lt hu h).le⟩

/-- At positive reduced discriminant, the velocity reflected across the orthogonal complement of
`collisionPoint ε a u` has positive inner product with that point. -/
theorem inner_collisionPoint_reflection_pos {ε : ℝ} {a u : E}
    (hD : 0 < collisionDiscriminant ε a u) :
    0 < inner ℝ (collisionPoint ε a u) ((ℝ ∙ collisionPoint ε a u)ᗮ.reflection u) := by
  rw [TauCeti.inner_reflection_orthogonal_singleton]
  exact neg_pos.mpr
    ((inner_collisionPoint_velocity_lt_zero_iff (ne_zero_of_collisionDiscriminant_pos hD)).2 hD)

/-- For an initial displacement with `ε ≤ ‖a‖`, including initial contact, and a time `0 ≤ s`,
the position after the two-body map also satisfies `ε ≤ ‖(twoBodyMap ε s a u).1‖`. -/
theorem le_norm_twoBodyMap_fst {ε s : ℝ} {a u : E}
    (ha : ε ≤ ‖a‖) (hs : 0 ≤ s) : ε ≤ ‖(twoBodyMap ε s a u).1‖ := by
  by_cases hε : 0 ≤ ε
  swap
  · exact (le_of_not_ge hε).trans (norm_nonneg _)
  by_cases h : HasCollisionBy ε s a u
  · rw [twoBodyMap_of_hasCollisionBy h]
    obtain ⟨_, hD, ht⟩ := (hasCollisionBy_iff ε s a u).1 h
    let q := collisionPoint ε a u
    have hu : u ≠ 0 := h.ne_zero
    have hq : ‖q‖ = ε := norm_collisionPoint hε hu hD.le
    have hout : 0 ≤ inner ℝ q ((ℝ ∙ q)ᗮ.reflection u) :=
      (inner_collisionPoint_reflection_pos hD).le
    exact hq.ge.trans (norm_le_norm_add_smul_of_inner_nonneg hout (sub_nonneg.mpr ht))
  · rw [twoBodyMap_of_not_hasCollisionBy h]
    exact le_of_not_gt fun hn ↦ h (hasCollisionBy_of_norm_lt ha hs hn)

/-- For a collision radius `0 ≤ ε` and a displacement with `ε ≤ ‖a‖`, `HasCollisionBy ε 0 a u`
holds exactly when the pair is on the collision sphere and approaching. -/
theorem hasCollisionBy_zero_iff {ε : ℝ} {a u : E} (hε : 0 ≤ ε) (ha : ε ≤ ‖a‖) :
    HasCollisionBy ε 0 a u ↔ ‖a‖ = ε ∧ inner ℝ a u < 0 := by
  rw [hasCollisionBy_iff]
  constructor
  · rintro ⟨hi, hD, ht⟩
    have hu : u ≠ 0 := ne_zero_of_collisionDiscriminant_pos hD
    have hzero : collisionTime ε a u = 0 := le_antisymm ht (collisionTime_nonneg hε ha hi.le)
    have hnorm := norm_collisionPoint hε hu hD.le
    rw [collisionPoint_eq_self_of_collisionTime_eq_zero hzero] at hnorm
    exact ⟨hnorm, hi⟩
  · rintro ⟨hn, hi⟩
    exact ⟨hi, collisionDiscriminant_pos_of_norm_eq hn hi.ne,
      (collisionTime_eq_zero_of_norm_eq hn hi).le⟩

/-- When `HasCollisionBy ε 0 a u` fails, the two-body map at time zero leaves the state
unchanged. -/
theorem twoBodyMap_zero_of_not_hasCollisionBy {ε : ℝ} {a u : E}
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
    refine ⟨?_, hD, by linarith⟩
    simpa only [zero_smul, add_zero] using
      (monotone_inner_add_smul_self_right a u hs).trans_lt hi
  · rintro ⟨hi, hD, ht⟩
    have hst : s < collisionTime ε a u := by
      by_contra! ht'
      exact h₀ ⟨hi, hD, ht'⟩
    have hAt := (inner_collisionPoint_velocity_lt_zero_iff hu).2 hD
    rw [collisionPoint_def] at hAt
    exact ⟨(monotone_inner_add_smul_self_right a u hst.le).trans_lt hAt, hD, by linarith⟩

/-- The right-continuous two-body map satisfies the semigroup law at nonnegative times. -/
theorem twoBodyMap_add {ε s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (a u : E) :
    twoBodyMap ε (s + r) a u =
      twoBodyMap ε r (twoBodyMap ε s a u).1 (twoBodyMap ε s a u).2 := by
  by_cases h : HasCollisionBy ε s a u
  · obtain ⟨-, hD, ht⟩ := (hasCollisionBy_iff ε s a u).1 h
    have h' : HasCollisionBy ε (s + r) a u := h.mono (le_add_of_nonneg_right hr)
    rw [twoBodyMap_of_hasCollisionBy h, twoBodyMap_of_hasCollisionBy h']
    let t := collisionTime ε a u
    let q := collisionPoint ε a u
    let w := (ℝ ∙ q)ᗮ.reflection u
    have hout : 0 ≤ inner ℝ q w := (inner_collisionPoint_reflection_pos hD).le
    have hn : ¬ HasCollisionBy ε r (q + (s - t) • w) w := by
      intro hc
      have hmono := monotone_inner_add_smul_self_right q w (sub_nonneg.2 ht)
      simp only [zero_smul, add_zero] at hmono
      exact hc.1.not_ge (hout.trans hmono)
    dsimp only
    rw [twoBodyMap_of_not_hasCollisionBy hn]
    congr 1
    module
  · rw [twoBodyMap_of_not_hasCollisionBy h]
    have he := hasCollisionBy_shift_iff (r := r) hs h
    by_cases h' : HasCollisionBy ε (s + r) a u
    · rw [twoBodyMap_of_hasCollisionBy h', twoBodyMap_of_hasCollisionBy (he.2 h')]
      have hu : u ≠ 0 := h'.ne_zero
      rw [collisionTime_add_smul _ _ _ hu, collisionPoint_add_smul]
      congr 1
      module
    · rw [twoBodyMap_of_not_hasCollisionBy h',
        twoBodyMap_of_not_hasCollisionBy (fun h'' ↦ h' (he.1 h''))]
      congr 1
      module

end TauCeti.HardSphere
