/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Flat position spaces for hard spheres

A flat position space has a Euclidean additive cover that is isometric and
preserves volume locally. The short lift recovers a displacement in the cover
from a displacement below the injectivity radius. The cover is an open quotient map, so a
flat position space is second countable and path connected.

The carrier abstracts the Euclidean positions in Gallagher, Saint-Raymond and Texier,
*From Newton to Boltzmann*, Chapter 4, and the torus positions in Bodineau, Gallagher,
Saint-Raymond and Simonella, *Statistical dynamics of a hard sphere gas*, §1.1.
-/

public section

open Function MeasureTheory Set Topology
open scoped ENNReal Topology

namespace TauCeti.HardSphere

/-- A proper normed position group equipped with a Euclidean cover, an injectivity
radius, and a translation-invariant measure agreeing locally with Euclidean volume. -/
class FlatPositionSpace (d : ℕ) (X : Type*) [NormedAddCommGroup X] [ProperSpace X]
    [MeasureSpace X] [BorelSpace X] where
  /-- The additive covering map. -/
  cover : EuclideanSpace ℝ (Fin d) →+ X
  /-- The injectivity radius. -/
  radius : ℝ≥0∞
  /-- The injectivity radius is positive. -/
  radius_pos : 0 < radius
  /-- Every position has a Euclidean lift. -/
  surjective_cover : Surjective cover
  /-- The cover does not increase norms. -/
  norm_cover_le (a : EuclideanSpace ℝ (Fin d)) : ‖cover a‖ ≤ ‖a‖
  /-- A position of norm below the radius has a lift with the same norm. -/
  exists_lift (x : X) (hx : ENNReal.ofReal ‖x‖ < radius) :
    ∃ a, cover a = x ∧ ‖a‖ = ‖x‖
  /-- The cover is injective on the open ball of the injectivity radius. -/
  injOn_cover : InjOn cover {a | ENNReal.ofReal ‖a‖ < radius}
  /-- The measure of positions is invariant under translations. -/
  isAddLeftInvariant_volume : (volume : Measure X).IsAddLeftInvariant
  /-- Measurable sets inside the injectivity ball retain their volume under the cover. -/
  volume_image_cover (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A)
    (hAρ : A ⊆ {a | ENNReal.ofReal ‖a‖ < radius}) : volume (cover '' A) = volume A

namespace FlatPositionSpace

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
  [MeasureSpace X] [BorelSpace X] [flat : FlatPositionSpace d X]

/-- The short lift is the unique lift in the injectivity ball when the position is
inside that ball, with value zero for positions outside it. -/
noncomputable def shortLift (x : X) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hx : ENNReal.ofReal ‖x‖ < radius d X then (exists_lift x hx).choose else 0

/-- A position inside the injectivity ball is the image of its short lift. -/
@[simp]
theorem cover_shortLift {x : X} (hx : ‖x‖ₑ < radius d X) :
    (cover (d := d)) (shortLift x) = x := by
  rw [shortLift, dite_eq_left (by simpa only [ofReal_norm] using hx)]
  exact (exists_lift x (by simpa only [ofReal_norm] using hx)).choose_spec.1

/-- The short lift has the same norm as the position in the injectivity ball. -/
@[simp]
theorem norm_shortLift {x : X} (hx : ‖x‖ₑ < radius d X) :
    ‖(shortLift (d := d)) x‖ = ‖x‖ := by
  rw [shortLift, dite_eq_left (by simpa only [ofReal_norm] using hx)]
  exact (exists_lift x (by simpa only [ofReal_norm] using hx)).choose_spec.2

/-- Outside the injectivity ball there is no lift in that ball. -/
theorem not_exists_lift_of_radius_le {x : X} (hx : radius d X ≤ ENNReal.ofReal ‖x‖) :
    ¬ ∃ a, (cover (d := d)) a = x ∧ ENNReal.ofReal ‖a‖ < radius d X := by
  rintro ⟨a, rfl, ha⟩
  exact ha.not_ge (hx.trans (ENNReal.ofReal_le_ofReal (norm_cover_le a)))

/-- The short lift is zero outside the injectivity ball. -/
@[simp]
theorem shortLift_eq_zero_of_radius_le {x : X} (hx : radius d X ≤ ‖x‖ₑ) :
    (shortLift (d := d)) x = 0 := by
  rw [shortLift, dite_eq_right (by simpa only [ofReal_norm] using hx.not_gt)]

/-- The short lift recovers any lift inside the injectivity ball. -/
@[simp]
theorem shortLift_cover {a : EuclideanSpace ℝ (Fin d)}
    (ha : ‖a‖ₑ < radius d X) :
    shortLift ((cover (X := X)) a) = a := by
  have ha' : ENNReal.ofReal ‖a‖ < radius d X := by simpa only [ofReal_norm] using ha
  have hx := (ENNReal.ofReal_le_ofReal (norm_cover_le (X := X) a)).trans_lt ha'
  have hx' : ‖(cover (X := X)) a‖ₑ < radius d X := by simpa only [ofReal_norm] using hx
  exact (injOn_cover (d := d) (X := X))
    (by rw [mem_ofPred_eq, norm_shortLift hx']; exact hx) ha' (cover_shortLift hx')

/-- The short lift of zero is zero. -/
@[simp]
theorem shortLift_zero : (shortLift (d := d)) (0 : X) = 0 := by
  have h : ENNReal.ofReal ‖(0 : EuclideanSpace ℝ (Fin d))‖ < radius d X := by
    rw [norm_zero, ENNReal.ofReal_zero]
    exact radius_pos
  rw [← (cover (d := d) (X := X)).map_zero, shortLift_cover (by simpa only [ofReal_norm] using h)]

/-- A position inside the injectivity ball has exactly one lift inside that ball. -/
theorem existsUnique_lift {x : X} (hx : ENNReal.ofReal ‖x‖ < radius d X) :
    ∃! a, (cover (d := d)) a = x ∧ ENNReal.ofReal ‖a‖ < radius d X := by
  refine ⟨shortLift x, ⟨cover_shortLift (by simpa only [ofReal_norm] using hx), ?_⟩, ?_⟩
  · rwa [norm_shortLift (by simpa only [ofReal_norm] using hx)]
  · rintro a ⟨hax, ha⟩
    rw [← hax]
    exact (shortLift_cover (by simpa only [mem_ofPred_eq, ofReal_norm] using ha)).symm

/-- Taking a short lift commutes with negation. -/
@[simp]
theorem shortLift_neg (x : X) : (shortLift (d := d)) (-x) = -shortLift x := by
  by_cases hx : ENNReal.ofReal ‖x‖ < radius d X
  · have ha : ENNReal.ofReal ‖-(shortLift (d := d)) x‖ < radius d X := by
      rw [norm_neg, norm_shortLift (by simpa only [ofReal_norm] using hx)]
      exact hx
    have ha' : ‖-(shortLift (d := d)) x‖ₑ < radius d X := by simpa only [ofReal_norm] using ha
    rw [← shortLift_cover (X := X) ha', map_neg,
      cover_shortLift (by simpa only [ofReal_norm] using hx)]
  · have hnx : radius d X ≤ ENNReal.ofReal ‖-x‖ := by simpa only [norm_neg] using le_of_not_gt hx
    rw [shortLift_eq_zero_of_radius_le (by simpa only [ofReal_norm] using hnx),
      shortLift_eq_zero_of_radius_le (by simpa only [ofReal_norm] using le_of_not_gt hx),
      neg_zero]

/-- The cover is 1-Lipschitz. -/
theorem lipschitzWith_cover : LipschitzWith 1 (cover (d := d) (X := X)) := by
  intro a b
  simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm, ← map_sub]
  exact ENNReal.ofReal_le_ofReal (norm_cover_le (X := X) (a - b))

/-- A covering displacement shorter than the injectivity radius preserves its norm. -/
theorem norm_cover_eq {a : EuclideanSpace ℝ (Fin d)}
    (ha : ENNReal.ofReal ‖a‖ < radius d X) : ‖(cover (X := X)) a‖ = ‖a‖ := by
  have hx := (ENNReal.ofReal_le_ofReal (norm_cover_le (X := X) a)).trans_lt ha
  rw [← norm_shortLift (by simpa only [ofReal_norm] using hx),
    shortLift_cover (by simpa only [ofReal_norm] using ha)]

/-- At short displacements the covered difference has the original Euclidean norm. -/
theorem norm_cover_sub_eq {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ENNReal.ofReal ‖a - b‖ < radius d X) :
    ‖(cover (X := X)) a - cover b‖ = ‖a - b‖ := by
  rw [← map_sub, norm_cover_eq hab]

/-- At distances below the injectivity radius, the cover preserves distances. -/
theorem edist_cover_eq {a b : EuclideanSpace ℝ (Fin d)} (hab : edist a b < radius d X) :
    edist ((cover (X := X)) a) (cover b) = edist a b := by
  simp only [edist_dist, dist_eq_norm] at hab ⊢
  rw [norm_cover_sub_eq hab]

/-- The image of a ball of radius at most the injectivity radius is a ball of the same radius. -/
theorem image_eball_cover (a : EuclideanSpace ℝ (Fin d)) {r : ℝ≥0∞}
    (hr : r ≤ radius d X) :
    (cover (X := X)) '' Metric.eball a r = Metric.eball (cover a) r := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [Metric.mem_eball, edist_cover_eq ((Metric.mem_eball.1 hb).trans_le hr)]
    exact hb
  · intro hx
    have hb : ENNReal.ofReal ‖x - (cover (d := d)) a‖ < r := by
      simpa only [Metric.mem_eball, edist_dist, dist_eq_norm] using hx
    obtain ⟨b, hbc, hbn⟩ := exists_lift (d := d) (x - cover a) (hb.trans_le hr)
    refine ⟨b + a, ?_, by rw [map_add, hbc, sub_add_cancel]⟩
    rwa [Metric.mem_eball, edist_dist, dist_eq_norm, add_sub_cancel_right, hbn]

/-- The metric-ball version of the local ball image formula. -/
theorem image_ball_cover (a : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : ENNReal.ofReal r ≤ radius d X) :
    (cover (X := X)) '' Metric.ball a r = Metric.ball (cover a) r := by
  simpa only [Metric.eball_ofReal] using image_eball_cover a hr

/-- The radius ball in the cover is the set of lifts of norm below the radius. -/
theorem eball_zero_eq (d : ℕ) (X : Type*) [NormedAddCommGroup X] [ProperSpace X]
    [MeasureSpace X] [BorelSpace X] [FlatPositionSpace d X] :
    Metric.eball (0 : EuclideanSpace ℝ (Fin d)) (radius d X) =
      {a | ENNReal.ofReal ‖a‖ < radius d X} := by
  ext a
  simp [Metric.mem_eball, edist_dist, dist_eq_norm]

/-- The covering homomorphism is an open map. -/
theorem isOpenMap_cover : IsOpenMap (cover (d := d) (X := X)) := by
  intro U hU
  rw [EMetric.isOpen_iff] at hU ⊢
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, hr0, hrU⟩ := hU a ha
  let s := min r (radius d X)
  refine ⟨s, lt_min hr0 (radius_pos (d := d) (X := X)), ?_⟩
  rw [← image_eball_cover a (min_le_right _ _)]
  exact image_mono ((Metric.eball_subset_eball (min_le_left _ _)).trans hrU)

/-- The short lift is continuous on the injectivity ball. -/
theorem continuousOn_shortLift :
    ContinuousOn (shortLift (d := d)) (Metric.eball (0 : X) (radius d X)) := by
  have hi := (isOpenMap_cover (d := d) (X := X)).domRestrict
    (Metric.isOpen_eball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := radius d X))
  have hl : LeftInvOn (shortLift (d := d)) (cover (X := X))
      (Metric.eball (0 : EuclideanSpace ℝ (Fin d)) (radius d X)) :=
    fun a ha ↦ by
      rw [eball_zero_eq] at ha
      exact shortLift_cover (by simpa only [mem_ofPred_eq, ofReal_norm] using ha)
  have h := hi.continuousOn_image_of_leftInvOn hl
  rw [image_eball_cover _ le_rfl, map_zero] at h
  exact h

/-- The short lift is Borel measurable: it is continuous on the injectivity ball and zero outside
it. -/
@[fun_prop]
theorem measurable_shortLift : Measurable (shortLift (d := d) (X := X)) := by
  classical
  have h : (shortLift (d := d) (X := X)) = (Metric.eball (0 : X) (radius d X)).piecewise
      shortLift 0 := by
    funext x
    by_cases hx : x ∈ Metric.eball (0 : X) (radius d X)
    · rw [piecewise_eq_of_mem _ _ _ hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx, Pi.zero_apply, shortLift_eq_zero_of_radius_le]
      rwa [Metric.mem_eball, edist_zero_right, not_lt] at hx
  rw [h]
  exact continuousOn_shortLift.measurable_piecewise continuousOn_const
    Metric.isOpen_eball.measurableSet

/-- The Euclidean cover of a flat position space is an open quotient map. -/
theorem isOpenQuotientMap_cover : IsOpenQuotientMap (cover (d := d) (X := X)) :=
  ⟨surjective_cover, lipschitzWith_cover.continuous, isOpenMap_cover⟩

include flat in
/-- The position space is second countable, since it has an open Euclidean cover. -/
theorem secondCountableTopology_of_cover : SecondCountableTopology X :=
  (isOpenQuotientMap_cover (d := d) (X := X)).secondCountableTopology

include flat in
/-- A flat position space is path connected, as an image of Euclidean space. -/
theorem pathConnectedSpace_of_cover : PathConnectedSpace X :=
  (surjective_cover (d := d) (X := X)).pathConnectedSpace lipschitzWith_cover.continuous

/-- Free transport at fixed time and velocity is a translation homeomorphism. -/
def freeTransport (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) : X ≃ₜ X :=
  Homeomorph.addRight (cover (t • v))

/-- Free transport adds the covered displacement. -/
@[simp]
theorem freeTransport_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) (x : X) :
    freeTransport t v x = x + cover (t • v) := by
  rw [freeTransport, Homeomorph.coe_addRight]

/-- The inverse of free transport is free transport for the opposite time. -/
theorem freeTransport_symm (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (freeTransport (X := X) t v).symm = freeTransport (-t) v := by
  ext x
  apply (freeTransport (X := X) t v).injective
  rw [Homeomorph.apply_symm_apply, freeTransport_apply, freeTransport_apply,
    neg_smul, map_neg, neg_add_cancel_right]

/-- Inverse free transport subtracts the covered displacement. -/
@[simp]
theorem freeTransport_symm_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) (x : X) :
    (freeTransport t v).symm x = x - cover (t • v) := by
  rw [freeTransport_symm, freeTransport_apply, neg_smul, map_neg, sub_eq_add_neg]

/-- Free transport is continuous jointly in time and position. -/
theorem continuous_freeTransport (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun z : ℝ × X ↦ freeTransport z.1 v z.2) :=
  continuous_snd.add (lipschitzWith_cover.continuous.comp (continuous_fst.smul continuous_const))

end FlatPositionSpace

noncomputable instance (d : ℕ) : FlatPositionSpace d (EuclideanSpace ℝ (Fin d)) where
  cover := AddMonoidHom.id _
  radius := ∞
  radius_pos := by simp
  surjective_cover := fun x ↦ ⟨x, rfl⟩
  norm_cover_le _ := le_rfl
  exists_lift x _ := ⟨x, rfl, rfl⟩
  injOn_cover := fun _ _ _ _ h ↦ h
  isAddLeftInvariant_volume := inferInstance
  volume_image_cover A _ _ := by rw [AddMonoidHom.coe_id, image_id]

namespace FlatPositionSpace

/-- The cover of Euclidean space is the identity. -/
@[simp]
theorem cover_euclidean {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : cover x = x :=
  rfl

/-- The injectivity radius of Euclidean space is infinite. -/
@[simp]
theorem radius_euclidean (d : ℕ) : radius d (EuclideanSpace ℝ (Fin d)) = ∞ :=
  rfl

/-- The Euclidean short lift is defined on all of space and is the identity. -/
@[simp]
theorem shortLift_euclidean {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : shortLift x = x := by
  have h : ENNReal.ofReal ‖x‖ < radius d (EuclideanSpace ℝ (Fin d)) := by
    rw [radius_euclidean]
    exact ENNReal.ofReal_lt_top
  have he : ‖x‖ₑ < radius d (EuclideanSpace ℝ (Fin d)) := by simpa only [ofReal_norm] using h
  simpa only [cover_euclidean] using shortLift_cover he

/-- In Euclidean space free transport adds the time-scaled velocity. -/
theorem freeTransport_euclidean {d : ℕ} (t : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    freeTransport t v x = x + t • v := by rw [freeTransport_apply, cover_euclidean]

end FlatPositionSpace
end TauCeti.HardSphere
