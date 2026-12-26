/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Alexander.ShortTime
public import TauCeti.Dynamics.HardSphere.PairMap.Basic
public import TauCeti.Dynamics.HardSphere.Trajectory.Basic
import TauCeti.Dynamics.HardSphere.Scattering.Reflection
import TauCeti.Dynamics.HardSphere.Trajectory.Uniqueness
import TauCeti.Dynamics.HardSphere.TwoBody.Grazing

/-!
# The step map of hard-sphere dynamics

Let `S_{δ,R}` be the set `TauCeti.HardSphere.shortTimeSet` of the configurations of `N` hard spheres
of diameter `ε` whose motion for the time `δ` splits into independent two-body problems. Two
particles form a near pair when their distance is at most `r = ε + 2 R δ`. On `S_{δ,R}` every
particle `i` has at most one near partner (`TauCeti.HardSphere.nearPartner`). The step map
(`TauCeti.HardSphere.stepMap`) moves each particle with its near partner by the pair map
`TauCeti.HardSphere.pairMap`, and by free transport if it has none. The blocks are disjoint, so each
particle is moved exactly once.

For `ε + 4 R δ` below the injectivity radius, the step maps for the times `t ∈ [0, δ]` give the
hard-sphere trajectory that starts at a configuration of `S_{δ,R}`. On `[0, δ]` only near pairs come
into contact, and each of them at most once.

## Main definitions

* `TauCeti.HardSphere.nearPairs`: the pairs of particles at distance at most `r`.
* `TauCeti.HardSphere.nearPartner`: the near partner of a particle, or the particle itself.
* `TauCeti.HardSphere.stepMap`: the step map.

## Main results

* `TauCeti.HardSphere.isTrajectory_stepMap`: `t ↦ Φ_t Z` is a trajectory on `[0, δ]` for every
  `Z ∈ S_{δ,R}`, and `TauCeti.HardSphere.stepMap_zero` says that it starts at `Z`.
* `TauCeti.HardSphere.dist_le_of_dist_stepMap_le`: only near pairs come into contact.
* `TauCeti.HardSphere.subsingleton_contactTimes_stepMap`: every pair comes into contact at most
  once.
* `TauCeti.HardSphere.injOn_stepMap`: the step map is injective on `S_{δ,R}`.
* `TauCeti.HardSphere.pairwise_nearPairs_of_mem_shortTimeSet`: the near pairs of a configuration of
  `S_{δ,R}` form a matching.
* `TauCeti.HardSphere.sum_norm_sq_stepMap`: the step map preserves the kinetic energy, so that the
  velocities stay in the ball of radius `R`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the proof of Proposition 4.1.1).
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

/-! ### Near partners -/

section NearPartner

variable {N : ℕ} {X V : Type*} [PseudoMetricSpace X] {r : ℝ} {Z : Fin N → X × V}

/-- The unordered pairs of different particles at distance at most `r`. -/
def nearPairs (r : ℝ) (Z : Fin N → X × V) : Set (Sym2 (Fin N)) :=
  Sym2.fromRel (r := fun i j ↦ i ≠ j ∧ dist (Z i).1 (Z j).1 ≤ r)
    ⟨fun _ _ h ↦ ⟨h.1.symm, (dist_comm _ _).trans_le h.2⟩⟩

/-- A pair is near when its members are different and at distance at most `r`. -/
@[simp]
theorem mk_mem_nearPairs {i j : Fin N} :
    s(i, j) ∈ nearPairs r Z ↔ i ≠ j ∧ dist (Z i).1 (Z j).1 ≤ r :=
  Sym2.fromRel_prop

/-- The **near partner** of the particle `i` at the range `r`: a particle at distance at most `r`
from `i`, or `i` itself if there is none. For configurations of `shortTimeSet` and `r = ε + 2 R δ`
there is at most one such particle. -/
noncomputable def nearPartner (r : ℝ) (Z : Fin N → X × V) : Fin N → Fin N :=
  (nearPairs r Z).pairPartner

theorem nearPartner_def (r : ℝ) (Z : Fin N → X × V) :
    nearPartner r Z = (nearPairs r Z).pairPartner :=
  (rfl)

/-- A particle different from its near partner is within the range of it. -/
theorem dist_nearPartner_le {i : Fin N} (h : nearPartner r Z i ≠ i) :
    dist (Z i).1 (Z (nearPartner r Z i)).1 ≤ r :=
  (mk_mem_nearPairs.1 (Set.mk_pairPartner_mem_of_ne h)).2

/-- A particle with another one in its range is not its own near partner. -/
theorem nearPartner_ne_self_of_dist_le {i j : Fin N} (hij : i ≠ j) (h : dist (Z i).1 (Z j).1 ≤ r) :
    nearPartner r Z i ≠ i := by
  have hex : ∃ k, s(i, k) ∈ nearPairs r Z := ⟨j, mk_mem_nearPairs.2 ⟨hij, h⟩⟩
  exact (mk_mem_nearPairs.1 (Set.mk_pairPartner_mem hex)).1.symm

/-- A particle is its own near partner when no other particle is in its range. -/
theorem nearPartner_eq_self_iff {i : Fin N} :
    nearPartner r Z i = i ↔ ∀ j, i ≠ j → r < dist (Z i).1 (Z j).1 :=
  ⟨fun h _ hij ↦ not_le.1 fun hle ↦ nearPartner_ne_self_of_dist_le hij hle h, fun h ↦
    by_contra fun hne ↦ (h _ (Ne.symm hne)).not_ge (dist_nearPartner_le hne)⟩

/-- If the near pairs form a matching, the near partner of `i` is the only particle near to `i`. -/
theorem nearPartner_eq_of_dist_le (hM : (nearPairs r Z).Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q)
    {i j : Fin N} (hij : i ≠ j) (h : dist (Z i).1 (Z j).1 ≤ r) : nearPartner r Z i = j :=
  hM.pairPartner_eq_of_mem (mk_mem_nearPairs.2 ⟨hij, h⟩)

/-- If the near pairs form a matching, the near partner function is an involution. -/
theorem nearPartner_involutive (hM : (nearPairs r Z).Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q) :
    Function.Involutive (nearPartner r Z) :=
  hM.pairPartner_involutive

end NearPartner

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε δ R r s t : ℝ}
  {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- The near pairs of a configuration of `S_{δ,R}` form a matching. -/
theorem pairwise_nearPairs_of_mem_shortTimeSet (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) :
    (nearPairs (ε + 2 * R * δ) Z).Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q := by
  rintro p hp q hq hpq i ⟨j, rfl⟩ ⟨k, rfl⟩
  have hj := mk_mem_nearPairs.1 hp
  have hk := mk_mem_nearPairs.1 hq
  exact hpq (by rw [eq_of_dist_le_of_mem_shortTimeSet hZ hj.1 hk.1 hj.2 hk.2])

/-! ### The step map -/

/-- The **step map** for the time `s` with near pairs at the range `r`: every particle moves with
its near partner by the pair map, and by free transport if it has none. The step map `Φ_δ` of
`S_{δ,R}` has the range `r = ε + 2 R δ` and the time `s = δ`. -/
noncomputable def stepMap (d : ℕ) [FlatPositionSpace d X] (ε r s : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) : Fin N → X × EuclideanSpace ℝ (Fin d) :=
  fun i ↦ if nearPartner r Z i = i then freeFlow d X N s Z i
    else pairMap d ε s i (nearPartner r Z i) Z i

/-- A particle without near partner moves by free transport. -/
theorem stepMap_apply_of_nearPartner_eq_self {i : Fin N} (h : nearPartner r Z i = i) (ε s : ℝ) :
    stepMap d ε r s Z i = freeFlow d X N s Z i := by
  simp only [stepMap, h, ↓reduceIte]

/-- A particle with a near partner moves with it by the pair map. -/
theorem stepMap_apply_of_nearPartner_ne_self {i : Fin N} (h : nearPartner r Z i ≠ i) (ε s : ℝ) :
    stepMap d ε r s Z i = pairMap d ε s i (nearPartner r Z i) Z i := by
  simp only [stepMap, h, ↓reduceIte]

/-- If the near pairs form a matching, the step map moves the two particles of a near pair by their
pair map. -/
theorem stepMap_apply_of_dist_le (hM : (nearPairs r Z).Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q)
    {i j : Fin N} (hij : i ≠ j) (h : dist (Z i).1 (Z j).1 ≤ r) (ε s : ℝ) :
    stepMap d ε r s Z i = pairMap d ε s i j Z i ∧ stepMap d ε r s Z j = pairMap d ε s i j Z j := by
  have h' : dist (Z j).1 (Z i).1 ≤ r := by rwa [dist_comm]
  refine ⟨?_, ?_⟩
  · rw [stepMap_apply_of_nearPartner_ne_self (nearPartner_ne_self_of_dist_le hij h),
      nearPartner_eq_of_dist_le hM hij h]
  · rw [stepMap_apply_of_nearPartner_ne_self (nearPartner_ne_self_of_dist_le hij.symm h'),
      nearPartner_eq_of_dist_le hM hij.symm h', pairMap_swap]

/-- The speeds of two particles of a configuration of `S_{δ,R}`. -/
private theorem norm_sq_add_norm_sq_le (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) {i j : Fin N}
    (hij : i ≠ j) : ‖(Z i).2‖ ^ 2 + ‖(Z j).2‖ ^ 2 ≤ R ^ 2 := by
  rw [← Finset.sum_pair (f := fun l ↦ ‖(Z l).2‖ ^ 2) hij]
  exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans
    (mem_shortTimeSet_iff.1 hZ).2.1

private theorem norm_snd_le (hR : 0 ≤ R) (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) (i : Fin N) :
    ‖(Z i).2‖ ≤ R :=
  abs_le_of_sq_le_sq' ((Finset.single_le_sum (f := fun l ↦ ‖(Z l).2‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans (mem_shortTimeSet_iff.1 hZ).2.1) hR |>.2

/-- The near pairs of a configuration of `S_{δ,R}` are in the domain of their pair map. -/
theorem mem_pairMapDomain_of_mem_shortTimeSet (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) {i j : Fin N} (hij : i ≠ j)
    (h : dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ) : Z ∈ pairMapDomain (X := X) d ε δ i j :=
  mem_pairMapDomain_of_norm_le hδ (mem_hardCoreSet_iff.1 (mem_shortTimeSet_iff.1 hZ).1 hij)
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hρ) (norm_snd_le hR hZ i)
    (norm_snd_le hR hZ j)

/-- By time `t` the step map moves every particle by at most `R t`. -/
theorem dist_stepMap_fst_le (hε : 0 ≤ ε) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) (ht : 0 ≤ t) (i : Fin N) :
    dist (stepMap d ε (ε + 2 * R * δ) t Z i).1 (Z i).1 ≤ R * t := by
  by_cases h : nearPartner (ε + 2 * R * δ) Z i = i
  · rw [stepMap_apply_of_nearPartner_eq_self h, freeFlow_apply, dist_eq_norm, add_sub_cancel_left]
    refine (norm_cover_le _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_snd_le hR hZ i) ht
  rw [stepMap_apply_of_nearPartner_ne_self h, pairMap_apply_left, dist_eq_norm,
    add_sub_cancel_left]
  set j := nearPartner (ε + 2 * R * δ) Z i
  have hij : i ≠ j := Ne.symm h
  have hle := dist_nearPartner_le h
  have ha := le_norm_shortLift_of_mem_pairMapDomain hδ
    (mem_pairMapDomain_of_mem_shortTimeSet hR hδ hρ hZ hij hle)
  have h1 := norm_twoBodyMap_fst_sub_le (u := (Z i).2 - (Z j).2) hε ha ht
  have h2 := norm_sq_add_norm_sq_le hZ hij
  have h3 := parallelogram_law_with_norm ℝ (Z i).2 (Z j).2
  have h4 : ‖(Z i).2 + (Z j).2‖ + ‖(Z i).2 - (Z j).2‖ ≤ 2 * R := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (‖(Z i).2 + (Z j).2‖ - ‖(Z i).2 - (Z j).2‖)]
  refine (norm_cover_le _).trans ?_
  rw [relativeMotion_def, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h5 := norm_add_le (t • ((Z i).2 + (Z j).2))
    ((twoBodyMap ε t (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)).1 -
      shortLift ((Z i).1 - (Z j).1))
  rw [norm_smul, Real.norm_of_nonneg ht] at h5
  nlinarith [mul_le_mul_of_nonneg_left h4 ht]

/-! ### Contacts under the step map -/

/-- **Only near pairs come into contact** by time `δ`: two particles at distance at most `ε` after
the step map for a time `t ∈ [0, δ]` are at distance at most `ε + 2 R δ` at the start. -/
theorem dist_le_of_dist_stepMap_le (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) (ht : t ∈ Icc 0 δ) {i j : Fin N}
    (h : dist (stepMap d ε (ε + 2 * R * δ) t Z i).1 (stepMap d ε (ε + 2 * R * δ) t Z j).1 ≤ ε) :
    dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ := by
  have hδ := ht.1.trans ht.2
  have hi := dist_stepMap_fst_le hε hR hδ hρ hZ ht.1 i
  have hj := dist_stepMap_fst_le hε hR hδ hρ hZ ht.1 j
  rw [dist_comm] at hi
  have h4 := dist_triangle4 (Z i).1 (stepMap d ε (ε + 2 * R * δ) t Z i).1
    (stepMap d ε (ε + 2 * R * δ) t Z j).1 (Z j).1
  nlinarith [mul_le_mul_of_nonneg_left ht.2 hR]

/-- A contact of a configuration of `S_{δ,R}` is outgoing, read through the short lift. -/
private theorem inner_shortLift_pos (hε : 0 ≤ ε)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) {i j : Fin N} (hij : i ≠ j)
    (hlt : ‖(Z i).1 - (Z j).1‖ₑ < radius d X)
    (h : ‖shortLift (d := d) ((Z i).1 - (Z j).1)‖ = ε) :
    0 < inner ℝ (shortLift (d := d) ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2) := by
  have hc : s(i, j) ∈ contactPairs ε Z :=
    mk_mem_contactPairs.2 ⟨hij, by rw [dist_eq_norm, ← norm_shortLift hlt, h]⟩
  have := (mem_shortTimeSet_iff.1 hZ).2.2.2.1 i j hc
  rw [normalVelocity_def, contactNormal_def, real_inner_smul_right, real_inner_comm] at this
  exact pos_of_mul_pos_right this (by positivity)

section NearPair

variable (hε : 0 ≤ ε) (hR : 0 ≤ R) (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
  (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) {i j : Fin N} (hij : i ≠ j)
  (h : dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ)

include hε hR hρ hZ hij h

/-- At the start, the motion of a near pair has no collision. -/
private theorem not_hasCollisionBy_zero_of_near (hδ : 0 ≤ δ) :
    ¬ HasCollisionBy ε 0 (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2) := by
  have hdom := mem_pairMapDomain_of_mem_shortTimeSet hR hδ hρ hZ hij h
  rw [hasCollisionBy_zero_iff hε (le_norm_shortLift_of_mem_pairMapDomain hδ hdom)]
  exact fun hc ↦ (inner_shortLift_pos hε hZ hij
    (enorm_sub_lt_radius_of_mem_pairMapDomain hδ hdom) hc.1).not_gt hc.2

/-- **Contacts of a near pair** under the step map are outgoing, and those at a positive time are
collisions at this time. -/
private theorem contact_of_near (ht : t ∈ Icc 0 δ)
    (hc : dist (stepMap d ε (ε + 2 * R * δ) t Z i).1 (stepMap d ε (ε + 2 * R * δ) t Z j).1 = ε) :
    0 < inner ℝ (relativeMotion d ε t i j Z).1 (relativeMotion d ε t i j Z).2 ∧
      (0 < t → HasCollisionBy ε t (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2) ∧
        collisionTime ε (shortLift (d := d) ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2) = t) := by
  have hδ := ht.1.trans ht.2
  have hdom := mem_pairMapDomain_of_mem_shortTimeSet hR hδ hρ hZ hij h
  obtain ⟨hi, hj⟩ := stepMap_apply_of_dist_le (pairwise_nearPairs_of_mem_shortTimeSet hZ) hij h ε t
  rw [hi, hj, dist_pairMap hε ht.1 (pairMapDomain_anti ht.2 hdom), relativeMotion_def] at hc
  rw [relativeMotion_def]
  exact inner_twoBodyMap_pos_of_norm_eq hε (le_norm_shortLift_of_mem_pairMapDomain hδ hdom)
    (inner_shortLift_pos hε hZ hij (enorm_sub_lt_radius_of_mem_pairMapDomain hδ hdom))
    ((mem_shortTimeSet_iff.1 hZ).2.2.2.2 i j hij h) ht hc

/-- The relative position and velocity of a near pair after the step map. -/
private theorem relative_stepMap (ht : t ∈ Icc 0 δ) :
    shortLift ((stepMap d ε (ε + 2 * R * δ) t Z i).1 - (stepMap d ε (ε + 2 * R * δ) t Z j).1) =
        (relativeMotion d ε t i j Z).1 ∧
      (stepMap d ε (ε + 2 * R * δ) t Z i).2 - (stepMap d ε (ε + 2 * R * δ) t Z j).2 =
        (relativeMotion d ε t i j Z).2 := by
  obtain ⟨hi, hj⟩ := stepMap_apply_of_dist_le (pairwise_nearPairs_of_mem_shortTimeSet hZ) hij h ε t
  rw [hi, hj, pairMap_snd_sub]
  exact ⟨shortLift_pairMap hε ht.1 (pairMapDomain_anti ht.2
    (mem_pairMapDomain_of_mem_shortTimeSet hR (ht.1.trans ht.2) hρ hZ hij h)), rfl⟩

end NearPair

/-- **The step map for the time `0` is the identity** on `S_{δ,R}`. -/
theorem stepMap_zero (hε : 0 ≤ ε) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) : stepMap d ε (ε + 2 * R * δ) 0 Z = Z := by
  funext i
  by_cases h : nearPartner (ε + 2 * R * δ) Z i = i
  · rw [stepMap_apply_of_nearPartner_eq_self h, Flow.map_zero_apply]
  · rw [stepMap_apply_of_nearPartner_ne_self h, pairMap_zero_of_not_hasCollisionBy
      (not_hasCollisionBy_zero_of_near hε hR hρ hZ (Ne.symm h) (dist_nearPartner_le h) hδ)]

/-- **Two particles come into contact at most once** by time `δ`. -/
theorem subsingleton_contactTimes_stepMap (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) {i j : Fin N} (hij : i ≠ j) :
    {t ∈ Icc 0 δ | dist (stepMap d ε (ε + 2 * R * δ) t Z i).1
      (stepMap d ε (ε + 2 * R * δ) t Z j).1 = ε}.Subsingleton := by
  have key {s t : ℝ} (hs : s ∈ {t ∈ Icc 0 δ | dist (stepMap d ε (ε + 2 * R * δ) t Z i).1
      (stepMap d ε (ε + 2 * R * δ) t Z j).1 = ε}) (ht : t ∈ {t ∈ Icc 0 δ |
        dist (stepMap d ε (ε + 2 * R * δ) t Z i).1
          (stepMap d ε (ε + 2 * R * δ) t Z j).1 = ε}) (h0 : 0 < t) : s = t := by
    have hnear := dist_le_of_dist_stepMap_le hε hR hρ hZ ht.1 ht.2.le
    obtain ⟨hct, hτ⟩ := (contact_of_near hε hR hρ hZ hij hnear ht.1 ht.2).2 h0
    rcases hs.1.1.eq_or_lt with rfl | hs0
    · -- A contact at the start is outgoing, and is not followed by a collision.
      have := (contact_of_near hε hR hρ hZ hij hnear hs.1 hs.2).1
      rw [relativeMotion_def, twoBodyMap_of_not_hasCollisionBy
        (not_hasCollisionBy_zero_of_near hε hR hρ hZ hij hnear hs.1.2), zero_smul, add_zero] at this
      exact absurd ((hasCollisionBy_iff _ _ _ _).1 hct).1 this.not_gt
    · exact ((contact_of_near hε hR hρ hZ hij hnear hs.1 hs.2).2 hs0).2.symm.trans hτ
  intro s hs t ht
  rcases ht.1.1.eq_or_lt with h0 | h0
  · rcases hs.1.1.eq_or_lt with h0' | h0'
    · exact h0'.symm.trans h0
    · exact (key ht hs h0').symm
  · exact key hs ht h0

/-! ### The step map gives the trajectory -/

/-- The velocity of a particle with a near partner. -/
private theorem stepMap_snd {i : Fin N} (h : nearPartner r Z i ≠ i) (ε t : ℝ) :
    (stepMap d ε r t Z i).2 = (2 : ℝ)⁻¹ • ((Z i).2 + (Z (nearPartner r Z i)).2 +
      (twoBodyMap ε t (shortLift ((Z i).1 - (Z (nearPartner r Z i)).1))
        ((Z i).2 - (Z (nearPartner r Z i)).2)).2) := by
  rw [stepMap_apply_of_nearPartner_ne_self h, pairMap_apply_left, relativeMotion_def]

/-- The velocity of a particle changes only at the collision time of its near pair. -/
private theorem stepMap_snd_eq (i : Fin N) (h : nearPartner r Z i ≠ i →
      (collisionTime ε (shortLift (d := d) ((Z i).1 - (Z (nearPartner r Z i)).1))
        ((Z i).2 - (Z (nearPartner r Z i)).2) ≤ s ↔
      collisionTime ε (shortLift (d := d) ((Z i).1 - (Z (nearPartner r Z i)).1))
        ((Z i).2 - (Z (nearPartner r Z i)).2) ≤ t)) :
    (stepMap d ε r s Z i).2 = (stepMap d ε r t Z i).2 := by
  by_cases hi : nearPartner r Z i = i
  · rw [stepMap_apply_of_nearPartner_eq_self hi, stepMap_apply_of_nearPartner_eq_self hi,
      freeFlow_snd, freeFlow_snd]
  · rw [stepMap_snd hi, stepMap_snd hi, twoBodyMap_snd_eq_of_iff (h hi)]

/-- Every particle moves by the time integral of its velocity. -/
private theorem stepMap_fst_eq_add_integral (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) (ht : t ∈ Icc 0 δ) (i : Fin N) :
    IntervalIntegrable (fun q ↦ (stepMap d ε (ε + 2 * R * δ) q Z i).2) volume 0 t ∧
      (stepMap d ε (ε + 2 * R * δ) t Z i).1 =
        (Z i).1 + cover (∫ q in (0 : ℝ)..t, (stepMap d ε (ε + 2 * R * δ) q Z i).2) := by
  by_cases h : nearPartner (ε + 2 * R * δ) Z i = i
  · simp only [stepMap_apply_of_nearPartner_eq_self h, freeFlow_apply,
      intervalIntegral.integral_const, sub_zero, and_true]
    exact intervalIntegrable_const
  · have hδ := ht.1.trans ht.2
    have hdom := pairMapDomain_anti ht.2
      (mem_pairMapDomain_of_mem_shortTimeSet hR hδ hρ hZ (Ne.symm h) (dist_nearPartner_le h))
    refine ⟨?_, ?_⟩
    · simp only [stepMap_snd h]
      exact (intervalIntegrable_const.add (intervalIntegrable_twoBodyMap_snd hε
        (le_norm_shortLift_of_mem_pairMapDomain ht.1 hdom) ht.1)).smul (2 : ℝ)⁻¹
    · simp only [stepMap_apply_of_nearPartner_ne_self h]
      exact pairMap_fst_left_eq_add_integral hε ht.1 hdom

/-- Just before the time of a contact, the velocity of a particle in contact is given by the contact
scattering, since the particle collides at this time. -/
private theorem eventually_stepMap_snd_eq_of_mem_contactPairs (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) (ht : t ∈ Icc 0 δ) (h0 : 0 < t)
    (hM : IsContactMatching ε (stepMap d ε (ε + 2 * R * δ) t Z)) {i j : Fin N}
    (hj : s(i, j) ∈ contactPairs ε (stepMap d ε (ε + 2 * R * δ) t Z)) :
    ∀ᶠ q in 𝓝[<] t, (stepMap d ε (ε + 2 * R * δ) q Z i).2 =
      (contactScatter d ε (stepMap d ε (ε + 2 * R * δ) t Z) i).2 := by
  obtain ⟨hij, hc⟩ := mk_mem_contactPairs.1 hj
  have hnear := dist_le_of_dist_stepMap_le hε hR hρ hZ ht hc.le
  obtain ⟨hct, hτ⟩ := (contact_of_near hε hR hρ hZ hij hnear ht hc).2 h0
  obtain ⟨hfst, hsnd⟩ := relative_stepMap hε hR hρ hZ hij hnear ht
  obtain ⟨-, hD, -⟩ := (hasCollisionBy_iff _ _ _ _).1 hct
  have hq := norm_collisionPoint hε hct.ne_zero hD.le
  have hB := twoBodyMap_collisionTime (hτ.symm ▸ hct)
  rw [hτ, ← relativeMotion_def] at hB
  have hscatter : (contactScatter d ε (stepMap d ε (ε + 2 * R * δ) t Z) i).2 = (Z i).2 := by
    have hpair := congrArg Prod.fst (contactScatter_pair hM hj)
    rw [scatter_apply, contactNormal_def, hfst, hsnd, hB] at hpair
    have hv : (stepMap d ε (ε + 2 * R * δ) t Z i).2 = (2 : ℝ)⁻¹ • ((Z i).2 + (Z j).2 +
        (relativeMotion d ε t i j Z).2) := by
      rw [(stepMap_apply_of_dist_le (pairwise_nearPairs_of_mem_shortTimeSet hZ) hij hnear ε t).1,
        pairMap_apply_left]
    have hrefl := reflection_sub_two_inner_smul hq ((Z i).2 - (Z j).2)
    rw [hv, hB] at hpair
    refine hpair.trans ?_
    refine Eq.trans ?_ ((congrArg (fun w ↦ (2 : ℝ)⁻¹ • ((Z i).2 + (Z j).2 + w)) hrefl).trans ?_)
      <;> module
  filter_upwards [self_mem_nhdsWithin] with q (hq : q < t)
  have hnc : ¬ HasCollisionBy ε q (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2) :=
    fun h ↦ (hq.trans_eq hτ.symm).not_ge ((hasCollisionBy_iff _ _ _ _).1 h).2.2
  rw [hscatter,
    (stepMap_apply_of_dist_le (pairwise_nearPairs_of_mem_shortTimeSet hZ) hij hnear ε q).1,
    pairMap_apply_left_of_not_hasCollisionBy hnc, freeFlow_snd]

/-- The left limit of the velocities is given by the contact scattering. -/
private theorem eventually_stepMap_snd_eq_contactScatter (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) (ht : t ∈ Icc 0 δ) (h0 : 0 < t)
    (hM : IsContactMatching ε (stepMap d ε (ε + 2 * R * δ) t Z)) (i : Fin N) :
    ∀ᶠ q in 𝓝[<] t, (stepMap d ε (ε + 2 * R * δ) q Z i).2 =
      (contactScatter d ε (stepMap d ε (ε + 2 * R * δ) t Z) i).2 := by
  by_cases hi : ∃ j, s(i, j) ∈ contactPairs ε (stepMap d ε (ε + 2 * R * δ) t Z)
  · obtain ⟨j, hj⟩ := hi
    exact eventually_stepMap_snd_eq_of_mem_contactPairs hε hR hρ hZ ht h0 hM hj
  · -- The velocity of a particle without contacts is constant near `t`.
    have hscatter : (contactScatter d ε (stepMap d ε (ε + 2 * R * δ) t Z) i).2 =
        (stepMap d ε (ε + 2 * R * δ) t Z i).2 := by
      rw [contactScatter_snd_of_isContactMatching hM, contactVelocity_def,
        matchingVelocityScatter_apply_of_fixed _ _ _ (contactPartner_of_not_exists hi)]
    rw [hscatter]
    by_cases h : nearPartner (ε + 2 * R * δ) Z i = i
    · exact .of_forall fun q ↦ stepMap_snd_eq i fun h' ↦ absurd h h'
    set j := nearPartner (ε + 2 * R * δ) Z i
    have hij : i ≠ j := Ne.symm h
    have hnear : dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ := dist_nearPartner_le h
    by_cases hct : HasCollisionBy ε t (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)
    · obtain ⟨-, hD, hτ⟩ := (hasCollisionBy_iff _ _ _ _).1 hct
      have hne : collisionTime ε (shortLift (d := d) ((Z i).1 - (Z j).1))
          ((Z i).2 - (Z j).2) ≠ t := by
        intro hτ'
        refine hi ⟨j, mk_mem_contactPairs.2 ⟨hij, ?_⟩⟩
        have hB := twoBodyMap_collisionTime (hτ'.symm ▸ hct)
        rw [hτ', ← relativeMotion_def] at hB
        obtain ⟨hi', hj'⟩ := stepMap_apply_of_dist_le
          (pairwise_nearPairs_of_mem_shortTimeSet hZ) hij hnear ε t
        rw [hi', hj', dist_pairMap hε ht.1 (pairMapDomain_anti ht.2
          (mem_pairMapDomain_of_mem_shortTimeSet hR (ht.1.trans ht.2) hρ hZ hij hnear)), hB]
        exact norm_collisionPoint hε hct.ne_zero hD.le
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hτ.lt_of_ne hne))] with q hq
      exact stepMap_snd_eq i fun _ ↦ iff_of_true (le_of_lt hq) hτ
    · filter_upwards [self_mem_nhdsWithin] with q (hq : q < t)
      rw [stepMap_snd h, stepMap_snd h, twoBodyMap_of_not_hasCollisionBy hct,
        twoBodyMap_of_not_hasCollisionBy fun h' ↦ hct (h'.mono hq.le)]

/-- The contacts under the step map form a matching. -/
private theorem isContactMatching_stepMap (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) (ht : t ∈ Icc 0 δ) :
    IsContactMatching ε (stepMap d ε (ε + 2 * R * δ) t Z) :=
  isContactMatching_of_dist_le_of_mem_shortTimeSet hZ fun _ _ h ↦
    dist_le_of_dist_stepMap_le hε hR hρ hZ ht (mk_mem_contactPairs.1 h).2.le

/-- The velocities under the step map change only at the collision times of the near pairs. -/
private theorem exists_stepMap_snd_eq (ε r δ : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    ∃ T ⊆ Icc 0 δ, (∀ a b, (T ∩ Icc a b).Finite) ∧
      ∀ I ⊆ Icc 0 δ, I.OrdConnected → Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i,
        (stepMap d ε r s Z i).2 = (stepMap d ε r t Z i).2 := by
  refine ⟨Icc 0 δ ∩ range fun i ↦ collisionTime ε
    (shortLift (d := d) ((Z i).1 - (Z (nearPartner r Z i)).1))
    ((Z i).2 - (Z (nearPartner r Z i)).2), inter_subset_left,
    fun _ _ ↦ (finite_range _).subset (inter_subset_left.trans inter_subset_right),
    fun I hI hIc hIT s hs t ht i ↦ stepMap_snd_eq i fun _ ↦ ?_⟩
  refine ⟨fun h ↦ not_lt.1 fun h' ↦ ?_, fun h ↦ not_lt.1 fun h' ↦ ?_⟩
  · have := hIc.out ht hs ⟨h'.le, h⟩
    exact disjoint_left.1 hIT this ⟨hI this, i, rfl⟩
  · have := hIc.out hs ht ⟨h'.le, h⟩
    exact disjoint_left.1 hIT this ⟨hI this, i, rfl⟩

/-- The velocities under the step map are constant just after every time. -/
private theorem eventually_stepMap_snd_eq (ε r t : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (i : Fin N) : ∀ᶠ q in 𝓝[>] t, (stepMap d ε r q Z i).2 = (stepMap d ε r t Z i).2 := by
  set τ := collisionTime ε
    (shortLift (d := d) ((Z i).1 - (Z (nearPartner r Z i)).1))
    ((Z i).2 - (Z (nearPartner r Z i)).2)
  have hev : ∀ᶠ q in 𝓝[>] t, (τ ≤ q ↔ τ ≤ t) := by
    rcases le_or_gt τ t with h | h
    · filter_upwards [self_mem_nhdsWithin] with q (hq : t < q)
      exact iff_of_true (h.trans hq.le) h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with q (hq : q < τ)
      exact iff_of_false hq.not_ge h.not_ge
  exact hev.mono fun q hq ↦ stepMap_snd_eq i fun _ ↦ hq

/-- **The step map gives the trajectory**: for `Z ∈ S_{δ,R}` the path `t ↦ Φ_t Z` is a hard-sphere
trajectory on `[0, δ]`. It starts at `Z` by `TauCeti.HardSphere.stepMap_zero`. -/
theorem isTrajectory_stepMap (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) :
    IsTrajectory d ε (Icc 0 δ) fun t ↦ stepMap d ε (ε + 2 * R * δ) t Z := by
  have hfst : ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, s ≤ t → ∀ i,
      (stepMap d ε (ε + 2 * R * δ) t Z i).1 = (stepMap d ε (ε + 2 * R * δ) s Z i).1 +
        cover (∫ q in s..t, (stepMap d ε (ε + 2 * R * δ) q Z i).2) := by
    intro s hs t ht _ i
    obtain ⟨his, hs'⟩ := stepMap_fst_eq_add_integral hε hR hρ hZ hs i
    obtain ⟨hit, ht'⟩ := stepMap_fst_eq_add_integral hε hR hρ hZ ht i
    rw [hs', ht', ← intervalIntegral.integral_interval_sub_left hit his, map_sub]
    abel
  have hsnd := exists_stepMap_snd_eq (d := d) ε (ε + 2 * R * δ) δ Z
  have hcont (i : Fin N) := continuousOn_fst_of_exists_snd_eq
    (Z := fun t ↦ stepMap d ε (ε + 2 * R * δ) t Z) ordConnected_Icc hfst hsnd i
  refine
    { mem_hardCoreSet := fun t ht ↦ mem_hardCoreSet_iff.2 fun i j hij ↦ ?_
      fst_eq_add_cover_integral := hfst
      exists_snd_eq := hsnd
      isContactMatching := fun t ht ↦ isContactMatching_stepMap hε hR hρ hZ ht
      normalVelocity_pos := fun t ht i j h ↦ ?_
      continuousWithinAt_Ioi := fun t ht ↦ tendsto_pi_nhds.2 fun i ↦
        (((hcont i) t ht).mono inter_subset_left).tendsto.prodMk_nhds
          (tendsto_nhds_of_eventually_eq (nhdsWithin_mono t inter_subset_right
            (eventually_stepMap_snd_eq ε _ t Z i)))
      tendsto_contactScatter := fun t ht ↦ tendsto_pi_nhds.2 fun i ↦ ?_ }
  · by_contra! hlt
    have h := dist_le_of_dist_stepMap_le hε hR hρ hZ ht hlt.le
    obtain ⟨hi, hj⟩ := stepMap_apply_of_dist_le
      (pairwise_nearPairs_of_mem_shortTimeSet hZ) hij h ε t
    rw [hi, hj] at hlt
    exact hlt.not_ge (le_dist_pairMap hε ht.1 (pairMapDomain_anti ht.2
      (mem_pairMapDomain_of_mem_shortTimeSet hR (ht.1.trans ht.2) hρ hZ hij h)))
  · obtain ⟨hij, hc⟩ := mk_mem_contactPairs.1 h
    have hnear := dist_le_of_dist_stepMap_le hε hR hρ hZ ht hc.le
    obtain ⟨hx, hv⟩ := relative_stepMap hε hR hρ hZ hij hnear ht
    rw [normalVelocity_def, contactNormal_def, hx, hv, real_inner_smul_right, real_inner_comm]
    have hpos := (contact_of_near hε hR hρ hZ hij hnear ht hc).1
    refine mul_pos (inv_pos.2 (hε.lt_of_ne fun h0 ↦ hpos.ne' ?_)) hpos
    -- For `ε = 0` the relative position is zero.
    rw [← hx, sub_eq_zero.2 (dist_eq_zero.1 (hc.trans h0.symm)), shortLift_zero, inner_zero_left]
  · rcases ht.1.eq_or_lt with rfl | h0
    · have : Icc 0 δ ∩ Iio (0 : ℝ) = ∅ :=
        eq_empty_of_forall_notMem fun q hq ↦ hq.1.1.not_gt hq.2
      rw [this, nhdsWithin_empty]
      exact tendsto_bot
    refine Tendsto.prodMk_nhds (y := (contactScatter d ε (stepMap d ε (ε + 2 * R * δ) t Z) i).2)
      ?_ (tendsto_nhds_of_eventually_eq (nhdsWithin_mono t inter_subset_right
        (eventually_stepMap_snd_eq_contactScatter hε hR hρ hZ ht h0
          (isContactMatching_stepMap hε hR hρ hZ ht) i)))
    rw [contactScatter_fst]
    exact (((hcont i) t ht).mono inter_subset_left).tendsto

/-- **The step map is injective** on `S_{δ,R}`: two trajectories on `[0, δ]` that agree at a time
agree at the start. -/
theorem injOn_stepMap (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hρ : ENNReal.ofReal (ε + 4 * R * δ) < radius d X) (ht : t ∈ Icc 0 δ) :
    InjOn (stepMap d ε (ε + 2 * R * δ) t) (shortTimeSet (X := X) d ε δ R N) := by
  intro Z hZ Z' hZ' h
  have hδ := ht.1.trans ht.2
  have := (isTrajectory_stepMap hε hR hρ hZ).eqOn ordConnected_Icc
    (isTrajectory_stepMap hε hR hρ hZ') ht h ⟨le_rfl, hδ⟩
  simpa only [stepMap_zero hε hR hδ hρ hZ, stepMap_zero hε hR hδ hρ hZ'] using this

/-- **The step map keeps the kinetic energy** if the near pairs form a matching, as they do in the
configurations of `S_{δ,R}` (`pairwise_nearPairs_of_mem_shortTimeSet`). So the velocities stay in
the ball of radius `R`. -/
theorem sum_norm_sq_stepMap (hM : (nearPairs r Z).Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q)
    (ε t : ℝ) : ∑ i, ‖(stepMap d ε r t Z i).2‖ ^ 2 = ∑ i, ‖(Z i).2‖ ^ 2 := by
  -- Pair every particle with its near partner.
  set e := nearPartner r Z
  have he : Function.Involutive e := nearPartner_involutive hM
  have hsum (f : Fin N → ℝ) : ∑ i, f (e i) = ∑ i, f i := Equiv.sum_comp he.toPerm f
  have hpair (i : Fin N) : ‖(stepMap d ε r t Z i).2‖ ^ 2 +
      ‖(stepMap d ε r t Z (e i)).2‖ ^ 2 = ‖(Z i).2‖ ^ 2 + ‖(Z (e i)).2‖ ^ 2 := by
    by_cases h : e i = i
    · rw [h, stepMap_apply_of_nearPartner_eq_self h, freeFlow_snd]
    · obtain ⟨hi, hj⟩ := stepMap_apply_of_dist_le hM (Ne.symm h) (dist_nearPartner_le h) ε t
      rw [hi, hj, norm_sq_pairMap_add]
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hpair i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    hsum fun i ↦ ‖(stepMap d ε r t Z i).2‖ ^ 2, hsum fun i ↦ ‖(Z i).2‖ ^ 2] at h
  linarith

end TauCeti.HardSphere
