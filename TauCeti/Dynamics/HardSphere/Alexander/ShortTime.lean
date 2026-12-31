/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Alexander.NearTriple
public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact
public import TauCeti.Dynamics.HardSphere.TwoBody.Grazing
import TauCeti.Dynamics.HardSphere.Configurations.CollisionNull
import TauCeti.Dynamics.HardSphere.PositionSpace.RelativeState

/-!
# Configurations whose motion is pairwise for a short time

In a system of `N` hard spheres of diameter `ε` whose velocities satisfy `∑ i, ‖v_i‖² ≤ R²`, two
particles that collide within a time `δ` are at distance at most `ε + 2 R δ` at the start: they form
a near pair (`TauCeti.HardSphere.nearPairs`). The set `S_{δ,R}`
(`TauCeti.HardSphere.shortTimeSet`) collects the weakly separated configurations with such
velocities in which no particle is near to two others, every contact is outgoing, and the free
relative motion of no near pair grazes within `[0, δ]`. On this set the motion for the
time `δ` splits into independent two-body problems. It is the domain of the time step in the proof
of Alexander's theorem, that almost every configuration has a hard-sphere trajectory for all
times.

## Main results

* `TauCeti.HardSphere.eq_of_dist_le_of_mem_shortTimeSet`: in a configuration of `S_{δ,R}` a particle
  has at most one near partner, so the near pairs form a matching
  (`TauCeti.HardSphere.pairwise_nearPairs_of_mem_shortTimeSet`). In particular, for `0 ≤ R δ`, the
  contact pairs do (`TauCeti.HardSphere.isContactMatching_of_mem_shortTimeSet`), and so do the
  contact pairs of every configuration in which only near pairs are at contact
  (`TauCeti.HardSphere.isContactMatching_of_dist_le_of_mem_shortTimeSet`).
* `TauCeti.HardSphere.measurableSet_shortTimeSet`: `S_{δ,R}` is a Borel set.
* `TauCeti.HardSphere.volume_sdiff_shortTimeSet_le`: the weakly separated configurations with
  positions in `K` and velocities in the ball of radius `R` that are not in `S_{δ,R}` have volume
  at most `N³ μ_X(K)^(N - 2) (ω_d ((ε + 2 R δ)^d - ε^d))² vol(B^(dN)_R)`, the bound of the
  near-triple estimate: the other excluded configurations are null. The bound is of order `δ²`, so
  the error of the `t / δ` steps up to a time `t` tends to `0` with `δ`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the proof of Proposition 4.1.1).
-/

public section

open MeasureTheory Set

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

section NearPairs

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

/-- The set of the near pairs is a Borel function of the configuration. -/
@[fun_prop]
theorem measurable_nearPairs [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [MeasurableSpace V] (r : ℝ) :
    Measurable (nearPairs r : (Fin N → X × V) → Set (Sym2 (Fin N))) := by
  refine measurable_set_iff.2 fun p ↦ ?_
  induction p using Sym2.ind with
  | mk i j =>
    simp only [mk_mem_nearPairs]
    exact measurable_const.and
      (measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) measurable_const))

end NearPairs

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε δ R : ℝ} {K : Set X}
  {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- The set `S_{δ,R}` of the weakly separated configurations with `∑ i, ‖v_i‖² ≤ R²` in which no
particle is within distance `ε + 2 R δ` of two others, every contact is outgoing, and the free
relative motion of no two particles at distance at most `ε + 2 R δ` grazes within `[0, δ]`. -/
def shortTimeSet (d : ℕ) [FlatPositionSpace d X] (ε δ R : ℝ) (N : ℕ) :
    Set (Fin N → X × EuclideanSpace ℝ (Fin d)) :=
  {Z | Z ∈ hardCoreSet ε N ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2 ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ →
      ε + 2 * R * δ < dist (Z i).1 (Z k).1) ∧
    (∀ i j, s(i, j) ∈ contactPairs ε Z → 0 < normalVelocity d ε Z i j) ∧
    ∀ i j, i ≠ j → dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ →
      ¬ HasGrazingBy ε δ (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)}

@[simp]
theorem mem_shortTimeSet_iff :
    Z ∈ shortTimeSet (X := X) d ε δ R N ↔ Z ∈ hardCoreSet ε N ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2 ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ →
        ε + 2 * R * δ < dist (Z i).1 (Z k).1) ∧
      (∀ i j, s(i, j) ∈ contactPairs ε Z → 0 < normalVelocity d ε Z i j) ∧
      ∀ i j, i ≠ j → dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ →
        ¬ HasGrazingBy ε δ (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2) :=
  Iff.rfl

/-- The configurations of `S_{δ,R}` are weakly separated. -/
theorem shortTimeSet_subset_hardCoreSet :
    shortTimeSet (X := X) d ε δ R N ⊆ hardCoreSet ε N :=
  fun _ hZ ↦ hZ.1

/-- **The near pairs form a matching**: in a configuration of `S_{δ,R}` a particle `i` has at most
one other particle within distance `ε + 2 R δ`. -/
theorem eq_of_dist_le_of_mem_shortTimeSet (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hj : dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ)
    (hk : dist (Z i).1 (Z k).1 ≤ ε + 2 * R * δ) : j = k :=
  by_contra fun hjk ↦ (hZ.2.2.1 i j k hij hik hjk hj).not_ge hk

/-- The near pairs of a configuration of `S_{δ,R}` form a matching. -/
theorem pairwise_nearPairs_of_mem_shortTimeSet (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) :
    (nearPairs (ε + 2 * R * δ) Z).Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q := by
  rintro p hp q hq hpq i ⟨j, rfl⟩ ⟨k, rfl⟩
  have hj := mk_mem_nearPairs.1 hp
  have hk := mk_mem_nearPairs.1 hq
  exact hpq (by rw [eq_of_dist_le_of_mem_shortTimeSet hZ hj.1 hk.1 hj.2 hk.2])

/-- If only near pairs of a configuration of `S_{δ,R}` are at contact in `Z'`, then the contact
pairs of `Z'` form a matching. -/
theorem isContactMatching_of_dist_le_of_mem_shortTimeSet
    {Z' : Fin N → X × EuclideanSpace ℝ (Fin d)} (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N)
    (hZ' : ∀ i j, s(i, j) ∈ contactPairs ε Z' → dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ) :
    IsContactMatching ε Z' := by
  refine (isContactMatching_iff _ _).2 ((pairwise_nearPairs_of_mem_shortTimeSet hZ).mono fun p ↦ ?_)
  induction p using Sym2.ind with
  | mk i j => exact fun h ↦ mk_mem_nearPairs.2 ⟨(mk_mem_contactPairs.1 h).1, hZ' i j h⟩

/-- For `0 ≤ R δ`, the contact pairs of a configuration of `S_{δ,R}` form a matching. -/
theorem isContactMatching_of_mem_shortTimeSet (hRδ : 0 ≤ R * δ)
    (hZ : Z ∈ shortTimeSet (X := X) d ε δ R N) : IsContactMatching ε Z :=
  isContactMatching_of_dist_le_of_mem_shortTimeSet hZ fun i j h ↦ by
    linarith [(mk_mem_contactPairs.1 h).2]

/-- The configurations of `S_{δ,R}` with positions in `K` are not in the near-triple set. -/
theorem disjoint_shortTimeSet_nearTripleSet :
    Disjoint (shortTimeSet (X := X) d ε δ R N) (nearTripleSet ε (2 * R * δ) R K N) := by
  refine disjoint_left.2 fun Z hZ h ↦ ?_
  obtain ⟨-, -, -, i, j, k, hij, hik, hjk, hj, hk⟩ := mem_nearTripleSet_iff.1 h
  exact hjk (eq_of_dist_le_of_mem_shortTimeSet hZ hij hik hj hk)

/-! ### Conditions on one pair -/

/-- Below the injectivity radius, the near pairs whose motion grazes are described by a condition on
the relative state. -/
private theorem setOf_near_hasGrazingBy_eq {r : ℝ} (hr : ENNReal.ofReal r < radius d X)
    (ε δ : ℝ) (i j : Fin N) :
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d) | dist (Z i).1 (Z j).1 ≤ r ∧
        HasGrazingBy ε δ (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)} =
      {Z | ‖(Z i).1 - (Z j).1‖ₑ < radius d X ∧
        ((shortLift ((Z i).1 - (Z j).1), (Z i).2 - (Z j).2) :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ∈
          {p | HasGrazingBy ε δ p.1 p.2} ∩ {p | ‖p.1‖ ≤ r}} := by
  ext Z
  simp only [mem_ofPred_eq, mem_inter_iff, dist_eq_norm]
  constructor
  · rintro ⟨h, hg⟩
    have hlt : ‖(Z i).1 - (Z j).1‖ₑ < radius d X := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal h).trans_lt hr
    exact ⟨hlt, hg, (norm_shortLift hlt).trans_le h⟩
  · rintro ⟨hlt, hg, h⟩
    exact ⟨(norm_shortLift hlt).symm.trans_le h, hg⟩

/-- **The near pairs whose motion grazes are null.** -/
private theorem volume_near_hasGrazingBy_eq_zero {r : ℝ} (hε : 0 < ε)
    (hr : ENNReal.ofReal r < radius d X) (δ : ℝ) {i j : Fin N} (hij : i ≠ j) :
    volume {Z : Fin N → X × EuclideanSpace ℝ (Fin d) | dist (Z i).1 (Z j).1 ≤ r ∧
      HasGrazingBy ε δ (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)} = 0 := by
  have : (volume :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [setOf_near_hasGrazingBy_eq hr]
  exact volume_relativeState_mem_eq_zero
    (measure_mono_null inter_subset_left (addHaar_hasGrazingBy_eq_zero _ hε.ne' δ)) hij

/-! ### Measurability and the volume of the complement -/

/-- **The set `S_{δ,R}` is Borel.** -/
theorem measurableSet_shortTimeSet : MeasurableSet (shortTimeSet (X := X) d ε δ R N) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have hS : shortTimeSet (X := X) d ε δ R N = hardCoreSet ε N ∩
      {Z | ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2} ∩
      (⋂ (i) (j) (k) (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k),
        {Z | dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ ∧ dist (Z i).1 (Z k).1 ≤ ε + 2 * R * δ}ᶜ) ∩
      (⋂ (i) (j) (_ : i ≠ j), {Z | dist (Z i).1 (Z j).1 = ε ∧ normalVelocity d ε Z i j ≤ 0}ᶜ) ∩
      ⋂ (i) (j) (_ : i ≠ j), {Z | dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ ∧
        HasGrazingBy ε δ (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)}ᶜ := by
    ext Z
    simp only [mem_shortTimeSet_iff, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq,
      not_and, not_le, mk_mem_contactPairs, and_imp, and_assoc]
  have h (l m : Fin N) : MeasurableSet {Z : Fin N → X × EuclideanSpace ℝ (Fin d) |
      dist (Z l).1 (Z m).1 ≤ ε + 2 * R * δ} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [hS]
  refine ((((isClosed_hardCoreSet ε N).measurableSet.inter
    (measurableSet_le (by fun_prop) (by fun_prop))).inter ?_).inter ?_).inter ?_
  · exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun k ↦ .iInter fun _ ↦ .iInter fun _ ↦
      .iInter fun _ ↦ ((h i j).inter (h i k)).compl
  · refine .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ .compl ?_
    simp only [ofPred_and, normalVelocity_def, contactNormal_def]
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  · refine .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ .compl ?_
    rw [ofPred_and]
    exact (h i j).inter ((measurableSet_hasGrazingBy ε δ).preimage
      (f := fun Z : Fin N → X × _ ↦ (shortLift ((Z i).1 - (Z j).1), (Z i).2 - (Z j).2))
      (by fun_prop))

/-- A weakly separated configuration with velocities in the ball of radius `R` that is not in
`S_{δ,R}` has a particle near to two others, a contact, or a near pair whose motion grazes. -/
private theorem sdiff_shortTimeSet_subset :
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d) | Z ∈ hardCoreSet ε N ∧ (∀ l, (Z l).1 ∈ K) ∧
        ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2} \ shortTimeSet d ε δ R N ⊆
      nearTripleSet ε (2 * R * δ) R K N ∪
        ({Z | ∃ i j, i ≠ j ∧ dist (Z i).1 (Z j).1 = ε} ∪
          ⋃ (i) (j) (_ : i ≠ j), {Z | dist (Z i).1 (Z j).1 ≤ ε + 2 * R * δ ∧
            HasGrazingBy ε δ (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)}) := by
  rintro Z ⟨⟨hZ, hK, hR⟩, hS⟩
  by_contra h
  simp only [mem_union, not_or] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine hS ⟨hZ, hR, fun i j k hij hik hjk hj ↦ not_le.1 fun hk ↦
    h₁ (mem_nearTripleSet_iff.2 ⟨hZ, hK, hR, i, j, k, hij, hik, hjk, hj, hk⟩),
    fun i j hij ↦ ?_, fun i j hij hd hg ↦ ?_⟩
  · exact absurd ⟨i, j, mk_mem_contactPairs.1 hij⟩ h₂
  · exact h₃ (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, hd, hg⟩⟩⟩)

/-- **The excluded configurations have the volume of the near triples.** For `ε > 0`, `0 ≤ R δ` and
`ε + 2 R δ` below the injectivity radius, the weakly separated configurations with positions in `K`
and velocities in the ball of radius `R` that are not in `S_{δ,R}` have at most the volume of the
near-triple set with `η = 2 R δ`: the others have a contact or a grazing near pair, and form a null
set. -/
theorem volume_sdiff_shortTimeSet_le_nearTripleSet (hε : 0 < ε) (hRδ : 0 ≤ R * δ)
    (hρ : ENNReal.ofReal (ε + 2 * R * δ) < radius d X) (K : Set X) (N : ℕ) :
    volume ({Z : Fin N → X × EuclideanSpace ℝ (Fin d) | Z ∈ hardCoreSet ε N ∧
        (∀ l, (Z l).1 ∈ K) ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2} \ shortTimeSet d ε δ R N) ≤
      volume (nearTripleSet ε (2 * R * δ) R K N : Set (Fin N → X × EuclideanSpace ℝ (Fin d))) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have hρ' : ENNReal.ofReal ε < radius d X :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hρ
  refine (measure_mono sdiff_shortTimeSet_subset).trans ((measure_union_le _ _).trans_eq ?_)
  have hcontact : volume {Z : Fin N → X × EuclideanSpace ℝ (Fin d) |
      ∃ i j, i ≠ j ∧ dist (Z i).1 (Z j).1 = ε} = 0 :=
    Measure.pi_anyContact_eq_zero volume volume (fun x ↦ volume_sphere_eq_zero x hε hρ') N
  rw [measure_union_null hcontact ?_, add_zero]
  exact measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦
    volume_near_hasGrazingBy_eq_zero hε hρ δ hij

/-- **The volume of the configurations excluded from a time step** is of order `δ²`: for `ε > 0`,
`0 ≤ R`, `0 ≤ δ` and `ε + 2 R δ` below the injectivity radius, the weakly separated configurations
with positions in `K` and velocities in the ball of radius `R` that are not in `S_{δ,R}` have volume
at most `N³ μ_X(K)^(N - 2) (ω_d ((ε + 2 R δ)^d - ε^d))² ω_(N d) R^(N d)`. -/
theorem volume_sdiff_shortTimeSet_le (hε : 0 < ε) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hρ : ENNReal.ofReal (ε + 2 * R * δ) < radius d X) (K : Set X) (N : ℕ) :
    volume ({Z : Fin N → X × EuclideanSpace ℝ (Fin d) | Z ∈ hardCoreSet ε N ∧
        (∀ l, (Z l).1 ∈ K) ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2} \ shortTimeSet d ε δ R N) ≤
      N ^ 3 * volume K ^ (N - 2) *
        (unitBallVolume d * ENNReal.ofReal ((ε + 2 * R * δ) ^ d - ε ^ d)) ^ 2 *
          (unitBallVolume (N * d) * ENNReal.ofReal R ^ (N * d)) :=
  (volume_sdiff_shortTimeSet_le_nearTripleSet hε (mul_nonneg hR hδ) hρ K N).trans
    (volume_nearTripleSet_le hε hρ hR K N)

/-- For at most two particles, almost every weakly separated configuration with velocities in the
ball of radius `R` is in `S_{δ,R}`. -/
theorem volume_sdiff_shortTimeSet_eq_zero_of_le_two (hN : N ≤ 2) (hε : 0 < ε) (hRδ : 0 ≤ R * δ)
    (hρ : ENNReal.ofReal (ε + 2 * R * δ) < radius d X) :
    volume ({Z : Fin N → X × EuclideanSpace ℝ (Fin d) | Z ∈ hardCoreSet ε N ∧
      ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2} \ shortTimeSet d ε δ R N) = 0 := by
  have h := volume_sdiff_shortTimeSet_le_nearTripleSet hε hRδ hρ (univ : Set X) N
  rw [nearTripleSet_eq_empty_of_le_two hN, measure_empty] at h
  simpa only [mem_univ, implies_true, true_and] using nonpos_iff_eq_zero.1 h

end TauCeti.HardSphere
