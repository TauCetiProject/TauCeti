/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace
public import TauCeti.Dynamics.HardSphere.TwoBody.Map

/-!
# Hard-sphere pair maps

The pair map evolves two particles using the Euclidean two-body map on the short
lift of their relative position. It keeps the mean velocity and advances the two
positions by the displacements reconstructed from that mean and the relative
motion. The lift remains valid for steps whose displacement budget stays below
the injectivity radius. In an ambient configuration the map fixes all other
particles, so it can be applied independently on disjoint pairs.

The use of independent two-body motions in a short step is from I. Gallagher,
L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: hard spheres and
short-range potentials*, §4.1, proof of Proposition 4.1.1.
-/

public section

noncomputable section

open Function Set
open scoped ENNReal

namespace TauCeti.HardSphere

open FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => X × E

/-- Advance an isolated ordered pair by time `s`. If `a` is its initial short
relative lift, `b` the final Euclidean relative position and `w` the mean velocity,
the displacements are `s • w + (1 / 2) • (b - a)` and
`s • w - (1 / 2) • (b - a)`. The velocities have mean `w` and the relative
velocity returned by the two-body map. -/
def pairStep (ε s : ℝ) (p : P × P) : P × P :=
  let a : E := shortLift (p.1.1 - p.2.1)
  let u := p.1.2 - p.2.2
  let w := (1 / 2 : ℝ) • (p.1.2 + p.2.2)
  let q := twoBodyMap ε s a u
  let h := (1 / 2 : ℝ) • (q.1 - a)
  ((p.1.1 + cover (s • w + h), w + (1 / 2 : ℝ) • q.2),
    (p.2.1 + cover (s • w - h), w - (1 / 2 : ℝ) • q.2))

/-- The isolated step in terms of the initial short lift, mean velocity and final
relative state. -/
theorem pairStep_apply (ε s : ℝ) (p : P × P) :
    let a : E := shortLift (p.1.1 - p.2.1)
    let w := (1 / 2 : ℝ) • (p.1.2 + p.2.2)
    let q := twoBodyMap ε s a (p.1.2 - p.2.2)
    let h := (1 / 2 : ℝ) • (q.1 - a)
    pairStep ε s p =
      ((p.1.1 + cover (s • w + h), w + (1 / 2 : ℝ) • q.2),
        (p.2.1 + cover (s • w - h), w - (1 / 2 : ℝ) • q.2)) := (rfl)

/-- An isolated step with no nongrazing collision agrees with free transport of both
particles. -/
theorem pairStep_of_not_hasCollisionBy {ε s : ℝ} {p : P × P}
    (h : ¬ HasCollisionBy ε s (shortLift (p.1.1 - p.2.1)) (p.1.2 - p.2.2)) :
    pairStep ε s p = ((p.1.1 + cover (s • p.1.2), p.1.2),
      (p.2.1 + cover (s • p.2.2), p.2.2)) := by
  rw [pairStep_apply, twoBodyMap_of_not_hasCollisionBy h]
  simp only [add_sub_cancel_left]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · apply congrArg (fun v : E ↦ p.1.1 + cover v)
    module
  · module
  · apply congrArg (fun v : E ↦ p.2.1 + cover v)
    module
  · module

/-- Reordering the two input particles reorders the outputs. -/
@[simp]
theorem pairStep_swap (ε s : ℝ) (p : P × P) :
    pairStep ε s p.swap = (pairStep ε s p).swap := by
  have ha : (shortLift (p.2.1 - p.1.1) : E) = -shortLift (p.1.1 - p.2.1) := by
    rw [← neg_sub, shortLift_neg]
  have hu : p.2.2 - p.1.2 = -(p.1.2 - p.2.2) := (neg_sub _ _).symm
  rw [pairStep_apply, pairStep_apply]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [ha, hu, twoBodyMap_neg_neg, add_comm p.2.2]
  simp only [Prod.fst_neg, Prod.snd_neg, smul_neg, sub_neg_eq_add]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl)
  · apply congrArg (fun v : E ↦ p.2.1 + cover v)
    module
  · abel
  · apply congrArg (fun v : E ↦ p.1.1 + cover v)
    module

/-- A pair step preserves the sum of the velocities. -/
@[simp]
theorem pairStep_velocity_add (ε s : ℝ) (p : P × P) :
    (pairStep ε s p).1.2 + (pairStep ε s p).2.2 = p.1.2 + p.2.2 := by
  rw [pairStep_apply]
  dsimp
  module

/-- The difference of the velocities after a pair step is the two-body relative velocity. -/
theorem pairStep_velocity_sub (ε s : ℝ) (p : P × P) :
    (pairStep ε s p).1.2 - (pairStep ε s p).2.2 =
      (twoBodyMap ε s (shortLift (p.1.1 - p.2.1)) (p.1.2 - p.2.2)).2 := by
  rw [pairStep_apply]
  dsimp
  module

/-- The sum of squared speeds of the pair is invariant. -/
@[simp]
theorem pairStep_norm_velocity_sq_add (ε s : ℝ) (p : P × P) :
    ‖(pairStep ε s p).1.2‖ ^ 2 + ‖(pairStep ε s p).2.2‖ ^ 2 =
      ‖p.1.2‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ (pairStep ε s p).1.2 (pairStep ε s p).2.2
  rw [pairStep_velocity_add, pairStep_velocity_sub, norm_twoBodyMap_snd] at h
  linarith [parallelogram_law_with_norm ℝ p.1.2 p.2.2]

/-- In the short-lift region, the relative position after the step is the
projection of the final Euclidean relative position. -/
theorem pairStep_position_sub (ε s : ℝ) (p : P × P)
    (h : ‖p.1.1 - p.2.1‖ₑ < radius d X) :
    (pairStep ε s p).1.1 - (pairStep ε s p).2.1 =
      cover (twoBodyMap ε s (shortLift (p.1.1 - p.2.1)) (p.1.2 - p.2.2)).1 := by
  let a : E := shortLift (p.1.1 - p.2.1)
  let b := (twoBodyMap ε s a (p.1.2 - p.2.2)).1
  have ha : cover a = p.1.1 - p.2.1 := cover_shortLift h
  have hdiff (w : E) :
      (w + (1 / 2 : ℝ) • (b - a)) - (w - (1 / 2 : ℝ) • (b - a)) = b - a := by
    module
  calc
    _ = (p.1.1 - p.2.1) + cover (b - a) := by
      rw [pairStep_apply]
      dsimp only
      rw [add_sub_add_comm, ← map_sub, hdiff]
    _ = cover b := by rw [map_sub, ha]; abel


private theorem enorm_position_sub_lt_radius {s : ℝ} {p : P × P} (hs : 0 ≤ s)
    (hρ : ENNReal.ofReal (‖p.1.1 - p.2.1‖ + s * ‖p.1.2 - p.2.2‖) < radius d X) :
    ‖p.1.1 - p.2.1‖ₑ < radius d X := by
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (mul_nonneg hs (norm_nonneg _)))).trans_lt hρ

private theorem enorm_twoBodyMap_fst_shortLift_lt_radius {ε s : ℝ} {p : P × P}
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (ha : ε ≤ ‖p.1.1 - p.2.1‖)
    (hρ : ENNReal.ofReal (‖p.1.1 - p.2.1‖ + s * ‖p.1.2 - p.2.2‖) < radius d X) :
    ‖(twoBodyMap ε s (shortLift (p.1.1 - p.2.1) : E) (p.1.2 - p.2.2)).1‖ₑ < radius d X := by
  have hn := norm_shortLift (enorm_position_sub_lt_radius hs hρ)
  have hb := norm_twoBodyMap_fst_le (u := p.1.2 - p.2.2) hε (hn ▸ ha) hs
  rw [hn] at hb
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hb).trans_lt hρ

/-- If the initial separation plus the relative displacement budget is below the
injectivity radius, lifting the final separation recovers the final Euclidean
relative position. -/
theorem pairStep_shortLift_position_sub {ε s : ℝ} {p : P × P} (hε : 0 ≤ ε)
    (hs : 0 ≤ s) (ha : ε ≤ ‖p.1.1 - p.2.1‖)
    (hρ : ENNReal.ofReal (‖p.1.1 - p.2.1‖ + s * ‖p.1.2 - p.2.2‖) < radius d X) :
    (shortLift ((pairStep ε s p).1.1 - (pairStep ε s p).2.1) : E) =
      (twoBodyMap ε s (shortLift (p.1.1 - p.2.1)) (p.1.2 - p.2.2)).1 := by
  rw [pairStep_position_sub ε s p (enorm_position_sub_lt_radius hs hρ)]
  exact shortLift_cover (enorm_twoBodyMap_fst_shortLift_lt_radius hε hs ha hρ)

/-- In the short-step regime the two evolved positions remain at least one diameter
apart. The relative displacement budget can be bounded by twice a common bound on
the initial speeds, by the triangle inequality. -/
theorem le_norm_pairStep_position_sub {ε s : ℝ} {p : P × P}
    (hs : 0 ≤ s) (ha : ε ≤ ‖p.1.1 - p.2.1‖)
    (hρ : ENNReal.ofReal (‖p.1.1 - p.2.1‖ + s * ‖p.1.2 - p.2.2‖) < radius d X) :
    ε ≤ ‖(pairStep ε s p).1.1 - (pairStep ε s p).2.1‖ := by
  by_cases hε : 0 ≤ ε
  swap
  · exact (le_of_not_ge hε).trans (norm_nonneg _)
  have hi := enorm_position_sub_lt_radius hs hρ
  have hb := enorm_twoBodyMap_fst_shortLift_lt_radius hε hs ha hρ
  rw [pairStep_position_sub ε s p hi, norm_cover_eq (by simpa only [ofReal_norm] using hb)]
  exact le_norm_twoBodyMap_fst (norm_shortLift hi ▸ ha) hs

/-- Update particles `i` and `j` by their isolated pair step. If the labels
coincide the map is the identity. -/
def pairMap (ε s : ℝ) (i j : Fin N) (Z : Fin N → P) : Fin N → P :=
  if i = j then Z
  else
    let p := pairStep ε s (Z i, Z j)
    update (update Z i p.1) j p.2

/-- Selecting the same label twice gives the identity map. -/
@[simp]
theorem pairMap_same (ε s : ℝ) (i : Fin N) (Z : Fin N → P) :
    pairMap ε s i i Z = Z := by simp [pairMap]

/-- The first selected coordinate is the first output of the isolated step. -/
@[simp]
theorem pairMap_apply_left (ε s : ℝ) {i j : Fin N} (hij : i ≠ j) (Z : Fin N → P) :
    pairMap ε s i j Z i = (pairStep ε s (Z i, Z j)).1 := by
  simp [pairMap, hij, update_of_ne]

/-- The second selected coordinate is the second output of the isolated step. -/
@[simp]
theorem pairMap_apply_right (ε s : ℝ) {i j : Fin N} (hij : i ≠ j) (Z : Fin N → P) :
    pairMap ε s i j Z j = (pairStep ε s (Z i, Z j)).2 := by
  simp [pairMap, hij]

/-- A pair map fixes each coordinate outside its pair. -/
theorem pairMap_apply_of_ne (ε s : ℝ) {i j k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (Z : Fin N → P) : pairMap ε s i j Z k = Z k := by
  by_cases hij : i = j <;> simp [pairMap, hij, update_of_ne, hki, hkj]

/-- The ambient pair map depends only on the unordered pair of labels. -/
theorem pairMap_swap (ε s : ℝ) (i j : Fin N) (Z : Fin N → P) :
    pairMap ε s j i Z = pairMap ε s i j Z := by
  by_cases hij : i = j
  · subst j
    rfl
  have h := pairStep_swap ε s (Z i, Z j)
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simpa [hij, Ne.symm hij] using congrArg Prod.snd h
  rcases eq_or_ne k j with rfl | hkj
  · simpa [hij, Ne.symm hij] using congrArg Prod.fst h
  rw [pairMap_apply_of_ne _ _ hkj hki, pairMap_apply_of_ne _ _ hki hkj]

/-- Pair maps of disjoint pairs commute, even with different step durations and diameters. -/
theorem pairMap_commute (ε ε' s t : ℝ) {i j k l : Fin N}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Function.Commute (pairMap (d := d) (X := X) ε s i j) (pairMap ε' t k l) := by
  by_cases hij : i = j
  · subst j
    intro Z
    simp
  by_cases hkl : k = l
  · subst l
    intro Z
    simp
  intro Z
  funext m
  rcases eq_or_ne m i with rfl | hmi
  · simp [pairMap_apply_of_ne, hik, hil, hjk, hjl, hij]
  rcases eq_or_ne m j with rfl | hmj
  · simp [pairMap_apply_of_ne, hik, hil, hjk, hjl, hij]
  rcases eq_or_ne m k with rfl | hmk
  · simp [pairMap_apply_of_ne, hik.symm, hjk.symm, hil.symm, hjl.symm, hkl]
  rcases eq_or_ne m l with rfl | hml
  · simp [pairMap_apply_of_ne, hik.symm, hjk.symm, hil.symm, hjl.symm, hkl]
  simp [pairMap_apply_of_ne, hmi, hmj, hmk, hml]

end TauCeti.HardSphere
