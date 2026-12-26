/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic
public import TauCeti.Dynamics.HardSphere.TwoBody.Displacement

/-!
# Pair maps in the `N`-particle phase space

The pair map `P^{ij}_s` (`TauCeti.HardSphere.pairMap`) runs the hard-sphere motion of the two
particles `i` and `j` for time `s` and fixes every other coordinate. It is read off the relative
data of the pair: with `a = ℓ(x_i − x_j)` the short lift of the relative position,
`u = v_i − v_j`, `w = v_i + v_j` and `(b, u') = B_s(a, u)` the two-body map, the new velocities are
`(w ± u') / 2` and the particles are displaced by `π((s w ± (b − a)) / 2)`, with the sign `+` for
`i` and `−` for `j`. So the sum of the two velocities is kept and the two displacements in the
Euclidean cover differ by the displacement `b − a` of the relative motion.

The map describes the motion of the pair on the domain `TauCeti.HardSphere.pairMapDomain` of the
configurations with `ε ≤ ‖x_i − x_j‖` and `‖x_i − x_j‖ + s ‖v_i − v_j‖ < ρ`, with `ρ` the
injectivity radius: there the separation stays below `ρ` up to time `s`. For `0 ≤ s` it contains
the configurations with `ε ≤ ‖x_i − x_j‖` and `‖x_i − x_j‖ + 2 R s < ρ` whose speeds `‖v_i‖`,
`‖v_j‖` are at most `R` (`TauCeti.HardSphere.mem_pairMapDomain_of_norm_le`).

## Main results

* `TauCeti.HardSphere.shortLift_pairMap`, `TauCeti.HardSphere.pairMap_snd_sub`,
  `TauCeti.HardSphere.pairMap_snd_add`: in the coordinates `(a, u, w)` the pair map is
  `(a, u, w) ↦ (B_s(a, u), w)`.
* `TauCeti.HardSphere.pairMap_fst_left_eq_add_integral`,
  `TauCeti.HardSphere.pairMap_fst_right_eq_add_integral`: each of the two particles moves by the
  image under the cover of the time integral of its velocity.
* `TauCeti.HardSphere.le_dist_pairMap`: the two particles stay at distance at least `ε`.
* `TauCeti.HardSphere.pairMap_swap`, `TauCeti.HardSphere.pairMap_comp`,
  `TauCeti.HardSphere.pairMap_translatePositions`: the pair map depends on the unordered pair, and
  is equivariant under relabelling and under common translations of the positions.
* `TauCeti.HardSphere.pairMap_comm`: pair maps of disjoint pairs commute.
* `TauCeti.HardSphere.pairMap_add`: the semigroup law `P^{ij}_{s + r} = P^{ij}_r ∘ P^{ij}_s`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the pair step in the proof of Proposition 4.1.1).
-/

public section

open Function MeasureTheory Set

namespace TauCeti.HardSphere

open FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- The state `(b, u') = B_s(ℓ(x_i − x_j), v_i − v_j)` of the relative motion of the particles `i`
and `j` after time `s`, read through the short lift `ℓ` of the relative position. -/
noncomputable def relativeMotion (d : ℕ) [FlatPositionSpace d X] (ε s : ℝ) (i j : Fin N)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  twoBodyMap ε s (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)

theorem relativeMotion_def (ε s : ℝ) (i j : Fin N) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    relativeMotion d ε s i j Z =
      twoBodyMap ε s (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2) :=
  (rfl)

/-- The state of the particle `i` after the pair motion of `i` and `j` for time `s`. -/
private noncomputable def pairState (ε s : ℝ) (i j : Fin N)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) : X × EuclideanSpace ℝ (Fin d) :=
  ((Z i).1 + cover ((2 : ℝ)⁻¹ • (s • ((Z i).2 + (Z j).2) +
      ((relativeMotion d ε s i j Z).1 - shortLift ((Z i).1 - (Z j).1)))),
    (2 : ℝ)⁻¹ • ((Z i).2 + (Z j).2 + (relativeMotion d ε s i j Z).2))

/-- The **pair map** `P^{ij}_s`: on the domain `pairMapDomain` and for `0 ≤ s`, the particles `i`
and `j` move for time `s` as two hard spheres of diameter `ε`, and every other particle keeps its
position and velocity. The map is defined everywhere by the following formula. With
`a = ℓ(x_i − x_j)`, `w = v_i + v_j` and `(b, u') = B_s(a, v_i − v_j)`, the particle `i` goes to
`(x_i + π((s w + (b − a)) / 2), (w + u') / 2)` and `j` to
`(x_j + π((s w − (b − a)) / 2), (w − u') / 2)`. -/
noncomputable def pairMap (d : ℕ) [FlatPositionSpace d X] (ε s : ℝ) (i j : Fin N)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) : Fin N → X × EuclideanSpace ℝ (Fin d) :=
  update (update Z j (pairState ε s j i Z)) i (pairState ε s i j Z)

/-- The configurations on which the pair map `P^{ij}_s` is the motion of the pair: the two
particles are at distance at least `ε`, and their relative speed is too small for the separation
to reach the injectivity radius by time `s`. -/
def pairMapDomain (d : ℕ) [FlatPositionSpace d X] (ε s : ℝ) (i j : Fin N) :
    Set (Fin N → X × EuclideanSpace ℝ (Fin d)) :=
  {Z | ε ≤ dist (Z i).1 (Z j).1 ∧
    ENNReal.ofReal (dist (Z i).1 (Z j).1 + s * ‖(Z i).2 - (Z j).2‖) < radius d X}

@[simp]
theorem mem_pairMapDomain_iff {ε s : ℝ} {i j : Fin N} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} :
    Z ∈ pairMapDomain (X := X) d ε s i j ↔ ε ≤ dist (Z i).1 (Z j).1 ∧
      ENNReal.ofReal (dist (Z i).1 (Z j).1 + s * ‖(Z i).2 - (Z j).2‖) < radius d X :=
  Iff.rfl

variable {ε s : ℝ} {i j : Fin N} {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- Two particles at distance at least `ε` with speeds at most `R` and
`‖x_i − x_j‖ + 2 R s < ρ` are in the domain of the pair map `P^{ij}_s`. -/
theorem mem_pairMapDomain_of_norm_le {R : ℝ} (hs : 0 ≤ s) (hε : ε ≤ dist (Z i).1 (Z j).1)
    (hρ : ENNReal.ofReal (dist (Z i).1 (Z j).1 + 2 * R * s) < radius d X)
    (hi : ‖(Z i).2‖ ≤ R) (hj : ‖(Z j).2‖ ≤ R) : Z ∈ pairMapDomain (X := X) d ε s i j := by
  refine ⟨hε, (ENNReal.ofReal_le_ofReal ?_).trans_lt hρ⟩
  have : ‖(Z i).2 - (Z j).2‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  nlinarith

/-- The domain of the pair map shrinks with time. -/
theorem pairMapDomain_anti {r : ℝ} (hrs : r ≤ s) :
    pairMapDomain (X := X) d ε s i j ⊆ pairMapDomain (X := X) d ε r i j := fun _ hZ ↦
  ⟨hZ.1, (ENNReal.ofReal_le_ofReal (by gcongr)).trans_lt hZ.2⟩

/-- The domain of the pair map does not depend on the order of the pair. -/
theorem pairMapDomain_swap (ε s : ℝ) (i j : Fin N) :
    pairMapDomain (X := X) d ε s j i = pairMapDomain (X := X) d ε s i j := by
  ext Z
  rw [mem_pairMapDomain_iff, mem_pairMapDomain_iff, dist_comm (Z j).1, norm_sub_rev (Z j).2]

/-- On the domain of the pair map, the relative position has a short lift. -/
theorem enorm_sub_lt_radius_of_mem_pairMapDomain (hs : 0 ≤ s)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) : ‖(Z i).1 - (Z j).1‖ₑ < radius d X := by
  rw [← ofReal_norm, ← dist_eq_norm]
  exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))).trans_lt hZ.2

/-- On the domain of the pair map, the short lift of the relative position has norm at least `ε`. -/
theorem le_norm_shortLift_of_mem_pairMapDomain (hs : 0 ≤ s)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    ε ≤ ‖shortLift (d := d) ((Z i).1 - (Z j).1)‖ := by
  rw [norm_shortLift (enorm_sub_lt_radius_of_mem_pairMapDomain hs hZ), ← dist_eq_norm]
  exact hZ.1

/-! ### The new states -/

/-- Exchanging the two particles changes the sign of their relative motion. -/
theorem relativeMotion_swap (ε s : ℝ) (i j : Fin N) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    relativeMotion d ε s j i Z = -relativeMotion d ε s i j Z := by
  rw [relativeMotion, relativeMotion, ← twoBodyMap_neg_neg, neg_sub, ← shortLift_neg, neg_sub]

/-- The pair map fixes the particles outside the pair. -/
@[simp]
theorem pairMap_apply_of_ne (ε s : ℝ) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) : pairMap d ε s i j Z k = Z k := by
  rw [pairMap, update_of_ne hki, update_of_ne hkj]

/-- The state of the first particle of the pair after the pair map. -/
theorem pairMap_apply_left (ε s : ℝ) (i j : Fin N) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    pairMap d ε s i j Z i =
      ((Z i).1 + cover ((2 : ℝ)⁻¹ • (s • ((Z i).2 + (Z j).2) +
          ((relativeMotion d ε s i j Z).1 - shortLift ((Z i).1 - (Z j).1)))),
        (2 : ℝ)⁻¹ • ((Z i).2 + (Z j).2 + (relativeMotion d ε s i j Z).2)) := by
  rw [pairMap, update_self, pairState]

/-- **The pair map does not depend on the order of the pair.** -/
theorem pairMap_swap (ε s : ℝ) (i j : Fin N) :
    pairMap (X := X) d ε s j i = pairMap d ε s i j := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  funext Z
  -- Both sides are, by definition, two updates of `Z` at the distinct indices `i` and `j`.
  exact update_comm hij _ _ _

/-- The state of the second particle of the pair after the pair map. -/
theorem pairMap_apply_right (ε s : ℝ) (i j : Fin N) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    pairMap d ε s i j Z j =
      ((Z j).1 + cover ((2 : ℝ)⁻¹ • (s • ((Z i).2 + (Z j).2) -
          ((relativeMotion d ε s i j Z).1 - shortLift ((Z i).1 - (Z j).1)))),
        (2 : ℝ)⁻¹ • ((Z i).2 + (Z j).2 - (relativeMotion d ε s i j Z).2)) := by
  -- Exchanging the pair keeps the total velocity and changes the sign of the relative displacement.
  have h : s • ((Z j).2 + (Z i).2) +
        ((relativeMotion d ε s j i Z).1 - shortLift ((Z j).1 - (Z i).1)) =
      s • ((Z i).2 + (Z j).2) -
        ((relativeMotion d ε s i j Z).1 - shortLift ((Z i).1 - (Z j).1)) := by
    rw [relativeMotion_swap ε s i j, ← neg_sub (Z i).1, shortLift_neg, Prod.fst_neg]
    module
  rw [← pairMap_swap, pairMap_apply_left, h, relativeMotion_swap ε s i j, Prod.snd_neg,
    add_comm (Z j).2 (Z i).2, ← sub_eq_add_neg]

/-- **The pair map keeps the sum of the two velocities.** -/
theorem pairMap_snd_add (ε s : ℝ) (i j : Fin N) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    (pairMap d ε s i j Z i).2 + (pairMap d ε s i j Z j).2 = (Z i).2 + (Z j).2 := by
  rw [pairMap_apply_left, pairMap_apply_right]
  module

/-- The relative velocity after the pair map is that of the two-body map. -/
theorem pairMap_snd_sub (ε s : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    (pairMap d ε s i j Z i).2 - (pairMap d ε s i j Z j).2 = (relativeMotion d ε s i j Z).2 := by
  rw [pairMap_apply_left, pairMap_apply_right]
  module

/-- Below the injectivity radius, the relative position after the pair map is the image under the
cover of that of the two-body map. -/
theorem pairMap_fst_sub (hρ : ‖(Z i).1 - (Z j).1‖ₑ < radius d X) (s : ℝ) :
    (pairMap d ε s i j Z i).1 - (pairMap d ε s i j Z j).1 =
      cover (relativeMotion d ε s i j Z).1 := by
  rw [pairMap_apply_left, pairMap_apply_right]
  set a := shortLift (d := d) ((Z i).1 - (Z j).1)
  have ha : (Z i).1 - (Z j).1 = cover a := (cover_shortLift hρ).symm
  rw [add_sub_add_comm, ha, ← map_sub, ← map_add]
  congr 1
  module

/-- On the domain of the pair map, the relative motion stays below the injectivity radius. -/
theorem enorm_relativeMotion_fst_lt_radius (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    ‖(relativeMotion d ε s i j Z).1‖ₑ < radius d X := by
  have ha := norm_shortLift (enorm_sub_lt_radius_of_mem_pairMapDomain hs hZ)
  rw [← dist_eq_norm] at ha
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hZ.2
  rw [relativeMotion_def, ← ha]
  exact norm_twoBodyMap_fst_le hε (le_norm_shortLift_of_mem_pairMapDomain hs hZ) hs

/-- **The relative position after the pair map** has the short lift given by the two-body map:
`ℓ(x_i' − x_j') = B_s(a, u)₁`. -/
theorem shortLift_pairMap (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    shortLift ((pairMap d ε s i j Z i).1 - (pairMap d ε s i j Z j).1) =
      (relativeMotion d ε s i j Z).1 := by
  rw [pairMap_fst_sub (enorm_sub_lt_radius_of_mem_pairMapDomain hs hZ),
    shortLift_cover (enorm_relativeMotion_fst_lt_radius hε hs hZ)]

/-- The distance of the two particles after the pair map. -/
theorem dist_pairMap (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    dist (pairMap d ε s i j Z i).1 (pairMap d ε s i j Z j).1 =
      ‖(relativeMotion d ε s i j Z).1‖ := by
  rw [dist_eq_norm, pairMap_fst_sub (enorm_sub_lt_radius_of_mem_pairMapDomain hs hZ),
    norm_cover_eq (by simpa using enorm_relativeMotion_fst_lt_radius hε hs hZ)]

/-- **The two particles stay at distance at least `ε`** under the pair map. -/
theorem le_dist_pairMap (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    ε ≤ dist (pairMap d ε s i j Z i).1 (pairMap d ε s i j Z j).1 := by
  rw [dist_pairMap hε hs hZ]
  exact le_norm_twoBodyMap_fst (le_norm_shortLift_of_mem_pairMapDomain hs hZ) hs

/-- When the relative motion has no collision by time `s`, the first particle of the pair moves by
free transport. -/
theorem pairMap_apply_left_of_not_hasCollisionBy
    (h : ¬ HasCollisionBy ε s (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)) :
    pairMap d ε s i j Z i = freeFlow d X N s Z i := by
  rw [pairMap_apply_left, relativeMotion, twoBodyMap_of_not_hasCollisionBy h, freeFlow_apply]
  congr 1
  · refine congrArg ((Z i).1 + cover ·) ?_
    module
  · module

/-- When the relative motion has no collision by time `s`, the second particle of the pair moves
by free transport. -/
theorem pairMap_apply_right_of_not_hasCollisionBy
    (h : ¬ HasCollisionBy ε s (shortLift ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)) :
    pairMap d ε s i j Z j = freeFlow d X N s Z j := by
  rw [← pairMap_swap]
  refine pairMap_apply_left_of_not_hasCollisionBy ?_
  rwa [← neg_sub (Z i).1, shortLift_neg, ← neg_sub (Z i).2, hasCollisionBy_neg_neg]

/-! ### Conservation laws -/

/-- **The pair map conserves the kinetic energy of the pair.** -/
theorem norm_sq_pairMap_add (ε s : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    ‖(pairMap d ε s i j Z i).2‖ ^ 2 + ‖(pairMap d ε s i j Z j).2‖ ^ 2 =
      ‖(Z i).2‖ ^ 2 + ‖(Z j).2‖ ^ 2 := by
  have h₁ := parallelogram_law_with_norm ℝ (pairMap d ε s i j Z i).2 (pairMap d ε s i j Z j).2
  have h₂ := parallelogram_law_with_norm ℝ (Z i).2 (Z j).2
  rw [pairMap_snd_add, pairMap_snd_sub, relativeMotion_def, norm_twoBodyMap_snd] at h₁
  linarith

/-! ### Symmetries -/

/-- **The pair map is equivariant under relabelling**: `P^{ij}_s(Z ∘ e) = P^{e i, e j}_s(Z) ∘ e`. -/
theorem pairMap_comp (ε s : ℝ) (i j : Fin N) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) :
    pairMap d ε s i j (Z ∘ e) = pairMap d ε s (e i) (e j) Z ∘ e := by
  funext k
  rw [comp_apply]
  by_cases hki : k = i
  · subst hki
    simp only [pairMap_apply_left, relativeMotion, comp_apply]
  by_cases hkj : k = j
  · subst hkj
    simp only [pairMap_apply_right, relativeMotion, comp_apply]
  rw [pairMap_apply_of_ne _ _ hki hkj,
    pairMap_apply_of_ne _ _ (e.injective.ne hki) (e.injective.ne hkj), comp_apply]

/-- **The pair map commutes with common translations of the positions.** -/
theorem pairMap_translatePositions (ε s : ℝ) (i j : Fin N) (y : X)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    pairMap d ε s i j (translatePositions y Z) = translatePositions y (pairMap d ε s i j Z) := by
  funext k
  rw [translatePositions_apply]
  by_cases hki : k = i
  · subst hki
    simp only [pairMap_apply_left, relativeMotion, translatePositions_apply,
      add_sub_add_right_eq_sub, add_right_comm]
  by_cases hkj : k = j
  · subst hkj
    simp only [pairMap_apply_right, relativeMotion, translatePositions_apply,
      add_sub_add_right_eq_sub, add_right_comm]
  rw [pairMap_apply_of_ne _ _ hki hkj, pairMap_apply_of_ne _ _ hki hkj, translatePositions_apply]

/-- The new states of the pair depend only on the old states of the pair. -/
theorem pairMap_congr {Z' : Fin N → X × EuclideanSpace ℝ (Fin d)} (ε s : ℝ) (hi : Z i = Z' i)
    (hj : Z j = Z' j) : pairMap d ε s i j Z i = pairMap d ε s i j Z' i ∧
      pairMap d ε s i j Z j = pairMap d ε s i j Z' j := by
  simp only [pairMap_apply_left, pairMap_apply_right, relativeMotion, hi, hj, and_self]

/-- **Pair maps of disjoint pairs commute**, also for different diameters and times. -/
theorem pairMap_comm {k l : Fin N} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (ε s ε' s' : ℝ) :
    Function.Commute (pairMap (X := X) d ε s i j) (pairMap (X := X) d ε' s' k l) := by
  intro Z
  -- Each map leaves the pair of the other one unchanged.
  have h₁ := pairMap_congr (Z := pairMap d ε' s' k l Z) (Z' := Z) (i := i) (j := j) ε s
    (pairMap_apply_of_ne ε' s' hik hil Z) (pairMap_apply_of_ne ε' s' hjk hjl Z)
  have h₂ := pairMap_congr (Z := pairMap d ε s i j Z) (Z' := Z) (i := k) (j := l) ε' s'
    (pairMap_apply_of_ne ε s hik.symm hjk.symm Z) (pairMap_apply_of_ne ε s hil.symm hjl.symm Z)
  funext m
  by_cases hmi : m = i
  · subst hmi
    rw [h₁.1, pairMap_apply_of_ne _ _ hik hil]
  by_cases hmj : m = j
  · subst hmj
    rw [h₁.2, pairMap_apply_of_ne _ _ hjk hjl]
  rw [pairMap_apply_of_ne _ _ hmi hmj]
  by_cases hmk : m = k
  · subst hmk
    rw [h₂.1]
  by_cases hml : m = l
  · subst hml
    rw [h₂.2]
  rw [pairMap_apply_of_ne _ _ hmk hml, pairMap_apply_of_ne _ _ hmk hml,
    pairMap_apply_of_ne _ _ hmi hmj]

/-! ### Dependence on time -/

/-- **The first particle of the pair moves by the time integral of its velocity.** -/
theorem pairMap_fst_left_eq_add_integral (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    (pairMap d ε s i j Z i).1 =
      (Z i).1 + cover (∫ r in (0 : ℝ)..s, (pairMap d ε r i j Z i).2) := by
  have ha := le_norm_shortLift_of_mem_pairMapDomain hs hZ
  have hint := twoBodyMap_fst_eq_add_integral (u := (Z i).2 - (Z j).2) hε ha hs
  simp only [pairMap_apply_left, relativeMotion]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_twoBodyMap_snd hε ha hs), intervalIntegral.integral_const, hint,
    add_sub_cancel_left, sub_zero]

/-- **The second particle of the pair moves by the time integral of its velocity.** -/
theorem pairMap_fst_right_eq_add_integral (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    (pairMap d ε s i j Z j).1 =
      (Z j).1 + cover (∫ r in (0 : ℝ)..s, (pairMap d ε r i j Z j).2) := by
  simp only [← pairMap_swap (X := X) (d := d) ε _ i j]
  exact pairMap_fst_left_eq_add_integral hε hs (pairMapDomain_swap (X := X) (d := d) ε s i j ▸ hZ)

/-- When the relative state has no collision by time `0`, the pair map at time `0` is the identity.
On the domain of the pair map this means that the pair is not at an incoming contact; off it, an
overlapping approaching pair has a collision by time `0`. -/
theorem pairMap_zero_of_not_hasCollisionBy (h : ¬ HasCollisionBy ε 0 (shortLift ((Z i).1 - (Z j).1))
    ((Z i).2 - (Z j).2)) : pairMap d ε 0 i j Z = Z := by
  funext k
  by_cases hki : k = i
  · subst hki
    rw [pairMap_apply_left_of_not_hasCollisionBy h, Flow.map_zero_apply]
  by_cases hkj : k = j
  · subst hkj
    rw [pairMap_apply_right_of_not_hasCollisionBy h, Flow.map_zero_apply]
  rw [pairMap_apply_of_ne _ _ hki hkj]

/-- The relative motion of the pair for time `s + r` is that for time `r` after the pair map for
time `s`, at times `0 ≤ s` and `0 ≤ r`, on the domain of `P^{ij}_s`. -/
theorem relativeMotion_add {r : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    relativeMotion d ε (s + r) i j Z = relativeMotion d ε r i j (pairMap d ε s i j Z) := by
  rw [relativeMotion, twoBodyMap_add hs hr, relativeMotion, shortLift_pairMap hε hs hZ,
    pairMap_snd_sub, relativeMotion]

/-- The semigroup law for the first particle of the pair, at times `0 ≤ s` and `0 ≤ r`, on the
domain of `P^{ij}_s`. -/
theorem pairMap_add_apply_left {r : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    pairMap d ε (s + r) i j Z i = pairMap d ε r i j (pairMap d ε s i j Z) i := by
  rw [pairMap_apply_left, pairMap_apply_left, pairMap_snd_add, shortLift_pairMap hε hs hZ,
    ← relativeMotion_add hε hs hr hZ, pairMap_apply_left]
  congr 1
  simp only
  rw [add_assoc, ← map_add]
  refine congrArg ((Z i).1 + cover ·) ?_
  module

/-- **The semigroup law of the pair map**: `P^{ij}_{s + r} = P^{ij}_r ∘ P^{ij}_s` at times
`0 ≤ s` and `0 ≤ r`, on the domain of `P^{ij}_s`. -/
theorem pairMap_add {r : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hZ : Z ∈ pairMapDomain (X := X) d ε s i j) :
    pairMap d ε (s + r) i j Z = pairMap d ε r i j (pairMap d ε s i j Z) := by
  funext k
  by_cases hki : k = i
  · subst hki
    exact pairMap_add_apply_left hε hs hr hZ
  by_cases hkj : k = j
  · subst hkj
    simp only [← pairMap_swap (X := X) (d := d) ε _ i k]
    exact pairMap_add_apply_left hε hs hr (pairMapDomain_swap (X := X) (d := d) ε s i k ▸ hZ)
  simp only [pairMap_apply_of_ne _ _ hki hkj]

end TauCeti.HardSphere
