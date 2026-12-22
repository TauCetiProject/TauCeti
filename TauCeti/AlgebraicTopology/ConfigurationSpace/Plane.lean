/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Path
public import TauCeti.AlgebraicTopology.ConfigurationSpace.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Path connectedness, basepoints and half-twists in the configuration spaces of the plane

The configuration spaces of `n` points of the plane are
`TauCeti.OrderedConfiguration (Fin n) ℂ` and `TauCeti.UnorderedConfiguration (Fin n) ℂ`. This file
proves that they are path connected, fixes their basepoints and constructs the loops that
represent the standard generators of the braid group.

Two ordered configurations `z` and `w` of the plane are joined inside the complex line
`c ↦ z + c (w - z)` through them: two distinct labels collide for at most one parameter `c`, so
the line leaves the configuration space at countably many parameters, and the complement of a
countable subset of `ℂ` is path connected. Hence the ordered configuration space is path
connected, and so is its quotient, the unordered configuration space, by Mathlib's
`Quotient.instPathConnectedSpace`.

The ordered basepoint `TauCeti.OrderedConfiguration.planeBase n` is the configuration
`(0, 1, …, n - 1)` of integer points on the real axis, and the unordered basepoint
`TauCeti.UnorderedConfiguration.planeBase n` is its image.

For `i : Fin (n - 1)` and a real time `t`, the *half-twist* configuration
`TauCeti.OrderedConfiguration.halfTwist i t` is obtained from the basepoint by turning the points
`i` and `i + 1` through the angle `π t` counterclockwise about their midpoint `i + 1/2`, the other
points staying fixed: its `i`-th point is `i + 1/2 - exp (π t I) / 2` and its `(i + 1)`-st point is
`i + 1/2 + exp (π t I) / 2`. The two moving points stay at distance `1/2` from the midpoint, on
opposite sides, while every other point is an integer at distance at least `3/2` from it, so the
points remain pairwise distinct. At time `0` this is the basepoint, and advancing the time by `1`
exchanges the labels of the two moving points; in particular at time `1` it is the basepoint
relabelled by the transposition of `i` and `i + 1`.

Hence the half-twist is a path of ordered configurations from the basepoint to its relabelling,
`TauCeti.OrderedConfiguration.halfTwistPath i`, and its image is a loop of unordered
configurations, `TauCeti.UnorderedConfiguration.halfTwistLoop i`, based at the unordered
basepoint. The class of this loop is the geometric counterpart of the generator
`TauCeti.BraidGroup.sigma i`, and the ordered path is its lift through the order-forgetting
covering map, ending at the transposition of the two crossed strands.

## Main definitions

* `TauCeti.OrderedConfiguration.planeBase`, `TauCeti.UnorderedConfiguration.planeBase`: the
  basepoints of the configuration spaces of the plane.
* `TauCeti.OrderedConfiguration.halfTwist`: the half-twist configurations.
* `TauCeti.OrderedConfiguration.halfTwistPath`: the path of ordered configurations traced by a
  half-twist.
* `TauCeti.UnorderedConfiguration.halfTwistLoop`: the loop of unordered configurations traced by a
  half-twist.

## Main results

* `TauCeti.OrderedConfiguration.joined`, `TauCeti.OrderedConfiguration.instPathConnectedSpace`:
  the ordered configuration space of countably many points of the plane is path connected.
* `TauCeti.OrderedConfiguration.halfTwist_zero`, `TauCeti.OrderedConfiguration.halfTwist_one`: the
  half-twist starts at the basepoint and ends at its relabelling by the transposition.
* `TauCeti.OrderedConfiguration.halfTwist_add_one`: advancing the time by `1` exchanges the labels
  of the two moving points.
* `TauCeti.OrderedConfiguration.continuous_halfTwist`: the half-twist is continuous in the time.

## References

* J. S. Birman and T. E. Brendle, *Braids: a survey*, arXiv:math/0409205, §1.1–§1.2, for the
  configuration spaces of the plane and the elementary braids as loops of configurations.
* R. Fox and L. Neuwirth, *The braid groups*, Math. Scand. 10 (1962), 119–126.
-/

public section

open Complex Function
open TauCeti.BraidGroup (strand strandSucc val_strand val_strandSucc strand_ne_strandSucc)

namespace TauCeti

variable {n : ℕ}

namespace OrderedConfiguration

section PathConnected

variable {ι : Type*} [Countable ι]

/-- Any two ordered configurations of countably many points of the plane are joined by a path of
configurations: the complex line through them leaves the configuration space at countably many
parameters only, at most one for each pair of labels, and the complement of a countable subset of
`ℂ` is path connected. -/
theorem joined (z w : OrderedConfiguration ι ℂ) : Joined z w := by
  -- The complex line through `z` and `w`, and the parameters at which it is a configuration.
  let p : ℂ → ι → ℂ := fun c i ↦ z.val i + c * (w.val i - z.val i)
  let S : Set ℂ := {c | Injective (p c)}
  have hS : Sᶜ.Countable := by
    have hsub : Sᶜ ⊆ ⋃ ij : ι × ι, {c | ij.1 ≠ ij.2 ∧ p c ij.1 = p c ij.2} := fun c hc ↦ by
      obtain ⟨i, j, hij, hne⟩ : ∃ i j, p c i = p c j ∧ i ≠ j := by
        simpa [S, Injective] using hc
      exact Set.mem_iUnion.mpr ⟨(i, j), hne, hij⟩
    refine (Set.countable_iUnion fun ij ↦ Set.Subsingleton.countable ?_).mono hsub
    -- Two distinct points of a configuration collide for at most one parameter.
    rintro c ⟨hne, hc⟩ c' ⟨-, hc'⟩
    by_contra hcc'
    refine hne (z.property (sub_eq_zero.mp ?_))
    have hdiff : w.val ij.1 - z.val ij.1 - (w.val ij.2 - z.val ij.2) = 0 :=
      (mul_eq_zero.mp (by linear_combination hc - hc')).resolve_left (sub_ne_zero.mpr hcc')
    linear_combination hc - c * hdiff
  have hconn : IsPathConnected S := by
    simpa using hS.isPathConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_real_complex]; norm_num)
  have h0 : (0 : ℂ) ∈ S := by simpa [S, p] using z.property
  have h1 : (1 : ℂ) ∈ S := by simpa [S, p] using w.property
  have hcont : Continuous fun c : S ↦ (⟨p c, c.property⟩ : OrderedConfiguration ι ℂ) :=
    Continuous.subtype_mk (by fun_prop) _
  convert (hconn.joinedIn 0 h0 1 h1).joined_subtype.map hcont using 1 <;>
    exact Subtype.ext (funext fun i ↦ by simp [p])

/-- The ordered configuration space of countably many points of the plane is path connected. -/
instance instPathConnectedSpace : PathConnectedSpace (OrderedConfiguration ι ℂ) where
  nonempty :=
    let ⟨f, hf⟩ := Countable.exists_injective_nat ι
    ⟨⟨fun i ↦ (f i : ℂ), Nat.cast_injective.comp hf⟩⟩
  joined := joined

end PathConnected

/-- The standard basepoint of the ordered configuration space of the plane: the points
`0, 1, …, n - 1` of the real axis, in this order. -/
def planeBase (n : ℕ) : OrderedConfiguration (Fin n) ℂ :=
  ⟨fun k ↦ ((k : ℕ) : ℂ), fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩

@[simp]
theorem planeBase_apply (k : Fin n) : (planeBase n).val k = ((k : ℕ) : ℂ) :=
  (rfl)

/-- A natural number other than `i` and `i + 1` is not at distance `1/2` from `i + 1/2`. -/
private theorem natCast_ne_add_half_add {i k : ℕ} (hk : k ≠ i) (hk' : k ≠ i + 1) {w : ℂ}
    (hw : ‖w‖ = 1) : (k : ℂ) ≠ (i : ℂ) + 1 / 2 + w / 2 := by
  intro h
  have hw' : w = ((2 * (k : ℤ) - 2 * (i : ℤ) - 1 : ℤ) : ℂ) := by
    push_cast
    linear_combination -2 * h
  rw [hw', norm_intCast] at hw
  have habs : |2 * (k : ℤ) - 2 * (i : ℤ) - 1| = 1 := by exact_mod_cast hw
  rcases (abs_eq zero_le_one).mp habs with h1 | h1 <;> omega

/-- The coordinates of the half-twist configuration. -/
private noncomputable def halfTwistAux (i : Fin (n - 1)) (t : ℝ) (k : Fin n) : ℂ :=
  if k = strand i then ((i : ℕ) : ℂ) + 1 / 2 - exp ((Real.pi * t : ℝ) * I) / 2
  else if k = strandSucc i then ((i : ℕ) : ℂ) + 1 / 2 + exp ((Real.pi * t : ℝ) * I) / 2
  else ((k : ℕ) : ℂ)

private theorem injective_halfTwistAux (i : Fin (n - 1)) (t : ℝ) :
    Injective (halfTwistAux i t) := by
  set m : ℂ := ((i : ℕ) : ℂ) + 1 / 2
  set E : ℂ := exp ((Real.pi * t : ℝ) * I)
  have hE1 : ‖E‖ = 1 := norm_exp_ofReal_mul_I _
  have hE1' : ‖-E‖ = 1 := by rw [norm_neg, hE1]
  have hE0 : E ≠ 0 := exp_ne_zero _
  -- A point other than the two moving ones is an integer, so not at distance `1/2` from `m`.
  have hfar (k : Fin n) (h : k ≠ strand i) (h' : k ≠ strandSucc i) {w : ℂ} (hw : ‖w‖ = 1) :
      ((k : ℕ) : ℂ) ≠ m + w / 2 :=
    natCast_ne_add_half_add (fun hk ↦ h (Fin.ext (by simpa using hk)))
      (fun hk ↦ h' (Fin.ext (by simpa using hk))) hw
  -- Each point is the first moving point, the second moving point, or a fixed point.
  have hval (k : Fin n) : (k = strand i ∧ halfTwistAux i t k = m + -E / 2) ∨
      (k = strandSucc i ∧ halfTwistAux i t k = m + E / 2) ∨
      (k ≠ strand i ∧ k ≠ strandSucc i ∧ halfTwistAux i t k = ((k : ℕ) : ℂ)) := by
    by_cases h : k = strand i
    · exact .inl ⟨h, by rw [halfTwistAux, ite_eq_left h]; ring⟩
    · by_cases h' : k = strandSucc i
      · exact .inr (.inl ⟨h', by rw [halfTwistAux, ite_eq_right h, ite_eq_left h']⟩)
      · exact .inr (.inr ⟨h, h', by rw [halfTwistAux, ite_eq_right h, ite_eq_right h']⟩)
  intro a b hab
  rcases hval a with ⟨ha, hza⟩ | ⟨ha, hza⟩ | ⟨ha, ha', hza⟩ <;>
    rcases hval b with ⟨hb, hzb⟩ | ⟨hb, hzb⟩ | ⟨hb, hb', hzb⟩ <;> rw [hza, hzb] at hab
  · exact ha.trans hb.symm
  · exact absurd (by linear_combination -hab) hE0
  · exact absurd hab.symm (hfar b hb hb' hE1')
  · exact absurd (by linear_combination hab) hE0
  · exact ha.trans hb.symm
  · exact absurd hab.symm (hfar b hb hb' hE1)
  · exact absurd hab (hfar a ha ha' hE1')
  · exact absurd hab (hfar a ha ha' hE1)
  · exact Fin.ext (Nat.cast_injective hab)

/-- The half-twist configuration at time `t`: the points `i` and `i + 1` of the basepoint have
turned through the angle `π t` counterclockwise about their midpoint `i + 1/2`, and the other
points have stayed fixed. -/
noncomputable def halfTwist (i : Fin (n - 1)) (t : ℝ) : OrderedConfiguration (Fin n) ℂ :=
  ⟨halfTwistAux i t, injective_halfTwistAux i t⟩

/-- The points of the half-twist configuration: the `i`-th and `(i + 1)`-st are the two ends of
the diameter at angle `π t` of the circle of radius `1/2` about `i + 1/2`, and the others are the
points of the basepoint. -/
theorem halfTwist_apply (i : Fin (n - 1)) (t : ℝ) (k : Fin n) :
    (halfTwist i t).val k =
      if k = strand i then ((i : ℕ) : ℂ) + 1 / 2 - exp ((Real.pi * t : ℝ) * I) / 2
      else if k = strandSucc i then ((i : ℕ) : ℂ) + 1 / 2 + exp ((Real.pi * t : ℝ) * I) / 2
      else ((k : ℕ) : ℂ) :=
  (rfl)

@[simp]
theorem halfTwist_apply_strand (i : Fin (n - 1)) (t : ℝ) :
    (halfTwist i t).val (strand i) =
      ((i : ℕ) : ℂ) + 1 / 2 - exp ((Real.pi * t : ℝ) * I) / 2 := by
  simp [halfTwist_apply]

@[simp]
theorem halfTwist_apply_strandSucc (i : Fin (n - 1)) (t : ℝ) :
    (halfTwist i t).val (strandSucc i) =
      ((i : ℕ) : ℂ) + 1 / 2 + exp ((Real.pi * t : ℝ) * I) / 2 := by
  simp [halfTwist_apply, (strand_ne_strandSucc i).symm]

theorem halfTwist_apply_of_ne (i : Fin (n - 1)) (t : ℝ) {k : Fin n} (h : k ≠ strand i)
    (h' : k ≠ strandSucc i) : (halfTwist i t).val k = ((k : ℕ) : ℂ) := by
  simp [halfTwist_apply, h, h']

/-- The half-twist starts at the basepoint. -/
@[simp]
theorem halfTwist_zero (i : Fin (n - 1)) : halfTwist i 0 = planeBase n := by
  refine Subtype.ext (funext fun k ↦ ?_)
  obtain rfl | h := eq_or_ne k (strand i)
  · simp
  obtain rfl | h' := eq_or_ne k (strandSucc i)
  · simp only [halfTwist_apply_strandSucc, planeBase_apply, val_strandSucc]
    push_cast
    simp only [mul_zero, zero_mul, exp_zero]
    ring
  · rw [halfTwist_apply_of_ne i _ h h', planeBase_apply]

/-- Advancing the time of a half-twist by `1` exchanges the labels of its two moving points. -/
theorem halfTwist_add_one (i : Fin (n - 1)) (t : ℝ) :
    halfTwist i (t + 1) = Equiv.swap (strand i) (strandSucc i) • halfTwist i t := by
  have hexp : exp ((Real.pi * (t + 1) : ℝ) * I) = -exp ((Real.pi * t : ℝ) * I) := by
    -- Split the exponent as `π t I + π I`, the sum that `exp_add` and `exp_pi_mul_I` consume.
    have harg : ((Real.pi * (t + 1) : ℝ) : ℂ) * I = (Real.pi * t : ℝ) * I + Real.pi * I := by
      push_cast
      ring
    rw [harg, exp_add, exp_pi_mul_I, mul_neg_one]
  refine Subtype.ext (funext fun k ↦ ?_)
  rw [smul_apply, Equiv.swap_inv]
  obtain rfl | h := eq_or_ne k (strand i)
  · simp only [Equiv.swap_apply_left, halfTwist_apply_strand, halfTwist_apply_strandSucc, hexp]
    ring
  obtain rfl | h' := eq_or_ne k (strandSucc i)
  · simp only [Equiv.swap_apply_right, halfTwist_apply_strand, halfTwist_apply_strandSucc, hexp]
    ring
  · simp only [Equiv.swap_apply_of_ne_of_ne h h', halfTwist_apply_of_ne i _ h h']

/-- The half-twist ends at the basepoint relabelled by the transposition of its two moving
points. -/
@[simp]
theorem halfTwist_one (i : Fin (n - 1)) :
    halfTwist i 1 = Equiv.swap (strand i) (strandSucc i) • planeBase n := by
  simpa using halfTwist_add_one i 0

/-- The half-twist configuration depends continuously on the time. -/
theorem continuous_halfTwist (i : Fin (n - 1)) :
    Continuous (halfTwist i : ℝ → OrderedConfiguration (Fin n) ℂ) := by
  refine continuous_induced_rng.mpr (continuous_pi fun k ↦ ?_)
  simp only [comp_apply, halfTwist_apply]
  split_ifs <;> fun_prop

/-- The path of ordered configurations traced by the half-twist of the points `i` and `i + 1`:
it runs from the basepoint to the basepoint relabelled by the transposition of the two points. -/
noncomputable def halfTwistPath (i : Fin (n - 1)) :
    Path (planeBase n) (Equiv.swap (strand i) (strandSucc i) • planeBase n) where
  toFun t := halfTwist i t
  continuous_toFun := (continuous_halfTwist i).comp continuous_subtypeVal
  source' := by simp
  target' := by simp

@[simp]
theorem halfTwistPath_apply (i : Fin (n - 1)) (t : unitInterval) :
    halfTwistPath i t = halfTwist i t :=
  (rfl)

end OrderedConfiguration

namespace UnorderedConfiguration

/-- The standard basepoint of the unordered configuration space of the plane: the set of points
`0, 1, …, n - 1` of the real axis. -/
def planeBase (n : ℕ) : UnorderedConfiguration (Fin n) ℂ :=
  mk (OrderedConfiguration.planeBase n)

@[simp]
theorem mk_planeBase (n : ℕ) : mk (OrderedConfiguration.planeBase n) = planeBase n :=
  (rfl)

/-- The loop of unordered configurations traced by the half-twist of the points `i` and `i + 1`,
based at the unordered basepoint: the two points exchange places by a counterclockwise half-turn
about their midpoint, so the path of ordered configurations closes up after forgetting the
order. -/
noncomputable def halfTwistLoop (i : Fin (n - 1)) : Path (planeBase n) (planeBase n) :=
  ((OrderedConfiguration.halfTwistPath i).map continuous_quotient_mk').cast (mk_planeBase n).symm
    ((mk_planeBase n).symm.trans MulAction.orbitRel.Quotient.quotient_smul_eq.symm)

@[simp]
theorem halfTwistLoop_apply (i : Fin (n - 1)) (t : unitInterval) :
    halfTwistLoop i t = mk (OrderedConfiguration.halfTwist i t) :=
  (rfl)

end UnorderedConfiguration

end TauCeti
