/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.AddCircleAdd
public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.WeakMixing.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Checks for weak mixing of a map

Checks for `TauCeti.WeakMixing`.

* **Two points.** On two points of equal mass, both the swap and the identity preserve the diagonal
  of the square, which has half of the mass. So neither is weakly mixing, although the swap is
  ergodic (`TauCeti.ergodic_not_count`).
* **Rotations.** No rotation of a circle `ℝ / pℤ` is weakly mixing, since the character
  `x ↦ exp (2πix / p)` is a nonconstant eigenfunction. For `t / p` irrational the rotation by `t` is
  ergodic.
* **One point.** Every self-map of a one-point probability space is strongly mixing, hence weakly
  mixing.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.WeakMixingMap

/-- No injective self-map of two points of equal mass is weakly mixing. -/
theorem not_weakMixing_count_of_injective {T : Bool → Bool} (hT : Function.Injective T) :
    ¬WeakMixing T (Measure.count : Measure Bool) := fun h ↦ by
  -- The square of `T` preserves the diagonal, which has neither measure zero nor full measure.
  have hinv : Prod.map T T ⁻¹' {p | p.1 = p.2} = {p : Bool × Bool | p.1 = p.2} := by
    ext p
    simp [hT.eq_iff]
  have hpos (p : Bool × Bool) : ((Measure.count : Measure Bool).prod Measure.count) {p} ≠ 0 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp
  have hc := h.ergodic_prodMap.aeconst_set (MeasurableSet.of_discrete).nullMeasurableSet
    (.of_eq hinv)
  rw [Filter.eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ] at hc
  rcases hc with hc | hc
  · exact hpos (true, true) (measure_mono_null (by simp) hc)
  · exact hpos (true, false) (measure_mono_null (by simp) hc)

/-- The swap of two points of equal mass is ergodic and not weakly mixing. -/
example : Ergodic not (Measure.count : Measure Bool) ∧
    ¬WeakMixing not (Measure.count : Measure Bool) :=
  ⟨ergodic_not_count, not_weakMixing_count_of_injective Bool.involutive_not.injective⟩

/-- The identity of two points of equal mass is not weakly mixing. -/
example : ¬WeakMixing id (Measure.count : Measure Bool) :=
  not_weakMixing_count_of_injective Function.injective_id

/-- **Rotations are not weakly mixing.** The character `x ↦ exp (2πix / p)` is a nonconstant
eigenfunction of every rotation of `ℝ / pℤ`. -/
theorem not_weakMixing_add_left {p : ℝ} [Fact (0 < p)] (a : AddCircle p) :
    ¬WeakMixing (a + ·) (volume : Measure (AddCircle p)) := fun h ↦ by
  have hcont : Continuous fun x : AddCircle p ↦ (AddCircle.toCircle x : ℂ) :=
    continuous_subtypeVal.comp AddCircle.continuous_toCircle
  obtain ⟨c, hc⟩ := h.exists_ae_eq_const_of_comp_ae_eq_mul hcont.aestronglyMeasurable
    (Circle.norm_coe (AddCircle.toCircle a)) (.of_forall fun x ↦ by
      simp [AddCircle.toCircle_add])
  have heq := (hcont.ae_eq_iff_eq volume continuous_const).1 hc
  obtain ⟨x, hx⟩ := exists_ne (0 : AddCircle p)
  exact hx (AddCircle.injective_toCircle (Fact.out : 0 < p).ne'
    (Circle.ext ((congrFun heq x).trans (congrFun heq 0).symm)))

/-- An irrational rotation is ergodic and not weakly mixing. -/
example {p t : ℝ} [Fact (0 < p)] (ht : Irrational (t / p)) :
    Ergodic ((t : AddCircle p) + ·) volume ∧ ¬WeakMixing ((t : AddCircle p) + ·) volume :=
  ⟨AddCircle.ergodic_add_left_coe_iff.2 ht, not_weakMixing_add_left _⟩

/-- Every self-map of a one-point probability space is strongly mixing. -/
theorem isMixingOfOrder_one_of_subsingleton {X : Type*} [MeasurableSpace X] [Subsingleton X]
    {μ : Measure X} [IsProbabilityMeasure μ] (T : X → X) : IsMixingOfOrder T μ 1 := by
  obtain rfl : T = id := funext fun x ↦ Subsingleton.elim _ _
  refine isMixingOfOrder_one_iff.2 ⟨.id μ, mixingAlong_iterateMulAct_iff.2 fun A B _ _ ↦ ?_⟩
  simp only [Function.iterate_id, Set.preimage_id]
  convert tendsto_const_nhds using 2
  rcases Set.eq_empty_or_nonempty A with rfl | hA
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty hA]
    simp

/-- Every self-map of a one-point probability space is weakly mixing. -/
example {X : Type*} [MeasurableSpace X] [Subsingleton X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X → X) : WeakMixing T μ :=
  (isMixingOfOrder_one_of_subsingleton T).weakMixing

end TauCeti.Examples.WeakMixingMap
