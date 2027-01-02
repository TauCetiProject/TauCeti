/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Exponential
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gamma.Lukacs

/-!
# Checks for Lukacs' characterization of the gamma law

Let `X` and `Y` be independent and almost surely positive, with `X` not almost surely constant. By
Lukacs' theorem, `X / (X + Y)` is independent of `X + Y` exactly when `X` and `Y` have gamma laws
with a common rate.

* The rate must be common. For independent gamma variables, the ratio is independent of the sum
  exactly when the two rates agree. So it is not for exponential variables of rates `1` and `2`.
* Nondegeneracy is needed. For positive constants the ratio and the sum are independent, and a
  constant does not have a gamma law.
* For `X` of law `Gamma(2, 1)` and `Y` of law `Gamma(3, 1)`, the ratio has the law `Beta(2, 3)` and
  is independent of the sum.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.Lukacs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- A variable with a gamma law is not almost surely constant, since gamma laws have no atoms. -/
private lemma not_ae_eq_const_of_hasLaw_gammaMeasure [NeZero P] {a r : ℝ}
    (hX : HasLaw X (gammaMeasure a r) P) (c : ℝ) : ¬ X =ᵐ[P] fun _ ↦ c := by
  intro hc
  have hne : ∀ᵐ ω ∂P, X ω ≠ c :=
    (hX.ae_iff (measurableSet_setOfPred.1 (measurableSet_singleton c).compl)).2
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton c))
  obtain ⟨ω, h, h'⟩ := (hc.and hne).exists
  exact h' h

/-- For independent gamma variables `X` and `Y`, the ratio `X / (X + Y)` is independent of the sum
`X + Y` exactly when the rates of `X` and `Y` agree. -/
theorem indepFun_div_add_iff_of_hasLaw_gammaMeasure {a b r s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (gammaMeasure a r) P)
    (hY : HasLaw Y (gammaMeasure b s) P) :
    ((fun ω ↦ X ω / (X ω + Y ω)) ⟂ᵢ[P] fun ω ↦ X ω + Y ω) ↔ r = s := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := hX.isProbabilityMeasure
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hpos {Z : Ω → ℝ} {c q : ℝ} (hZ : HasLaw Z (gammaMeasure c q) P) : ∀ᵐ ω ∂P, 0 < Z ω :=
      (hZ.ae_iff (p := fun x ↦ 0 < x) (measurableSet_setOfPred.1 measurableSet_Ioi)).2
        (ae_pos_gammaMeasure c q)
    obtain ⟨a', b', t, ha', hb', ht, hX', hY'⟩ := (indepFun_div_add_add_iff hX.aemeasurable
      hY.aemeasurable hXY (hpos hX) (hpos hY)
      (not_ae_eq_const_of_hasLaw_gammaMeasure hX)).1 h
    -- The rate of a gamma variable is the supremum of its exponential moments.
    have hrt := (hX.integrableExpSet_gammaMeasure ha hr).symm.trans
      (hX'.integrableExpSet_gammaMeasure ha' ht)
    have hst := (hY.integrableExpSet_gammaMeasure hb hs).symm.trans
      (hY'.integrableExpSet_gammaMeasure hb' ht)
    exact (Set.Iio_injective hrt).trans (Set.Iio_injective hst).symm
  · rintro rfl
    exact indepFun_div_add_of_hasLaw_gammaMeasure ha hb hr hXY hX hY

/-- For independent exponential variables `X` of rate `1` and `Y` of rate `2`, the ratio
`X / (X + Y)` is not independent of the sum `X + Y`. -/
example (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (expMeasure 1) P) (hY : HasLaw Y (expMeasure 2) P) :
    ¬ (fun ω ↦ X ω / (X ω + Y ω)) ⟂ᵢ[P] fun ω ↦ X ω + Y ω := by
  rw [expMeasure] at hX hY
  rw [indepFun_div_add_iff_of_hasLaw_gammaMeasure one_pos one_pos one_pos two_pos hXY hX hY]
  norm_num

/-- Two constants have independent ratio and sum, and no constant has a gamma law. So
nondegeneracy cannot be dropped from Lukacs' theorem. -/
example [IsProbabilityMeasure P] (x y : ℝ) :
    ((fun _ : Ω ↦ x / (x + y)) ⟂ᵢ[P] fun _ ↦ x + y) ∧
      ∀ a r : ℝ, ¬ HasLaw (fun _ : Ω ↦ x) (gammaMeasure a r) P :=
  ⟨indepFun_const_left _ _,
    fun _ _ h ↦ not_ae_eq_const_of_hasLaw_gammaMeasure h x .rfl⟩

/-- For independent `X` of law `Gamma(2, 1)` and `Y` of law `Gamma(3, 1)`, the ratio `X / (X + Y)`
has the law `Beta(2, 3)` and is independent of the sum `X + Y`. -/
example (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (gammaMeasure 2 1) P)
    (hY : HasLaw Y (gammaMeasure 3 1) P) :
    HasLaw (fun ω ↦ X ω / (X ω + Y ω)) (betaMeasure 2 3) P ∧
      (fun ω ↦ X ω / (X ω + Y ω)) ⟂ᵢ[P] fun ω ↦ X ω + Y ω :=
  ⟨hasLaw_div_add_gammaMeasure_of_indepFun two_pos three_pos one_pos hXY hX hY,
    indepFun_div_add_of_hasLaw_gammaMeasure two_pos three_pos one_pos hXY hX hY⟩

end TauCeti.Examples.Lukacs
