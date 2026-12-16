/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Vector.Basic

/-!
# Coordinate vector pre-Brownian motion relative to a filtration

`TauCeti.Probability.IsFilteredPreBrownianVector ℱ B P` says that the coordinate family
`B : ι → ℝ≥0 → Ω → ℝ` is a coordinate vector pre-Brownian motion (`IsPreBrownianVector`) whose
coordinates are adapted to `ℱ` and whose vector increments `(B i t - B i s)ᵢ`, `s ≤ t`, are
independent of `ℱ s`. Independence of each coordinate increment separately would not suffice for
stochastic calculus in several dimensions: the cross increments `ΔBᵢ ΔBⱼ` must be centered given the
past, which uses the joint law of the increment vector.

* `TauCeti.Probability.IsFilteredPreBrownianVector.indep_comp_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianVector.indepFun_sub`: every measurable function of
  the increment vector `(B i t - B i s)ᵢ` is independent of `ℱ s`, and the increment vector is
  independent of every `ℱ s`-measurable random variable.
* `TauCeti.Probability.IsFilteredPreBrownianVector.isFilteredPreBrownianReal`: each coordinate is
  a pre-Brownian motion relative to `ℱ`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.isFilteredPreBrownianReal_sum_mul`: so is every
  unit combination `∑ᵢ uᵢ Bᵢ`, `∑ᵢ uᵢ² = 1`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.precomp`: restricting coordinates along an
  injective map gives again a coordinate vector pre-Brownian motion relative to `ℱ`.
* `TauCeti.Probability.IsPreBrownianVector.isFilteredPreBrownianVector_natural`: a coordinate
  vector pre-Brownian motion is one relative to its natural filtration.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991, §3.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix

namespace TauCeti.Probability

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ}

/-- `B` is a **coordinate vector pre-Brownian motion relative to the filtration `ℱ`** under `P`:
its coordinates are independent pre-Brownian motions, each adapted to `ℱ`, and for `s ≤ t` the
increment vector `(B i t - B i s)ᵢ` is independent of `ℱ s`. -/
structure IsFilteredPreBrownianVector (ℱ : Filtration ℝ≥0 mΩ) (B : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop extends IsPreBrownianVector B P where
  /-- Each coordinate `B i t` is `ℱ t`-measurable. -/
  adapted (i : ι) : Adapted ℱ (B i)
  /-- The increment vector `(B i t - B i s)ᵢ` is independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t →
    Indep (.comap (fun ω i ↦ B i t ω - B i s ω) inferInstance) (ℱ s) P

namespace IsFilteredPreBrownianVector

/-- A measurable function of the increment vector is independent of the past. -/
theorem indep_comp_sub (hB : IsFilteredPreBrownianVector ℱ B P) {s t : ℝ≥0} (hst : s ≤ t)
    {β : Type*} [MeasurableSpace β] {g : (ι → ℝ) → β} (hg : Measurable g) :
    Indep (.comap (fun ω ↦ g fun i ↦ B i t ω - B i s ω) inferInstance) (ℱ s) P :=
  indep_of_indep_of_le_left (hB.indep_sub hst) (hg.comp (comap_measurable _)).comap_le

/-- A random variable measurable at the left endpoint is independent of the following increment
vector. -/
theorem indepFun_sub (hB : IsFilteredPreBrownianVector ℱ B P) {s t : ℝ≥0} (hst : s ≤ t)
    {E : Type*} [MeasurableSpace E] {Y : Ω → E} (hY : Measurable[ℱ s] Y) :
    IndepFun Y (fun ω i ↦ B i t ω - B i s ω) P :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (hB.indep_sub hst).symm hY.comap_le)

/-- Each coordinate of a vector pre-Brownian motion relative to `ℱ` is a pre-Brownian motion
relative to `ℱ`. -/
theorem isFilteredPreBrownianReal (hB : IsFilteredPreBrownianVector ℱ B P) (i : ι) :
    IsFilteredPreBrownianReal ℱ (B i) P where
  toIsPreBrownianReal := hB.isPreBrownianReal i
  adapted := hB.adapted i
  indep_sub _ _ hst := hB.indep_comp_sub hst (measurable_pi_apply i)

/-- Restricting coordinates along an injective map preserves being a coordinate vector
pre-Brownian motion relative to `ℱ`. -/
theorem precomp {κ : Type*} {g : κ → ι} (hg : Function.Injective g)
    (hB : IsFilteredPreBrownianVector ℱ B P) :
    IsFilteredPreBrownianVector ℱ (fun k ↦ B (g k)) P where
  toIsPreBrownianVector := hB.toIsPreBrownianVector.precomp hg
  adapted k := hB.adapted (g k)
  indep_sub _ _ hst := hB.indep_comp_sub hst (g := fun y k ↦ y (g k)) (by fun_prop)

/-- Every unit combination `∑ᵢ uᵢ Bᵢ`, `∑ᵢ uᵢ² = 1`, of the coordinates of a vector pre-Brownian
motion relative to `ℱ` is a pre-Brownian motion relative to `ℱ`. -/
theorem isFilteredPreBrownianReal_sum_mul [Fintype ι] (hB : IsFilteredPreBrownianVector ℱ B P)
    {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ ∑ i, u i * B i t ω) P where
  toIsPreBrownianReal := by
    have hA : (Matrix.of fun (_ : Unit) i ↦ u i) * (Matrix.of fun (_ : Unit) i ↦ u i)ᵀ = 1 := by
      ext
      simpa [Matrix.mul_apply, sq] using hu
    simpa [Matrix.mulVec, dotProduct] using
      (hB.toIsPreBrownianVector.mulVec_of_mul_transpose_eq_one hA).isPreBrownianReal ()
  adapted t := Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hB.adapted i t)
  indep_sub s t hst := by
    have heq : (fun ω ↦ ∑ i, u i * B i t ω) - (fun ω ↦ ∑ i, u i * B i s ω) =
        fun ω ↦ ∑ i, u i * (B i t ω - B i s ω) := by
      ext ω
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [heq]
    exact hB.indep_comp_sub hst (g := fun y ↦ ∑ i, u i * y i) (by fun_prop)

end IsFilteredPreBrownianVector

/-- A coordinate vector pre-Brownian motion is a pre-Brownian motion relative to the natural
filtration of its vector of coordinates: by the weak Markov property
`TauCeti.Probability.IsPreBrownianVector.indepFun_sub_past`, the increments after time `s` are
independent of `(B · u, u ≤ s)`. -/
theorem IsPreBrownianVector.isFilteredPreBrownianVector_natural [Countable ι]
    (hB : IsPreBrownianVector B P) (hmeas : ∀ t, StronglyMeasurable fun ω i ↦ B i t ω) :
    IsFilteredPreBrownianVector (Filtration.natural (fun t ω i ↦ B i t ω) hmeas) B P where
  toIsPreBrownianVector := hB
  adapted i t := (measurable_pi_apply i).comp
    (Filtration.stronglyAdapted_natural hmeas t).measurable
  indep_sub s t hst := by
    rw [Filtration.natural_eq_comap]
    refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp (hB.indepFun_sub_past hst)) ?_
    have : (fun ω (j : Set.Iic s) i ↦ B i j ω) =
        (fun y j i ↦ y i j) ∘ fun ω i (j : Set.Iic s) ↦ B i j ω := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable fun (y : ι → Set.Iic s → ℝ) j i ↦
      y i j).comap_le

end TauCeti.Probability
