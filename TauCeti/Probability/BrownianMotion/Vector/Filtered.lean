/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Vector.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

/-!
# Coordinate vector pre-Brownian motion relative to a filtration

A family `B : ι → ℝ≥0 → Ω → ℝ` of independent pre-Brownian coordinates
(`TauCeti.Probability.IsPreBrownianVector`) is a **vector pre-Brownian motion relative to the
filtration `ℱ`** (`TauCeti.Probability.IsFilteredPreBrownianVector ℱ B P`) if every coordinate is
adapted to `ℱ` and, for `s ≤ t`, the whole vector increment `(B i t - B i s)ᵢ` is independent of
`ℱ s`. This is the vector form of `TauCeti.Probability.IsFilteredPreBrownianReal`. Independence
of the joint increment, and not merely of each coordinate increment, is what stochastic calculus
with several driving coordinates needs: the mixed terms `(B i t - B i s) (B j t - B j s)` of a
multidimensional Taylor expansion are only controlled relative to `ℱ s` through it.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianVector`: the predicate.
* `TauCeti.Probability.IsFilteredPreBrownianVector.isFilteredPreBrownianReal`: each coordinate
  is a pre-Brownian motion relative to `ℱ`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.precomp`: restricting to a subfamily of
  coordinates preserves the predicate.
* `TauCeti.Probability.IsFilteredPreBrownianVector.isFilteredPreBrownianReal_sum_mul`: for a
  finite index type and `∑ i, u i ^ 2 = 1`, the linear combination `∑ i, u i * B i` is a
  pre-Brownian motion relative to `ℱ`.
* `TauCeti.Probability.IsPreBrownianVector.isFilteredPreBrownianVector_natural`: a vector
  pre-Brownian motion with countably many coordinates is a vector pre-Brownian motion relative to
  its natural filtration.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §2.1 and §3.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ}

/-- `B` is a **coordinate vector pre-Brownian motion relative to the filtration `ℱ`** under `P`:
its coordinates are independent pre-Brownian motions, each coordinate is adapted to `ℱ`, and for
`s ≤ t` the vector increment `(B i t - B i s)ᵢ` is independent of `ℱ s`. -/
structure IsFilteredPreBrownianVector (ℱ : Filtration ℝ≥0 mΩ) (B : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop extends IsPreBrownianVector B P where
  /-- Each coordinate is adapted to `ℱ`. -/
  adapted : ∀ i, Adapted ℱ (B i)
  /-- The vector increment `(B i t - B i s)ᵢ` is independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t →
    Indep (.comap (fun ω i ↦ B i t ω - B i s ω) inferInstance) (ℱ s) P

namespace IsFilteredPreBrownianVector

/-- Every measurable function of the vector increment `(B i t - B i s)ᵢ` is independent of
`ℱ s`. -/
theorem indep_comp_sub (hB : IsFilteredPreBrownianVector ℱ B P) {s t : ℝ≥0} (hst : s ≤ t)
    {β : Type*} [MeasurableSpace β] {f : (ι → ℝ) → β} (hf : Measurable f) :
    Indep (.comap (fun ω ↦ f fun i ↦ B i t ω - B i s ω) inferInstance) (ℱ s) P := by
  refine indep_of_indep_of_le_left (hB.indep_sub hst) ?_
  rw [show (fun ω ↦ f fun i ↦ B i t ω - B i s ω) = f ∘ fun ω i ↦ B i t ω - B i s ω from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

/-- Each coordinate of a vector pre-Brownian motion relative to `ℱ` is a pre-Brownian motion
relative to `ℱ`. -/
theorem isFilteredPreBrownianReal (hB : IsFilteredPreBrownianVector ℱ B P) (i : ι) :
    IsFilteredPreBrownianReal ℱ (B i) P where
  toIsPreBrownianReal := hB.isPreBrownianReal i
  adapted := hB.adapted i
  indep_sub s t hst := by
    have h := hB.indep_comp_sub hst (measurable_pi_apply i)
    have hfun : B i t - B i s = fun ω ↦ B i t ω - B i s ω := by
      funext ω
      simp
    rwa [hfun]

/-- Restricting coordinates along an injective map preserves
`TauCeti.Probability.IsFilteredPreBrownianVector`. -/
theorem precomp {κ : Type*} {g : κ → ι} (hg : Function.Injective g)
    (hB : IsFilteredPreBrownianVector ℱ B P) :
    IsFilteredPreBrownianVector ℱ (fun k ↦ B (g k)) P where
  toIsPreBrownianVector := hB.toIsPreBrownianVector.precomp hg
  adapted k := hB.adapted (g k)
  indep_sub _ _ hst := hB.indep_comp_sub hst (f := fun x k ↦ x (g k)) (by fun_prop)

/-- A linear combination `∑ i, u i * B i` of the coordinates of a finite vector pre-Brownian
motion relative to `ℱ`, with coefficients of unit Euclidean norm, is a pre-Brownian motion
relative to `ℱ`. -/
theorem isFilteredPreBrownianReal_sum_mul [Fintype ι] (hB : IsFilteredPreBrownianVector ℱ B P)
    {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ ∑ i, u i * B i t ω) P where
  toIsPreBrownianReal := by
    -- Realize the coordinates in `EuclideanSpace ℝ ι`, where the combination is the projection
    -- onto the unit vector `u`.
    have hnorm : ‖WithLp.toLp 2 u‖ = 1 := by
      simp [EuclideanSpace.norm_eq, hu]
    have h := (hB.isPreBrownian_sum_smul
      (EuclideanSpace.basisFun ι ℝ)).isPreBrownianReal_inner_of_norm_eq_one hnorm
    have hinner : (fun t ω ↦
        ⟪WithLp.toLp 2 u, ∑ i, B i t ω • EuclideanSpace.basisFun ι ℝ i⟫) =
          fun t ω ↦ ∑ i, u i * B i t ω := by
      funext t ω
      simp only [inner_sum, inner_smul_right, EuclideanSpace.inner_basisFun_real, mul_comm]
    rwa [hinner] at h
  adapted t := Finset.measurable_sum _ fun i _ ↦ (hB.adapted i t).const_mul (u i)
  indep_sub s t hst := by
    have h := hB.indep_comp_sub hst (f := fun x ↦ ∑ i, u i * x i) (by fun_prop)
    have hfun : ((fun ω ↦ ∑ i, u i * B i t ω) - fun ω ↦ ∑ i, u i * B i s ω) =
        fun ω ↦ ∑ i, u i * (B i t ω - B i s ω) := by
      funext ω
      simp [mul_sub, Finset.sum_sub_distrib]
    rwa [hfun]

end IsFilteredPreBrownianVector

/-- A vector pre-Brownian motion with countably many coordinates is a vector pre-Brownian motion
relative to its natural filtration, generated by the vector process `t ↦ (B i t)ᵢ`: by the
weak Markov property `TauCeti.Probability.IsPreBrownianVector.indepFun_sub_past`, the vector
increments after time `s` are independent of `(B i u)_{i, u ≤ s}`. -/
theorem IsPreBrownianVector.isFilteredPreBrownianVector_natural [Countable ι]
    (hB : IsPreBrownianVector B P) (hmeas : ∀ t, StronglyMeasurable fun ω i ↦ B i t ω) :
    IsFilteredPreBrownianVector (Filtration.natural (fun t ω i ↦ B i t ω) hmeas) B P where
  toIsPreBrownianVector := hB
  adapted i t :=
    (measurable_pi_apply i).comp (Filtration.stronglyAdapted_natural hmeas t).measurable
  indep_sub s t hst := by
    rw [Filtration.natural_eq_comap]
    refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp (hB.indepFun_sub_past hst))
      ?_
    -- The past of the vector process is the past of the coordinate family, with the time and
    -- coordinate arguments swapped.
    have hswap : (fun ω (u : Set.Iic s) i ↦ B i u ω) =
        (fun (x : ι → Set.Iic s → ℝ) (u : Set.Iic s) i ↦ x i u) ∘
          fun ω i (u : Set.Iic s) ↦ B i u ω := rfl
    rw [hswap, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable
      fun (x : ι → Set.Iic s → ℝ) (u : Set.Iic s) i ↦ x i u).comap_le

end TauCeti.Probability
