/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Generalized
public import TauCeti.Probability.Distributions.MarchenkoPastur.Silverstein.BoundaryValue
public import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Measure.ResolventTransform.Density

/-!
# The density of the generalized Marchenko–Pastur law

Let `μ` be the generalized Marchenko–Pastur law of a population law `ν` on `[0, ∞)` and a ratio
`y > 0`, with resolvent transform `m`. Its companion transform `s(z) = y m(z) - (1 - y) / z` solves
Silverstein's equation in the open upper half-plane, so it extends continuously to the real axis
without `0`, and to `0` as well if `y (1 - ν {0}) > 1`. We define the extension and deduce, by
Stieltjes inversion, that `μ` has the continuous density `(π y)⁻¹ Im s(x)` away from `0`. No
assumption on `ν` other than its support is needed; in particular `ν` may be discrete. The mass at
`0` is `TauCeti.Probability.measureReal_singleton_zero_generalizedMarchenkoPastur`.

## Main definitions

* `TauCeti.Probability.generalizedMarchenkoPasturCompanion y ν`: the companion transform, extended
  by continuity from the open upper half-plane.

## Main results

* `TauCeti.Probability.isSilversteinBoundaryValue_generalizedMarchenkoPasturCompanion`,
  `TauCeti.Probability.tendsto_generalizedMarchenkoPasturCompanion`: on the real axis without `0`,
  and also at `0` if `y (1 - ν {0}) > 1`, its values are limits from the upper half-plane and
  satisfy Silverstein's equation.
* `TauCeti.Probability.continuousOn_generalizedMarchenkoPasturCompanion`: its continuity at these
  points of the closed upper half-plane.
* `TauCeti.Probability.exists_pos_eq_generalizedMarchenkoPasturCompanion_zero`: its value at `0` is
  a positive real number if `y (1 - ν {0}) > 1`.
* `TauCeti.Probability.restrict_compl_zero_generalizedMarchenkoPastur`: the density away from `0`.

## References

* J. W. Silverstein, S.-I. Choi, *Analysis of the limiting spectral distribution of large
  dimensional random matrices*, J. Multivariate Anal. 54 (1995), 295–309, Theorem 1.1.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped NNReal ENNReal Topology Real

namespace TauCeti.Probability

variable {ν : Measure ℝ} {y : ℝ≥0} {z : ℂ} {x : ℝ}

/-- The companion transform `s(z) = y m(z) - (1 - y) / z` of the generalized Marchenko–Pastur law,
where `m` is its resolvent transform, extended by continuity from the open upper half-plane. If `ν`
is a probability measure on `[0, ∞)` and `y ≠ 0`, it is the solution of Silverstein's equation in
the open upper half-plane, and the limit of this solution at every real `x ≠ 0`, and also at `0` if
`y (1 - ν {0}) > 1`. If `y (1 - ν {0}) ≤ 1`, the solution tends to infinity at `0`, and the value
there has no meaning. -/
def generalizedMarchenkoPasturCompanion (y : ℝ≥0) (ν : Measure ℝ) : ℂ → ℂ :=
  extendFrom {z | 0 < z.im} fun z ↦
    y * resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ) z - (1 - (y : ℝ)) * z⁻¹

/-- The companion transform in the open upper half-plane. -/
theorem generalizedMarchenkoPasturCompanion_of_im_pos (hz : 0 < z.im) :
    generalizedMarchenkoPasturCompanion y ν z =
      y * resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ) z -
        (1 - (y : ℝ)) * z⁻¹ := by
  refine extendFrom_eq (subset_closure hz) (ContinuousAt.continuousWithinAt ?_)
  exact (continuousAt_const.mul (continuousAt_resolventTransform_of_im_ne_zero hz.ne')).sub
    (continuousAt_const.mul (continuousAt_inv₀ (ne_zero_of_im_pos hz)))

variable [IsProbabilityMeasure ν]

/-- In the open upper half-plane, the companion transform solves Silverstein's equation. -/
theorem isSilversteinSolution_generalizedMarchenkoPasturCompanion (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (hy : y ≠ 0) (hz : 0 < z.im) :
    IsSilversteinSolution ν y z (generalizedMarchenkoPasturCompanion y ν z) := by
  rw [generalizedMarchenkoPasturCompanion_of_im_pos hz]
  exact isSilversteinSolution_generalizedMarchenkoPastur hν hy hz

/-- The extended companion transform is a boundary value of the solution of Silverstein's equation,
and it is the limit of its values in the open upper half-plane. -/
private lemma exists_tendsto_generalizedMarchenkoPasturCompanion (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hz : 0 ≤ z.im) (hz₀ : z ≠ 0 ∨ 1 < y * (1 - ν.real {0})) :
    IsSilversteinBoundaryValue ν y z (generalizedMarchenkoPasturCompanion y ν z) ∧
      Tendsto (generalizedMarchenkoPasturCompanion y ν) (𝓝[{z | 0 < z.im}] z)
        (𝓝 (generalizedMarchenkoPasturCompanion y ν z)) := by
  obtain ⟨s, hs, hlim⟩ := exists_isSilversteinBoundaryValue_tendsto hy
    (fun w hw ↦ isSilversteinSolution_generalizedMarchenkoPastur hν hy hw) hz hz₀
  have hcl : z ∈ closure {z : ℂ | 0 < z.im} := by
    rw [closure_setOfPred_lt_im]
    exact hz
  have hval : generalizedMarchenkoPasturCompanion y ν z = s := extendFrom_eq hcl hlim
  rw [hval]
  exact ⟨hs, hlim.congr' (eventually_mem_nhdsWithin.mono fun w hw ↦
    (generalizedMarchenkoPasturCompanion_of_im_pos hw).symm)⟩

/-- In the closed upper half-plane away from `0`, and also at `0` if `y (1 - ν {0}) > 1`, the
companion transform is a boundary value of the solution of Silverstein's equation. -/
theorem isSilversteinBoundaryValue_generalizedMarchenkoPasturCompanion (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (hy : y ≠ 0) (hz : 0 ≤ z.im) (hz₀ : z ≠ 0 ∨ 1 < y * (1 - ν.real {0})) :
    IsSilversteinBoundaryValue ν y z (generalizedMarchenkoPasturCompanion y ν z) :=
  (exists_tendsto_generalizedMarchenkoPasturCompanion hν hy hz hz₀).1

/-- The companion transform tends to its values in the closed upper half-plane away from `0`, and
also at `0` if `y (1 - ν {0}) > 1`. -/
theorem tendsto_generalizedMarchenkoPasturCompanion (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hz : 0 ≤ z.im) (hz₀ : z ≠ 0 ∨ 1 < y * (1 - ν.real {0})) :
    Tendsto (generalizedMarchenkoPasturCompanion y ν) (𝓝[{z | 0 < z.im}] z)
      (𝓝 (generalizedMarchenkoPasturCompanion y ν z)) :=
  (exists_tendsto_generalizedMarchenkoPasturCompanion hν hy hz hz₀).2

/-- The companion transform has a positive real value at `0` if `y (1 - ν {0}) > 1`. -/
theorem exists_pos_eq_generalizedMarchenkoPasturCompanion_zero (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (h : 1 < y * (1 - ν.real {0})) :
    ∃ r : ℝ, 0 < r ∧ generalizedMarchenkoPasturCompanion y ν 0 = r := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp [zero_le_one.not_gt] at h
  exact (isSilversteinBoundaryValue_generalizedMarchenkoPasturCompanion hν hy zero_im.ge
    (.inr h)).exists_pos_eq_of_zero hν

/-- The companion transform is continuous on the closed upper half-plane without `0`, and also at
`0` if `y (1 - ν {0}) > 1`. -/
theorem continuousOn_generalizedMarchenkoPasturCompanion (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0) :
    ContinuousOn (generalizedMarchenkoPasturCompanion y ν)
      {z | 0 ≤ z.im ∧ (z ≠ 0 ∨ 1 < y * (1 - ν.real {0}))} := by
  refine continuousOn_extendFrom (fun z hz ↦ ?_) fun z hz ↦ ?_
  · rw [closure_setOfPred_lt_im]
    exact hz.1
  · obtain ⟨s, -, hs⟩ := exists_isSilversteinBoundaryValue_tendsto hy
      (fun w hw ↦ isSilversteinSolution_generalizedMarchenkoPastur hν hy hw) hz.1 hz.2
    exact ⟨s, hs⟩

/-- The companion transform is continuous on the real axis without `0`, and also at `0` if
`y (1 - ν {0}) > 1`. -/
theorem continuousOn_generalizedMarchenkoPasturCompanion_ofReal (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (hy : y ≠ 0) :
    ContinuousOn (fun x : ℝ ↦ generalizedMarchenkoPasturCompanion y ν x)
      {x | x ≠ 0 ∨ 1 < y * (1 - ν.real {0})} :=
  (continuousOn_generalizedMarchenkoPasturCompanion hν hy).comp continuous_ofReal.continuousOn
    fun x hx ↦ ⟨(ofReal_im x).ge, hx.imp_left ofReal_ne_zero.2⟩

/-- The vertical limits of the companion transform at the real axis without `0`, and also at `0` if
`y (1 - ν {0}) > 1`. -/
theorem tendsto_generalizedMarchenkoPasturCompanion_add_mul_I (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hx : x ≠ 0 ∨ 1 < y * (1 - ν.real {0})) :
    Tendsto (fun η : ℝ ↦ generalizedMarchenkoPasturCompanion y ν (x + η * I)) (𝓝[>] 0)
      (𝓝 (generalizedMarchenkoPasturCompanion y ν x)) := by
  exact (tendsto_generalizedMarchenkoPasturCompanion hν hy (ofReal_im x).ge
    (hx.imp_left ofReal_ne_zero.2)).comp (Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos x)

/-- On the negative half-line the companion transform is real. -/
theorem im_generalizedMarchenkoPasturCompanion_of_neg (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hx : x < 0) : (generalizedMarchenkoPasturCompanion y ν x).im = 0 := by
  have hb := isSilversteinBoundaryValue_generalizedMarchenkoPasturCompanion hν hy
    (ofReal_im x).ge (.inl (ofReal_ne_zero.2 hx.ne))
  have hlim := tendsto_generalizedMarchenkoPasturCompanion_add_mul_I hν hy (.inl hx.ne)
  have hline : Tendsto (fun η : ℝ ↦ (x : ℂ) + η * I) (𝓝[>] 0) (𝓝 x) :=
    (Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos x).mono_right nhdsWithin_le_nhds
  have hnonneg := ge_of_tendsto ((continuous_im.tendsto _).comp (hline.mul hlim)) <| by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (isSilversteinSolution_generalizedMarchenkoPasturCompanion hν hy
      (by simpa using hη)).im_mul_nonneg hν
  rw [im_ofReal_mul] at hnonneg
  exact le_antisymm (nonpos_of_mul_nonneg_right hnonneg hx) hb.im_nonneg

/-- The vertical limits of the resolvent transform of the generalized Marchenko–Pastur law at the
real axis, away from `0`. -/
theorem tendsto_resolventTransform_generalizedMarchenkoPastur (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hx : x ≠ 0) :
    Tendsto (fun η : ℝ ↦ resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ)
      (x + η * I)) (𝓝[>] 0) (𝓝 ((y : ℂ)⁻¹ *
        (generalizedMarchenkoPasturCompanion y ν x + (1 - (y : ℝ)) * (x : ℂ)⁻¹))) := by
  have hy' : ((y : ℝ) : ℂ) ≠ 0 := by simpa using hy
  have hline : Tendsto (fun η : ℝ ↦ (x : ℂ) + η * I) (𝓝[>] 0) (𝓝 x) :=
    (Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos x).mono_right nhdsWithin_le_nhds
  refine (((tendsto_generalizedMarchenkoPasturCompanion_add_mul_I hν hy (.inl hx)).add
    ((hline.inv₀ (ofReal_ne_zero.2 hx)).const_mul (1 - ((y : ℝ) : ℂ)))).const_mul
      (y : ℂ)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [generalizedMarchenkoPasturCompanion_of_im_pos (by simpa using hη), sub_add_cancel,
    inv_mul_cancel_left₀ hy']

/-- **The density of the generalized Marchenko–Pastur law.** Away from `0`, the law has the
continuous density `x ↦ (π y)⁻¹ Im s(x)`, where `s` is the boundary value of its companion
transform. -/
theorem restrict_compl_zero_generalizedMarchenkoPastur (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0) :
    (generalizedMarchenkoPastur y ν : Measure ℝ).restrict {0}ᶜ =
      (volume.restrict {0}ᶜ).withDensity fun x : ℝ ↦ ENNReal.ofReal
        ((π * y)⁻¹ * (generalizedMarchenkoPasturCompanion y ν x).im) := by
  refine Measure.restrict_eq_withDensity_of_tendsto_im_resolventTransform _
    isOpen_compl_singleton (continuousOn_const.mul (continuous_im.comp_continuousOn
      ((continuousOn_generalizedMarchenkoPasturCompanion_ofReal hν hy).mono
        fun x hx ↦ .inl (mem_compl_singleton_iff.1 hx)))) fun x hx ↦ ?_
  have h := ((continuous_im.tendsto _).comp (tendsto_resolventTransform_generalizedMarchenkoPastur
    hν hy (mem_compl_singleton_iff.1 hx))).const_mul π⁻¹
  have him : π⁻¹ * ((y : ℂ)⁻¹ * (generalizedMarchenkoPasturCompanion y ν x +
      (1 - (y : ℝ)) * (x : ℂ)⁻¹)).im =
        (π * y)⁻¹ * (generalizedMarchenkoPasturCompanion y ν x).im := by
    have h₁ : ((1 - ((y : ℝ) : ℂ)) * (x : ℂ)⁻¹) = (((1 - y) * x⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have h₂ : ((y : ℝ) : ℂ)⁻¹ = (((y : ℝ)⁻¹ : ℝ) : ℂ) := (ofReal_inv _).symm
    rw [h₁, h₂, im_ofReal_mul, add_im, ofReal_im, add_zero, mul_inv, mul_assoc]
  rwa [him] at h

/-- The generalized Marchenko–Pastur law has no atoms away from `0`. -/
theorem generalizedMarchenkoPastur_singleton_of_ne_zero (hν : ∀ᵐ t ∂ν, 0 ≤ t) (hy : y ≠ 0)
    (hx : x ≠ 0) : (generalizedMarchenkoPastur y ν : Measure ℝ) {x} = 0 := by
  have h : (generalizedMarchenkoPastur y ν : Measure ℝ).restrict {0}ᶜ {x} = 0 := by
    rw [restrict_compl_zero_generalizedMarchenkoPastur hν hy]
    exact withDensity_absolutelyContinuous _ _
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (measure_singleton x))
  rwa [Measure.restrict_apply (measurableSet_singleton x),
    inter_eq_left.2 (singleton_subset_iff.2 (mem_compl_singleton_iff.2 hx))] at h

end TauCeti.Probability
