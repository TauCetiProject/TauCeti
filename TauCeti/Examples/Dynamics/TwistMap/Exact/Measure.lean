/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.Exact.Measure
public import TauCeti.Examples.Dynamics.TwistMap.Exact.Area
public import TauCeti.Examples.Dynamics.TwistMap.OpenStrip.Basic

/-!
# Exact monotone twist maps preserve `ρ dx dy`: checks

Checks for `TauCeti.IsExactForPrimitive.map_withDensity`, for the primitive
`λ = y dx` (`ρ = 1`) on the plane (`J = ℝ`): the standard map
`(x, y) ↦ (x + y + ε sin 2πx, y + ε sin 2πx)`, a monotone twist map
(`TauCeti.isMonotoneTwistMap_standardMap`) exact for `y dx`
(`TauCeti.Examples.ExactTwistMap.isExactForPrimitive_standardMap`), preserves Lebesgue measure
on `ℝ²`, for every `ε`.
-/

public section

noncomputable section

open Set MeasureTheory TauCeti.Examples.ExactTwistMap TauCeti.Examples.TwistMapExactArea

namespace TauCeti.Examples.TwistMapExactMeasure

/-- The standard map preserves Lebesgue measure on `ℝ²`, for every `ε`, because it is an exact
monotone twist map for `y dx`. -/
theorem measurePreserving_standardMap (ε : ℝ) :
    MeasurePreserving (standardMap ε) volume volume := by
  have hF := isMonotoneTwistMap_standardMap ε
  have h := (isExactForPrimitive_standardMap ε).map_withDensity hF.isOpen hF.source_eq
    hF.target_eq hF.contDiffOn differentiableOn_snd fun p _ => by
      rw [fderiv_snd_zero_one]
      exact one_pos
  simp only [fderiv_snd_zero_one, ENNReal.ofReal_one, univ_prod_univ, Measure.restrict_univ,
    withDensity_const, one_smul] at h
  exact ⟨(standardMap ε).continuous.measurable, h⟩

end TauCeti.Examples.TwistMapExactMeasure
