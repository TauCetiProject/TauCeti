/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.MeasureTheory.Function.Lp.InfiniteDimensional
import TauCeti.MeasureTheory.Function.Lp.Linfty.CopyOfC0
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.Probability.RandomSums.LpC0

/-!
# Copies of `c₀` in Bochner spaces over the unit interval

The scalar space `L∞([0, 1])` contains `c₀` isometrically
(`TauCeti.Examples.RandomSums.exists_linearIsometry_zeroAtInfty_Lp_top_unitInterval`), although the
one-dimensional scalar field does not. So for a nonzero Banach space `X` and `1 ≤ p ≤ ∞`, the space
`Lᵖ([0, 1]; X)` contains no copy of `c₀` exactly when `p < ∞` and `X` contains none
(`TauCeti.Examples.RandomSums.forall_not_antilipschitzWith_Lp_unitInterval_iff`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to Section 6.4, pp. 51–52.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ZeroAtInfty

namespace TauCeti.Examples.RandomSums

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every scalar space `Lᵖ([0, 1])` is infinite-dimensional, since the Lebesgue measure has no
atoms. -/
private theorem not_finiteDimensional_Lp_unitInterval (p : ℝ≥0∞) :
    ¬ FiniteDimensional 𝕜 (Lp 𝕜 p (volume.restrict (Icc (0 : ℝ) 1))) := by
  have : NoAtoms (volume.restrict (Icc (0 : ℝ) 1)) := Measure.noAtoms_of_nullSingletonClass
  have : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp [Measure.restrict_eq_zero]⟩
  exact not_finiteDimensional_Lp_of_noAtoms 𝕜 _ p

/-- **The scalar space `L∞([0, 1])` contains `c₀` isometrically.** -/
theorem exists_linearIsometry_zeroAtInfty_Lp_top_unitInterval :
    Nonempty (C₀(ℕ, 𝕜) →ₗᵢ[𝕜] Lp 𝕜 ∞ (volume.restrict (Icc (0 : ℝ) 1))) :=
  exists_linearIsometry_zeroAtInfty_Lp_top_of_not_finiteDimensional 𝕜
    (not_finiteDimensional_Lp_unitInterval ∞)

/-- **Copies of `c₀` in `Lᵖ([0, 1]; X)`.** For `1 ≤ p ≤ ∞` and a nonzero real or complex Banach
space `X`, the space `Lᵖ([0, 1]; X)` contains no copy of `c₀` exactly when `p < ∞` and `X` contains
no copy of `c₀`. -/
theorem forall_not_antilipschitzWith_Lp_unitInterval_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [Nontrivial X] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (∀ (T : C₀(ℕ, 𝕜) →L[𝕜] Lp X p (volume.restrict (Icc (0 : ℝ) 1))) (K : ℝ≥0),
        ¬AntilipschitzWith K T) ↔
      p ≠ ∞ ∧ ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T :=
  Probability.forall_not_antilipschitzWith_Lp_iff_of_not_finiteDimensional
    (not_finiteDimensional_Lp_unitInterval p)

end TauCeti.Examples.RandomSums
