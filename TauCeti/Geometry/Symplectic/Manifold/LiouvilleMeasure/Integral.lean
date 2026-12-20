/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Integral
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# The Liouville measure and the integral of the symplectic volume form

Let `σ` be a nondegenerate smooth two-form on a manifold `M` modelled on a space of dimension
`2 * n`. Its volume form `σⁿ / n!` (`TauCeti.SmoothTwoForm.volumeForm`) vanishes nowhere, and
orients `M` (`TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation`). There are then two ways
to measure volume: the oriented integral `∫_M σⁿ / n!` of the volume form against this
orientation (`TauCeti.integralTopForm`), and the Liouville measure
(`TauCeti.SmoothTwoForm.liouvilleMeasure`), the measure `|σⁿ / n!|`, which uses no orientation.
This file proves that they agree: for every continuous compactly supported function `f`,

`∫_M f σⁿ / n! = ∫ f dμ_σ`

(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_fun_smul_volumeForm`), and on a compact
manifold the symplectic volume `∫_M σⁿ / n!` is the total Liouville mass
(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm`), while `∫_M σⁿ` is `n!` times
it (`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_wedgePow`). On a nonempty compact
manifold the symplectic volume is positive
(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_pos`).

Integrals of forms are governed by de Rham theory: on a closed manifold, `∫_M σⁿ` depends only on
the class of `σ`, and its variation is computed by expanding powers of cohomology classes. Through
this comparison such computations become statements about the Liouville measure, as in the
Duistermaat–Heckman theorem, where the density of the pushforward of the Liouville measure on a
chamber of regular values is a reduced symplectic volume. Conversely, measure-theoretic properties
of the Liouville measure, such as its positivity on nonempty open sets, give positivity of the
symplectic volume.

The identity is the case of the volume form of
`TauCeti.RoughForm.integralTopForm_ofTopForm_fun_smul_eq_integral_measure`, since the symplectic
orientation is the orientation determined by the volume form.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_fun_smul_volumeForm`: integrating
  `f σⁿ / n!` against the symplectic orientation is integrating `f` against the Liouville measure.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm`: on a compact manifold
  `∫_M σⁿ / n!` is the total Liouville mass.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_wedgePow`: on a compact manifold
  `∫_M σⁿ` is `n!` times the total Liouville mass.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_pos`: on a nonempty compact
  manifold of positive dimension the symplectic volume `∫_M σⁿ / n!` is positive.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.1 (the Liouville measure).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Chapter 3 (the volume form `ωⁿ / n!` of a symplectic manifold).
-/

public section

noncomputable section

open Module MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

section Positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} [NeZero n] {σ : SmoothTwoForm I M}

/-- **The symplectic volume is positive.** On a nonempty compact manifold of dimension `2 * n`
with `n ≠ 0`, the integral of the volume form `σⁿ / n!` of a nondegenerate two-form `σ` against
its symplectic orientation is positive. -/
theorem IsNondegenerate.integralTopForm_volumeForm_pos [CompactSpace M] [Nonempty M]
    (h : σ.IsNondegenerate) (hn : finrank ℝ E = 2 * n) :
    0 < integralTopForm (h.volumeOrientation hn) (σ.volumeForm n).val := by
  rw [h.volumeOrientation_eq_ofTopForm]
  exact integralTopForm_ofTopForm_pos hn _ _

end Positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {n : ℕ} [hn : Fact (finrank ℝ E = 2 * n)] {σ : SmoothTwoForm I M}

/-- **The Liouville measure integrates the symplectic volume form.** For a nondegenerate two-form
`σ` and a continuous compactly supported function `f`, the integral of the top form `f σⁿ / n!`
against the symplectic orientation is the integral of `f` against the Liouville measure. -/
theorem IsNondegenerate.integralTopForm_fun_smul_volumeForm (h : σ.IsNondegenerate) {f : M → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    integralTopForm (h.volumeOrientation hn.out) (fun x ↦ f x • (σ.volumeForm n).val x) =
      ∫ x, f x ∂σ.liouvilleMeasure n := by
  rw [h.volumeOrientation_eq_ofTopForm, liouvilleMeasure_def]
  exact RoughForm.integralTopForm_ofTopForm_fun_smul_eq_integral_measure _ _ hf hc

/-- **The symplectic volume is the total Liouville mass.** On a compact manifold with a
nondegenerate two-form `σ`, the integral of the volume form `σⁿ / n!` against the symplectic
orientation is the total mass of the Liouville measure. -/
theorem IsNondegenerate.integralTopForm_volumeForm [CompactSpace M] (h : σ.IsNondegenerate) :
    integralTopForm (h.volumeOrientation hn.out) (σ.volumeForm n).val =
      (σ.liouvilleMeasure n).real univ := by
  rw [h.volumeOrientation_eq_ofTopForm, liouvilleMeasure_def]
  exact RoughForm.integralTopForm_ofTopForm_eq_measureReal_univ _ _

/-- On a compact manifold with a nondegenerate two-form `σ`, the integral of the top power `σⁿ`
against the symplectic orientation is `n!` times the total mass of the Liouville measure. -/
theorem IsNondegenerate.integralTopForm_wedgePow [CompactSpace M] (h : σ.IsNondegenerate) :
    integralTopForm (h.volumeOrientation hn.out) (SmoothForm.wedgePow σ n).val =
      n.factorial * (σ.liouvilleMeasure n).real univ := by
  rw [wedgePow_eq_factorial_smul_volumeForm, Submodule.coe_smul, integralTopForm_smul,
    h.integralTopForm_volumeForm]

end SmoothTwoForm

end TauCeti
