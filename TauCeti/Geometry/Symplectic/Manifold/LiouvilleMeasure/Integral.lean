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
(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_pos`). Against an arbitrary
orientation of a compact connected manifold, which is the symplectic orientation or its opposite,
`∫_M σⁿ / n!` is nonzero
(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_ne_zero`), and it is the total
Liouville mass up to sign
(`TauCeti.SmoothTwoForm.IsNondegenerate.abs_integralTopForm_volumeForm`), also when read through a
diffeomorphism (`TauCeti.SmoothTwoForm.IsNondegenerate.abs_integralTopForm_mpullback_volumeForm`).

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
* `TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_ne_zero`: if the manifold is
  moreover connected, it is nonzero against every orientation.
* `TauCeti.SmoothTwoForm.IsNondegenerate.abs_integralTopForm_volumeForm`: on a compact connected
  manifold, `|∫_M σⁿ / n!|` is the total Liouville mass for every orientation.
* `TauCeti.SmoothTwoForm.IsNondegenerate.abs_integralTopForm_mpullback_volumeForm`: the same for the
  pullback of `τⁿ / n!` along a diffeomorphism `Θ : M ≃ N`, with the total Liouville mass of `τ`.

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

/-- **The symplectic volume is nonzero against every orientation.** On a nonempty compact
preconnected manifold of positive dimension, the integral of the volume form `σⁿ / n!` of a
nondegenerate two-form `σ` against any orientation is nonzero. -/
theorem IsNondegenerate.integralTopForm_volumeForm_ne_zero [CompactSpace M] [Nonempty M]
    [PreconnectedSpace M] (h : σ.IsNondegenerate) (o : Manifold.Orientation I M (Fin (2 * n))) :
    integralTopForm o (σ.volumeForm n).val ≠ 0 := by
  have hn : finrank ℝ E = 2 * n := by simpa using o.card_eq.symm
  have hpos := h.integralTopForm_volumeForm_pos hn
  -- The orientation is the symplectic orientation or its opposite.
  rcases o.eq_or_eq_neg (h.volumeOrientation hn) with rfl | rfl
  · exact hpos.ne'
  · rw [integralTopForm_neg]
    exact neg_ne_zero.2 hpos.ne'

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

/-- **The symplectic volume against an arbitrary orientation.** On a compact preconnected manifold
with a nondegenerate two-form `σ`, the integral of `σⁿ / n!` against any orientation is, up to
sign, the total mass of the Liouville measure: the orientation is the symplectic orientation or
its opposite. -/
theorem IsNondegenerate.abs_integralTopForm_volumeForm [CompactSpace M] [PreconnectedSpace M]
    (h : σ.IsNondegenerate) (o : Manifold.Orientation I M (Fin (2 * n))) :
    |integralTopForm o (σ.volumeForm n).val| = (σ.liouvilleMeasure n).real univ := by
  rcases o.eq_or_eq_neg (h.volumeOrientation hn.out) with rfl | rfl
  · rw [h.integralTopForm_volumeForm, abs_of_nonneg measureReal_nonneg]
  · rw [integralTopForm_neg, abs_neg, h.integralTopForm_volumeForm,
      abs_of_nonneg measureReal_nonneg]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- **The symplectic volume read through a diffeomorphism.** Let `Θ : M ≃ N` be a diffeomorphism
from a compact preconnected manifold and `τ` a nondegenerate two-form on `N`. Then the integral of
`Θ^* (τⁿ / n!)` against any orientation of `M` is, up to sign, the total Liouville mass of `τ`. -/
theorem IsNondegenerate.abs_integralTopForm_mpullback_volumeForm {H' N : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [LindelofSpace N] [CompactSpace M]
    [PreconnectedSpace M] {τ : SmoothTwoForm J N} (hτ : τ.IsNondegenerate) (Θ : M ≃ₘ⟮I, J⟯ N)
    (o : Manifold.Orientation I M (Fin (2 * n))) :
    |integralTopForm o (SmoothForm.mpullback Θ Θ.contMDiff (τ.volumeForm n)).val| =
      (τ.liouvilleMeasure n).real univ := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hpull : mpullback I J Θ τ.val = (SmoothForm.mpullback Θ Θ.contMDiff τ).val :=
    (SmoothForm.coe_mpullback Θ Θ.contMDiff τ).symm
  have hnd := hτ.isNondegenerate_mpullback_of_isLocalDiffeomorph Θ.isLocalDiffeomorph
  rw [SmoothForm.coe_mpullback, mpullback_volumeForm hpull, hnd.abs_integralTopForm_volumeForm o]
  -- The diffeomorphism carries the Liouville measure of `Θ^* τ` to that of `τ`.
  have hmp := Θ.toHomeomorph.measurePreserving_liouvilleMeasure (n := n)
    (Θ.contMDiff.mdifferentiable (by simp)) hpull
  simp only [measureReal_def, ← hmp.measure_preimage nullMeasurableSet_univ, preimage_univ]

end SmoothTwoForm

end TauCeti
