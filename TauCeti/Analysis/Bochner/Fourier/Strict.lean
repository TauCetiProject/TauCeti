/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Criterion
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.PositiveDefinite.Strict
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Strict positive definiteness of integrable functions

Let `Φ` be a continuous integrable function on a finite-dimensional real inner product space `V`.
This file characterizes when `Φ` is strictly positive definite, that is, when the translation
kernel `(x, y) ↦ Φ (x - y)` is Mathlib's `Matrix.PosDef`. Positive semidefiniteness together with
`Φ ≠ 0` suffices: the Bochner measure of `Φ` has the continuous density `𝓕⁻ Φ`, so its support
has an interior point as soon as `Φ` is not zero.

## Main results

* `TauCeti.posDef_iff_posSemidef_and_ne_zero`: `Φ` is strictly positive definite exactly when it
  is positive semidefinite and not zero.
* `TauCeti.posDef_iff_fourier_nonneg_and_ne_zero`: `Φ` is strictly positive definite exactly when
  its Fourier transform is nonnegative and not identically zero.
* `TauCeti.posDef_iff_of_integrable`: the same criterion in Wendland's form, which also lists the
  boundedness of `Φ`.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2005, Theorem 6.11.
-/

public section

open MeasureTheory
open scoped ComplexOrder FourierTransform

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A continuous integrable function is strictly positive definite exactly when it is positive
semidefinite and not zero. -/
theorem posDef_iff_posSemidef_and_ne_zero (Φ : V → ℂ) (hcont : Continuous Φ)
    (hint : Integrable Φ) :
    Matrix.PosDef (fun x y : V ↦ Φ (x - y)) ↔
      Matrix.PosSemidef (fun x y : V ↦ Φ (x - y)) ∧ Φ ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.posSemidef, ?_⟩, fun ⟨h, hne⟩ ↦ ?_⟩
  · rintro rfl
    exact lt_irrefl 0 (h.diag_pos (i := 0))
  -- The Bochner measure of `Φ` has the continuous density `g = 𝓕⁻ Φ`.
  let g (ξ : V) : ℝ := (𝓕⁻ Φ ξ).re
  have hg : Continuous g := Complex.continuous_re.comp hint.continuous_fourierInv
  have hg0 : 0 ≤ g := fourierInv_re_nonneg_of_posSemidef Φ h hcont
  have hgi : Integrable g := (integrable_fourierInv_of_posSemidef Φ h hint hcont).re
  let μ := (volume : Measure V).withDensity fun ξ ↦ ENNReal.ofReal (g ξ)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hgi.hasFiniteIntegral
  have hrep (v : V) : ∫ q, fourierAtom v q ∂μ = Φ v :=
    integral_fourierAtom_withDensity_re_fourierInv Φ h hint hcont v
  have hsupp : (Function.support g).Nonempty := by
    rw [Function.support_nonempty_iff]
    intro h0
    refine hne (funext fun v ↦ ?_)
    rw [← hrep v]
    simp [μ, h0]
  have hμ : (interior μ.support).Nonempty := by
    rw [Measure.support_withDensity_ofReal hg hg0]
    exact hsupp.mono (interior_maximal (subset_tsupport g) hg.isOpen_support)
  simpa only [hrep] using μ.posDef_of_interior_support_nonempty hμ

/-- A continuous integrable function is strictly positive definite exactly when its Fourier
transform is nonnegative and not identically zero. -/
theorem posDef_iff_fourier_nonneg_and_ne_zero (Φ : V → ℂ) (hcont : Continuous Φ)
    (hint : Integrable Φ) :
    Matrix.PosDef (fun x y : V ↦ Φ (x - y)) ↔ (∀ ξ, 0 ≤ 𝓕 Φ ξ) ∧ 𝓕 Φ ≠ 0 := by
  rw [posDef_iff_posSemidef_and_ne_zero Φ hcont hint, ← isPositiveDefiniteSub_iff_posSemidef,
    isPositiveDefiniteSub_iff_fourier_nonneg hint hcont]
  refine and_congr_right fun _ ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    ext ξ
    rw [Real.fourier_eq]
    simp
  · have hinv := hcont.fourierInv_fourier_eq hint (h ▸ integrable_zero V ℂ volume)
    ext v
    rw [← hinv, h, Real.fourierInv_eq]
    simp

/-- **Strict positive definiteness of integrable functions**: a continuous integrable function is
strictly positive definite exactly when it is bounded and its Fourier transform is nonnegative and
not identically zero. Boundedness follows from the other conditions, see
`TauCeti.posDef_iff_fourier_nonneg_and_ne_zero`. Wendland, *Scattered Data Approximation*,
Theorem 6.11. -/
theorem posDef_iff_of_integrable (Φ : V → ℂ) (hcont : Continuous Φ) (hint : Integrable Φ) :
    Matrix.PosDef (fun x y : V ↦ Φ (x - y)) ↔
      (∃ C, ∀ x, ‖Φ x‖ ≤ C) ∧ (∀ ξ, 0 ≤ 𝓕 Φ ξ) ∧ 𝓕 Φ ≠ 0 := by
  rw [posDef_iff_fourier_nonneg_and_ne_zero Φ hcont hint]
  refine ⟨fun h ↦ ⟨⟨(Φ 0).re, ?_⟩, h⟩, And.right⟩
  exact (isPositiveDefiniteSub_of_fourier_nonneg hint hcont h.1).norm_apply_le_map_zero_re

end TauCeti
