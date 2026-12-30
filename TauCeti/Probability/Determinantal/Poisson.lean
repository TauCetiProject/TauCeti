/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.Probability.PointProcess.Poisson.PointProcess
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Constructions.Pi.Diagonal

/-!
# The Poisson process as a determinantal point process

The kernel `1{x = y}` has the identity matrix as kernel matrix at every tuple of distinct points,
and a singular kernel matrix at every tuple with a repeated point. So for a reference measure `μ`
without atoms, under which almost every tuple has distinct points, its `n`-point kernel
determinant is `1` at `μⁿ`-almost every tuple, and its correlation functions are those of the
Poisson process with intensity `μ`: the integral of the kernel determinant over a product of
windows `B (c 0) × ⋯ × B (c (n - 1))` is `∏ᵢ μ(B_{c i})`. This is also the factorial count moment
`𝔼 ∏ⱼ N(Bⱼ)^{(nⱼ)}` of a Poisson point process with intensity `μ`
(`TauCeti.Probability.IsPoissonPointProcess.lintegral_factorialCountMoment`), on bounded windows
of finite intensity, and the intensity of a Poisson point process is finite on every bounded
window. So a Poisson point process with an atomless σ-finite intensity, on a space whose diagonal
is measurable, is determinantal with kernel `1{x = y}` with respect to its intensity.

With atoms the statement fails: for `μ` the unit mass at a point `a` whose singleton is a bounded
window, the count `N {a}` of the Poisson process is a Poisson variable of mean `1`, whose second
factorial moment is `1`, while the two-point kernel determinant at `(a, a)` is `0`.

## Main results

* `TauCeti.Probability.IsPoissonPointProcess.isDeterminantal`: a Poisson point process with an
  atomless σ-finite intensity `μ` is determinantal with kernel `1{x = y}` with respect to `μ`.

## References

* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2024, Example 5.1.6, pp. 229–230.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS, 2009, §4.2.
-/

public section

open MeasureTheory Matrix Set Function
open scoped ENNReal ComplexOrder

namespace TauCeti.Probability

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  [DecidableEq S] {P : Measure Ω} {N : Ω → PointMeasure S} {μ : Measure S}

/-- **The Poisson process is determinantal** (BBK Example 5.1.6): a Poisson point process with an
atomless σ-finite intensity `μ`, on a space whose diagonal is measurable, is a determinantal point
process with kernel `1{x = y}` with respect to `μ`. Its kernel determinants are `1` at tuples of
distinct points and `0` otherwise, and its factorial count moments on disjoint bounded windows are
`∏ᵢ μ(B_{c i})`. -/
theorem IsPoissonPointProcess.isDeterminantal [MeasurableEq S] [SigmaFinite μ]
    [NullSingletonClass μ] (h : IsPoissonPointProcess P N μ) :
    IsDeterminantal P N (fun x y ↦ if x = y then (1 : 𝕜) else 0) μ := by
  have hK : Matrix.of (fun x y : S ↦ if x = y then (1 : 𝕜) else 0) = 1 := by
    ext x y
    rw [of_apply, Matrix.one_apply]
  refine ⟨h.measurable, ?_, fun n ↦ ae_of_all _ fun x ↦ ?_, fun {m n} B c hB hBc hd ↦ ?_⟩
  · exact Measurable.ite (p := fun q : S × S ↦ q.1 = q.2)
      (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const measurable_const
  · rw [hK]
    exact (PosSemidef.one.submatrix x).det_nonneg
  -- At almost every tuple the points are distinct, and the kernel determinant is `1`.
  have hdet : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
      ENNReal.ofReal (RCLike.re ((Matrix.of fun x y : S ↦ if x = y then (1 : 𝕜) else 0).submatrix
        x x).det) = 1 := by
    filter_upwards [Measure.ae_injective_pi fun _ ↦ μ] with x hx
    simp [hK, submatrix_one x hx]
  rw [h.lintegral_factorialCountMoment B c hB
      (fun i ↦ (h.measure_lt_top_of_isCompact_closure (hB (c i)) (hBc (c i))).ne) hd,
    setLIntegral_congr_fun_ae (MeasurableSet.univ_pi fun i ↦ hB (c i))
      (hdet.mono fun x hx _ ↦ hx),
    setLIntegral_one, Measure.pi_pi]

end TauCeti.Probability
