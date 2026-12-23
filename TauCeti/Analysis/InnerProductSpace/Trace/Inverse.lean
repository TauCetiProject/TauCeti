/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Trace
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Analysis.InnerProductSpace.BilinearForm.End
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Inverse-metric traces of bilinear forms

For a continuous nondegenerate bilinear form `g` on a finite-dimensional real vector space, raising
one index of a bilinear form with the inverse of `g` and taking the endomorphism trace gives its
trace with respect to `g`. When `g` is the inner product, this is the metric trace. For a symmetric
form, the trace of the square of the raised endomorphism is the sum of squared coefficients in any
orthonormal basis.

## References

* P. Topping, *Lectures on the Ricci Flow*, LMS Lecture Note Series 325, CUP (2006), §2.3.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public section

noncomputable section

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Finite-dimensional real inner product spaces are complete. -/
local instance traceInverseCompleteSpace : CompleteSpace F :=
  FiniteDimensional.completeSpace ℝ F

/-- If `g` is the inner product, raising one index of a bilinear form and taking
the endomorphism trace gives its metric trace. -/
theorem _root_.ContinuousLinearMap.traceCLM_inverse_comp_eq_metricTrace
    (g : F →L[ℝ] F →L[ℝ] ℝ) (hg : ∀ v w, g v w = inner ℝ v w)
    (B : F →L[ℝ] F →L[ℝ] ℝ) :
    traceCLM ℝ F (g.inverse ∘L B) = LinearMap.BilinMap.metricTrace B.toBilinForm := by
  rw [traceCLM_apply, g.toLinearMap_inverse_comp_eq_bilinFormToEnd hg B,
    LinearMap.BilinForm.trace_bilinFormToEnd]

/-- The trace of the product of two raised-index forms is their coefficient
pairing in any orthonormal basis when the first form is symmetric. -/
theorem _root_.ContinuousLinearMap.traceCLM_inverse_comp_comp_inverse_comp_eq_sum_mul
    (g : F →L[ℝ] F →L[ℝ] ℝ) (hg : ∀ v w, g v w = inner ℝ v w)
    (A : F →L[ℝ] F →L[ℝ] ℝ) (hA : ∀ v w, A v w = A w v)
    (B : F →L[ℝ] F →L[ℝ] ℝ) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F) :
    traceCLM ℝ F (g.inverse ∘L (A ∘L (g.inverse ∘L B))) =
      ∑ i, ∑ j, A (b i) (b j) * B (b i) (b j) := by
  have hsymm : A.toBilinForm.IsSymm := ⟨hA⟩
  rw [← ContinuousLinearMap.comp_assoc, traceCLM_apply, ContinuousLinearMap.toLinearMap_comp,
    g.toLinearMap_inverse_comp_eq_bilinFormToEnd hg A,
    g.toLinearMap_inverse_comp_eq_bilinFormToEnd hg B]
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    LinearMap.BilinForm.trace_bilinFormToEnd_comp_bilinFormToEnd_of_isSymm b B.toBilinForm hsymm

/-- The trace of the square of a symmetric bilinear form with one index raised
is its squared coefficient sum in every orthonormal basis. -/
theorem _root_.ContinuousLinearMap.traceCLM_inverse_comp_self_eq_sum_sq
    (g : F →L[ℝ] F →L[ℝ] ℝ) (hg : ∀ v w, g v w = inner ℝ v w)
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F) :
    traceCLM ℝ F ((g.inverse ∘L B) ∘L (g.inverse ∘L B)) =
      ∑ i, ∑ j, B (b i) (b j) ^ 2 := by
  simpa only [ContinuousLinearMap.comp_assoc, pow_two] using
    g.traceCLM_inverse_comp_comp_inverse_comp_eq_sum_mul hg B hB B b

/-- Raising one index of a bilinear form `C` with the inverse of a nondegenerate form `g` and taking
the endomorphism trace gives the trace of `C` with respect to `g`. No symmetry or positivity of `g`
is assumed. -/
theorem _root_.ContinuousLinearMap.traceCLM_inverse_comp_eq_traceOf {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] (g : V →L[ℝ] V →L[ℝ] ℝ) (hg : g.toBilinForm.Nondegenerate)
    (C : V →L[ℝ] V →L[ℝ] ℝ) :
    traceCLM ℝ V (g.inverse ∘L C) = g.toBilinForm.traceOf hg C.toBilinForm := by
  rw [traceCLM_apply]
  refine (g.toBilinForm.traceOf_eq_trace hg fun v w ↦ ?_).symm
  simp [(ContinuousLinearMap.isInvertible_of_separatingLeft hg.1).self_apply_inverse]

/-- The trace of a bilinear form with respect to a nondegenerate form which is the inner product is
its metric trace. -/
theorem _root_.LinearMap.BilinForm.traceOf_eq_metricTrace (B : LinearMap.BilinForm ℝ F)
    (hB : B.Nondegenerate) (h : ∀ v w, B v w = inner ℝ v w) (C : LinearMap.BilinForm ℝ F) :
    B.traceOf hB C = LinearMap.BilinMap.metricTrace C := by
  rw [← LinearMap.BilinForm.trace_bilinFormToEnd]
  exact B.traceOf_eq_trace hB fun v w ↦ by
    rw [h, LinearMap.BilinForm.inner_bilinFormToEnd_left]

end TauCeti
