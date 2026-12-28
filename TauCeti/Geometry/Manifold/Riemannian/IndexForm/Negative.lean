/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A negative index-form direction from a parallel normal field

Let `a < b`. If a field `V` along a curve `γ` is `C¹` on `[a, b]`, parallel, nonzero and
orthogonal to the curve velocity on the open interval `(a, b)`, the curve velocity is nonzero on
`(a, b)`, and the curvature is positive for every independent pair of tangent vectors at the
points of `γ` on `(a, b)`, then the index form of `V` is strictly negative.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Part II (second variation and the
  index form).
-/

public section

open Bundle CovariantDerivative Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}

/-- **A nonzero parallel normal field gives a negative index-form direction.** With `a < b`, a
`C¹` lift on `[a, b]` and nonzero velocity, parallelism, normality, nonvanishing and positive
curvature on the open interval `(a, b)`, the index form of `V` is strictly negative. -/
theorem indexForm_neg_of_parallel_normal {a b : ℝ} (hab : a < b)
    (hVsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b))
    (hVpar : ∀ t ∈ Ioo a b, alongCurve (leviCivitaConnection I M) γ V t = 0)
    (hVnormal : ∀ t ∈ Ioo a b, inner ℝ (V t) (curveVelocity I γ t) = 0)
    (hVne : ∀ t ∈ Ioo a b, V t ≠ 0)
    (hvelne : ∀ t ∈ Ioo a b, curveVelocity I γ t ≠ 0)
    (hK : ∀ t ∈ Ioo a b, ∀ u v : TangentSpace I (γ t), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) u v v) u) :
    TauCeti.Manifold.indexForm I γ V V a b < 0 := by
  have hlt : ∀ t ∈ Ioo a b, TauCeti.Manifold.indexFormIntegrand I γ V V t < 0 := by
    intro t ht
    rw [TauCeti.Manifold.indexFormIntegrand_def, hVpar t ht]
    simp only [inner_zero_left, zero_sub]
    have hli : LinearIndependent ℝ ![V t, curveVelocity I γ t] := by
      apply linearIndependent_of_ne_zero_of_inner_eq_zero
      · intro i
        fin_cases i
        · exact hVne t ht
        · exact hvelne t ht
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [hVnormal t ht, real_inner_comm]
    have hpos := hK t ht (V t) (curveVelocity I γ t) hli
    exact neg_lt_zero.mpr hpos
  have hfi : IntervalIntegrable (TauCeti.Manifold.indexFormIntegrand I γ V V)
      MeasureTheory.volume a b :=
    TauCeti.Manifold.intervalIntegrable_indexFormIntegrand
      (by simpa [uIcc_of_le hab.le] using hVsmooth)
      (by simpa [uIcc_of_le hab.le] using hVsmooth)
  have hpos_int : 0 < ∫ t in a..b, (-TauCeti.Manifold.indexFormIntegrand I γ V V t) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hfi.neg (fun t ht ↦ ?_) hab
    linarith [hlt t ht]
  have hnegint : (∫ t in a..b, TauCeti.Manifold.indexFormIntegrand I γ V V t) < 0 := by
    rw [intervalIntegral.integral_neg] at hpos_int
    linarith
  simpa [TauCeti.Manifold.indexForm_def] using hnegint

end TauCeti.Manifold
