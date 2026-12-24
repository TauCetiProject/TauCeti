/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Bernstein

/-!
# Polynomial tests for Schatten estimates in Lipschitz functional calculus

For two bounded self-adjoint operators `A`, `B` and a bounded operator `V` between their
Hilbert spaces, a uniform Schatten bound on `q(A) V - V q(B)` for real polynomials whose
derivatives are bounded by `K` on a common spectral interval gives the same bound on
`f(A) V - V f(B)` for every `K`-Lipschitz function on that interval.

The Bernstein approximation theorem
`LipschitzOnWith.exists_polynomial_tendstoUniformlyOn_and_abs_derivative_le` preserves the
derivative bound. Continuous functional calculus then gives convergence in operator norm,
and `lowerSemicontinuous_schattenGauge` passes the estimate to the limit.
The converse follows from the mean value theorem,
so polynomial tests characterize the Lipschitz estimate with exactly the same constant.
The bound may be infinite; no Schatten membership of `V` is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.4 and 5.7.
* D. Potapov and F. Sukochev, *Operator-Lipschitz functions in Schatten–von Neumann classes*,
  Acta Math. 207 (2011), 375–389.
-/

public noncomputable section

open Filter Polynomial
open scoped ENNReal NNReal Topology

namespace TauCeti

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : F →L[ℂ] F} {B : E →L[ℂ] E} {a b : ℝ} {K : ℝ≥0} {C : ℝ≥0∞}

/-- A uniform Schatten bound for real polynomials with derivative bounded by `K` on a common
spectral interval passes to every function that is `K`-Lipschitz on the interval, with the
same bound. The two self-adjoint operators may act on different Hilbert spaces. -/
theorem schattenGauge_cfc_comp_sub_comp_cfc_le_of_polynomial
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hσA : spectrum ℝ A ⊆ Set.Icc a b) (hσB : spectrum ℝ B ⊆ Set.Icc a b)
    (V : E →L[ℂ] F)
    (hpoly : ∀ q : ℝ[X], (∀ x ∈ Set.Icc a b, |q.derivative.eval x| ≤ K) →
      schattenGauge p (aeval A q ∘L V - V ∘L aeval B q) ≤ C)
    {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Set.Icc a b)) :
    schattenGauge p (cfc f A ∘L V - V ∘L cfc f B) ≤ C := by
  obtain ⟨q, hq, hderiv⟩ := hf.exists_polynomial_tendstoUniformlyOn_and_abs_derivative_le
  have hlimA : Tendsto (fun n ↦ aeval A (q n)) atTop (𝓝 (cfc f A)) := by
    simpa only [cfc_polynomial _ A hA] using
      tendsto_cfc_fun (hq.mono hσA) (.of_forall fun n ↦ (q n).continuous.continuousOn)
  have hlimB : Tendsto (fun n ↦ aeval B (q n)) atTop (𝓝 (cfc f B)) := by
    simpa only [cfc_polynomial _ B hB] using
      tendsto_cfc_fun (hq.mono hσB) (.of_forall fun n ↦ (q n).continuous.continuousOn)
  have hcompA : Continuous (fun T : F →L[ℂ] F ↦ T ∘L V) :=
    continuous_id.clm_comp continuous_const
  have hcompB : Continuous (fun T : E →L[ℂ] E ↦ V ∘L T) :=
    continuous_const.clm_comp continuous_id
  exact ((lowerSemicontinuous_schattenGauge p).isClosed_preimage C).mem_of_tendsto
    ((hcompA.tendsto _ |>.comp hlimA).sub (hcompB.tendsto _ |>.comp hlimB))
    (.of_forall fun n ↦ hpoly (q n) (hderiv n))

/-- On a common spectral interval, a Schatten bound for all `K`-Lipschitz functions is
equivalent to the same bound for all real polynomials with derivative bounded by `K` there.
In particular, testing polynomials loses no constant in a Lipschitz quasicommutator estimate. -/
theorem schattenGauge_cfc_comp_sub_comp_cfc_le_iff_polynomial
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hσA : spectrum ℝ A ⊆ Set.Icc a b) (hσB : spectrum ℝ B ⊆ Set.Icc a b)
    (V : E →L[ℂ] F) :
    (∀ f : ℝ → ℝ, LipschitzOnWith K f (Set.Icc a b) →
      schattenGauge p (cfc f A ∘L V - V ∘L cfc f B) ≤ C) ↔
    ∀ q : ℝ[X], (∀ x ∈ Set.Icc a b, |q.derivative.eval x| ≤ K) →
      schattenGauge p (aeval A q ∘L V - V ∘L aeval B q) ≤ C := by
  constructor
  · intro h q hq
    have hLip : LipschitzOnWith K q.eval (Set.Icc a b) :=
      (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le
        (fun x _ ↦ q.differentiable.differentiableAt) (fun x hx ↦ by
          rw [← NNReal.coe_le_coe]
          simpa using hq x hx)
    simpa only [cfc_polynomial q A hA, cfc_polynomial q B hB] using h q.eval hLip
  · intro h f hf
    exact schattenGauge_cfc_comp_sub_comp_cfc_le_of_polynomial p hA hB hσA hσB V h hf

end TauCeti
