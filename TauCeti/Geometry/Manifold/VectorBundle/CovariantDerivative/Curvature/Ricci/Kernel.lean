/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Analysis.Normed.Operator.Splitting.KernelTransport

/-!
# Temporal transport of Ricci kernels

`CovariantDerivative.antitoneOn_ker_ricciTensor_of_hasDerivWithinAt_apply_eq_zero` shows that,
at a fixed point, the Ricci kernels of a family of spatially smooth connections decrease by
inclusion on `Icc a b`. The Ricci tensor is assumed continuous on `Icc a b`, its fixed pairings
are differentiable within `Ioo a b` with zero derivative on current null vectors there, and
nullity is nonincreasing on `Ioc a b`. These hypotheses are not derived from Ricci flow here.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Appendix A.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincare conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section Temporal

variable {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  [∀ t, ContMDiffCovariantDerivative (cov t) ∞] {a b : ℝ}

/-- For a time-dependent family of spatially smooth connections, assume Ricci is continuous on
`Icc a b` and all fixed Ricci pairings are differentiable within `Ioo a b`. If nullity is
nonincreasing on `Ioc a b` and pairing derivatives vanish on current null vectors on `Ioo a b`, then
the Ricci kernels decrease by inclusion on `Icc a b`. -/
theorem antitoneOn_ker_ricciTensor_of_hasDerivWithinAt_apply_eq_zero (x : M)
    (hc : ContinuousOn (fun t ↦ ((cov t).ricciTensor x).toContinuousBilinearMap) (Icc a b))
    (hA : ∀ t ∈ Ioo a b, ∀ v w : TangentSpace I x,
      DifferentiableWithinAt ℝ (fun s ↦ (cov s).ricciTensor x v w) (Ioo a b) t)
    (hdim : AntitoneOn (fun t ↦ finrank ℝ ((cov t).ricciTensor x).toContinuousBilinearMap.ker)
      (Ioc a b))
    (hann : ∀ t ∈ Ioo a b,
      ∀ v ∈ ((cov t).ricciTensor x).toContinuousBilinearMap.ker,
      ∀ w, HasDerivWithinAt (fun s ↦ (cov s).ricciTensor x v w) 0 (Ioo a b) t) :
    AntitoneOn (fun t ↦ ((cov t).ricciTensor x).toContinuousBilinearMap.ker) (Icc a b) := by
  -- The model-space norm induces the existing topology of the fixed tangent fibre.
  let _ : NormedAddCommGroup (TangentSpace I x) := inferInstanceAs (NormedAddCommGroup E)
  let _ : NormedSpace ℝ (TangentSpace I x) := inferInstanceAs (NormedSpace ℝ E)
  let A : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t ↦ ((cov t).ricciTensor x).toContinuousBilinearMap
  have hFun (v w : TangentSpace I x) :
      (fun s ↦ A s v w) = (fun s ↦ (cov s).ricciTensor x v w) :=
    funext fun s ↦ LinearMap.toContinuousBilinearMap_apply _ _ _
  have hDiff (t : ℝ) (ht : t ∈ Ioo a b) (v w : TangentSpace I x) :
      DifferentiableWithinAt ℝ (fun s ↦ A s v w) (Ioo a b) t := by
    rw [hFun v w]
    exact hA t ht v w
  have hAnn (t : ℝ) (ht : t ∈ Ioo a b) (v : TangentSpace I x) (hv : v ∈ (A t).ker)
      (w : TangentSpace I x) : HasDerivWithinAt (fun s ↦ A s v w) 0 (Ioo a b) t := by
    rw [hFun v w]
    exact hann t ht v hv w
  exact ContinuousLinearMap.antitoneOn_ker_of_hasDerivWithinAt_apply₂_eq_zero
    (A := A) hc hDiff hdim hAnn

end Temporal

end CovariantDerivative
