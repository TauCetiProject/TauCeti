/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner

/-!
# Bochner vanishing for functions of constant gradient length

The Bochner formula makes the Hessian of a harmonic function with constant gradient length
vanish wherever the Ricci tensor is nonnegative in the gradient direction. More locally, the
covariant derivative of the gradient vanishes at a point where the Laplacian of the squared
gradient length is nonpositive, the derivative of the Laplacian in the gradient direction is
nonnegative, and the Ricci tensor is nonnegative in the gradient direction.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace ContMDiff

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {f : M → ℝ}

/-- The Bochner formula forces the covariant derivative of the gradient to vanish when its three
terms have the indicated signs. The curvature condition concerns only the gradient direction. -/
theorem leviCivitaConnection_mgradient_eq_zero_of_laplaceBeltrami_norm_sq_mgradient_nonpos
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M)
    (hn : laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x ≤ 0)
    (hl : 0 ≤ mvfderiv I (laplaceBeltrami I f) x (mgradient I f x))
    (hr : 0 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
      (mgradient I f x) (mgradient I f x)) :
    CovariantDerivative.leviCivitaConnection I M (mgradient I f) x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : (∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2) ≤ 0 := by
    rw [laplaceBeltrami_norm_sq_mgradient hf x b] at hn
    linarith
  let A := CovariantDerivative.leviCivitaConnection I M (mgradient I f) x
  apply A.hilbertSchmidtInner_self_eq_zero_iff.mp
  refine le_antisymm ?_ A.hilbertSchmidtInner_self_nonneg
  rw [A.hilbertSchmidtInner_eq_sum_sum_inner_mul_inner A b b]
  simpa only [I.hessian_eq_inner_leviCivitaConnection_mgradient, sq, A] using hsum

/-- A smooth function that is harmonic and has constant gradient length near a point has
vanishing Hessian there if the Ricci tensor is nonnegative in its gradient direction. -/
theorem hessian_eq_zero_of_eventually_laplaceBeltrami_eq_zero_of_eventually_norm_mgradient_eq_const
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (hh : laplaceBeltrami I f =ᶠ[nhds x] 0) {c : ℝ}
    (hc : (fun y ↦ ‖mgradient I f y‖) =ᶠ[nhds x] fun _ ↦ c)
    (hr : 0 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x
      (mgradient I f x) (mgradient I f x)) (v w : TangentSpace I x) : hessian I f x v w = 0 := by
  have hnorm : (fun y ↦ ‖mgradient I f y‖ ^ 2) =ᶠ[nhds x] fun _ ↦ c ^ 2 :=
    hc.mono fun _ hy ↦ congrArg (· ^ 2) hy
  have hn : laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x = 0 :=
    (laplaceBeltrami_congr_of_eventuallyEq I contMDiffAt_const hnorm.symm).symm.trans
      (laplaceBeltrami_const I _ x)
  have hparallel :=
    hf.leviCivitaConnection_mgradient_eq_zero_of_laplaceBeltrami_norm_sq_mgradient_nonpos x
      hn.le (by rw [hh.mvfderiv_eq]; simp) hr
  rw [I.hessian_eq_inner_leviCivitaConnection_mgradient, hparallel]
  simp

end ContMDiff
