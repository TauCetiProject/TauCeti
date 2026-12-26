/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Short.Basic
public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.FreeLoop
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Reparametrization

/-!
# Radial deformation in filling width

For a family of C¹ loops contained in their normal evaluation balls of radius `r`, a
restriction of the exponential cone fills each slice of the relative contraction.
If `ℓ` uniformly bounds the loop lengths and `A` and `B` are nonnegative real bounds for
the exponential and logarithm differentials, the width is at most `A² B r ℓ`
(formally `ENNReal.ofReal (A ^ 2 * B * r) * ℓ`).

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Metric
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] {r A B : ℝ}

/-- For a family of C¹ loops in their normal evaluation balls of radius `r`, every slice of
the relative radial contraction has filling width at most `A² B r ℓ`. Here `ℓ` uniformly
bounds the loop lengths, and `A` and `B` are nonnegative real bounds for the exponential and
logarithm differentials on the corresponding normal domains. The budget is
`ENNReal.ofReal (A ^ 2 * B * r) * ℓ` in `ℝ≥0∞`. -/
theorem familyFillingWidth_radialFreeLoopHomotopy_le
    {P : Type*} [TopologicalSpace P] (F : C(P, freeLoopsInEvalBall (M := M) r))
    (hN : ∀ x : M, IsNormalDomain I M x (ball 0 r)) (hr : 0 < r)
    (hs : ∀ p, ContMDiff (𝓡 1) I 1 ((F p).val : Circle → M)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hExp : ∀ p, let x := (F p).val 1
      ∀ v ∈ ball (0 : TangentSpace I x) r, ∀ w : TangentSpace I x,
        ‖mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) v w‖ ≤ A * ‖w‖)
    (hLog : ∀ p, let x := (F p).val 1
      ∀ q ∈ riemannianExp I M x '' ball 0 r, ∀ w : TangentSpace I q,
        ‖mfderiv I 𝓘(ℝ, TangentSpace I x) (riemannianLog I M x (ball 0 r)) q w‖ ≤ B * ‖w‖)
    {ℓ : ℝ≥0∞} (hℓ : ∀ p, pathELength I (fun θ ↦ (F p).val (Circle.exp θ))
      (-Real.pi) Real.pi ≤ ℓ) (t : unitInterval) :
    familyFillingWidth I
      ((ContinuousMap.inclusion (fun _ h ↦
        mem_contractibleLoops_of_mem_freeLoopsInEvalBall hN h)).comp
        (((radialFreeLoopHomotopy hN hr).toHomotopy.curry t).comp F)) ≤
      ENNReal.ofReal (A ^ 2 * B * r) * ℓ := by
  refine familyFillingWidth_le_iff.2 fun p ↦ ?_
  have hrad : ((ContinuousMap.inclusion (fun _ h ↦
      mem_contractibleLoops_of_mem_freeLoopsInEvalBall hN h))
      ((radialFreeLoopHomotopy hN hr).toHomotopy (t, F p))).val = radialFreeLoop hN (t, F p) := by
    simp only [ContinuousMap.inclusion, ContinuousMap.coe_mk,
      ContinuousMap.HomotopyWith.coe_toHomotopy, coe_radialFreeLoopHomotopy_apply]
  have hbound := (fillingArea_radialFreeLoop_le_mul_pathELength hN (F p) (hs p) hA hB
    (hExp p) (hLog p) t).trans (mul_le_mul_right (hℓ p) _)
  simp only [ContinuousMap.comp_apply, ContinuousMap.Homotopy.curry_apply, hrad]
  simpa using hbound

end TauCeti.Manifold
