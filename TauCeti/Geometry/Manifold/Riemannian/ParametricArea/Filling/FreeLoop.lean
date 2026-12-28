/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Short.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.RiemannianExpCone
import Mathlib.Topology.Path
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Radial

/-!
# Filling area of radial free-loop contractions

Restricting the exponential cone over a C¹ loop in its normal evaluation ball gives a
filling for each slice of the radial contraction. Its area is bounded by the original
loop length times the cone area coefficient.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

attribute [local instance] finrank_real_complex_fact'

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section

variable [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] {r A B : ℝ}

/-- The radial slice of a `C¹` loop in a normal ball has filling area bounded by the
original loop length times the coefficient from the exponential and logarithm bounds. -/
theorem fillingArea_radialGeodesicHomotopy_le_mul_pathELength {p : M}
    (hn : IsNormalDomain I M p (ball 0 r)) {γ : Circle → M}
    (hγ : ContMDiff (𝓡 1) I 1 γ) (hγU : ∀ z, γ z ∈ riemannianExp I M p '' ball 0 r)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hExp : ∀ v ∈ ball (0 : TangentSpace I p) r, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ A * ‖w‖)
    (hLog : ∀ q ∈ riemannianExp I M p '' ball 0 r, ∀ w : TangentSpace I q,
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (ball 0 r)) q w‖ ≤ B * ‖w‖)
    (t : unitInterval) :
    fillingArea I (fun z : Circle ↦ radialGeodesicHomotopy I M p (ball 0 r) (t, γ z)) ≤
      ENNReal.ofReal (A ^ 2 * B * r) *
        pathELength I (fun θ ↦ γ (Circle.exp θ)) (-Real.pi) Real.pi := by
  let f : C(sphere (0 : ℂ) 1, M) := ⟨γ, hγ.continuous⟩
  have hg : IsLipschitzFilling f (riemannianExpCone I p (ball 0 r) f) :=
    isLipschitzFilling_riemannianExpCone hn hγ hγU
  have hslice : (fun z : Circle ↦ radialGeodesicHomotopy I M p (ball 0 r) (t, γ z)) =
      (hg.radialPath t : Circle → M) := by
    funext z
    exact (radialGeodesicHomotopy_def p (ball 0 r) (t, γ z)).trans
      (((hg.radialPath_apply t z).trans
        (riemannianExpCone_smul_coe p (ball 0 r) f z t.property.1)).symm)
  exact (congrArg (fillingArea I) hslice).le.trans
    ((hg.fillingArea_radialPath_le t).trans
      (parametricAreaOn_riemannianExpCone_le_mul_pathELength (Metric.pos_of_mem_ball hn.zero_mem)
        hn hγ hγU hA hB hExp hLog))

end

variable [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] {r A B : ℝ}

/-- Each slice of the radial contraction of a regular loop in its normal evaluation ball
has filling area bounded by the original length times the cone area coefficient. -/
theorem fillingArea_radialFreeLoop_le_mul_pathELength
    (hN : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    (γ : freeLoopsInEvalBall (M := M) r) (hγ : ContMDiff (𝓡 1) I 1 (γ.val : Circle → M))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hExp : ∀ v ∈ ball (0 : TangentSpace I (γ.val 1)) r, ∀ w : TangentSpace I (γ.val 1),
      ‖mfderiv 𝓘(ℝ, TangentSpace I (γ.val 1)) I (riemannianExp I M (γ.val 1)) v w‖ ≤
        A * ‖w‖)
    (hLog : ∀ q ∈ riemannianExp I M (γ.val 1) '' ball 0 r, ∀ w : TangentSpace I q,
      ‖mfderiv I 𝓘(ℝ, TangentSpace I (γ.val 1))
        (riemannianLog I M (γ.val 1) (ball 0 r)) q w‖ ≤ B * ‖w‖)
    (t : unitInterval) :
    fillingArea I (radialFreeLoop hN (t, γ) : Circle → M) ≤
      ENNReal.ofReal (A ^ 2 * B * r) *
        pathELength I (fun θ ↦ γ.val (Circle.exp θ)) (-Real.pi) Real.pi := by
  let x := γ.val 1
  let D := ball (0 : TangentSpace I x) r
  have hmem (z : Circle) : γ.val z ∈ riemannianExp I M x '' D :=
    (hN x).mem_image_riemannianExp_ball subset_rfl (mem_freeLoopsInEvalBall.1 γ.property z)
  have hslice : (radialFreeLoop hN (t, γ) : Circle → M) =
      fun z ↦ radialGeodesicHomotopy I M x D (t, γ.val z) := by
    funext z
    exact (radialFreeLoop_apply hN t γ z).trans (radialGeodesicHomotopy_def x D (t, γ.val z)).symm
  rw [hslice]
  exact fillingArea_radialGeodesicHomotopy_le_mul_pathELength (hN x) hγ hmem hA hB hExp hLog t

end TauCeti.Manifold
