/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.Ramp.Graph
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Winding

/-!
# Winding bounds in the ramp metric

The ramp bundle agrees with the product of the round circle bundle and the given spatial
bundle. Winding bounds therefore apply to loops measured in the ramp metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 19.7.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Manifold
open scoped ContDiff ENNReal Manifold TauCeti TauCeti.RoundCircle

namespace TauCeti.Manifold

variable {M E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω} {r : ℝ}

/-- The circumference times the absolute circle degree bounds the length in the ramp metric. -/
theorem ofReal_mul_abs_circleDegree_fst_le_pathELength_circleRampBundle
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hr : 0 < r)
    (γ : C(Circle, Circle × M)) (hγ : ContMDiff (𝓡 1) ((𝓡 1).prod I) 1 γ) (a : ℝ) :
    letI := circleRampBundle g hr
    ENNReal.ofReal (2 * Real.pi * r *
      |(((ContinuousMap.fst (α := Circle) (β := M)).comp γ).circleDegree : ℝ)|) ≤
      pathELength ((𝓡 1).prod I) (γ ∘ Circle.exp) a (a + 2 * Real.pi) := by
  let : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
    ⟨(sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let length (bundle : RiemannianBundle (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _)) :=
    let _ := bundle
    pathELength ((𝓡 1).prod I) (γ ∘ Circle.exp) a (a + 2 * Real.pi)
  have hlength := congrArg length (circleRampBundle_eq_riemannianBundleProd g hr)
  exact (ofReal_mul_abs_circleDegree_fst_le_pathELength hr γ hγ a).trans_eq hlength.symm

/-- A loop whose circle projection has degree one has at least the circle's circumference
as its length in the ramp metric. -/
theorem ofReal_circumference_le_pathELength_circleRampBundle_of_circleDegree_fst_eq_one
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hr : 0 < r)
    (γ : C(Circle, Circle × M)) (hγ : ContMDiff (𝓡 1) ((𝓡 1).prod I) 1 γ)
    (hd : ((ContinuousMap.fst (α := Circle) (β := M)).comp γ).circleDegree = 1) (a : ℝ) :
    letI := circleRampBundle g hr
    ENNReal.ofReal (2 * Real.pi * r) ≤
      pathELength ((𝓡 1).prod I) (γ ∘ Circle.exp) a (a + 2 * Real.pi) := by
  simpa only [hd, Int.cast_one, abs_one, mul_one] using
    ofReal_mul_abs_circleDegree_fst_le_pathELength_circleRampBundle g hr γ hγ a

end TauCeti.Manifold
