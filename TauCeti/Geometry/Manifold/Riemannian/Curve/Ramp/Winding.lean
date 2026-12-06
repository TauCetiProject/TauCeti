/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.Length
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-!
# Winding bounds for product loops

For a loop in the Riemannian product of a round circle and a manifold, the circle
projection gives a lower bound on the length. In particular, degree-one core loops
in an annulus have length at least the fixed circumference of the circle factor.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 19.7.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold TauCeti TauCeti.RoundCircle

namespace TauCeti.Manifold

variable {M E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [RiemannianBundle (TangentSpace I : M → Type _)]

/-- A loop in the scaled product has length at least the circumference times the absolute
degree of its circle projection. -/
theorem ofReal_mul_abs_circleDegree_fst_le_pathELength {r : ℝ} (hr : 0 < r)
    (γ : C(Circle, Circle × M)) (hγ : ContMDiff (𝓡 1) ((𝓡 1).prod I) 1 γ) (a : ℝ) :
    letI : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
      ⟨(sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
    ENNReal.ofReal (2 * Real.pi * r *
      |(((ContinuousMap.fst (α := Circle) (β := M)).comp γ).circleDegree : ℝ)|) ≤
      pathELength ((𝓡 1).prod I) (γ ∘ Circle.exp) a (a + 2 * Real.pi) := by
  let : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
    ⟨(sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
  refine (ofReal_mul_abs_circleDegree_le_pathELength hr
    ((ContinuousMap.fst (α := Circle) (β := M)).comp γ) hγ.fst a).trans ?_
  have hθ := hγ.comp (contMDiff_circleExp (m := 1))
  simpa only [ENNReal.coe_one, one_mul, Function.comp_def,
    ContinuousMap.comp_apply, ContinuousMap.fst_apply] using
    (pathELength_comp_le_mul_of_norm_mfderiv_le (C := 1)
      (a := a) (b := a + 2 * Real.pi) (f := @Prod.fst Circle M)
      (J := 𝓡 1) (hθ.mdifferentiable one_ne_zero).mdifferentiableOn
      (fun _ _ ↦ contMDiff_fst.mdifferentiableAt one_ne_zero)
      (fun t _ ↦ by
        simp only [NNReal.coe_one, one_mul]
        simpa only [tangentSpaceProdEquiv_apply, mfderiv_fst_apply] using
          norm_tangentSpaceProdEquiv_fst_le ((γ ∘ Circle.exp) t) _))

/-- A product loop whose circle projection has degree one has length at least the
circumference of the circle factor. -/
theorem ofReal_circumference_le_pathELength_of_circleDegree_fst_eq_one {r : ℝ} (hr : 0 < r)
    (γ : C(Circle, Circle × M)) (hγ : ContMDiff (𝓡 1) ((𝓡 1).prod I) 1 γ)
    (hd : ((ContinuousMap.fst (α := Circle) (β := M)).comp γ).circleDegree = 1) (a : ℝ) :
    letI : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
      ⟨(sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
    ENNReal.ofReal (2 * Real.pi * r) ≤
      pathELength ((𝓡 1).prod I) (γ ∘ Circle.exp) a (a + 2 * Real.pi) := by
  have h := ofReal_mul_abs_circleDegree_fst_le_pathELength hr γ hγ a
  simpa only [hd, Int.cast_one, abs_one, mul_one] using h

end TauCeti.Manifold
