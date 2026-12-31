/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Product
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Euclidean.Volume
public import TauCeti.Geometry.RicciFlow.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Reduced volume with a flat factor

Taking the product with the standard static Euclidean metric preserves normalized reduced
volume when the other factor's scalar curvature is continuous on the backward slab.
In particular, a static line preserves reduced volume for the explicit Einstein rescaling
family throughout its positive-scale domain.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SecondCountableTopology M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T τ : ℝ} {p : M}

/-- A standard static Euclidean factor leaves normalized reduced volume unchanged when the
other factor's scalar curvature is continuous on the slab. Both volumes vanish at nonpositive
times and on slabs outside the allowed time set. -/
theorem reducedVolume_prodTangentSpace_euclidean
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (x : F)
    (hRg : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ)) :
    reducedVolume (I.prod 𝓘(ℝ, F))
        (fun t ↦ (g t).prodTangentSpace ((riemannianMetricVectorSpace F).ofLE le_top))
        S T (p, x) τ = reducedVolume I g S T p τ := by
  by_cases hτ : 0 < τ
  swap
  · simp only [reducedVolume_eq_zero_of_nonpos (le_of_not_gt hτ)]
  by_cases hslab : Icc (T - τ) T ⊆ S
  swap
  · simp only [reducedVolume_eq_zero_of_not_subset hslab]
  have hflat (y : F) :
      ((riemannianMetricVectorSpace F).ofLE (m := ∞) le_top).scalarCurvature y = 0 :=
    ContMDiffRiemannianMetric.scalarCurvature_riemannianMetricVectorSpace_ofLE le_top y
  have hcont : ContinuousOn
      (fun z : ℝ × F ↦ ((riemannianMetricVectorSpace F).ofLE (m := ∞) le_top).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ) := by
    simp only [hflat, continuousOn_const]
  let h := (riemannianMetricVectorSpace F).ofLE (m := ∞) le_top
  have hone := ReducedGeometry.reducedVolume_euclidean_eq_one x hτ hslab
  have hfin : (∫⁻ y : WithMetric h, EReal.exp (-reducedDistance 𝓘(ℝ, F)
      (fun _ ↦ h) S T x y.ofWithMetric τ) ∂riemannianVolume 𝓘(ℝ, F) (WithMetric h)) ≠ ⊤ := by
    rw [reducedVolume_def] at hone
    exact (ENNReal.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ hone)).2
  calc
    _ = reducedVolume I g S T p τ * reducedVolume 𝓘(ℝ, F) (fun _ ↦ h) S T x τ := by
      apply reducedVolume_prodTangentSpace_of_weight_mul_of_lintegral_mul
      · intro q y
        exact exp_neg_reducedDistance_prodTangentSpace
          (Or.inr (isSmoothMetricFamilyOn_const h _).isContinuousMetricFamilyOn) hRg hcont
      · dsimp only
        exact lintegral_prod_mul_of_ne_top_right
          (μ := riemannianVolume I (WithMetric (g (T - τ))))
          (f := fun q ↦ EReal.exp (-reducedDistance I g S T p q.ofWithMetric τ))
          (ReducedGeometry.measurable_exp_neg_reducedDistance_euclidean x).aemeasurable hfin
    _ = _ := by rw [hone, mul_one]

/-- Adding a static line to the explicit Einstein rescaling family preserves normalized reduced
volume. The initial metric can be arbitrary. Both volumes vanish outside the allowed slab. -/
theorem reducedVolume_einsteinFlow_cylinder [I.Boundaryless]
    {g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {c : ℝ} (x : ℝ) :
    reducedVolume (I.prod 𝓘(ℝ)) (fun t ↦ (g₀.einsteinFlow c t).cylinder)
        {t | 2 * c * t < 1} T (p, x) τ =
      reducedVolume I (g₀.einsteinFlow c) {t | 2 * c * t < 1} T p τ := by
  by_cases hslab : Icc (T - τ) T ⊆ {t | 2 * c * t < 1}
  · have hs : IsSmoothMetricFamilyOn (g₀.einsteinFlow c) (Icc (T - τ) T) :=
      (isSmoothMetricFamilyOn_const g₀ _).of_inner_eq_const_smul
        (by fun_prop) (fun t ht y ↦ g₀.einsteinFlow_inner (hslab ht) y)
    simp_rw [ContMDiffRiemannianMetric.cylinder_eq_prodTangentSpace]
    exact reducedVolume_prodTangentSpace_euclidean x (continuousOn_scalarCurvature_Icc _ hs)
  · simp only [reducedVolume_eq_zero_of_not_subset hslab]

end TauCeti.Manifold
