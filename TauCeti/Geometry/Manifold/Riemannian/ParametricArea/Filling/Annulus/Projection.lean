/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Annulus.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Distance
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Area contraction for projected annuli

Projection to the second factor of a Riemannian product sends a Lipschitz annulus to a Lipschitz
annulus between the projected traces without increasing its parametric area. The comparison of
projected disk fillings follows by gluing and taking the infimum of the areas of the original
annuli. The factor is one for every metric on the first factor, including circles of any positive
circumference.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.6–19.7.
* [LeanEval annulus projection](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Comparison/AreaComparison/Projection/Complete.lean).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ENNReal Manifold NNReal TauCeti

namespace TauCeti

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {V E E' H H' M N : Type*}
  [NormedAddCommGroup V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [PseudoEMetricSpace M] [ChartedSpace H M]
  [PseudoEMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J N]

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace J x)]

section MetricTransport

variable [NormedSpace ℝ V]

/-- On a Riemannian product, the intrinsic and maximum distances yield the same Lipschitz
annulus competitors, with identical parameters and traces. -/
theorem isLipschitzAnnulus_ofRiemannianMetric_iff {γ₀ γ₁ : sphere (0 : V) 1 → M × N}
    {r : ℝ} {a : V → M × N} :
    @IsLipschitzAnnulus _ _ _ (.ofRiemannianMetric (I.prod J) (M × N)) _ γ₀ γ₁ r a ↔
      IsLipschitzAnnulus γ₀ γ₁ r a := by
  have hdist (x y : M × N) :
      @edist _ (PseudoEMetricSpace.ofRiemannianMetric (I.prod J) (M × N)).toEDist x y =
        riemannianEDist (I.prod J) x y := by
    let : PseudoEMetricSpace (M × N) := .ofRiemannianMetric (I.prod J) _
    exact IsRiemannianManifold.out (I := I.prod J) x y
  constructor
  · rintro ⟨hr, hr₁, ⟨L, hL⟩, h₀, h₁⟩
    refine ⟨hr, hr₁, ⟨L, ?_⟩, h₀, h₁⟩
    intro x hx y hy
    have h := hL hx hy
    rw [hdist] at h
    exact (Manifold.edist_prod_le_riemannianEDist (I := I) (J := J) (a x) (a y)).trans h
  · rintro ⟨hr, hr₁, ⟨L, hL⟩, h₀, h₁⟩
    have h : @LipschitzOnWith _ _ _ (.ofRiemannianMetric (I.prod J) (M × N))
        (2 * L) a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
      intro x hx y hy
      rw [hdist, ENNReal.coe_mul, mul_assoc]
      exact (Manifold.riemannianEDist_prod_le_two_mul_edist (I := I) (J := J) (a x) (a y)).trans
        (mul_le_mul_of_nonneg_left (hL hx hy) zero_le)
    exact @IsLipschitzAnnulus.mk V (M × N) _ (.ofRiemannianMetric (I.prod J) (M × N)) _
      γ₀ γ₁ r a hr hr₁ ⟨2 * L, h⟩ h₀ h₁

end MetricTransport

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The same annular filling area results from measuring Lipschitz continuity in either the
intrinsic Riemannian product distance or the maximum of the factor distances. -/
theorem annularFillingArea_ofRiemannianMetric_eq (γ₀ γ₁ : sphere (0 : V) 1 → M × N) :
    @annularFillingArea _ _ _ (.ofRiemannianMetric (I.prod J) (M × N)) _ _ _ _ _
      (I.prod J) _ _ _ _ _ _ γ₀ γ₁ = annularFillingArea (I.prod J) γ₀ γ₁ := by
  simp only [annularFillingArea_def, isLipschitzAnnulus_ofRiemannianMetric_iff]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- Projection of a Lipschitz annulus in a Riemannian product cannot increase its area. -/
theorem IsLipschitzAnnulus.parametricAreaOn_snd_le {γ₀ γ₁ : sphere (0 : V) 1 → M × N}
    {r : ℝ} {a : V → M × N} (ha : IsLipschitzAnnulus γ₀ γ₁ r a) :
    parametricAreaOn J (Prod.snd ∘ a) {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} ≤
      parametricAreaOn (I.prod J) a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
  obtain ⟨L, hL⟩ := ha.exists_lipschitzOnWith
  exact TauCeti.parametricAreaOn_snd_le (by simpa only [sub_zero] using
    (volume : Measure V).addHaar_setOf_le_norm_sub_le_ae_eq_interior 0 r 1)
    (hL.mono interior_subset).locallyLipschitzOn

/-- The infimum over annuli contracts under projection, with projected traces. -/
theorem annularFillingArea_snd_le (γ₀ γ₁ : sphere (0 : V) 1 → M × N) :
    annularFillingArea J (Prod.snd ∘ γ₀) (Prod.snd ∘ γ₁) ≤
      annularFillingArea (I.prod J) γ₀ γ₁ := by
  refine le_annularFillingArea_iff.2 fun r a ha ↦ ?_
  exact ((ha.postcomp LipschitzWith.prod_snd.lipschitzOnWith).annularFillingArea_le (I := J)).trans
    (ha.parametricAreaOn_snd_le (I := I) (J := J))

/-- The filling area of the second projected loop is at most the filling area of the first
projected loop plus the annular filling area between the original loops in the product. -/
theorem fillingArea_snd_le_add_annularFillingArea (γ₀ γ₁ : sphere (0 : V) 1 → M × N) :
    fillingArea J (Prod.snd ∘ γ₁) ≤
      fillingArea J (Prod.snd ∘ γ₀) + annularFillingArea (I.prod J) γ₀ γ₁ :=
  (fillingArea_le_add_annularFillingArea (Prod.snd ∘ γ₀) (Prod.snd ∘ γ₁)).trans
    (add_le_add_right (annularFillingArea_snd_le (I := I) (J := J) γ₀ γ₁) _)

end TauCeti
