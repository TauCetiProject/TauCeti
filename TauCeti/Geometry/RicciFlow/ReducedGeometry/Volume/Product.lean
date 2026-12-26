/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Product
import TauCeti.Geometry.Manifold.Riemannian.Prod.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Prod

/-!
# Reduced volume on products

When the reduced-volume weight separates into the weights of the factors, the
canonical product isometry and Tonelli's theorem give the product of the two
normalized reduced volumes. The power of the dimensional normalization splits
because model-space dimensions add.
On a valid slab, continuity and lower bounds on the scalar fields together
with continuity of the first metric family imply the weight identity.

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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  [SecondCountableTopology N]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {h : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {S : Set ℝ} {T τ : ℝ} {p : M} {x : N}

/-- If the reduced-volume weight splits pointwise, the normalized reduced volume of the product
is the product of the normalized reduced volumes of the factors. Each factor weight only needs
to be almost everywhere measurable for the corresponding earlier metric. -/
theorem reducedVolume_prodTangentSpace_of_weight_mul
    (hg : AEMeasurable (fun q : WithMetric (g (T - τ)) ↦
      EReal.exp (-reducedDistance I g S T p q.ofWithMetric τ))
      (riemannianVolume I (WithMetric (g (T - τ)))))
    (hh : AEMeasurable (fun y : WithMetric (h (T - τ)) ↦
      EReal.exp (-reducedDistance J h S T x y.ofWithMetric τ))
      (riemannianVolume J (WithMetric (h (T - τ)))))
    (hmul : ∀ q y,
      EReal.exp (-reducedDistance (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t))
        S T (p, x) (q, y) τ) =
        EReal.exp (-reducedDistance I g S T p q τ) *
          EReal.exp (-reducedDistance J h S T x y τ)) :
    reducedVolume (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) S T (p, x) τ =
      reducedVolume I g S T p τ * reducedVolume J h S T x τ := by
  by_cases hτ : 0 < τ
  swap
  · simp only [reducedVolume_eq_zero_of_nonpos (le_of_not_gt hτ), mul_zero]
  let g₁ := g (T - τ)
  let g₂ := h (T - τ)
  let e := WithMetric.prodTangentSpaceIsometry g₁ g₂
  let f (q : WithMetric g₁) := EReal.exp (-reducedDistance I g S T p q.ofWithMetric τ)
  let k (y : WithMetric g₂) := EReal.exp (-reducedDistance J h S T x y.ofWithMetric τ)
  have hmass : (∫⁻ z : WithMetric (g₁.prodTangentSpace g₂), f (e z).1 * k (e z).2
      ∂riemannianVolume (I.prod J) (WithMetric (g₁.prodTangentSpace g₂))) =
      (∫⁻ q, f q ∂riemannianVolume I (WithMetric g₁)) *
        (∫⁻ y, k y ∂riemannianVolume J (WithMetric g₂)) := by
    rw [e.measurePreserving_riemannianVolume.lintegral_comp_emb
      e.toDiffeomorph.toHomeomorph.measurableEmbedding (fun z ↦ f z.1 * k z.2),
      riemannianVolume_prod, lintegral_prod_mul hg hh]
  have hweight (z : WithMetric (g₁.prodTangentSpace g₂)) :
      EReal.exp (-reducedDistance (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t))
        S T (p, x) z.ofWithMetric τ) = f (e z).1 * k (e z).2 := by
    simpa only [e, f, k, WithMetric.prodTangentSpaceIsometry_apply,
      WithMetric.ofWithMetric_toWithMetric] using hmul z.ofWithMetric.1 z.ofWithMetric.2
  have hdim : -(Module.finrank ℝ (E × F) : ℝ) / 2 =
      -(Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ F : ℝ) / 2 := by
    rw [Module.finrank_prod, Nat.cast_add, neg_add, add_div]
  simp only [reducedVolume_def]
  rw [lintegral_congr hweight, hmass, hdim, Real.rpow_add (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  ac_rfl

/-- Normalized reduced volume is multiplicative when the first metric family and both scalar
curvatures are continuous on the slab, both scalar curvatures are bounded below there, and
both reduced-volume weights are almost everywhere measurable. At nonpositive times and on
slabs outside the allowed time set, all three reduced volumes vanish. -/
theorem reducedVolume_prodTangentSpace {R₁ R₂ : ℝ}
    (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hRg : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ))
    (hRh : ContinuousOn (fun z : ℝ × N ↦ (h z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ))
    (hg₀ : ∀ t ∈ Icc (T - τ) T, ∀ z, R₁ ≤ (g t).scalarCurvature z)
    (hh₀ : ∀ t ∈ Icc (T - τ) T, ∀ z, R₂ ≤ (h t).scalarCurvature z)
    (hm₁ : AEMeasurable (fun q : WithMetric (g (T - τ)) ↦
      EReal.exp (-reducedDistance I g S T p q.ofWithMetric τ))
      (riemannianVolume I (WithMetric (g (T - τ)))))
    (hm₂ : AEMeasurable (fun y : WithMetric (h (T - τ)) ↦
      EReal.exp (-reducedDistance J h S T x y.ofWithMetric τ))
      (riemannianVolume J (WithMetric (h (T - τ))))) :
    reducedVolume (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) S T (p, x) τ =
      reducedVolume I g S T p τ * reducedVolume J h S T x τ := by
  apply reducedVolume_prodTangentSpace_of_weight_mul hm₁ hm₂
  intro q y
  rw [reducedDistance_prodTangentSpace hg hRg hRh hg₀ hh₀,
    EReal.neg_add (Or.inl (reducedDistance_ne_bot_of_scalar_lower_bound hg₀))
      (Or.inr (reducedDistance_ne_bot_of_scalar_lower_bound hh₀)),
    sub_eq_add_neg, EReal.exp_add]

end TauCeti.Manifold
