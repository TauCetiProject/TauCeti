/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Product
import TauCeti.Geometry.Manifold.Riemannian.Prod.Volume
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Prod.Basic

/-!
# Reduced volume on products

When the reduced-volume weight separates and the factor weights are almost everywhere
measurable, the product isometry and Tonelli's theorem give multiplicativity of normalized
reduced volume. The same conclusion follows if the integral factorization is given directly.
The dimensional normalization splits because model-space dimensions add.
On a valid slab, continuity of both scalar fields and of either metric family
implies the weight identity.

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

/-- Pointwise and integral factorization of the weights imply factorization of normalized
reduced volume. The integral identity is taken on the product of the earlier factor volumes. -/
theorem reducedVolume_prodTangentSpace_of_weight_mul_of_lintegral_mul
    (hmul : ∀ q y,
      EReal.exp (-reducedDistance (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t))
        S T (p, x) (q, y) τ) =
        EReal.exp (-reducedDistance I g S T p q τ) *
          EReal.exp (-reducedDistance J h S T x y τ))
    (hmass :
      let μ := riemannianVolume I (WithMetric (g (T - τ)))
      let ν := riemannianVolume J (WithMetric (h (T - τ)))
      let f := fun q : WithMetric (g (T - τ)) ↦
        EReal.exp (-reducedDistance I g S T p q.ofWithMetric τ)
      let k := fun y : WithMetric (h (T - τ)) ↦
        EReal.exp (-reducedDistance J h S T x y.ofWithMetric τ)
      (∫⁻ z, f z.1 * k z.2 ∂μ.prod ν) = (∫⁻ q, f q ∂μ) * ∫⁻ y, k y ∂ν) :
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
  have hnorm : (∫⁻ z : WithMetric (g₁.prodTangentSpace g₂), f (e z).1 * k (e z).2
      ∂riemannianVolume (I.prod J) (WithMetric (g₁.prodTangentSpace g₂))) =
      (∫⁻ q, f q ∂riemannianVolume I (WithMetric g₁)) *
        (∫⁻ y, k y ∂riemannianVolume J (WithMetric g₂)) := by
    rw [e.measurePreserving_riemannianVolume.lintegral_comp_emb
      e.toDiffeomorph.toHomeomorph.measurableEmbedding (fun z ↦ f z.1 * k z.2),
      riemannianVolume_prod, hmass]
  have hweight (z : WithMetric (g₁.prodTangentSpace g₂)) :
      EReal.exp (-reducedDistance (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t))
        S T (p, x) z.ofWithMetric τ) = f (e z).1 * k (e z).2 := by
    simpa only [e, f, k, WithMetric.prodTangentSpaceIsometry_apply,
      WithMetric.ofWithMetric_toWithMetric] using hmul z.ofWithMetric.1 z.ofWithMetric.2
  have hdim : -(Module.finrank ℝ (E × F) : ℝ) / 2 =
      -(Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ F : ℝ) / 2 := by
    rw [Module.finrank_prod, Nat.cast_add, neg_add, add_div]
  simp only [reducedVolume_def]
  rw [lintegral_congr hweight, hnorm, hdim, Real.rpow_add (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  ac_rfl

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
      reducedVolume I g S T p τ * reducedVolume J h S T x τ :=
  reducedVolume_prodTangentSpace_of_weight_mul_of_lintegral_mul hmul (lintegral_prod_mul hg hh)

omit [SecondCountableTopology M] [SecondCountableTopology N] in
/-- If every product competitor projects to admissible factor competitors, the reduced-volume
weight of the product is the product of the factor weights. If one factor
has no admissible path and the other's actions are unbounded below, the product still has no
admissible path and its weight is zero. -/
theorem exp_neg_reducedDistance_prodTangentSpace_of_admissible_projections {q : M} {y : N}
    (hproj : 0 < τ → ∀ α, IsReducedActionPath (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) T
      (Real.sqrt τ) (p, x) (q, y) α →
      IsReducedActionPath I g T (Real.sqrt τ) p q (Prod.fst ∘ α) ∧
        IsReducedActionPath J h T (Real.sqrt τ) x y (Prod.snd ∘ α)) :
    EReal.exp (-reducedDistance (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t))
      S T (p, x) (q, y) τ) =
      EReal.exp (-reducedDistance I g S T p q τ) *
        EReal.exp (-reducedDistance J h S T x y τ) := by
  by_cases hs : 0 < τ ∧ Icc (T - τ) T ⊆ S
  swap
  · simp only [reducedDistance_eq_top_of_invalid_slab hs, EReal.neg_top, EReal.exp_bot, zero_mul]
  obtain ⟨hτ, hslab⟩ := hs
  have htop (hn : reducedDistance I g S T p q τ = ⊤ ∨ reducedDistance J h S T x y τ = ⊤) :
      reducedDistance (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t))
        S T (p, x) (q, y) τ = ⊤ := by
    refine top_unique ((le_reducedDistance_iff hτ hslab).2 ?_)
    intro α hα
    obtain ⟨hβ, hγ⟩ := hproj hτ α hα
    exact False.elim (hn.elim
      (fun ht ↦ (EReal.coe_lt_top _).not_ge (ht ▸ hβ.reducedDistance_le hτ hslab))
      (fun ht ↦ (EReal.coe_lt_top _).not_ge (ht ▸ hγ.reducedDistance_le hτ hslab)))
  by_cases hl : reducedDistance I g S T p q τ = ⊤
  · rw [htop (Or.inl hl), hl, EReal.neg_top, EReal.exp_bot, zero_mul]
  by_cases hr : reducedDistance J h S T x y τ = ⊤
  · rw [htop (Or.inr hr), hr, EReal.neg_top, EReal.exp_bot, mul_zero]
  rw [reducedDistance_prodTangentSpace_of_admissible_projections hproj
    (fun ht ↦ (hl ht).elim) (fun ht ↦ (hr ht).elim),
    EReal.neg_add (Or.inr hr) (Or.inl hl), sub_eq_add_neg, EReal.exp_add]

omit [SecondCountableTopology M] [SecondCountableTopology N] in
/-- When both scalar curvatures and either metric family are continuous on the backward slab,
the reduced-volume weight of the product is the product of the factor weights. -/
theorem exp_neg_reducedDistance_prodTangentSpace {q : M} {y : N}
    (hcMetric : IsContinuousMetricFamilyOn g (Icc (T - τ) T) ∨
      IsContinuousMetricFamilyOn h (Icc (T - τ) T))
    (hRg : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ))
    (hRh : ContinuousOn (fun z : ℝ × N ↦ (h z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ)) :
    EReal.exp (-reducedDistance (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t))
      S T (p, x) (q, y) τ) =
      EReal.exp (-reducedDistance I g S T p q τ) *
        EReal.exp (-reducedDistance J h S T x y τ) := by
  apply exp_neg_reducedDistance_prodTangentSpace_of_admissible_projections
  intro hτ α hα
  have ha := Real.sq_sqrt hτ.le
  exact hα.fst_and_snd_of_continuousOn (by rwa [ha]) (by rwa [ha]) (by rwa [ha])

/-- Normalized reduced volume is multiplicative when either metric family and both scalar
curvatures are continuous on the slab and both weights are almost everywhere measurable.
At nonpositive times and on slabs outside the allowed time set, all three volumes vanish. -/
theorem reducedVolume_prodTangentSpace
    (hcMetric : IsContinuousMetricFamilyOn g (Icc (T - τ) T) ∨
      IsContinuousMetricFamilyOn h (Icc (T - τ) T))
    (hRg : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ))
    (hRh : ContinuousOn (fun z : ℝ × N ↦ (h z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ))
    (hm₁ : AEMeasurable (fun q : WithMetric (g (T - τ)) ↦
      EReal.exp (-reducedDistance I g S T p q.ofWithMetric τ))
      (riemannianVolume I (WithMetric (g (T - τ)))))
    (hm₂ : AEMeasurable (fun y : WithMetric (h (T - τ)) ↦
      EReal.exp (-reducedDistance J h S T x y.ofWithMetric τ))
      (riemannianVolume J (WithMetric (h (T - τ))))) :
    reducedVolume (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) S T (p, x) τ =
      reducedVolume I g S T p τ * reducedVolume J h S T x τ :=
  reducedVolume_prodTangentSpace_of_weight_mul hm₁ hm₂
    (fun _ _ ↦ exp_neg_reducedDistance_prodTangentSpace hcMetric hRg hRh)

end TauCeti.Manifold
