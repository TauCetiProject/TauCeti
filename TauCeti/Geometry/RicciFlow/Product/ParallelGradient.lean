/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Product.Factor
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Flow
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Ricci flow on the zero level of a persistent parallel gradient

A common complete unit parallel gradient determines a single smooth product
identification for the time slices. The induced metrics on the actual zero level
then satisfy the Ricci-flow equation.

## References

* Kleiner and Lott, [*Notes on Perelman's papers*](https://arxiv.org/abs/math/0605667),
  Proposition 41.13. Its product splitting motivates the passage to the lower-dimensional
  Ricci flow once a common complete unit parallel gradient is supplied.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {f : M → ℝ} [ChartedSpace K {x : M // f x = 0}] [IsManifold J ∞ {x : M // f x = 0}]

local notation "L" => ({x : M // f x = 0})
local notation "ι₀" => (Subtype.val : L → M)
local notation "gℝ" => (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := (TangentSpace 𝓘(ℝ) : ℝ → Type _)))

/-- A supplied complete unit parallel gradient common to the time slices gives one fixed
product identification and a Ricci flow on the actual zero level, with its induced metrics. -/
theorem exists_fixed_zeroLevel_factor_ricciFlow
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {s : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hg : IsRicciFlowOn g s)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hι : IsSmoothEmbedding J I ∞ ι₀)
    {X : ∀ x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hc : IsCompleteVectorField X)
    (hgrad : ∀ t ∈ s, letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g t).toRiemannianMetric⟩
      mgradient I f = X)
    (hu : ∀ t ∈ s, ∀ x, (g t).inner x (X x) (X x) = 1)
    (hz : ∀ t ∈ s, letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g t).toRiemannianMetric⟩
      letI := Bundle.instIsContMDiffRiemannianBundle (g t)
      ∀ x (v w : TangentSpace I x), hessian I f x v w = 0) :
    let gL := fun t ↦ (g t).pullback ι₀ (by simpa using hι.contMDiff)
      (hι.isImmersion.mfderiv_injective (by simp))
    ∃ e : (ℝ × L) ≃ₘ^∞⟮𝓘(ℝ).prod J, I⟯ M,
      (∀ z, f (e z) = z.1) ∧
      (∀ z : L, e (0, z) = ι₀ z) ∧
      (∀ t ∈ s, ∀ p (u v : TangentSpace (𝓘(ℝ).prod J) p),
        (g t).inner (e p) (mfderiv (𝓘(ℝ).prod J) I e p u)
            (mfderiv (𝓘(ℝ).prod J) I e p v) = ((gℝ).prodTangentSpace (gL t)).inner p u v) ∧
      IsRicciFlowOn gL s := by
  let gL := fun t ↦ (g t).pullback ι₀ (by simpa using hι.contMDiff)
    (hι.isImmersion.mfderiv_injective (by simp))
  let φ := globalFlow X (hX.of_le (by simp)) hc
  have hφ : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) :=
    contMDiff_globalFlow_uncurry hc le_top hX
  have hmove : ∀ a x, f (φ a x) = f x + a := by
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t₀).toRiemannianMetric⟩
    obtain rfl := hgrad t₀ ht₀
    exact apply_globalFlow_mgradient_eq_add _ hc (hu t₀ ht₀)
  let e := φ.zeroLevelProductDiffeomorph hφ hf hι hmove
  have hprod (t : ℝ) (ht : t ∈ s) (p : ℝ × L)
      (u v : TangentSpace (𝓘(ℝ).prod J) p) :
      (g t).inner (e p) (mfderiv (𝓘(ℝ).prod J) I e p u)
        (mfderiv (𝓘(ℝ).prod J) I e p v) = ((gℝ).prodTangentSpace (gL t)).inner p u v := by
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    let _ := Bundle.instIsContMDiffRiemannianBundle (g t)
    obtain rfl := hgrad t ht
    have hk := isKillingField_mgradient_of_hessian_apply_self_eq_zero hX
      (fun x u ↦ hz t ht x u u)
    have hL (z : L) (v w : TangentSpace J z) : (gL t).inner z v w =
        inner ℝ (mfderiv J I ι₀ z v) (mfderiv J I ι₀ z w) := by
      simp only [gL, ContMDiffRiemannianMetric.pullback_inner,
        ContMDiffRiemannianMetric.inner_riemannianBundle (g t)]
    rw [← ContMDiffRiemannianMetric.inner_riemannianBundle (g t)]
    exact inner_mfderiv_zeroLevelProductDiffeomorph hc hk (hu t ht) hf hι (gL t) hL p u v
  exact ⟨e, Flow.apply_zeroLevelProductDiffeomorph φ hφ hf hι hmove,
    Flow.zeroLevelProductDiffeomorph_apply_zero φ hφ hf hι hmove,
    hprod, hg.snd_of_fixedProduct e 0 hprod⟩

end TauCeti.Manifold
