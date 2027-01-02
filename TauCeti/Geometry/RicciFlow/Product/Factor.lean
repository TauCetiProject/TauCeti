/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.RicciFlow.Einstein
import TauCeti.Geometry.RicciFlow.Product.Basic
import TauCeti.Geometry.RicciFlow.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Family
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Ricci flow on a fixed product factor

A product of two Ricci flows satisfies the Ricci flow equation at a time. In the other
direction, a product Ricci flow induces Ricci flow on its factors, also after a fixed
smooth identification with a product.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle ContMDiffRiemannianMetric Manifold Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {g₁ : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {g₂ : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {s : Set ℝ}

/-- If both factors satisfy the Ricci flow equation at `t`, so does their product. -/
theorem IsRicciFlowAt.prodTangentSpace {t : ℝ} (h₁ : IsRicciFlowAt g₁ t)
    (h₂ : IsRicciFlowAt g₂ t) :
    IsRicciFlowAt (fun s ↦ (g₁ s).prodTangentSpace (g₂ s)) t := by
  apply (isRicciFlowAt_iff _).mpr
  intro q u v
  rw [ContMDiffRiemannianMetric.ricciTensor_def, ← hasDerivWithinAt_univ]
  apply ContMDiffRiemannianMetric.hasDerivWithinAt_inner_prodTangentSpace_of_ricciFlow g₁ g₂ q u v
  · simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
      (h₁.hasDerivAt q.1 (Manifold.tangentSpaceProdEquiv q u).1
        (Manifold.tangentSpaceProdEquiv q v).1).hasDerivWithinAt (s := univ)
  · simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
      (h₂.hasDerivAt q.2 (Manifold.tangentSpaceProdEquiv q u).2
        (Manifold.tangentSpaceProdEquiv q v).2).hasDerivWithinAt (s := univ)

/-- A fixed first factor of dimension at most one preserves the Ricci flow equation. -/
theorem IsRicciFlowAt.const_prodTangentSpace_of_finrank_le_one
    {t : ℝ} (h : IsRicciFlowAt g₂ t)
    (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hE : Module.finrank ℝ E ≤ 1) :
    IsRicciFlowAt (fun s ↦ g₀.prodTangentSpace (g₂ s)) t := by
  have h₀ : IsRicciFlowAt (fun _ ↦ g₀) t := by
    apply (isRicciFlowAt_iff _).mpr
    intro q u v
    rw [ContMDiffRiemannianMetric.ricciTensor_def, ← hasDerivWithinAt_univ]
    exact hasDerivWithinAt_const_inner_neg_two_mul_ricciTensor_of_finrank_le_one hE u v
  exact h₀.prodTangentSpace h

/-- The metric family of the second factor of a product Ricci flow is a Ricci flow. -/
theorem IsRicciFlowOn.snd_of_prod
    (hg : IsRicciFlowOn (fun t ↦ (g₁ t).prodTangentSpace (g₂ t)) s) (a : M) :
    IsRicciFlowOn g₂ s := by
  let i : N → M × N := fun y ↦ (a, id y)
  have hi : ContMDiff J (I.prod J) (∞ + 1) i := contMDiff_const.prodMk contMDiff_id
  have hd (x : N) (v : TangentSpace J x) :
      Manifold.tangentSpaceProdEquiv (i x) (mfderiv J (I.prod J) i x v) = (0, v) := by
    simp only [i]
    rw [mfderiv_prodMk (f := fun _ : N ↦ a) (g := id) mdifferentiableAt_const mdifferentiableAt_id,
      mfderiv_const, mfderiv_id]
    exact Manifold.tangentSpaceProdEquiv_apply (I := I) (J := J) (a, id x) _
  have hinj (x : N) : Function.Injective (mfderiv J (I.prod J) i x) := by
    intro v w heq
    exact congrArg Prod.snd ((hd x v).symm.trans ((congrArg _ heq).trans (hd x w)))
  refine ⟨(hg.isSmoothMetricFamilyOn.pullback hi hinj).congr ?_, ?_⟩
  · intro t _
    ext x v w
    simp only [ContMDiffRiemannianMetric.pullback_inner,
      ContMDiffRiemannianMetric.prodTangentSpace_inner, hd]
    simp [i]
  · intro t ht y u v
    have hp := (hasDerivWithinAt_inner_prodTangentSpace_neg_two_mul_ricciTensor_iff
      g₁ g₂ (s := s) (t := t) (a, y)).mp fun w z ↦ by
        simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
          hg.hasDerivWithinAt t ht (a, y) w z
    simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using hp.2 u v

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {L : Type*} [TopologicalSpace L] {K' : ModelWithCorners ℝ G L}
  {P : Type*} [TopologicalSpace P] [ChartedSpace L P] [T2Space P] [IsManifold K' ∞ P]
  {g : ℝ → ContMDiffRiemannianMetric K' ∞ G (TangentSpace K' : P → Type _)}

/-- If one fixed diffeomorphism identifies each slice of a Ricci flow with a product,
then the second-factor metrics satisfy the Ricci-flow equation. -/
theorem IsRicciFlowOn.snd_of_fixedProduct (hg : IsRicciFlowOn g s)
    (e : (M × N) ≃ₘ^∞⟮I.prod J, K'⟯ P) (a : M)
    (he : ∀ t ∈ s, ∀ p (u v : TangentSpace (I.prod J) p),
      (g t).inner (e p) (mfderiv (I.prod J) K' e p u) (mfderiv (I.prod J) K' e p v) =
        ((g₁ t).prodTangentSpace (g₂ t)).inner p u v) :
    IsRicciFlowOn g₂ s := by
  have hs : ContMDiff (I.prod J) K' (∞ + 1) e := by simpa using e.contMDiff
  have hi (p : M × N) : (mfderiv (I.prod J) K' e p).IsInvertible :=
    (e.isLocalDiffeomorph p).isInvertible_mfderiv (by simp)
  apply (hg.pullback hs hi |>.congr (r' := fun t ↦ (g₁ t).prodTangentSpace (g₂ t)) ?_).snd_of_prod a
  intro t ht
  ext p u v
  simpa only [ContMDiffRiemannianMetric.pullback_inner] using (he t ht p u v).symm

end TauCeti
