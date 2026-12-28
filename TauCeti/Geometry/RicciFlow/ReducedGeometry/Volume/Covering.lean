/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Covering
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Pullback
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Reduced volume across a finite quotient covering

The weight of a quotient endpoint is determined by the infimum of reduced distances from a
chosen initial lift to the endpoint fiber. Integrating this weight on the pullback metric
multiplies the quotient reduced volume by the degree. The weight using a single endpoint lift
gives a lower bound for this integral.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace IsQuotientCoveringMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [LindelofSpace N] {G : Type*} [Group G] [Finite G] [MulAction G M] {f : M → N}
  {g : ℝ → ContMDiffRiemannianMetric J ∞ F (fun x : N ↦ TangentSpace J x)}
  {S : Set ℝ} {T τ : ℝ} {p : M}

open TauCeti.Manifold

/-- Multiplying the quotient reduced volume by the covering degree gives the normalized
integral upstairs of the weight determined by the infimum over each endpoint fiber. -/
theorem card_mul_reducedVolume_eq_lintegral_pullback (hc : IsQuotientCoveringMap f G)
    (hf : IsLocalDiffeomorph I J ((∞ : ℕ∞ω) + 1) f) :
    let g' := fun t ↦ (g t).pullback f hf.contMDiff
      (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).injective)
    (Nat.card G : ℝ≥0∞) * reducedVolume J g S T (f p) τ =
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x : WithMetric (g' (T - τ)),
          EReal.exp (-(⨅ y : f ⁻¹' {f x.ofWithMetric}, reducedDistance I g' S T p y.val τ))
          ∂riemannianVolume I (WithMetric (g' (T - τ))) := by
  dsimp only
  have hvol := hc.lintegral_withMetric_pullback hf (g (T - τ))
    (fun y ↦ EReal.exp (-reducedDistance J g S T (f p) y τ))
  rw [reducedVolume_def, (hf p).finrank_eq (by simp), mul_left_comm, ← hvol]
  congr 1
  apply lintegral_congr
  intro x
  rw [hc.isCoveringMap.reducedDistance_eq_iInf hf]

/-- The reduced volume of the pullback family from one initial lift is bounded by the covering
degree times the reduced volume downstairs. -/
theorem reducedVolume_pullback_le_card_mul (hc : IsQuotientCoveringMap f G)
    (hf : IsLocalDiffeomorph I J ((∞ : ℕ∞ω) + 1) f) :
    let g' := fun t ↦ (g t).pullback f hf.contMDiff
      (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).injective)
    reducedVolume I g' S T p τ ≤ (Nat.card G : ℝ≥0∞) * reducedVolume J g S T (f p) τ := by
  dsimp only
  rw [hc.card_mul_reducedVolume_eq_lintegral_pullback hf]
  apply reducedVolume_le_of_le_reducedDistance
  intro x
  exact iInf_le _ (⟨x.ofWithMetric, rfl⟩ : f ⁻¹' {f x.ofWithMetric})

end IsQuotientCoveringMap
