/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
public import TauCeti.Geometry.Manifold.Riemannian.LieDerivative
import TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Basic

/-!
# Differentiating metric pullbacks along flows

On the domain of a smooth flow, the derivative of a pulled-back metric pairing equals the
pullback of the metric Lie derivative. This is the first variation for the flow family,
whose variation field is the generating vector field pulled back along the flow. The same
calculation applies to a smooth family of maps with a prescribed variation field at a time.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

omit [T2Space M] in
/-- For a family whose variation field at a time is the pullback of `X` near `x`, the
time derivative of the fixed metric pairing is the pullback of the Lie derivative along `X`. -/
theorem hasDerivAt_inner_mfderiv_family_of_variationField
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {Φ : ℝ → M → M} {x : M} {t : ℝ}
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I 2 (Function.uncurry Φ) (t, x))
    (hfield : ∀ᶠ y in 𝓝 x, familyVariationField I Φ t y = X (Φ t y))
    (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ g.inner (Φ s x) (mfderiv I I (Φ s) x u) (mfderiv I I (Φ s) x v))
      (g.lieDerivative X (Φ t x) (mfderiv I I (Φ t) x u) (mfderiv I I (Φ t) x v)) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let cov := leviCivitaConnection I M
  have htor : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have hcov := (cov.alongMap_congr (Φ t) (familyVariationField I Φ t) hfield).trans
    (cov.alongMap_pullback (Φ t) (hΦ.curry_right.mdifferentiableAt (by norm_num))
      (X.contMDiff.mdifferentiableAt (by simp)))
  dsimp only [cov] at hcov
  have hd := hasDerivAt_inner_mfderiv_family (isMetricCompatible_leviCivitaConnection I)
    htor hΦ BoundarylessManifold.isInteriorPoint u v
  rw [lieDerivative_apply]
  simpa only [hcov, ContinuousLinearMap.comp_apply, inner_riemannianBundle] using hd

/-- On the domain of a smooth flow, the derivative of the pulled-back metric pairing is the
pullback of the metric Lie derivative. -/
theorem hasDerivAt_inner_mfderiv_flowOf
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} {t : ℝ} (ht : (t, x) ∈ flowDomain X) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ g.inner (flowOf X s x)
        (mfderiv I I (flowOf X s) x u) (mfderiv I I (flowOf X s) x v))
      (g.lieDerivative X (flowOf X t x)
        (mfderiv I I (flowOf X t) x u) (mfderiv I I (flowOf X t) x v)) t := by
  have hX := X.contMDiff.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hΦ : ContMDiffAt (𝓘(ℝ).prod I) I 2 (Function.uncurry (flowOf X)) (t, x) :=
    contMDiffAt_flowOf_comp (by norm_num) hX contMDiffAt_fst contMDiffAt_snd ht
  have hX₁ := hX.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hdom : ∀ᶠ y in 𝓝 x, (t, y) ∈ flowDomain X :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      ((isOpen_flowDomain hX₁).mem_nhds ht)
  have hfield : ∀ᶠ y in 𝓝 x, familyVariationField I (flowOf X) t y = X (flowOf X t y) :=
    hdom.mono fun y hy ↦ (familyVariationField_apply y).trans (curveVelocity_flowOf hX₁ hy)
  exact g.hasDerivAt_inner_mfderiv_family_of_variationField X hΦ hfield u v

end Bundle.ContMDiffRiemannianMetric
