/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
public import TauCeti.Geometry.Manifold.Riemannian.LieDerivative
import TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Basic

/-!
# Differentiating metric pullbacks along families

When the variation field of a family agrees locally with a vector field evaluated along the
family, the time derivative of the fixed metric pairing is given by the metric Lie derivative.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- For a family whose variation field at a time agrees near `x` with `X` evaluated along the
family, the time derivative of the fixed metric pairing is the pullback of the Lie derivative
along `X`. -/
theorem hasDerivAt_inner_mfderiv_family_of_variationField
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {Φ : ℝ → M → M} {x : M} {t : ℝ}
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I 2 (Function.uncurry Φ) (t, x))
    (hfield : ∀ᶠ y in 𝓝 x, familyVariationField I Φ t y = X (Φ t y))
    (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ g.inner (Φ s x) (mfderiv I I (Φ s) x u) (mfderiv I I (Φ s) x v))
      (g.lieDerivative X (Φ t x) (mfderiv I I (Φ t) x u) (mfderiv I I (Φ t) x v)) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let cov := CovariantDerivative.leviCivitaConnection I M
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

end Bundle.ContMDiffRiemannianMetric
