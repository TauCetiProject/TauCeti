/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# Parametric area under postcomposition

An upper bound on the norm of the differential of the outer map controls its
effect on the Jacobian and the area of a parametrization.
-/

public section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped ENNReal Manifold NNReal Topology

namespace TauCeti

variable {F E E' H H' M N : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- An operator-norm bound for the differential of the outer map bounds the
Jacobian of the composite by the corresponding power of that bound. -/
theorem riemannianJacobian_postcomp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {g : M → N} {x : F}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f x) (hg : MDifferentiableAt I J g (f x))
    {C : ℝ≥0} (hC : ‖mfderiv I J g (f x)‖ ≤ (C : ℝ)) :
    riemannianJacobian (I := J) b.toBasis (g ∘ f) x ≤
      (C : ℝ) ^ Module.finrank ℝ F * riemannianJacobian (I := I) b.toBasis f x := by
  rw [riemannianJacobian_eq_normDet, riemannianJacobian_eq_normDet, mfderiv_comp x hg hf]
  exact LinearMap.normDet_comp_le_of_norm_le _ _ hC

variable [MeasurableSpace F] [BorelSpace F]

/-- Postcomposition increases parametric area by at most the operator-norm bound
raised to the dimension of the domain. It suffices to have the differential
estimate almost everywhere on the carrier. -/
theorem parametricAreaOn_postcomp_le {f : F → M} {g : M → N} {s : Set F} {C : ℝ≥0}
    (h : ∀ᵐ x ∂volume.restrict s, MDifferentiableAt 𝓘(ℝ, F) I f x ∧
      MDifferentiableAt I J g (f x) ∧ ‖mfderiv I J g (f x)‖ ≤ (C : ℝ)) :
    parametricAreaOn J (g ∘ f) s ≤
      (C : ℝ≥0∞) ^ Module.finrank ℝ F * parametricAreaOn I f s := by
  let b := stdOrthonormalBasis ℝ F
  have hpow : ENNReal.ofReal ((C : ℝ) ^ Module.finrank ℝ F) =
      (C : ℝ≥0∞) ^ Module.finrank ℝ F := by
    rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [parametricAreaOn_eq_lintegral b, parametricAreaOn_eq_lintegral b, ← hpow,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg C) _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [riemannianJacobian_eq_normDet] using
    (riemannianJacobian_postcomp_le b hx.1 hx.2.1 hx.2.2)

end TauCeti
