/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.DeTurck.Tensor
public import TauCeti.Geometry.Manifold.Riemannian.LieDerivative.Pullback

/-!
# Pullback of the Ricci–DeTurck tensor

Pulling back both the metric and its geometric background transports the DeTurck field by the
inverse differential. The Ricci–DeTurck tensor then pulls back as a bilinear form. The
differential of the smooth map must be invertible everywhere.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle TauCeti VectorField
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

section Pointwise

variable [IsManifold I 2 M] [IsManifold J 2 N] {k kbar : ℕ∞ω}
  (g : ContMDiffRiemannianMetric J k F (TangentSpace J : N → Type _))
  (gbar : ContMDiffRiemannianMetric J kbar F (TangentSpace J : N → Type _))
  {f : M → N} (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
  (hk : k ≤ ∞) (hkbar : kbar ≤ ∞)

local notation "P[" h ", " hle "]" => ContMDiffRiemannianMetric.pullback h f
  (hf.of_le (add_le_add_left hle 1))
  (fun x ↦ ContinuousLinearMap.IsInvertible.injective (hinv x))

/-- The differential sends the DeTurck field of the two pullback metrics to the original
DeTurck field at the image point. -/
theorem mfderiv_deTurckVectorField_pullback_of_isInvertible
    (h1 : 1 ≤ k) (h1bar : 1 ≤ kbar) (x : M) :
    mfderiv I J f x (P[g, hk].deTurckVectorField P[gbar, hkbar] h1 h1bar x) =
      g.deTurckVectorField gbar h1 h1bar (f x) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨P[g, hk].toRiemannianMetric⟩
  let _ : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  have hIso := g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv hk
  obtain ⟨e, he⟩ := hIso.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [P[g, hk].deTurckVectorField_eq_sum_orthonormalBasis P[gbar, hkbar] h1 h1bar x b,
    g.deTurckVectorField_eq_sum_orthonormalBasis gbar h1 h1bar (f x) (b.map e), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.map_apply, he]
  exact g.mfderiv_leviCivitaConnection_difference_pullback_of_isInvertible
    gbar hf hinv hk hkbar h1 h1bar x (b i) (b i)

end Pointwise

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  (g gbar : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
  {f : M → N} (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible)

local notation "P[" h "]" => ContMDiffRiemannianMetric.pullback h f hf
  (fun x ↦ ContinuousLinearMap.IsInvertible.injective (hinv x))

/-- The whole DeTurck field of the two pullback metrics is the pulled back DeTurck field. -/
theorem coe_deTurckSection_pullback_of_isInvertible :
    ⇑(P[g].deTurckSection P[gbar]) = mpullback I J f (g.deTurckSection gbar) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨P[g].toRiemannianMetric⟩
  let _ : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  let hIso := g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv
  funext x
  exact ((hIso.mpullback_apply_eq_iff _ _).2 (by
    simp only [deTurckSection_apply,
      g.mfderiv_deTurckVectorField_pullback_of_isInvertible
        gbar hf hinv le_rfl le_rfl (by simp) (by simp)])).symm

variable [T2Space M] [T2Space N]

/-- Pulling back both metrics pulls back the Ricci–DeTurck tensor along the differential. -/
theorem ricciDeTurckTensor_pullback_of_isInvertible (x : M) (u v : TangentSpace I x) :
    (P[g].ricciDeTurckTensor P[gbar] x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) u v =
      (g.ricciDeTurckTensor gbar (f x) :
        TangentSpace J (f x) →L[ℝ] TangentSpace J (f x) →L[ℝ] ℝ)
        (mfderiv I J f x u) (mfderiv I J f x v) := by
  rw [ricciDeTurckTensor_apply, ricciDeTurckTensor_apply,
    g.lieDerivative_pullback_of_isInvertible hf hinv (g.deTurckSection gbar)
      (P[g].deTurckSection P[gbar]) (g.coe_deTurckSection_pullback_of_isInvertible gbar hf hinv),
    ricciTensor_def, ricciTensor_def,
    g.ricciTensor_pullback_of_isInvertible hf hinv]

end Bundle.ContMDiffRiemannianMetric
