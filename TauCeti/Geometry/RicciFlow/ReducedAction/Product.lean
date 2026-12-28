/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Reduced action on products

At a point where the product curve is differentiable, its square-time action density
splits into the densities of the projected curves. The action and interval integrability
results require differentiability almost everywhere between the endpoints.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {h : ℝ → ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)}
  {α : ℝ → M × N} {T s a b : ℝ}

/-- At a differentiable point, the reduced action density for the product metric
is the sum of the densities for the projected curves. -/
theorem regularizedReducedActionDensity_prodTangentSpace
    (hα : MDifferentiableAt 𝓘(ℝ) (I.prod J) α s) :
    regularizedReducedActionDensity (fun t ↦ (g t).prodTangentSpace (h t)) T α s =
      regularizedReducedActionDensity g T (Prod.fst ∘ α) s +
        regularizedReducedActionDensity h T (Prod.snd ∘ α) s := by
  simp only [regularizedReducedActionDensity_def, ContMDiffRiemannianMetric.prodTangentSpace_inner,
    ContMDiffRiemannianMetric.scalarCurvature_prodTangentSpace,
    tangentSpaceProdEquiv_curveVelocity hα, Function.comp_apply]
  ring

/-- On an open interval where the curve is differentiable, the product density agrees with
the sum of the projected densities. -/
theorem regularizedReducedActionDensity_prodTangentSpace_eqOn
    (hα : MDifferentiableOn 𝓘(ℝ) (I.prod J) α (uIoo a b)) :
    EqOn (regularizedReducedActionDensity (fun t ↦ (g t).prodTangentSpace (h t)) T α)
      (regularizedReducedActionDensity g T (Prod.fst ∘ α) +
        regularizedReducedActionDensity h T (Prod.snd ∘ α)) (uIoo a b) := by
  intro s hs
  exact regularizedReducedActionDensity_prodTangentSpace
    ((hα s hs).mdifferentiableAt (isOpen_Ioo.mem_nhds hs))

private theorem regularizedReducedActionDensity_prodTangentSpace_ae_eq
    (hα : ∀ᵐ s ∂volume.restrict (uIoo a b), MDifferentiableAt 𝓘(ℝ) (I.prod J) α s) :
    regularizedReducedActionDensity (fun t ↦ (g t).prodTangentSpace (h t)) T α =ᵐ[
      volume.restrict (uIoc a b)]
        regularizedReducedActionDensity g T (Prod.fst ∘ α) +
          regularizedReducedActionDensity h T (Prod.snd ∘ α) := by
  rw [uIoc, ← restrict_Ioo_eq_restrict_Ioc]
  exact hα.mono fun _ hs ↦ regularizedReducedActionDensity_prodTangentSpace hs

/-- The square-time action of a product curve differentiable almost everywhere is the sum
of its projected actions when the projected densities are interval integrable. -/
theorem regularizedReducedAction_prodTangentSpace
    (hα : ∀ᵐ s ∂volume.restrict (uIoo a b), MDifferentiableAt 𝓘(ℝ) (I.prod J) α s)
    (hg : IntervalIntegrable (regularizedReducedActionDensity g T (Prod.fst ∘ α)) volume a b)
    (hh : IntervalIntegrable (regularizedReducedActionDensity h T (Prod.snd ∘ α)) volume a b) :
    regularizedReducedAction (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) T α a b =
      regularizedReducedAction I g T (Prod.fst ∘ α) a b +
        regularizedReducedAction J h T (Prod.snd ∘ α) a b := by
  simp only [regularizedReducedAction_def]
  exact (intervalIntegral.integral_congr_ae_restrict
    (regularizedReducedActionDensity_prodTangentSpace_ae_eq hα)).trans
    (intervalIntegral.integral_add hg hh)

/-- For a product curve differentiable almost everywhere with integrable scalar
terms, the density is integrable exactly when both projected densities are integrable.
Almost everywhere measurability of either squared speed suffices in either orientation. -/
theorem intervalIntegrable_regularizedReducedActionDensity_prodTangentSpace_iff
    (hα : ∀ᵐ s ∂volume.restrict (uIoo a b), MDifferentiableAt 𝓘(ℝ) (I.prod J) α s)
    (hg : IntervalIntegrable
      (fun s ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s).1) volume a b)
    (hh : IntervalIntegrable
      (fun s ↦ 2 * s ^ 2 * (h (T - s ^ 2)).scalarCurvature (α s).2) volume a b)
    (hm : AEStronglyMeasurable (regularizedReducedEnergy g T (Prod.fst ∘ α))
      (volume.restrict (uIoo a b)) ∨
      AEStronglyMeasurable (regularizedReducedEnergy h T (Prod.snd ∘ α))
        (volume.restrict (uIoo a b))) :
    IntervalIntegrable
        (regularizedReducedActionDensity (fun t ↦ (g t).prodTangentSpace (h t)) T α) volume a b ↔
      IntervalIntegrable (regularizedReducedActionDensity g T (Prod.fst ∘ α)) volume a b ∧
        IntervalIntegrable (regularizedReducedActionDensity h T (Prod.snd ∘ α)) volume a b := by
  rw [intervalIntegrable_congr_ae (regularizedReducedActionDensity_prodTangentSpace_ae_eq hα)]
  have hint (f : ℝ → ℝ) : IntervalIntegrable f volume a b ↔ IntegrableOn f (uIoo a b) := by
    rw [intervalIntegrable_iff, uIoc, integrableOn_Ioc_iff_integrableOn_Ioo]
    rfl
  simp only [hint] at hg hh ⊢
  let k : ℝ → ℝ := fun s ↦ regularizedReducedEnergy g T (Prod.fst ∘ α) s / 2
  let l : ℝ → ℝ := fun s ↦ regularizedReducedEnergy h T (Prod.snd ∘ α) s / 2
  have hdg : regularizedReducedActionDensity g T (Prod.fst ∘ α) =
      k + (fun s ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s).1) :=
    funext (regularizedReducedActionDensity_eq_regularizedReducedEnergy_div_two_add g T _)
  have hdh : regularizedReducedActionDensity h T (Prod.snd ∘ α) =
      l + (fun s ↦ 2 * s ^ 2 * (h (T - s ^ 2)).scalarCurvature (α s).2) :=
    funext (regularizedReducedActionDensity_eq_regularizedReducedEnergy_div_two_add h T _)
  have hk : AEStronglyMeasurable k (volume.restrict (uIoo a b)) ∨
      AEStronglyMeasurable l (volume.restrict (uIoo a b)) := by
    exact hm.imp (fun h ↦ h.div₀ (aestronglyMeasurable_const (b := (2 : ℝ))))
      (fun h ↦ h.div₀ (aestronglyMeasurable_const (b := (2 : ℝ))))
  rw [hdg, hdh]
  exact integrable_add_add_iff_of_nonneg hk
    (ae_of_all _ fun s ↦ div_nonneg (regularizedReducedEnergy_nonneg g T _ s) (by norm_num))
    (ae_of_all _ fun s ↦ div_nonneg (regularizedReducedEnergy_nonneg h T _ s) (by norm_num)) hg hh

end TauCeti.Manifold
