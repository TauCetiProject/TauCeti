/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Difference
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pregeodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Conformal
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.VectorField.Regularity
public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter

/-!
# Conformal changes and null geodesics

A positive conformal change preserves the Lorentzian signature. Null geodesics of a Lorentzian
metric are pregeodesics for every positive smooth conformal change, so their images are unchanged.
-/

public section

open Bundle Set
open LinearMap.BilinForm
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The conformal change `exp (2 u) g` of a smooth Lorentzian metric. -/
def conformal (g : LorentzianMetric I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    LorentzianMetric I M :=
  ⟨g.val.conformal u hu, by
    rw [ContMDiffNondegenerateMetric.isLorentzian_iff_signature]
    intro x
    rw [ContMDiffNondegenerateMetric.signature_conformal]
    exact g.val.isLorentzian_iff_signature.mp g.property x⟩

@[simp] theorem conformal_apply (g : LorentzianMetric I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (v w : TangentSpace I x) :
    g.conformal u hu x v w = Real.exp (2 * u x) * g x v w := by
  rw [← LorentzianMetric.val_apply, ← LorentzianMetric.val_apply]
  exact ContMDiffNondegenerateMetric.conformal_apply g.val u hu x v w

end TauCeti.Manifold.LorentzianMetric

namespace CovariantDerivative

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {γ : ℝ → M} {s : Set ℝ}

/-- A null geodesic of a Lorentzian metric is a pregeodesic for a smooth positive conformal change.
The conformal connection tensor contributes only a multiple of the velocity when the velocity is
null, so the image is unchanged after reparametrization. -/
theorem IsGeodesicOn.isPregeodesicOn_conformal
    {g : LorentzianMetric I M} {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (h : g.val.leviCivitaConnection.IsGeodesicOn γ s)
    (hnull : ∀ t ∈ s,
      IsNull ((g (γ t)).toBilinForm) (curveVelocityWithin I γ s t)) :
    (g.conformal u hu).val.leviCivitaConnection.IsPregeodesicOn γ s := by
  let cov := g.val.leviCivitaConnection
  let cov' := (g.conformal u hu).val.leviCivitaConnection
  let vel : ℝ → TangentBundle I M := curveVelocityLiftWithin I γ s
  let f : ℝ → ℝ := fun t ↦ 2 * mvfderiv I u (γ t) (curveVelocityWithin I γ s t)
  have hf : ContinuousOn f s := by
    have hvel' : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 vel s := by
      exact h.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1)
        (by norm_num) h.uniqueDiffOn.uniqueMDiffOn
    have hdu : ContMDiff I.tangent 𝓘(ℝ) 0
        (fun p : TangentBundle I M ↦ mvfderiv I u p.proj p.snd) :=
      ContMDiff.contMDiff_mvfderiv_apply hu (m := 0) (by simp)
    have hscalar0 : ContinuousOn
        ((fun p : TangentBundle I M ↦ mvfderiv I u p.proj p.snd) ∘ vel) s :=
      hdu.continuous.comp_continuousOn hvel'.continuousOn
    have hscalar : ContinuousOn (fun t ↦ mvfderiv I u (γ t)
        (curveVelocityWithin I γ s t)) s := by
      exact hscalar0.congr fun _ _ ↦ by
        simp only [Function.comp_apply]
        rw [show vel _ = curveVelocityLiftWithin I γ s _ by rfl,
          curveVelocityLiftWithin_proj]
        simp
    exact (continuousOn_const.mul hscalar).congr fun _ _ ↦ by rfl
  refine ⟨h.uniqueDiffOn, h.contMDiffOn, ?_, ⟨f, hf, ?_⟩⟩
  · intro t ht
    exact (isNull_iff.mp (hnull t ht)).2
  intro t ht
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t :=
    h.contMDiffOn t ht |>.mdifferentiableWithinAt (by norm_num)
  have hsub := CovariantDerivative.alongCurveWithin_sub_alongCurveWithin
    cov cov' (curveVelocityWithin I γ s) (h.uniqueDiffOn t ht) hγ
  have hdiff : cov.difference cov' (γ t) (curveVelocityWithin I γ s t)
        (curveVelocityWithin I γ s t) =
      -(g.val.conformalConnectionTensor u (γ t)
        (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t)) := by
    have hd := CovariantDerivative.difference_apply cov cov'
      (FiberBundle.mdifferentiableAt_extend I E (curveVelocityWithin I γ s t))
    have hd' := congrArg (fun L ↦ L (curveVelocityWithin I γ s t)) hd
    simp only [FiberBundle.extend_apply_self] at hd'
    dsimp [cov, cov'] at hd' ⊢
    rw [hd']
    simp only [_root_.sub_apply]
    have hconn := ContMDiffNondegenerateMetric.leviCivitaConnection_conformal_apply
      (g := g.val) (u := u) hu
      (Y := FiberBundle.extend E (curveVelocityWithin I γ s t))
      (x := γ t) (v := curveVelocityWithin I γ s t)
        (FiberBundle.mdifferentiableAt_extend I E (curveVelocityWithin I γ s t))
    rw [show (g.conformal u hu).val.leviCivitaConnection
        (FiberBundle.extend E (curveVelocityWithin I γ s t)) (γ t)
        (curveVelocityWithin I γ s t) = _ by
      simpa [LorentzianMetric.conformal] using hconn]
    simp
  have hzero : cov.alongCurveWithin γ (curveVelocityWithin I γ s) s t = 0 := by
    simpa only [accelerationWithin_def] using h.accelerationWithin_eq_zero t ht
  have hacc' : cov'.alongCurveWithin γ (curveVelocityWithin I γ s) s t =
      g.val.conformalConnectionTensor u (γ t)
        (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) := by
    have hsub' : 0 - cov'.alongCurveWithin γ (curveVelocityWithin I γ s) s t =
        -g.val.conformalConnectionTensor u (γ t)
          (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) := by
      calc
        0 - cov'.alongCurveWithin γ (curveVelocityWithin I γ s) s t =
            cov.alongCurveWithin γ (curveVelocityWithin I γ s) s t -
              cov'.alongCurveWithin γ (curveVelocityWithin I γ s) s t := by rw [hzero]
        _ = _ := hsub.trans hdiff
    simpa using congrArg Neg.neg hsub'
  have hacc : accelerationWithin cov' γ s t =
      g.val.conformalConnectionTensor u (γ t)
        (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) := by
    simpa only [accelerationWithin_def] using hacc'
  rw [hacc, ContMDiffNondegenerateMetric.conformalConnectionTensor_apply]
  have hnull' : g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 0 := by
    simpa only [LorentzianMetric.val_apply, ContinuousLinearMap.toBilinForm_apply] using
      (isNull_iff.mp (hnull t ht)).1
  simp [f, hnull']
  module

end CovariantDerivative
