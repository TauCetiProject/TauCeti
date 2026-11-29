/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Norm
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.RicciIntegral
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Pullback
public import Mathlib.Data.EReal.Operations
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Stability tested by compactly supported ambient functions

Tests restrict to the regular hypersurface and may be nonzero arbitrarily close to its
singular set. Local finiteness of area over compact ambient sets suffices for the finite
Dirichlet and signed Ricci terms. The second fundamental form and inverse-square weight
contributions are nonnegative extended integrals, so they may be infinite.
-/

public noncomputable section

open Bundle Function MeasureTheory Module Set TauCeti.Manifold
open scoped ContDiff Manifold ENNReal NNReal

namespace TauCeti

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  (cov : CovariantDerivative J V (TangentSpace J : N → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The nonnegative second fundamental form contribution to the ambient stability inequality. -/
def ambientTestSecondFundamentalEnergy (f : M → N) (μ : Measure M) (ζ : N → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (immersionSecondFundamentalFormNormSq (I := I) cov f x * ζ (f x) ^ 2) ∂μ

/-- The finite terms in the ambient stability inequality, written as Dirichlet minus Ricci
energy. The normal Ricci trace does not require an orientation. -/
def ambientTestDirichletSubRicci (f : M → N) (μ : Measure M) (ζ : N → ℝ) : ℝ :=
  (∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) -
    ∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ

variable (I) in
/-- The strict stability energy is Dirichlet energy plus the inverse-square weight term.
The weight is allowed to vanish, and its inverse there is infinite. -/
def ambientTestWeightedEnergy (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0))
    (ζ : N → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖mgradient I (ζ ∘ f) x‖ ^ 2) +
    ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (ζ (f x) ^ 2) ∂μ

omit [T2Space N] [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] in
/-- Evaluation of the ambient curvature term as a nonnegative integral. -/
theorem ambientTestSecondFundamentalEnergy_def (f : M → N) (μ : Measure M) (ζ : N → ℝ) :
    ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ =
      ∫⁻ x, ENNReal.ofReal (immersionSecondFundamentalFormNormSq (I := I) cov f x *
        ζ (f x) ^ 2) ∂μ := by unfold ambientTestSecondFundamentalEnergy; rfl

/-- Evaluation of the finite terms of the ambient stability inequality. -/
theorem ambientTestDirichletSubRicci_def (f : M → N) (μ : Measure M) (ζ : N → ℝ) :
    ambientTestDirichletSubRicci (I := I) cov f μ ζ =
      (∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) -
        ∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ := by
  unfold ambientTestDirichletSubRicci
  rfl

omit [T2Space N] in
/-- Evaluation of the weighted Dirichlet and mass term. -/
theorem ambientTestWeightedEnergy_def (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) (ζ : N → ℝ) :
    ambientTestWeightedEnergy I f μ w ζ =
      ∫⁻ x, ENNReal.ofReal (‖mgradient I (ζ ∘ f) x‖ ^ 2) +
        ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (ζ (f x) ^ 2) ∂μ := by
  unfold ambientTestWeightedEnergy
  rfl

/-- Ambient stability of the regular hypersurface, with smooth compactly supported tests in
the ambient manifold. Here μ is the measure of the induced metric on the regular part. -/
def IsAmbientStable (f : M → N) (μ : Measure M) : Prop :=
  ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
    (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) ≤
      (ambientTestDirichletSubRicci (I := I) cov f μ ζ : EReal)

/-- Strict ambient stability with the given continuous nonnegative weight and positive constant.
The tests are defined on the ambient manifold, including at points of the singular set. -/
def IsAmbientStrictlyStableWith (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) (κ : ℝ≥0) : Prop :=
  0 < κ ∧ ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
    ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
      (κ : ℝ≥0∞) * ambientTestWeightedEnergy I f μ w ζ : ℝ≥0∞) : EReal) ≤
      (ambientTestDirichletSubRicci (I := I) cov f μ ζ : EReal)

/-- Strict ambient stability with a weight means the inequality holds with some positive
constant. -/
def IsAmbientStrictlyStable (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) : Prop :=
  ∃ κ, IsAmbientStrictlyStableWith (I := I) cov f μ w κ

/-- Unfold the ambient stable predicate in a client module. -/
theorem isAmbientStable_def (f : M → N) (μ : Measure M) :
    IsAmbientStable (I := I) cov f μ ↔
      ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
        (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) ≤
          (ambientTestDirichletSubRicci (I := I) cov f μ ζ : EReal) := by
  unfold IsAmbientStable
  rfl

/-- Unfold strict ambient stability with a given weight. -/
theorem isAmbientStrictlyStable_def (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) :
    IsAmbientStrictlyStable (I := I) cov f μ w ↔
      ∃ κ : ℝ≥0, 0 < κ ∧ ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
        ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
          (κ : ℝ≥0∞) * ambientTestWeightedEnergy I f μ w ζ : ℝ≥0∞) : EReal) ≤
          (ambientTestDirichletSubRicci (I := I) cov f μ ζ : EReal) := by
  unfold IsAmbientStrictlyStable IsAmbientStrictlyStableWith
  rfl

/-- Strict ambient stability implies ambient stability. -/
theorem IsAmbientStrictlyStableWith.isAmbientStable {f : M → N} {μ : Measure M}
    {w : C(N, ℝ≥0)} {κ : ℝ≥0} (h : IsAmbientStrictlyStableWith (I := I) cov f μ w κ) :
    IsAmbientStable (I := I) cov f μ := by
  intro ζ hζ
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 le_self_add).trans (h.2 ζ hζ)

/-- Strict ambient stability for some positive constant implies ambient stability. -/
theorem IsAmbientStrictlyStable.isAmbientStable {f : M → N} {μ : Measure M}
    {w : C(N, ℝ≥0)} (h : IsAmbientStrictlyStable (I := I) cov f μ w) :
    IsAmbientStable (I := I) cov f μ := by
  obtain ⟨κ, hκ⟩ := h
  exact hκ.isAmbientStable cov

/-- Ambient stability is equivalent to the inequality with the finite signed Ricci term
added to the curvature term. -/
theorem isAmbientStable_iff_add_ricci {f : M → N} {μ : Measure M} :
    IsAmbientStable (I := I) cov f μ ↔
      ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
        (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) +
          (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
          (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal) := by
  unfold IsAmbientStable ambientTestDirichletSubRicci
  simp only [EReal.coe_sub]
  refine forall_congr' fun ζ ↦ imp_congr_right fun _ ↦ ?_
  exact EReal.le_sub_iff_add_le (Or.inl (by simp)) (Or.inl (by simp))

/-- The weighted stability inequality allows both nonnegative curvature and weighted terms
to take the value infinity, while the Ricci term is a finite signed integral. -/
theorem isAmbientStrictlyStableWith_iff_add_ricci {f : M → N} {μ : Measure M}
    {w : C(N, ℝ≥0)} {κ : ℝ≥0} :
    IsAmbientStrictlyStableWith (I := I) cov f μ w κ ↔
      0 < κ ∧ ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
        ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
          (κ : ℝ≥0∞) * ambientTestWeightedEnergy I f μ w ζ : ℝ≥0∞) : EReal) +
          (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
          (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal) := by
  unfold IsAmbientStrictlyStableWith ambientTestDirichletSubRicci
  simp only [EReal.coe_sub]
  refine and_congr_right fun _ ↦ forall_congr' fun ζ ↦ imp_congr_right fun _ ↦ ?_
  exact EReal.le_sub_iff_add_le (Or.inl (by simp)) (Or.inl (by simp))

/-- Both real terms are integrable for a hypersurface with locally finite ambient area.
The gradient estimate uses the nonexpansion of the induced differential. -/
theorem ambientTest_integrable_dirichlet_and_ricci [OpensMeasurableSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J 0 V (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : ContMDiff I J 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (hr : finrank ℝ V = finrank ℝ E + 1) (hdf : ∀ x, ‖mfderiv I J f x‖ ≤ 1)
    {μ : Measure M} (hμ : ∀ K : Set N, IsCompact K → μ (f ⁻¹' K) < ⊤)
    (ζ : C^∞⟮J, N; ℝ⟯) (hζc : HasCompactSupport ζ) :
    Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ ∧
      Integrable (fun x ↦ cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2) μ := by
  have : IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 0)
  exact ⟨integrable_norm_sq_mgradient_comp_of_hasCompactSupport hf hdf
    (ζ.contMDiff.of_le (by simp)) hζc hμ,
    integrable_normalRicciTrace_mul_sq_comp_of_hasCompactSupport cov hf hinj hr hμ
      ζ.contMDiff.continuous hζc⟩

end TauCeti
