/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Norm
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Ricci.Integral
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Pullback
public import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stability tested by compactly supported ambient functions

Tests restrict to the regular hypersurface and may be nonzero arbitrarily close to its
singular set. Local finiteness of area over compact ambient sets suffices for the finite
Dirichlet and signed Ricci terms. The second fundamental form and inverse-square weight
contributions are nonnegative extended integrals, so they may be infinite.

## References

* Leon Simon, *Stable minimal hypersurfaces in ℝ^(N+1+ℓ) with singular set an arbitrary closed
  K ⊂ {0} × ℝ^ℓ*, Annals of Mathematics 197 (2023), §1, inequality (1.2),
  [doi:10.4007/annals.2023.197.3.4](https://doi.org/10.4007/annals.2023.197.3.4).
* Leon Simon, *A Liouville-type theorem for stable minimal hypersurfaces*, Ars Inveniendi
  Analytica (2021), Paper No. 5, §1, formula (1.4),
  [arXiv:2101.06404v2](https://arxiv.org/abs/2101.06404v2).
-/

public noncomputable section

open Bundle Function MeasureTheory Module Set TauCeti TauCeti.Manifold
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

variable (I) in
/-- The strict stability energy is Dirichlet energy plus the inverse-square weight term.
The weight is allowed to vanish, and its inverse there is infinite. -/
def ambientTestWeightedEnergy (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0))
    (ζ : N → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖mgradient I (ζ ∘ f) x‖ ^ 2) +
    ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (ζ (f x) ^ 2) ∂μ

omit [T2Space N] in
/-- Evaluation of the weighted Dirichlet and mass term. -/
theorem ambientTestWeightedEnergy_def (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) (ζ : N → ℝ) :
    ambientTestWeightedEnergy I f μ w ζ =
      ∫⁻ x, ENNReal.ofReal (‖mgradient I (ζ ∘ f) x‖ ^ 2) +
        ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (ζ (f x) ^ 2) ∂μ := by
  unfold ambientTestWeightedEnergy
  rfl

/-- The inverse-square weighted mass `∫ w⁻² ζ²` of a test along the immersion, in `[0, ∞]`. The
weight may vanish, and its inverse there is infinite. -/
def ambientTestWeightMass (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) (ζ : N → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (ζ (f x) ^ 2) ∂μ

omit [TopologicalSpace M] [T2Space N] in
/-- Evaluation of the inverse-square weighted mass. -/
theorem ambientTestWeightMass_def (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) (ζ : N → ℝ) :
    ambientTestWeightMass f μ w ζ =
      ∫⁻ x, ((w (f x) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (ζ (f x) ^ 2) ∂μ :=
  (rfl)

omit [T2Space N] in
/-- The inverse-square weighted mass is at most the weighted energy. -/
theorem ambientTestWeightMass_le_ambientTestWeightedEnergy {f : M → N} {μ : Measure M}
    {w : C(N, ℝ≥0)} {ζ : N → ℝ} :
    ambientTestWeightMass f μ w ζ ≤ ambientTestWeightedEnergy I f μ w ζ := by
  rw [ambientTestWeightedEnergy_def, ambientTestWeightMass_def]
  exact lintegral_mono fun _ ↦ le_add_self

variable {f : M → N} {ζ : N → ℝ}

local notation "G" => (fun x : M ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2)

omit [T2Space N] in
/-- Under integrability and positivity of the weight along the immersion, the weighted energy
is the sum of the real gradient and weighted mass integrals. -/
theorem ambientTestWeightedEnergy_eq_ofReal_integral_add {μ : Measure M} {w : C(N, ℝ≥0)}
    (hw : ∀ x, 0 < w (f x))
    (hG : Integrable G μ)
    (hW : Integrable (fun x ↦ ((w (f x) : ℝ) ^ 2)⁻¹ * ζ (f x) ^ 2) μ) :
    ambientTestWeightedEnergy I f μ w ζ =
      ENNReal.ofReal ((∫ x, G x ∂μ) + ∫ x, ((w (f x) : ℝ) ^ 2)⁻¹ * ζ (f x) ^ 2 ∂μ) := by
  have hnn : 0 ≤ᵐ[μ] (fun x ↦ G x + ((w (f x) : ℝ) ^ 2)⁻¹ * ζ (f x) ^ 2) :=
    .of_forall fun x ↦ add_nonneg (sq_nonneg _) (by positivity)
  have hfinite := ofReal_integral_eq_lintegral_ofReal (hG.add hW) hnn
  simp only [Pi.add_apply] at hfinite
  rw [ambientTestWeightedEnergy_def, ← integral_add hG hW, hfinite]
  apply lintegral_congr
  intro x
  have hp : 0 < (w (f x) : ℝ) := hw x
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (pow_pos hp 2), ENNReal.ofReal_pow hp.le]
  simp only [ENNReal.ofReal_coe_nnreal, ENNReal.inv_pow]

omit [T2Space N] in
/-- For an integrable gradient term, the weighted energy is the Dirichlet energy plus the
inverse-square weighted mass. -/
theorem ambientTestWeightedEnergy_eq_ofReal_integral_add_weightMass {μ : Measure M}
    {w : C(N, ℝ≥0)} (hG : Integrable G μ) :
    ambientTestWeightedEnergy I f μ w ζ =
      ENNReal.ofReal (∫ x, G x ∂μ) + ambientTestWeightMass f μ w ζ := by
  rw [ambientTestWeightedEnergy_def, ambientTestWeightMass_def,
    lintegral_add_left' hG.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hG (.of_forall fun _ ↦ sq_nonneg _)]

end TauCeti

namespace CovariantDerivative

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

omit [T2Space N] [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] in
/-- Evaluation of the ambient curvature term as a nonnegative integral. -/
theorem ambientTestSecondFundamentalEnergy_def (f : M → N) (μ : Measure M) (ζ : N → ℝ) :
    ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ =
      ∫⁻ x, ENNReal.ofReal (immersionSecondFundamentalFormNormSq (I := I) cov f x *
        ζ (f x) ^ 2) ∂μ := by unfold ambientTestSecondFundamentalEnergy; rfl

omit [T2Space N] [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] in
/-- The curvature term of the stability inequality vanishes when the second fundamental form
does, that is for totally geodesic maps. -/
theorem ambientTestSecondFundamentalEnergy_eq_zero {f : M → N} {μ : Measure M}
    (hB : ∀ x, immersionSecondFundamentalFormAt (I := I) cov f x = 0) (ζ : N → ℝ) :
    ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ = 0 := by
  rw [ambientTestSecondFundamentalEnergy_def]
  simp only [immersionSecondFundamentalFormNormSq_eq_zero_iff.2 (hB _), zero_mul,
    ENNReal.ofReal_zero, lintegral_zero]

/-- Evaluation of the finite terms of the ambient stability inequality. -/
theorem ambientTestDirichletSubRicci_def (f : M → N) (μ : Measure M) (ζ : N → ℝ) :
    ambientTestDirichletSubRicci (I := I) cov f μ ζ =
      (∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) -
        ∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ := by
  unfold ambientTestDirichletSubRicci
  rfl

omit [T2Space N] [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] in
/-- An integrable second-fundamental-form contribution has its ordinary real integral as energy. -/
theorem coe_ambientTestSecondFundamentalEnergy_eq_integral {f : M → N}
    {μ : Measure M} {ζ : N → ℝ}
    (hK : Integrable (fun x ↦ immersionSecondFundamentalFormNormSq (I := I) cov f x *
      ζ (f x) ^ 2) μ) :
    (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) =
      (↑(∫ x, immersionSecondFundamentalFormNormSq (I := I) cov f x * ζ (f x) ^ 2 ∂μ) : EReal) := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ immersionSecondFundamentalFormNormSq (I := I) cov f x *
      ζ (f x) ^ 2 :=
    .of_forall fun x ↦ mul_nonneg
      (immersionSecondFundamentalFormNormSq_nonneg (I := I) (cov := cov) (f := f) (x := x))
      (sq_nonneg _)
  rw [ambientTestSecondFundamentalEnergy_def, ← ofReal_integral_eq_lintegral_ofReal hK hnn,
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hnn)]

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

/-- Strict stability with a specified positive constant amounts to the weighted test inequality. -/
theorem isAmbientStrictlyStableWith_def (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0))
    (κ : ℝ≥0) :
    IsAmbientStrictlyStableWith (I := I) cov f μ w κ ↔
      0 < κ ∧ ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
        ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
          (κ : ℝ≥0∞) * ambientTestWeightedEnergy I f μ w ζ : ℝ≥0∞) : EReal) ≤
          (ambientTestDirichletSubRicci (I := I) cov f μ ζ : EReal) := by
  unfold IsAmbientStrictlyStableWith
  rfl

/-- Strict stability gives a witness for the weighted inequality and conversely. -/
theorem isAmbientStrictlyStable_def (f : M → N) (μ : Measure M) (w : C(N, ℝ≥0)) :
    IsAmbientStrictlyStable (I := I) cov f μ w ↔
      ∃ κ, IsAmbientStrictlyStableWith (I := I) cov f μ w κ := by
  unfold IsAmbientStrictlyStable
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

end CovariantDerivative
