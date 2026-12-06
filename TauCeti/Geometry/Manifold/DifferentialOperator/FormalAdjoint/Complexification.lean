/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Complexification.Basic

/-!
# Formal adjoints of complexified operators

Let `V` and `W` be real vector bundles over a manifold `M` whose fibre inner products are given by
Riemannian metrics `g_V` and `g_W`, and let `μ` be a measure on `M`. The complexified bundles
`ℂ ⊗ V` and `ℂ ⊗ W` carry the complexified metrics `g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')`
(`Bundle.ContMDiffRiemannianMetric.complexification`), the real parts of the Hermitian metrics
of the complexified bundles (`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`).

This file shows that complexification preserves formal adjoints. Let `Q : Γ(W) → Γ(V)` be a
formal adjoint of `P : Γ(V) → Γ(W)` with respect to `μ` (`LinearMap.IsFormalAdjoint`), neither
operator enlarging supports, as differential operators do. Then the complexified operators
`P_ℂ (s + i t) = P s + i P t` and `Q_ℂ` (`ContMDiffSection.complexifyLinearMap`) satisfy

`∫ g_ℂ(P_ℂ σ, τ) dμ = ∫ g_ℂ(σ, Q_ℂ τ) dμ` and `∫ ⟪P_ℂ σ, τ⟫_ℂ dμ = ∫ ⟪σ, Q_ℂ τ⟫_ℂ dμ`

for all smooth sections `σ` of `ℂ ⊗ V` and `τ` of `ℂ ⊗ W` one of which has compact support. So for
the Hermitian metrics of the complexified bundles, the formal adjoint of a complexified real
operator, such as the exterior derivative acting on complex-valued forms, is the complexification
of its real formal adjoint. This is what the Hodge theory of elliptic complexes of operators
between Hermitian bundles needs in order to apply to the complexification of a real complex.

Writing `σ = σ₁ + i σ₂` and `τ = τ₁ + i τ₂`, the complexified metric pairing `g_ℂ(P_ℂ σ, τ)` is
`g_W(P σ₁, τ₁) + g_W(P σ₂, τ₂)`, so the first identity follows from the real ones for the real
parts and for the imaginary parts. This is the bundle version of the identity for the
complexifications of formal transposes of operators on functions,
`LinearMap.IsFormalTranspose.integral_inner_complexifyLinearMap`, and its proof follows the same
route. The Hermitian metric is `⟪v, w⟫_ℂ = g_ℂ(v, w) + i g_ℂ(i v, w)`
(`Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace_inner`) and `i P_ℂ σ = P_ℂ (i σ)`, so
the second identity is the first one applied to `σ` and to `i σ`.

## Main results

* `LinearMap.IsFormalAdjoint.integral_complexification_inner_complexifyLinearMap`: the adjoint
  identity for the complexified metrics `g_ℂ`.
* `LinearMap.IsFormalAdjoint.integral_complexificationInnerProductSpace_inner_complexifyLinearMap`:
  the adjoint identity for the Hermitian metrics of the complexified bundles.
-/

public section

noncomputable section

open MeasureTheory Bundle TauCeti ContMDiffSection
open scoped ContDiff Manifold RealInnerProductSpace TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {n : ℕ∞ω} {gV : ContMDiffRiemannianMetric I n F V} {gW : ContMDiffRiemannianMetric I n F' W}

local notation "Γℂ⟮" A ", " U "⟯" => Cₛ^∞⟮I; Complexification A, fun x ↦ ℂ ⊗[ℝ] U x⟯

namespace LinearMap

/-- If `σ` or `τ` has compact support, then so does `s` or `t`, for sections whose supports lie
in those of `σ` and `τ`, such as their real parts or their imaginary parts. -/
private theorem isCompact_tsupport_or_of_subset {σ : Γℂ⟮F, V⟯} {τ : Γℂ⟮F', W⟯}
    {s : Cₛ^∞⟮I; F, V⟯} {t : Cₛ^∞⟮I; F', W⟯} (hs : s.tsupport ⊆ σ.tsupport)
    (ht : t.tsupport ⊆ τ.tsupport) (hστ : IsCompact σ.tsupport ∨ IsCompact τ.tsupport) :
    IsCompact s.tsupport ∨ IsCompact t.tsupport :=
  hστ.imp (·.of_isClosed_subset s.isClosed_tsupport hs)
    (·.of_isClosed_subset t.isClosed_tsupport ht)

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {Q : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}

/-- If `σ` or `τ` has compact support, then the pairings `g_ℂ(P_ℂ σ, τ)` and `g_ℂ(σ, Q_ℂ τ)` for
the complexified metrics are integrable. -/
private theorem integrable_complexification_inner_complexifyLinearMap
    (hP : ∀ s, (P s).tsupport ⊆ s.tsupport) (hQ : ∀ t, (Q t).tsupport ⊆ t.tsupport)
    (hgV : ∀ x v w, gV.inner x v w = ⟪v, w⟫) (hgW : ∀ x v w, gW.inner x v w = ⟪v, w⟫)
    {σ : Γℂ⟮F, V⟯} {τ : Γℂ⟮F', W⟯} (hστ : IsCompact σ.tsupport ∨ IsCompact τ.tsupport) :
    Integrable (fun x ↦ gW.complexification.inner x (complexifyLinearMap P σ x) (τ x)) μ ∧
      Integrable (fun x ↦ gV.complexification.inner x (σ x) (complexifyLinearMap Q τ x)) μ := by
  -- The metrics are continuous, so the pairings of sections are integrable.
  have : IsContinuousRiemannianBundle F V :=
    ⟨⟨gV.inner, gV.toContinuousRiemannianMetric.continuous, fun x v w ↦ (hgV x v w).symm⟩⟩
  have : IsContinuousRiemannianBundle F' W :=
    ⟨⟨gW.inner, gW.toContinuousRiemannianMetric.continuous, fun x v w ↦ (hgW x v w).symm⟩⟩
  -- The real parts and the imaginary parts pair separately.
  have hre := isCompact_tsupport_or_of_subset (tsupport_realPartLinearMap_subset σ)
    (tsupport_realPartLinearMap_subset τ) hστ
  have him := isCompact_tsupport_or_of_subset (tsupport_imaginaryPartLinearMap_subset σ)
    (tsupport_imaginaryPartLinearMap_subset τ) hστ
  simp only [ContMDiffRiemannianMetric.complexification_inner, hgV, hgW,
    ← realPartLinearMap_apply, ← imaginaryPartLinearMap_apply,
    realPartLinearMap_complexifyLinearMap, imaginaryPartLinearMap_complexifyLinearMap]
  exact ⟨(integrable_inner_apply_left hP hre).add (integrable_inner_apply_left hP him),
    (integrable_inner_apply_right hQ hre).add (integrable_inner_apply_right hQ him)⟩

/-- **Complexified formal adjoints for the complexified metrics.** Let `Q` be a formal adjoint of
`P` for `μ`, neither enlarging supports, for fibre inner products given by Riemannian metrics `g_V`
and `g_W`. Then `∫ g_ℂ(P_ℂ σ, τ) dμ = ∫ g_ℂ(σ, Q_ℂ τ) dμ` for the complexified operators and the
complexified metrics, whenever `σ` or `τ` has compact support. -/
theorem IsFormalAdjoint.integral_complexification_inner_complexifyLinearMap
    (h : P.IsFormalAdjoint Q μ) (hP : ∀ s, (P s).tsupport ⊆ s.tsupport)
    (hQ : ∀ t, (Q t).tsupport ⊆ t.tsupport) (hgV : ∀ x v w, gV.inner x v w = ⟪v, w⟫)
    (hgW : ∀ x v w, gW.inner x v w = ⟪v, w⟫) {σ : Γℂ⟮F, V⟯} {τ : Γℂ⟮F', W⟯}
    (hστ : IsCompact σ.tsupport ∨ IsCompact τ.tsupport) :
    ∫ x, gW.complexification.inner x (complexifyLinearMap P σ x) (τ x) ∂μ =
      ∫ x, gV.complexification.inner x (σ x) (complexifyLinearMap Q τ x) ∂μ := by
  -- The metrics are continuous, so the pairings of sections are integrable.
  have : IsContinuousRiemannianBundle F V :=
    ⟨⟨gV.inner, gV.toContinuousRiemannianMetric.continuous, fun x v w ↦ (hgV x v w).symm⟩⟩
  have : IsContinuousRiemannianBundle F' W :=
    ⟨⟨gW.inner, gW.toContinuousRiemannianMetric.continuous, fun x v w ↦ (hgW x v w).symm⟩⟩
  -- The real parts and the imaginary parts pair separately.
  have hre := isCompact_tsupport_or_of_subset (tsupport_realPartLinearMap_subset σ)
    (tsupport_realPartLinearMap_subset τ) hστ
  have him := isCompact_tsupport_or_of_subset (tsupport_imaginaryPartLinearMap_subset σ)
    (tsupport_imaginaryPartLinearMap_subset τ) hστ
  simp only [ContMDiffRiemannianMetric.complexification_inner, hgV, hgW,
    ← realPartLinearMap_apply, ← imaginaryPartLinearMap_apply,
    realPartLinearMap_complexifyLinearMap, imaginaryPartLinearMap_complexifyLinearMap]
  rw [integral_add (integrable_inner_apply_left hP hre) (integrable_inner_apply_left hP him),
    integral_add (integrable_inner_apply_right hQ hre) (integrable_inner_apply_right hQ him),
    h.integral_inner_eq hre, h.integral_inner_eq him]

/-- **Complexified formal adjoints for the Hermitian metrics.** Let `Q` be a formal adjoint of `P`
for `μ`, neither enlarging supports, for fibre inner products given by Riemannian metrics `g_V`
and `g_W`. Then `∫ ⟪P_ℂ σ, τ⟫_ℂ dμ = ∫ ⟪σ, Q_ℂ τ⟫_ℂ dμ` for the complexified operators and the
Hermitian metrics of the complexified bundles
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`), whenever `σ` or `τ` has
compact support. -/
theorem IsFormalAdjoint.integral_complexificationInnerProductSpace_inner_complexifyLinearMap
    (h : P.IsFormalAdjoint Q μ) (hP : ∀ s, (P s).tsupport ⊆ s.tsupport)
    (hQ : ∀ t, (Q t).tsupport ⊆ t.tsupport) (hgV : ∀ x v w, gV.inner x v w = ⟪v, w⟫)
    (hgW : ∀ x v w, gW.inner x v w = ⟪v, w⟫) {σ : Γℂ⟮F, V⟯} {τ : Γℂ⟮F', W⟯}
    (hστ : IsCompact σ.tsupport ∨ IsCompact τ.tsupport) :
    ∫ x, (letI := gW.complexificationNormedAddCommGroup x
          letI := gW.complexificationInnerProductSpace x
          Inner.inner ℂ (complexifyLinearMap P σ x) (τ x)) ∂μ =
      ∫ x, (letI := gV.complexificationNormedAddCommGroup x
          letI := gV.complexificationInnerProductSpace x
          Inner.inner ℂ (σ x) (complexifyLinearMap Q τ x)) ∂μ := by
  -- The Hermitian metric is `⟪v, w⟫_ℂ = g_ℂ(v, w) + i g_ℂ(i v, w)`, and `i P_ℂ σ = P_ℂ (i σ)`.
  have hσ : IsCompact (Complex.I • σ).tsupport ∨ IsCompact τ.tsupport := by
    rwa [tsupport_smul_of_normedAlgebra _ _ Complex.I_ne_zero]
  have i₁ := integrable_complexification_inner_complexifyLinearMap (μ := μ) hP hQ hgV hgW hστ
  have i₂ := integrable_complexification_inner_complexifyLinearMap (μ := μ) hP hQ hgV hgW hσ
  have hIσ (x : M) : Complex.I • σ x = (Complex.I • σ) x := by
    rw [coe_smul_of_normedAlgebra, Pi.smul_apply]
  have hIP (x : M) : Complex.I • complexifyLinearMap P σ x =
      complexifyLinearMap P (Complex.I • σ) x := by
    rw [map_smul, coe_smul_of_normedAlgebra, Pi.smul_apply]
  have hV (x : M) (v w : ℂ ⊗[ℝ] V x) :
      (letI := gV.complexificationNormedAddCommGroup x
       letI := gV.complexificationInnerProductSpace x
       Inner.inner ℂ v w) =
        (gV.complexification.inner x v w : ℂ) +
          Complex.I * (gV.complexification.inner x (Complex.I • v) w : ℂ) :=
    gV.complexification.complexInnerProductSpace_inner gV.complexification_inner_smul_I x v w
  have hW (x : M) (v w : ℂ ⊗[ℝ] W x) :
      (letI := gW.complexificationNormedAddCommGroup x
       letI := gW.complexificationInnerProductSpace x
       Inner.inner ℂ v w) =
        (gW.complexification.inner x v w : ℂ) +
          Complex.I * (gW.complexification.inner x (Complex.I • v) w : ℂ) :=
    gW.complexification.complexInnerProductSpace_inner gW.complexification_inner_smul_I x v w
  simp only [hV, hW, hIσ, hIP]
  -- So both sides split into the identities for the complexified metrics at `σ` and at `i σ`.
  rw [integral_add i₁.1.ofReal (i₂.1.ofReal.const_mul _),
    integral_add i₁.2.ofReal (i₂.2.ofReal.const_mul _), integral_const_mul, integral_const_mul]
  simp only [integral_complex_ofReal]
  rw [h.integral_complexification_inner_complexifyLinearMap hP hQ hgV hgW hστ,
    h.integral_complexification_inner_complexifyLinearMap hP hQ hgV hgW hσ]

end LinearMap
