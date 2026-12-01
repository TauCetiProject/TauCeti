/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
import TauCeti.Analysis.InnerProductSpace.Complex
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Formal adjoints of complex-linear operators and the complex pairings

Let `V` and `W` be complex vector bundles over a manifold `M` whose fibres carry real inner
products, and let `μ` be a measure on `M`. Formal adjunction (`LinearMap.IsFormalAdjoint`) is
defined with the real inner products. For complex-linear operators `P : Γ(V) → Γ(W)` and
`Q : Γ(W) → Γ(V)` it also gives the adjoint identity for the complex pairings
`⟪s x, r x⟫_ℂ = ⟪s x, r x⟫ - i ⟪s x, i r x⟫` (`ContMDiffSection.complexInnerSection`), the
Hermitian metrics whose real parts are the given inner products when multiplication by `i`
preserves them: the imaginary part of `⟪s, r⟫_ℂ` is `-⟪s, i r⟫`, and `Q (i r) = i Q r`.

## Main results

* `LinearMap.IsFormalAdjoint.integral_complexInnerSection_eq`: if `Q` is a formal adjoint of `P`
  for the real inner products, then `∫ ⟪P a, b⟫_ℂ dμ = ∫ ⟪a, Q b⟫_ℂ dμ` for compactly supported
  sections `a` and `b`.
* `LinearMap.IsFormalAdjoint.integral_complexInnerSection_self_eq_ofReal`: for a formally
  self-adjoint `P` and fibre inner products invariant under multiplication by `i`, the integral of
  `⟪s, P s⟫_ℂ` over a compactly supported section `s` is the real number `∫ ⟪s, P s⟫ dμ`.
* `LinearMap.isFormalAdjoint_iff_forall_integral_complexInnerSection_eq`: on a compact manifold
  the converse holds, so formal adjunction of complex-linear operators may be checked on the
  complex pairings.
* `LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq`: for fibres with Hermitian inner
  products whose real parts are smooth Riemannian metrics, the same with the Hermitian inner
  products `⟪P a, b⟫_ℂ` themselves.
-/

public section

noncomputable section

open MeasureTheory Bundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [FiberBundle F' W] [VectorBundle ℝ F' W] [VectorBundle ℂ F' W]
  [IsContMDiffRiemannianBundle I ∞ F' W]

/-- **Integration by parts for the complex pairings.** If the complex-linear operator `Q` is a
formal adjoint of the complex-linear operator `P` for the real inner products, then
`∫ ⟪P a, b⟫_ℂ dμ = ∫ ⟪a, Q b⟫_ℂ dμ` for the complex pairings
(`ContMDiffSection.complexInnerSection`) of compactly supported sections `a` and `b`. -/
theorem IsFormalAdjoint.integral_complexInnerSection_eq [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', W⟯} {Q : Cₛ^∞⟮I; F', W⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, V⟯}
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    {a : Cₛ^∞⟮I; F, V⟯} (ha : IsCompact a.tsupport) {b : Cₛ^∞⟮I; F', W⟯}
    (hb : IsCompact b.tsupport) :
    ∫ x, ContMDiffSection.complexInnerSection (P a) b x ∂μ =
      ∫ x, ContMDiffSection.complexInnerSection a (Q b) x ∂μ := by
  -- The real and imaginary parts of the complex pairings are the real pairings `⟪·, ·⟫` and
  -- `-⟪·, i ·⟫`, whose integrals agree by formal adjunction.
  have h₁ := hPQ.integral_inner_eq (s := a) (t := b) (Or.inl ha)
  have h₂ := hPQ.integral_inner_eq (s := a) (t := Complex.I • b) (Or.inl ha)
  simp only [LinearMap.coe_restrictScalars, map_smul, ContMDiffSection.coe_smul_of_normedAlgebra,
    Pi.smul_apply] at h₁ h₂
  have hl := ContMDiffSection.integrable_complexInnerSection (μ := μ) (s := P a) (Or.inr hb)
  have hr := ContMDiffSection.integrable_complexInnerSection (μ := μ) (r := Q b) (Or.inl ha)
  apply Complex.ext
  · rw [← RCLike.re_to_complex, ← integral_re hl, ← RCLike.re_to_complex, ← integral_re hr]
    simpa [TauCeti.extendRCLike_innerₗ_apply] using h₁
  · rw [← RCLike.im_to_complex, ← integral_im hl, ← RCLike.im_to_complex, ← integral_im hr]
    simpa [TauCeti.extendRCLike_innerₗ_apply, integral_neg] using h₂

/-- **The complex pairing of a formally self-adjoint operator is real.** Let `P` be a
complex-linear operator on the sections of `V` that is its own formal adjoint for the real inner
products, and suppose that multiplication by `i` preserves these inner products, so that the
complex pairings `⟪v, w⟫_ℂ = ⟪v, w⟫ - i ⟪v, i w⟫` are Hermitian. Then for a compactly supported
section `s` the integral of `⟪s, P s⟫_ℂ` is the real number `∫ ⟪s, P s⟫ dμ`. -/
theorem IsFormalAdjoint.integral_complexInnerSection_self_eq_ofReal [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hV : ∀ x (v w : V x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, V⟯}
    (hP : (P.restrictScalars ℝ).IsFormalAdjoint (P.restrictScalars ℝ) μ)
    {s : Cₛ^∞⟮I; F, V⟯} (hs : IsCompact s.tsupport) :
    ∫ x, ContMDiffSection.complexInnerSection s (P s) x ∂μ = ((∫ x, ⟪s x, P s x⟫ ∂μ : ℝ) : ℂ) := by
  have hint := ContMDiffSection.integrable_complexInnerSection (μ := μ) (r := P s) (Or.inl hs)
  -- Pointwise `⟪P s, s⟫_ℂ` is the conjugate of `⟪s, P s⟫_ℂ`, and the two integrals agree by formal
  -- self-adjointness, so the integral is its own conjugate.
  have hconj : (starRingEnd ℂ) (∫ x, ContMDiffSection.complexInnerSection s (P s) x ∂μ) =
      ∫ x, ContMDiffSection.complexInnerSection s (P s) x ∂μ := by
    rw [← integral_conj, ← hP.integral_complexInnerSection_eq hs hs]
    simp only [ContMDiffSection.complexInnerSection_apply, TauCeti.conj_extendRCLike_innerₗ (hV _)]
  rw [← Complex.conj_eq_iff_re.1 hconj, ← RCLike.re_to_complex, ← integral_re hint]
  simp [ContMDiffSection.complexInnerSection_apply]

/-- **Formal adjoints on a compact manifold through the complex pairings.** On a compact manifold,
for a measure finite on compact sets, a complex-linear operator `Q` is a formal adjoint of a
complex-linear operator `P` for the real inner products exactly when
`∫ ⟪P a, b⟫_ℂ dμ = ∫ ⟪a, Q b⟫_ℂ dμ` for all smooth sections `a` and `b`, for the complex pairings
(`ContMDiffSection.complexInnerSection`). -/
theorem isFormalAdjoint_iff_forall_integral_complexInnerSection_eq [MeasurableSpace M]
    [OpensMeasurableSpace M] [CompactSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', W⟯} {Q : Cₛ^∞⟮I; F', W⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, V⟯} :
    (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ ↔
      ∀ a b, ∫ x, ContMDiffSection.complexInnerSection (P a) b x ∂μ =
        ∫ x, ContMDiffSection.complexInnerSection a (Q b) x ∂μ := by
  refine ⟨fun h a b ↦ h.integral_complexInnerSection_eq
    (ContMDiffSection.isClosed_tsupport a).isCompact
    (ContMDiffSection.isClosed_tsupport b).isCompact,
    fun h ↦ isFormalAdjoint_iff.2 fun a b _ ↦ ?_⟩
  -- The real inner products are the real parts of the complex pairings, which are continuous,
  -- hence integrable on the compact manifold.
  have hint (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : Integrable f μ :=
    f.contMDiff.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h' := congrArg Complex.re (h a b)
  rw [← RCLike.re_to_complex, ← integral_re (hint _), ← RCLike.re_to_complex,
    ← integral_re (hint _)] at h'
  simpa [TauCeti.extendRCLike_innerₗ_apply] using h'

end LinearMap

/-! ### Hermitian fibres -/

namespace LinearMap

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℂ (W x)] [FiberBundle F' W] [VectorBundle ℝ F' W] [VectorBundle ℂ F' W]

/-- **Formal adjoints through Hermitian metrics.** On a compact manifold, for a measure finite on
compact sets, let the fibres of `V` and `W` carry Hermitian inner products whose real parts
`Re ⟪·, ·⟫_ℂ` (`InnerProductSpace.rclikeToReal`) are smooth Riemannian metrics. A complex-linear
operator `Q` is a formal adjoint of a complex-linear operator `P` for these real parts exactly when
`∫ ⟪P a, b⟫_ℂ dμ = ∫ ⟪a, Q b⟫_ℂ dμ` for all smooth sections `a` and `b`. -/
theorem isFormalAdjoint_iff_forall_integral_inner_eq [MeasurableSpace M] [OpensMeasurableSpace M]
    [CompactSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hV : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
      IsContMDiffRiemannianBundle I ∞ F V)
    (hW : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (W x)
      IsContMDiffRiemannianBundle I ∞ F' W)
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', W⟯} {Q : Cₛ^∞⟮I; F', W⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, V⟯} :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (W x)
    (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ ↔
      ∀ a b, ∫ x, ⟪P a x, b x⟫_ℂ ∂μ = ∫ x, ⟪a x, Q b x⟫_ℂ ∂μ := by
  -- Put the real fibre metrics `Re ⟪·, ·⟫_ℂ` in scope so that `hV` and `hW` can be used as
  -- instances.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (W x)
  have : IsContMDiffRiemannianBundle I ∞ F V := hV
  have : IsContMDiffRiemannianBundle I ∞ F' W := hW
  rw [isFormalAdjoint_iff_forall_integral_complexInnerSection_eq]
  simp [ContMDiffSection.complexInnerSection_apply, TauCeti.extendRCLike_innerₗ_eq_inner]

end LinearMap
