/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Conjugation
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.Complexification.Basic

/-!
# Formal adjoints of complexified operators between Riemannian bundles

Let `V` and `W` be real vector bundles over a manifold `M` with Riemannian metrics `g` and `h`,
let `μ` be a measure on `M`, and let `P : Γ(V) → Γ(W)` and `Q : Γ(W) → Γ(V)` be real-linear
operators on smooth sections. Formal adjunction for the metrics `g` and `h` is
`LinearMap.IsFormalAdjoint` for the copies `TauCeti.WithFiberMetric` of `V` and `W` carrying them:
`∫ h(P s, t) dμ = ∫ g(s, Q t) dμ` whenever `s` or `t` has compact support.

The complexifications `P_ℂ` and `Q_ℂ` (`ContMDiffSection.complexifyLinearMap`) act on the sections
of the complexified bundles `ℂ ⊗ V` and `ℂ ⊗ W` by `P` and `Q` on real and imaginary parts. These
bundles carry the Hermitian metrics of the complexifications of `g` and `h`
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`),

`⟪s + i t, s' + i t'⟫ = g(s, s') + g(t, t') + i (g(s, t') - g(t, s'))`.

This file shows that if `P` and `Q` are formally adjoint for `g` and `h`, then `P_ℂ` and `Q_ℂ`
satisfy the Hermitian adjoint identity

`∫ ⟪P_ℂ u, v⟫ dμ = ∫ ⟪u, Q_ℂ v⟫ dμ`

for compactly supported sections `u` of `ℂ ⊗ V` and `v` of `ℂ ⊗ W` (both supports compact)
(`LinearMap.IsFormalAdjoint.integral_inner_complexifyLinearMap`). Expanding `u` and `v` into real
and imaginary parts, the real part of `⟪P_ℂ u, v⟫` is a sum of two real pairings `h(P a, c)` and
its imaginary part a difference of two, so the identity follows from four real ones. Conversely,
on sections `1 ⊗ s` and `1 ⊗ t` included from the real bundles the Hermitian pairing is the real
one; so on a compact manifold, formal adjunction of `P` and `Q` is equivalent to the Hermitian
adjoint identity for all sections
(`LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq`). If neither `P` nor
`Q` enlarges supports, as differential operators do, then neither do their complexifications
(`ContMDiffSection.tsupport_complexifyLinearMap_apply_subset`), and the Hermitian adjoint identity
holds as soon as one of `u` and `v` has compact support
(`LinearMap.IsFormalAdjoint.integral_inner_complexifyLinearMap_of_tsupport_subset`), on any
manifold.

This is the form in which the Hodge theory of elliptic complexes of complex bundles takes the
formal adjoints of its operators, and it is how formal adjoints of complexified real operators,
such as the complexified exterior derivative on the bundles `ℂ ⊗ Λᵏ T*M` of complex-valued forms,
are computed from their real formal adjoints.

The first Hermitian adjoint identity above needs both supports compact but no hypothesis on `P`
and `Q`. The one-support version has a counterpart, again for operators not enlarging supports, on
bundles whose fibre inner products are already given by the Riemannian metrics `g_V` and `g_W` (so
that `LinearMap.IsFormalAdjoint` is formal adjunction for them directly). Then the complexified
operators satisfy

`∫ g_ℂ(P_ℂ σ, τ) dμ = ∫ g_ℂ(σ, Q_ℂ τ) dμ` and `∫ ⟪P_ℂ σ, τ⟫_ℂ dμ = ∫ ⟪σ, Q_ℂ τ⟫_ℂ dμ`

for all smooth sections `σ` of `ℂ ⊗ V` and `τ` of `ℂ ⊗ W` one of which has compact support, both
for the complexified metrics `g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')`
(`Bundle.ContMDiffRiemannianMetric.complexification`) and for the Hermitian metrics. Writing
`σ = σ₁ + i σ₂` and `τ = τ₁ + i τ₂`, the pairing `g_ℂ(P_ℂ σ, τ)` is
`g_W(P σ₁, τ₁) + g_W(P σ₂, τ₂)`, so the first identity follows from the real ones for the real
parts and for the imaginary parts. This is the bundle version of the identity for the
complexifications of formal transposes of operators on functions,
`LinearMap.IsFormalTranspose.integral_inner_complexifyLinearMap`, and its proof follows the same
route. The Hermitian metric is `⟪v, w⟫_ℂ = g_ℂ(v, w) + i g_ℂ(i v, w)`
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace_inner_eq_complexification`)
and `i P_ℂ σ = P_ℂ (i σ)`, so the second identity is the first one applied to `σ` and to `i σ`.

## Main results

* `LinearMap.IsFormalAdjoint.integral_inner_complexifyLinearMap`: complexifications of formally
  adjoint real operators satisfy the Hermitian adjoint identity, for the Hermitian metrics of the
  complexifications, on pairs of compactly supported sections.
* `LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq`: on a compact
  manifold, real operators are formally adjoint exactly when their complexifications satisfy the
  Hermitian adjoint identity for all sections.
* `LinearMap.forall_integral_inner_complexifyLinearMap_eq_iff`: the same equivalence with the real
  identity written as `∫ h(P u, v) dμ = ∫ g(u, Q v) dμ`, without the copies of `V` and `W`.
* `LinearMap.forall_re_integral_inner_complexifyLinearMap_nonneg_iff`: on a compact manifold, a real
  operator is nonnegative exactly when its complexification is.
* `ContMDiffSection.integral_inner_complexification`: the integral of the Hermitian pairing in terms
  of the real pairings of real and imaginary parts.
* `ContMDiffSection.integrable_inner_complexification`: the Hermitian pairing of two smooth
  sections of `ℂ ⊗ V`, one of which has compact support, is integrable.
* `ContMDiffSection.forall_integral_inner_intrinsicConj_eq_iff`: two operators satisfy the Hermitian
  adjoint identity exactly when their conjugates do.
* `LinearMap.IsFormalAdjoint.integral_inner_complexifyLinearMap_of_tsupport_subset`: for operators
  not enlarging supports, the Hermitian adjoint identity for the Hermitian metrics of the
  complexifications of `gV` and `gW` when one of the two sections has compact support.
* `LinearMap.IsFormalAdjoint.integral_complexification_inner_complexifyLinearMap`: for operators
  not enlarging supports, the adjoint identity for the complexified metrics `g_ℂ` when one of the
  two sections has compact support.
* `LinearMap.IsFormalAdjoint.integral_complexificationInnerProductSpace_inner_complexifyLinearMap`:
  for operators not enlarging supports, the Hermitian adjoint identity when one of the two
  sections has compact support.

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (adjoints of differential operators between Hermitian bundles).
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2 (the Hermitian
  structure of the complexification of a real Euclidean vector space).
-/

public section

noncomputable section

open MeasureTheory Bundle TauCeti ContMDiffSection
open scoped ComplexConjugate ContDiff Manifold TensorProduct InnerProductSpace

section WithFiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {W : M → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]

/-- The Hermitian pairing of two smooth sections of `ℂ ⊗ V`, for the Hermitian metric of the
complexification of `g`, in terms of the real pairings of their real and imaginary parts, read
on the copy of `V` carrying `g`. -/
private theorem inner_complexification_apply (g : ContMDiffRiemannianMetric I n F V)
    (s t : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) (x : M) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    let e := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) g.toContinuousRiemannianMetric
    ⟪s x, t x⟫_ℂ =
      ((⟪e (realPartLinearMap I F ∞ V s) x, e (realPartLinearMap I F ∞ V t) x⟫_ℝ +
          ⟪e (imaginaryPartLinearMap I F ∞ V s) x, e (imaginaryPartLinearMap I F ∞ V t) x⟫_ℝ :
            ℝ) : ℂ) +
        Complex.I *
          ((⟪e (realPartLinearMap I F ∞ V s) x, e (imaginaryPartLinearMap I F ∞ V t) x⟫_ℝ -
            ⟪e (imaginaryPartLinearMap I F ∞ V s) x, e (realPartLinearMap I F ∞ V t) x⟫_ℝ :
              ℝ) : ℂ) := by
  simp only [WithFiberMetric.contMDiffSectionEquiv_apply, WithFiberMetric.inner_toWithFiberMetric,
    realPartLinearMap_apply, imaginaryPartLinearMap_apply]
  exact g.complexificationInnerProductSpace_inner x (s x) (t x)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- The real and imaginary parts of a compactly supported section of `ℂ ⊗ V`, read on the copy of
`V` carrying a metric `g`, have compact support. -/
private theorem isCompact_tsupport_parts (g : ContMDiffRiemannianMetric I n F V)
    {σ : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯} (hσ : IsCompact σ.tsupport) :
    IsCompact (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        g.toContinuousRiemannianMetric (realPartLinearMap I F ∞ V σ)).tsupport ∧
      IsCompact (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        g.toContinuousRiemannianMetric (imaginaryPartLinearMap I F ∞ V σ)).tsupport := by
  simp only [WithFiberMetric.tsupport_contMDiffSectionEquiv]
  exact ⟨hσ.of_isClosed_subset (isClosed_tsupport _) (tsupport_realPartLinearMap_subset σ),
    hσ.of_isClosed_subset (isClosed_tsupport _) (tsupport_imaginaryPartLinearMap_subset σ)⟩

/-- The integral of the Hermitian pairing of two smooth sections of `ℂ ⊗ V`, one of which has
compact support, in terms of the integrals of the real pairings of their real and imaginary
parts. -/
theorem ContMDiffSection.integral_inner_complexification [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (g : ContMDiffRiemannianMetric I n F V)
    {s t : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯}
    (hst : IsCompact s.tsupport ∨ IsCompact t.tsupport) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    let e := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) g.toContinuousRiemannianMetric
    ∫ x, ⟪s x, t x⟫_ℂ ∂μ =
      ((∫ x, ⟪e (realPartLinearMap I F ∞ V s) x, e (realPartLinearMap I F ∞ V t) x⟫_ℝ ∂μ +
          ∫ x, ⟪e (imaginaryPartLinearMap I F ∞ V s) x,
            e (imaginaryPartLinearMap I F ∞ V t) x⟫_ℝ ∂μ : ℝ) : ℂ) +
        Complex.I *
          ((∫ x, ⟪e (realPartLinearMap I F ∞ V s) x,
              e (imaginaryPartLinearMap I F ∞ V t) x⟫_ℝ ∂μ -
            ∫ x, ⟪e (imaginaryPartLinearMap I F ∞ V s) x,
              e (realPartLinearMap I F ∞ V t) x⟫_ℝ ∂μ : ℝ) : ℂ) := by
  intro e
  -- The four real pairings of parts are integrable, as one factor of each has compact support.
  have hc {σ : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯} (hσ : IsCompact σ.tsupport) :=
    isCompact_tsupport_parts g hσ
  have i₁₁ := integrable_inner (μ := μ) (hst.imp (hc · |>.1) (hc · |>.1))
  have i₂₂ := integrable_inner (μ := μ) (hst.imp (hc · |>.2) (hc · |>.2))
  have i₁₂ := integrable_inner (μ := μ) (hst.imp (hc · |>.1) (hc · |>.2))
  have i₂₁ := integrable_inner (μ := μ) (hst.imp (hc · |>.2) (hc · |>.1))
  simp only [inner_complexification_apply g s t]
  rw [integral_add (i₁₁.add i₂₂).ofReal ((i₁₂.sub i₂₁).ofReal.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, integral_add i₁₁ i₂₂, integral_sub i₁₂ i₂₁]

/-- The Hermitian pairing `x ↦ ⟪s x, t x⟫` of two smooth sections of `ℂ ⊗ V`, for the Hermitian
metric of the complexification of a Riemannian metric `g`, is integrable for every measure finite on
compact sets when one of the two sections has compact support. -/
theorem ContMDiffSection.integrable_inner_complexification [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (g : ContMDiffRiemannianMetric I n F V)
    {s t : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯}
    (hst : IsCompact s.tsupport ∨ IsCompact t.tsupport) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    Integrable (fun x ↦ ⟪s x, t x⟫_ℂ) μ := by
  let _ := fun x ↦ g.complexificationNormedAddCommGroup x
  let _ := fun x ↦ g.complexificationInnerProductSpace x
  -- `ContMDiffSection.integrable_inner_complex` asks for the real structure that the fibres get
  -- from their complex inner product space structure (`NormedSpace.complexToReal`), which
  -- `VectorBundle.restrictScalars` provides. On `ℂ ⊗[ℝ] V x` this real structure agrees
  -- definitionally, but not reducibly, with the tensor-product `Module ℝ`, so it is installed in
  -- its place.
  let _ : ∀ x, Module ℝ (ℂ ⊗[ℝ] V x) := fun x ↦
    (NormedSpace.complexToReal (E := ℂ ⊗[ℝ] V x)).toModule
  have _ : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  refine ContMDiffSection.integrable_inner_complex ?_ hst
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (ℂ ⊗[ℝ] V x)
  have := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  exact IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)

namespace LinearMap

/-- The common core of the Hermitian adjoint identities for complexified formal adjoints: the
identity holds as soon as each of the three Hermitian pairings `⟪P_ℂ u, v⟫`, `⟪u, Q_ℂ v⟫` and
`⟪u, v⟫` has a factor with compact support. -/
private theorem IsFormalAdjoint.integral_inner_complexifyLinearMap_of_isCompact_or
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {gV : ContMDiffRiemannianMetric I n F V} {gW : ContMDiffRiemannianMetric I n G W}
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {Q : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
    (h : ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {u : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯}
    {v : Cₛ^∞⟮I; Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯}
    (hPuv : IsCompact (complexifyLinearMap P u).tsupport ∨ IsCompact v.tsupport)
    (huQv : IsCompact u.tsupport ∨ IsCompact (complexifyLinearMap Q v).tsupport)
    (huv : IsCompact u.tsupport ∨ IsCompact v.tsupport) :
    letI := fun x ↦ gV.complexificationNormedAddCommGroup x
    letI := fun x ↦ gV.complexificationInnerProductSpace x
    letI := fun x ↦ gW.complexificationNormedAddCommGroup x
    letI := fun x ↦ gW.complexificationInnerProductSpace x
    ∫ x, ⟪complexifyLinearMap P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, complexifyLinearMap Q v x⟫_ℂ ∂μ := by
  set eV := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    gV.toContinuousRiemannianMetric
  set eW := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    gW.toContinuousRiemannianMetric
  -- Each of the four real pairings of parts is an instance of formal adjunction.
  have key (a : Cₛ^∞⟮I; F, V⟯) (b : Cₛ^∞⟮I; G, W⟯)
      (hab : IsCompact (eV a).tsupport ∨ IsCompact (eW b).tsupport) :
      ∫ x, ⟪eW (P a) x, eW b x⟫_ℝ ∂μ = ∫ x, ⟪eV a x, eV (Q b) x⟫_ℝ ∂μ := by
    simpa [eV, eW] using h.integral_inner_eq (s := eV a) (t := eW b) hab
  rw [integral_inner_complexification gW hPuv, integral_inner_complexification gV huQv]
  simp only [realPartLinearMap_complexifyLinearMap, imaginaryPartLinearMap_complexifyLinearMap]
  rcases huv with hu | hv
  · obtain ⟨h₁, h₂⟩ := isCompact_tsupport_parts gV hu
    rw [key _ _ (.inl h₁), key _ _ (.inl h₂), key _ _ (.inl h₁), key _ _ (.inl h₂)]
  · obtain ⟨h₁, h₂⟩ := isCompact_tsupport_parts gW hv
    rw [key _ _ (.inr h₁), key _ _ (.inr h₂), key _ _ (.inr h₂), key _ _ (.inr h₁)]

/-- **Complexified formal adjoints satisfy the Hermitian adjoint identity.** Let `Q` be a formal
adjoint of `P` for the Riemannian metrics `gV` on `V` and `gW` on `W` and the measure `μ`, that
is, on the copies of `V` and `W` carrying these metrics. Then their complexifications satisfy the
Hermitian adjoint identity for the Hermitian metrics of the complexifications of `gV` and `gW`:
`∫ ⟪P_ℂ u, v⟫ dμ = ∫ ⟪u, Q_ℂ v⟫ dμ` for sections `u` of `ℂ ⊗ V` and `v` of `ℂ ⊗ W` that are both
compactly supported. -/
theorem IsFormalAdjoint.integral_inner_complexifyLinearMap [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {gV : ContMDiffRiemannianMetric I n F V} {gW : ContMDiffRiemannianMetric I n G W}
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {Q : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
    (h : ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {u : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯}
    {v : Cₛ^∞⟮I; Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯}
    (hu : IsCompact u.tsupport) (hv : IsCompact v.tsupport) :
    letI := fun x ↦ gV.complexificationNormedAddCommGroup x
    letI := fun x ↦ gV.complexificationInnerProductSpace x
    letI := fun x ↦ gW.complexificationNormedAddCommGroup x
    letI := fun x ↦ gW.complexificationInnerProductSpace x
    ∫ x, ⟪complexifyLinearMap P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, complexifyLinearMap Q v x⟫_ℂ ∂μ :=
  h.integral_inner_complexifyLinearMap_of_isCompact_or (.inr hv) (.inl hu) (.inl hu)

/-- **Formal adjunction through complexification.** On a compact manifold, the real operators `P`
and `Q` are formally adjoint for the Riemannian metrics `gV` on `V` and `gW` on `W` and the
measure `μ` exactly when their complexifications satisfy `∫ ⟪P_ℂ u, v⟫ dμ = ∫ ⟪u, Q_ℂ v⟫ dμ`
for all smooth sections `u` of `ℂ ⊗ V` and `v` of `ℂ ⊗ W`, for the Hermitian metrics of the
complexifications of `gV` and `gW`. -/
theorem isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {gV : ContMDiffRiemannianMetric I n F V} {gW : ContMDiffRiemannianMetric I n G W}
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {Q : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯} :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).symm.toLinearMap) μ ↔
      letI := fun x ↦ gV.complexificationNormedAddCommGroup x
      letI := fun x ↦ gV.complexificationInnerProductSpace x
      letI := fun x ↦ gW.complexificationNormedAddCommGroup x
      letI := fun x ↦ gW.complexificationInnerProductSpace x
      ∀ (u : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯)
        (v : Cₛ^∞⟮I; Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯),
        ∫ x, ⟪complexifyLinearMap P u x, v x⟫_ℂ ∂μ =
          ∫ x, ⟪u x, complexifyLinearMap Q v x⟫_ℂ ∂μ := by
  refine ⟨fun h u v ↦ h.integral_inner_complexifyLinearMap (isClosed_tsupport u).isCompact
    (isClosed_tsupport v).isCompact, fun h ↦ isFormalAdjoint_iff.2 fun s t _ ↦ ?_⟩
  set eV := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    gV.toContinuousRiemannianMetric
  set eW := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    gW.toContinuousRiemannianMetric
  -- On sections `1 ⊗ s` and `1 ⊗ t` included from the real bundles, the Hermitian pairing is the
  -- real pairing.
  have h₁ := h (oneTmulLinearMap I F ∞ V (eV.symm s)) (oneTmulLinearMap I G ∞ W (eW.symm t))
  simp only [inner_complexification_apply, complexifyLinearMap_oneTmulLinearMap,
    realPartLinearMap_oneTmulLinearMap, imaginaryPartLinearMap_oneTmulLinearMap, map_zero,
    coe_zero, Pi.zero_apply, inner_zero_left, inner_zero_right, add_zero, sub_zero,
    Complex.ofReal_zero, mul_zero, integral_complex_ofReal, Complex.ofReal_inj] at h₁
  simpa [eV, eW] using h₁

/-- **Adjoint identities through complexification.** On a compact manifold, the real operators `P`
and `Q` satisfy `∫ gW(P u, v) dμ = ∫ gV(u, Q v) dμ` for all smooth sections exactly when their
complexifications satisfy `∫ ⟪P_ℂ u, v⟫ dμ = ∫ ⟪u, Q_ℂ v⟫ dμ` for all smooth sections, for the
Hermitian metrics of the complexifications of `gV` and `gW`. -/
theorem forall_integral_inner_complexifyLinearMap_eq_iff [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {gV : ContMDiffRiemannianMetric I n F V} {gW : ContMDiffRiemannianMetric I n G W}
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {Q : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯} :
    letI := fun x ↦ gV.complexificationNormedAddCommGroup x
    letI := fun x ↦ gV.complexificationInnerProductSpace x
    letI := fun x ↦ gW.complexificationNormedAddCommGroup x
    letI := fun x ↦ gW.complexificationInnerProductSpace x
    (∀ (u : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯)
        (v : Cₛ^∞⟮I; Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯),
        ∫ x, ⟪complexifyLinearMap P u x, v x⟫_ℂ ∂μ =
          ∫ x, ⟪u x, complexifyLinearMap Q v x⟫_ℂ ∂μ) ↔
      ∀ u v, ∫ x, gW.inner x (P u x) (v x) ∂μ = ∫ x, gV.inner x (u x) (Q v x) ∂μ := by
  rw [← isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq, isFormalAdjoint_iff]
  set eV := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    gV.toContinuousRiemannianMetric
  set eW := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    gW.toContinuousRiemannianMetric
  refine ⟨fun h u v ↦ ?_, fun h s t _ ↦ ?_⟩
  · simpa [eV, eW] using h (eV u) (eW v) (.inl (ContMDiffSection.isClosed_tsupport _).isCompact)
  · obtain ⟨u, rfl⟩ := eV.surjective s
    obtain ⟨v, rfl⟩ := eW.surjective t
    simpa [eV, eW] using h u v

/-- **Nonnegativity through complexification.** On a compact manifold, a real operator `P` satisfies
`0 ≤ ∫ g(P u, u) dμ` for all smooth sections of `V` exactly when its complexification satisfies
`0 ≤ re ∫ ⟪P_ℂ u, u⟫ dμ` for all smooth sections of `ℂ ⊗ V`, for the Hermitian metric of the
complexification of `g`. -/
theorem forall_re_integral_inner_complexifyLinearMap_nonneg_iff [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {g : ContMDiffRiemannianMetric I n F V} {P : Module.End ℝ Cₛ^∞⟮I; F, V⟯} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    (∀ u : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯,
      0 ≤ RCLike.re (∫ x, ⟪complexifyLinearMap P u x, u x⟫_ℂ ∂μ)) ↔
      ∀ u, 0 ≤ ∫ x, g.inner x (P u x) (u x) ∂μ := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  have key (u : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
      RCLike.re (∫ x, ⟪complexifyLinearMap P u x, u x⟫_ℂ ∂μ) =
        ∫ x, g.inner x (P (realPartLinearMap I F ∞ V u) x) (realPartLinearMap I F ∞ V u x) ∂μ +
          ∫ x, g.inner x (P (imaginaryPartLinearMap I F ∞ V u) x)
            (imaginaryPartLinearMap I F ∞ V u x) ∂μ := by
    rw [integral_inner_complexification g (.inl (ContMDiffSection.isClosed_tsupport _).isCompact)]
    simp [-realPartLinearMap_apply, -imaginaryPartLinearMap_apply]
  refine ⟨fun h u ↦ ?_, fun h u ↦ (key u).symm ▸ add_nonneg (h _) (h _)⟩
  have h₁ := h (oneTmulLinearMap I F ∞ V u)
  rw [key] at h₁
  simpa using h₁

/-- **Complexified formal adjoints satisfy the Hermitian adjoint identity, one support compact.**
Let `Q` be a formal adjoint of `P` for the Riemannian metrics `gV` on `V` and `gW` on `W` and the
measure `μ`, neither operator enlarging supports, as differential operators do. Then their
complexifications satisfy `∫ ⟪P_ℂ u, v⟫ dμ = ∫ ⟪u, Q_ℂ v⟫ dμ` for the Hermitian metrics of the
complexifications of `gV` and `gW`, for smooth sections `u` of `ℂ ⊗ V` and `v` of `ℂ ⊗ W` one of
which has compact support. -/
theorem IsFormalAdjoint.integral_inner_complexifyLinearMap_of_tsupport_subset
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {gV : ContMDiffRiemannianMetric I n F V} {gW : ContMDiffRiemannianMetric I n G W}
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {Q : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
    (h : ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hP : ∀ s, (P s).tsupport ⊆ s.tsupport) (hQ : ∀ t, (Q t).tsupport ⊆ t.tsupport)
    {u : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯}
    {v : Cₛ^∞⟮I; Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯}
    (huv : IsCompact u.tsupport ∨ IsCompact v.tsupport) :
    letI := fun x ↦ gV.complexificationNormedAddCommGroup x
    letI := fun x ↦ gV.complexificationInnerProductSpace x
    letI := fun x ↦ gW.complexificationNormedAddCommGroup x
    letI := fun x ↦ gW.complexificationInnerProductSpace x
    ∫ x, ⟪complexifyLinearMap P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, complexifyLinearMap Q v x⟫_ℂ ∂μ :=
  -- The complexified operators do not enlarge supports either.
  h.integral_inner_complexifyLinearMap_of_isCompact_or
    (huv.imp_left (·.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_complexifyLinearMap_apply_subset hP u)))
    (huv.imp_right (·.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_complexifyLinearMap_apply_subset hQ v))) huv

end LinearMap

/-- **Conjugation preserves adjoint identities.** Two complex-linear operators between the smooth
sections of `ℂ ⊗ V` and `ℂ ⊗ W` satisfy `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for the Hermitian metrics
of the complexifications of `gV` and `gW` exactly when their conjugates `Pᶜ` and `Qᶜ`
(`ContMDiffSection.intrinsicConj`) do: conjugation of sections is antiunitary. -/
theorem ContMDiffSection.forall_integral_inner_intrinsicConj_eq_iff [MeasurableSpace M]
    {μ : Measure M} {gV : ContMDiffRiemannianMetric I n F V}
    {gW : ContMDiffRiemannianMetric I n G W}
    {P : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯ →ₗ[ℂ]
      Cₛ^∞⟮I; Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯}
    {Q : Cₛ^∞⟮I; Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯ →ₗ[ℂ]
      Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯} :
    letI := fun x ↦ gV.complexificationNormedAddCommGroup x
    letI := fun x ↦ gV.complexificationInnerProductSpace x
    letI := fun x ↦ gW.complexificationNormedAddCommGroup x
    letI := fun x ↦ gW.complexificationInnerProductSpace x
    (∀ u v, ∫ x, ⟪intrinsicConj P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, intrinsicConj Q v x⟫_ℂ ∂μ) ↔
      ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ := by
  let := fun x ↦ gV.complexificationNormedAddCommGroup x
  let := fun x ↦ gV.complexificationInnerProductSpace x
  let := fun x ↦ gW.complexificationNormedAddCommGroup x
  let := fun x ↦ gW.complexificationInnerProductSpace x
  have hV (x : M) (a b : ℂ ⊗[ℝ] V x) : ⟪a, tmulConj (V x) b⟫_ℂ = conj ⟪tmulConj (V x) a, b⟫_ℂ := by
    rw [gV.complexificationInnerProductSpace_inner_eq_sesqComplexification,
      gV.complexificationInnerProductSpace_inner_eq_sesqComplexification,
      ← LinearMap.BilinForm.sesqComplexification_tmulConj_tmulConj, tmulConj_tmulConj]
  have hW (x : M) (a b : ℂ ⊗[ℝ] W x) : ⟪tmulConj (W x) a, b⟫_ℂ = conj ⟪a, tmulConj (W x) b⟫_ℂ := by
    rw [gW.complexificationInnerProductSpace_inner_eq_sesqComplexification,
      gW.complexificationInnerProductSpace_inner_eq_sesqComplexification,
      ← LinearMap.BilinForm.sesqComplexification_tmulConj_tmulConj, tmulConj_tmulConj]
  simp only [intrinsicConj_apply, conjEquiv_apply, hV, hW, integral_conj,
    (starRingEnd ℂ).injective.eq_iff]
  simp only [← conjEquiv_apply]
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ h _ _⟩
  obtain ⟨u, rfl⟩ := (conjEquiv I F ∞ V).surjective u
  obtain ⟨v, rfl⟩ := (conjEquiv I G ∞ W).surjective v
  exact h u v

end WithFiberMetric

section FiberInnerProduct

open scoped RealInnerProductSpace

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

/-- Let `Q` be a formal adjoint of `P`, neither enlarging supports. If `σ` or `τ` has compact
support, then the pairings `g_ℂ(P_ℂ σ, τ)` and `g_ℂ(σ, Q_ℂ τ)` for the complexified metrics are
integrable and have the same integral. -/
private theorem IsFormalAdjoint.integrable_and_integral_complexification_inner_complexifyLinearMap
    (h : P.IsFormalAdjoint Q μ) (hP : ∀ s, (P s).tsupport ⊆ s.tsupport)
    (hQ : ∀ t, (Q t).tsupport ⊆ t.tsupport) (hgV : ∀ x v w, gV.inner x v w = ⟪v, w⟫)
    (hgW : ∀ x v w, gW.inner x v w = ⟪v, w⟫) {σ : Γℂ⟮F, V⟯} {τ : Γℂ⟮F', W⟯}
    (hστ : IsCompact σ.tsupport ∨ IsCompact τ.tsupport) :
    Integrable (fun x ↦ gW.complexification.inner x (complexifyLinearMap P σ x) (τ x)) μ ∧
      Integrable (fun x ↦ gV.complexification.inner x (σ x) (complexifyLinearMap Q τ x)) μ ∧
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
  refine ⟨(integrable_inner_apply_left hP hre).add (integrable_inner_apply_left hP him),
    (integrable_inner_apply_right hQ hre).add (integrable_inner_apply_right hQ him), ?_⟩
  rw [integral_add (integrable_inner_apply_left hP hre) (integrable_inner_apply_left hP him),
    integral_add (integrable_inner_apply_right hQ hre) (integrable_inner_apply_right hQ him),
    h.integral_inner_eq hre, h.integral_inner_eq him]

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
      ∫ x, gV.complexification.inner x (σ x) (complexifyLinearMap Q τ x) ∂μ :=
  (h.integrable_and_integral_complexification_inner_complexifyLinearMap hP hQ hgV hgW hστ).2.2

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
  have i₁ := h.integrable_and_integral_complexification_inner_complexifyLinearMap hP hQ hgV hgW hστ
  have i₂ := h.integrable_and_integral_complexification_inner_complexifyLinearMap hP hQ hgV hgW hσ
  have hIσ (x : M) : Complex.I • σ x = (Complex.I • σ) x := by
    rw [coe_smul_of_normedAlgebra, Pi.smul_apply]
  have hIP (x : M) : Complex.I • complexifyLinearMap P σ x =
      complexifyLinearMap P (Complex.I • σ) x := by
    rw [map_smul, coe_smul_of_normedAlgebra, Pi.smul_apply]
  simp only [ContMDiffRiemannianMetric.complexificationInnerProductSpace_inner_eq_complexification,
    hIσ, hIP]
  -- So both sides split into the identities for the complexified metrics at `σ` and at `i σ`.
  rw [integral_add i₁.1.ofReal (i₂.1.ofReal.const_mul _),
    integral_add i₁.2.1.ofReal (i₂.2.1.ofReal.const_mul _), integral_const_mul, integral_const_mul]
  simp only [integral_complex_ofReal]
  rw [i₁.2.2, i₂.2.2]

end LinearMap

end FiberInnerProduct
