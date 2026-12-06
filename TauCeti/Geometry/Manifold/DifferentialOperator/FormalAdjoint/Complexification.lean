/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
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
(`LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq`).

This is the form in which the Hodge theory of elliptic complexes of complex bundles takes the
formal adjoints of its operators, and it is how formal adjoints of complexified real operators,
such as the complexified exterior derivative on the bundles `ℂ ⊗ Λᵏ T*M` of complex-valued forms,
are computed from their real formal adjoints.

## Main results

* `LinearMap.IsFormalAdjoint.integral_inner_complexifyLinearMap`: complexifications of formally
  adjoint real operators satisfy the Hermitian adjoint identity, for the Hermitian metrics of the
  complexifications, on pairs of compactly supported sections.
* `LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq`: on a compact
  manifold, real operators are formally adjoint exactly when their complexifications satisfy the
  Hermitian adjoint identity for all sections.

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (adjoints of differential operators between Hermitian bundles).
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2 (the Hermitian
  structure of the complexification of a real Euclidean vector space).
-/

public section

noncomputable section

open MeasureTheory Bundle TauCeti ContMDiffSection
open scoped ContDiff Manifold TensorProduct InnerProductSpace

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
private theorem integral_inner_complexification [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] (g : ContMDiffRiemannianMetric I n F V)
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

namespace LinearMap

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
    ∫ x, ⟪complexifyLinearMap P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, complexifyLinearMap Q v x⟫_ℂ ∂μ := by
  set eV := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    gV.toContinuousRiemannianMetric
  set eW := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    gW.toContinuousRiemannianMetric
  -- Each of the four real pairings of parts is an instance of formal adjunction.
  have key (a : Cₛ^∞⟮I; F, V⟯) (b : Cₛ^∞⟮I; G, W⟯) (ha : IsCompact (eV a).tsupport) :
      ∫ x, ⟪eW (P a) x, eW b x⟫_ℝ ∂μ = ∫ x, ⟪eV a x, eV (Q b) x⟫_ℝ ∂μ := by
    simpa [eV, eW] using h.integral_inner_eq (s := eV a) (t := eW b) (.inl ha)
  rw [integral_inner_complexification gW (.inr hv), integral_inner_complexification gV (.inl hu)]
  simp only [realPartLinearMap_complexifyLinearMap, imaginaryPartLinearMap_complexifyLinearMap]
  obtain ⟨h₁, h₂⟩ := isCompact_tsupport_parts gV hu
  rw [key _ _ h₁, key _ _ h₂, key _ _ h₁, key _ _ h₂]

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

end LinearMap
