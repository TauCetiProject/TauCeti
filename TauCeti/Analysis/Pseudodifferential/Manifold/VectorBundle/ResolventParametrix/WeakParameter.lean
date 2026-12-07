/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix
import TauCeti.Analysis.InnerProductSpace.Complex
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.LowerBound
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Classical
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Topology.VectorBundle.Riemannian.Gram
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The weakly parametric resolvent parametrix of a positive elliptic operator on a bundle

Let `E` be a smooth complex vector bundle over a manifold `M` modelled on `ℝⁿ`, whose fibres carry
real inner products depending continuously on the base point and invariant under multiplication by
`i`, the real parts of a Hermitian metric. Let `P : Γ(E) → Γ(E)` be a classical pseudodifferential
operator of order `d` whose principal symbol `σ_d(P)(x, ξ)` is symmetric and positive definite for
the fibre metric at every nonzero covector, as for a strictly positive formally self-adjoint
elliptic operator (`TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_isFormalAdjoint`,
`TauCeti.IsSectionClassicalElliptic.inner_sectionClassicalPrincipalSymbol_pos`). Seeley's
construction of the complex powers of `P` approximates the normalized resolvent
`(1 - r P)⁻¹ = -λ (P - λ)⁻¹`, `r = 1 / λ`, by parametrices of the weakly parametric calculus of
Grubb and Seeley. This file reads that construction in one chart and one frame of `E`; it is the
bundle form of
`TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add` for
operators on functions.

Let `e` be a chart of the maximal atlas whose source lies in the base set of a trivialization `t`
of `E`, with model fibre a finite-dimensional complex inner product space `V`, and let `φ`, `ψ`,
`ψ₁`, `θ` be cutoffs in the chart target with `ψ = 1` on the support of `φ`, `ψ₁ = 1` near that of
`ψ` and `θ = 1` on that of `ψ₁`. The compression `u ↦ θ · t (P (t⁻¹ ((θ u) ∘ e))) ∘ e⁻¹` of `P` is
the quantization of a classical symbol `a` with values in the operators on `V`
(`TauCeti.exists_quantizeSchwartzValue_eq_apply_chartCutoffSection`).

**Positivity in the frame.** Where `θ = 1`, the principal symbol of `a` is `σ_d(P)` read in the
frame, `t ∘ σ_d(P) ∘ t⁻¹`
(`TauCeti.coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol`).
The frame need not be orthonormal, so this is not self-adjoint on `V`; it is self-adjoint and
positive for the Hermitian metric read in the frame, whose Gram operator `G(y)` on `V` depends
continuously on the position (`Bundle.Trivialization.exists_continuousOn_inner_apply_eq`): the
operators `G(y) a_d(y, η)` are self-adjoint with
`μ ‖η‖ ^ d ‖v‖² ≤ re ⟪G(y) a_d(y, η) v, v⟫` near the support of `ψ`, for some `μ > 0`
(`TauCeti.HomogeneousSymbol.exists_isOpen_mul_le_re_inner_of_pos`). This is the hypothesis under
which `a` agrees near the support of `ψ` with a symbol `p` that is parameter-elliptic for large
spectral parameters in a sector
(`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq_of_isSelfAdjoint_mul`).

**The parametrix**
(`TauCeti.exists_isParameterElliptic_chartCutoffSection_sub_smul_eq_add`).
With `Bₙ(r)` the truncated right parametrix of `1 - r p`
(`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix`), a smooth section `u` of `E`
read as `uφ = φ · t(u ∘ e⁻¹)` (`OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz`) and `g`
the section `t⁻¹ ((θ w) ∘ e)` of the compactly supported `w = ψ₁ · Op(Bₙ(r)) uφ`
(`Bundle.Trivialization.chartCutoffSection`),

`ψ · t((g - r P g) ∘ e⁻¹) = uφ + r Op(ψ τ(r)) uφ`

on the chart target, where the symbols `τ(r)` of order `d - N` give operators
`H^s → H^{s + N - d}` bounded uniformly in `r`. Since `r = 1 / λ`, the local parametrix inverts
`1 - r P` near the support of `φ` up to an error of size `O(‖λ‖⁻¹)` from `H^s` to
`H^{s + N - d}`, for all large spectral parameters in the sector. As for functions, `P` is not
local, so the identity only controls `g - r P g` where `ψ ≠ 0`.

## Main results

* `TauCeti.exists_isParameterElliptic_chartCutoffSection_sub_smul_eq_add`:
  the weakly parametric right parametrix of `1 - r P` in a chart and a frame of `E`, for large
  spectral parameters in a sector.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §9 and §11.
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology Distributions SchwartzMap InnerProductSpace
  RealInnerProductSpace ComplexConjugate

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {d : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t]

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- Where the cutoff `θ` is `1`, the principal symbol of the chart symbol `a` of `P` is the
principal symbol of `P` read in the frame: `t⁻¹ (a_d(y, η) v) = σ_d(P)(x, ξ) (t⁻¹ v)` at
`x = e⁻¹ y`, for the covector `ξ = ⟪η, ·⟫ ∘ de_x`. -/
private theorem symm_coefficient_principal_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {hE : e.source ⊆ t.baseSet}
    {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n V V d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        θ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ u) (e.symm y)))
    {y : CoordinateSpace n} (hy : y ∈ e.target) (hθ : θ y = 1) (η : CoordinateSpace n) (v : V) :
    t.symm (e.symm y) (a.principal.coefficient (y, η) v) =
      sectionClassicalPrincipalSymbol d P (e.symm y)
        ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm y)))
        (t.symm (e.symm y) v) := by
  have hx : e.symm y ∈ t.baseSet := hE (e.map_target hy)
  have h := coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol hP hE ha
    (e.map_target hy) η v
  rw [e.right_inv hy, hθ, mul_one, Complex.ofReal_one, one_smul] at h
  rw [h, ← t.symmL_apply (R := ℂ) hx, t.symmL_continuousLinearMapAt hx]

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **The Gram operator in a chart.** The Gram operators `G(y)` of the fibre metric read in the
frame `t` at the points `e⁻¹ y` of a chart whose source lies in the base set of `t` are
self-adjoint operators on `V`, continuous on the chart target, with
`⟪v, G(y) w⟫ = ⟪t⁻¹ v, t⁻¹ w⟫_ℂ` and `re ⟪G(y) w, v⟫ = ⟪t⁻¹ v, t⁻¹ w⟫`, and they are bounded and
uniformly positive on every compact subset of the chart target. -/
private theorem exists_chartGram [IsContinuousRiemannianBundle V E]
    (hI : ∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ)
    (hE : e.source ⊆ t.baseSet) :
    ∃ G : CoordinateSpace n → V →L[ℂ] V, ContinuousOn G e.target ∧
      (∀ y ∈ e.target, ∀ v w : V, ⟪v, G y w⟫_ℂ =
        Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E (e.symm y)) (t.symm (e.symm y) v))
          (t.symm (e.symm y) w)) ∧
      (∀ y ∈ e.target, ∀ v w : V,
        RCLike.re ⟪G y w, v⟫_ℂ = ⟪t.symm (e.symm y) v, t.symm (e.symm y) w⟫_ℝ) ∧
      (∀ y ∈ e.target, IsSelfAdjoint (G y)) ∧
      ∀ K ⊆ e.target, IsCompact K → ∃ γ B, 0 < γ ∧ ∀ y ∈ K, ‖G y‖ ≤ B ∧
        ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G y v, v⟫_ℂ := by
  have hx : ∀ y ∈ e.target, e.symm y ∈ t.baseSet := fun y hy ↦ hE (e.map_target hy)
  obtain ⟨G₀, hG₀c, hG₀⟩ := t.exists_continuousOn_inner_apply_eq hI
  have hGc : ContinuousOn (fun y ↦ G₀ (e.symm y)) e.target := hG₀c.comp e.continuousOn_symm hx
  have hG (y : CoordinateSpace n) (hy : y ∈ e.target) (v w : V) := hG₀ _ (hx y hy) v w
  have hre (y : CoordinateSpace n) (hy : y ∈ e.target) (v w : V) :
      RCLike.re ⟪G₀ (e.symm y) w, v⟫_ℂ = ⟪t.symm (e.symm y) v, t.symm (e.symm y) w⟫_ℝ := by
    rw [inner_re_symm, hG y hy, RCLike.re_to_complex, re_extendRCLike_innerₗ]
  refine ⟨fun y ↦ G₀ (e.symm y), hGc, hG, hre, fun y hy ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 fun v w ↦ ?_, fun K hKt hK ↦ ?_⟩
  · rw [ContinuousLinearMap.coe_coe, ← inner_conj_symm, hG y hy, hG y hy,
      conj_extendRCLike_innerₗ (hI _)]
  -- Uniform positivity on `K` is the lower bound for the identity symbol of degree `0`.
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hGc.mono hKt)
  obtain ⟨W, -, hKW, -, γ, hγ, hγW⟩ :=
    (HomogeneousSymbol.id (CoordinateSpace n) ℝ V).exists_isOpen_mul_le_re_inner_of_pos
      e.open_target hGc hK hKt fun y hy ξ hξ v hv ↦ by
        rw [HomogeneousSymbol.coefficient_id hξ, ContinuousLinearMap.id_apply, hre y (hKt hy)]
        exact real_inner_self_pos.2 ((t.symm_apply_ne_zero_iff (R := ℂ) (hx y (hKt hy))).2 hv)
  refine ⟨γ, B, hγ, fun y hy ↦ ⟨hB y hy, fun v ↦ ?_⟩⟩
  simpa [HomogeneousSymbol.coefficient_id] using hγW y (hKW hy) 1 one_ne_zero v

/-- **A parameter-elliptic symbol agreeing with the chart symbol.** If the principal symbol of `P`
is symmetric and positive definite for the fibre metric over the support of `ψ₁`, with `ψ₁ = 1`
near the support of `ψ` and `θ = 1` on the support of `ψ₁`, then the symbol `a` of the chart
compression of `P` by `θ` in the frame `t` agrees near the support of `ψ` with a symbol which is
parameter-elliptic for large spectral parameters in a sector. -/
private theorem exists_isParameterElliptic_eq_chartSymbol [IsContinuousRiemannianBundle V E]
    (hI : ∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hsym : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ((sectionClassicalPrincipalSymbol d P (e.symm y) ξ).restrictScalars ℝ).IsSymmetric)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → ∀ v : E (e.symm y), v ≠ 0 →
        0 < ⟪sectionClassicalPrincipalSymbol d P (e.symm y) ξ v, v⟫_ℝ)
    {a : ClassicalSymbol n V V d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        θ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ u) (e.symm y)))
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ p : Symbol n V V d, p.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ) := by
  -- The open set `U` where `ψ₁ = 1` contains the support of `ψ`; there `θ = 1`.
  set U := interior {y | ψ₁ y = 1}
  have hKU : tsupport ψ ⊆ U := fun y hy ↦
    mem_interior_iff_mem_nhds.2 (hψψ₁.filter_mono (nhds_le_nhdsSet hy))
  have hUψ₁ : ∀ y ∈ U, y ∈ tsupport ψ₁ := fun y hy ↦
    subset_tsupport _ (by rw [Function.mem_support, interior_subset hy]; exact one_ne_zero)
  have hUt : ∀ y ∈ U, y ∈ e.target := fun y hy ↦ ψ₁.tsupport_subset (hUψ₁ y hy)
  have hx : ∀ y ∈ e.target, e.symm y ∈ t.baseSet := fun y hy ↦ hE (e.map_target hy)
  -- The Gram operator `G(y)` of the fibre metric read in the frame `t`, at `e⁻¹ y`.
  obtain ⟨G, hGc, hG, hre, hGsa, hGK⟩ := exists_chartGram hI hE
  -- A nonzero frequency gives a nonzero covector.
  have hξ (y : CoordinateSpace n) (hy : y ∈ e.target) {η : CoordinateSpace n} (hη : η ≠ 0) :
      (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm y)) ≠ 0 := fun h0 ↦ hη <|
    (innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.maximalAtlas_subset_of_le (by simp) he)
      (e.map_target hy)).1 h0
  -- A uniform lower bound for `re ⟪G(y) a_d(y, η) v, v⟫` near the support of `ψ`.
  obtain ⟨U', hU', hKU', hU'U, μ, hμ, hμU'⟩ := a.principal.exists_isOpen_mul_le_re_inner_of_pos
    isOpen_interior (hGc.mono hUt) ψ.hasCompactSupport.isCompact hKU fun y hy η hη v hv ↦ by
      have hyU := hKU hy
      rw [hre y (hUt y hyU), symm_coefficient_principal_apply hP ha (hUt y hyU)
        (hψ₁θ y (hUψ₁ y hyU)), real_inner_comm]
      exact hpos y (hUψ₁ y hyU) _ (hξ y (hUt y hyU) hη) _
        ((t.symm_apply_ne_zero_iff (R := ℂ) (hx y (hUt y hyU))).2 hv)
  have hU't : ∀ y ∈ U', y ∈ e.target := fun y hy ↦ hUt y (hU'U hy)
  refine a.exists_isParameterElliptic_inter_ball_eq_of_isSelfAdjoint_mul
    ψ.hasCompactSupport.isCompact hU' hKU' (fun y hy ↦ hGsa y (hU't y hy)) ?_ ?_ hμ hμU' hc hR
  · exact fun K' hK'U' hK' ↦ hGK K' (fun y hy ↦ hU't y (hK'U' hy)) hK'
  · -- `G(y) a_d(y, η)` is self-adjoint, since `σ_d(P)` is symmetric for the fibre metric.
    intro y hy η _
    have hyt := hU't y hy
    have hθ := hψ₁θ y (hUψ₁ y (hU'U hy))
    refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 fun v w ↦ ?_
    rw [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, mul_apply_eq_comp, ← inner_conj_symm,
      hG y hyt, hG y hyt, conj_extendRCLike_innerₗ (hI _),
      symm_coefficient_principal_apply hP ha hyt hθ, symm_coefficient_principal_apply hP ha hyt hθ,
      extendRCLike_innerₗ_apply_eq_of_isSymmetric (hsym y (hUψ₁ y (hU'U hy)) _)]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **A local parametrix identity, read on the bundle.** Let `p` agree with the chart symbol `a`
of `P` over the support of `ψ`, where `θ = 1`, and let `w` be a Schwartz function. If the
quantization of the symbol `1 - r p` satisfies, at the point `y`,
`ψ · Op(1 - r p) w = ψ · uφ + r T` for the reading `uφ = φ · t(u ∘ e⁻¹)` of the section `u`, then
the section `g = t⁻¹ ((θ w) ∘ e)` satisfies `ψ(y) t((g - r P g)(e⁻¹ y)) = uφ(y) + r T`. -/
private theorem smul_continuousLinearMapAt_sub_smul_chartCutoffSection_apply_eq
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {hE : e.source ⊆ t.baseSet}
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) {a : ClassicalSymbol n V V d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        θ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ u) (e.symm y)))
    {p : Symbol n V V d}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ))
    (r : ℂ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : 𝓢(CoordinateSpace n, V))
    (y : CoordinateSpace n) {T : V} (hT : ψ y = 0 → T = 0)
    (hid : ∀ {μ : ℝ} (b : Symbol n V V μ), b.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      (ψ y : ℂ) • quantizeSchwartzValue b.coefficient w y =
        (ψ y : ℂ) • e.sectionCutoffPushforwardSchwartz he t φ
          ((e.symm_image_tsupport_subset_source φ).trans hE) u y + r • T) :
    (ψ y : ℂ) • t.continuousLinearMapAt ℂ (e.symm y)
        ((t.chartCutoffSection he hE θ w - r • P (t.chartCutoffSection he hE θ w)) (e.symm y)) =
      e.sectionCutoffPushforwardSchwartz he t φ ((e.symm_image_tsupport_subset_source φ).trans hE)
        u y + r • T := by
  set uφ := e.sectionCutoffPushforwardSchwartz he t φ
    ((e.symm_image_tsupport_subset_source φ).trans hE) u
  have hψuφ : (ψ y : ℂ) • uφ y = uφ y := by
    rw [OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply]
    by_cases hφy : φ y = 0
    · simp [hφy]
    · simp [hφψ y (subset_tsupport _ hφy)]
  by_cases hψy : ψ y = 0
  · -- Outside the support of `ψ` both sides vanish, since `ψ = 1` on the support of `φ`.
    have hφy : φ y = 0 := by
      by_contra h
      exact one_ne_zero ((hφψ y (subset_tsupport _ h)).symm.trans hψy)
    simp [hψy, hT hψy, uφ, hφy]
  have hy : y ∈ tsupport ψ := subset_tsupport _ hψy
  have hyt : y ∈ e.target := ψ.tsupport_subset hy
  have hxt : e.symm y ∈ t.baseSet := hE (e.map_target hyt)
  obtain ⟨b, hb, hOpb⟩ := p.exists_coefficient_eq_one_sub_smul r
  -- On the chart, `t g = w` and `t (P g) = Op(a) w = Op(p) w`, since `θ = 1` and `p = a` at `y`.
  have hg : t.continuousLinearMapAt ℂ (e.symm y) (t.chartCutoffSection he hE θ w (e.symm y)) =
      w y := by
    rw [t.chartCutoffSection_apply_of_mem he hE _ _ (e.map_target hyt), e.right_inv hyt,
      hθψ y hy, one_smul, ← t.symmL_apply (R := ℂ) hxt, t.continuousLinearMapAt_symmL hxt]
  have hPg : t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ w) (e.symm y)) =
      quantizeSchwartzValue p.coefficient w y := by
    rw [quantizeSchwartzValue_congr_left (hpa y hy) w, ha w y, hθψ y hy, one_smul]
  have hsub : t.continuousLinearMapAt ℂ (e.symm y)
      ((t.chartCutoffSection he hE θ w - r • P (t.chartCutoffSection he hE θ w)) (e.symm y)) =
        quantizeSchwartzValue b.coefficient w y := by
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, map_sub,
      ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, map_smul, hg, hPg, hOpb]
  rw [hsub, hid b hb, hψuφ]

/-- **The weakly parametric right parametrix of `1 - r P` in a chart and a frame of a bundle.**
Let the fibres of `E` carry real inner products depending continuously on the base point and
invariant under multiplication by `i`, and let `P : Γ(E) → Γ(E)` be a classical pseudodifferential
operator of order `d`. Let `e` be a chart of the maximal atlas whose source lies in the base set of
a trivialization `t` of `E`, and `φ`, `ψ`, `ψ₁`, `θ` cutoffs in its target with `ψ = 1` on the
support of `φ`, `ψ₁ = 1` near the support of `ψ` and `θ = 1` on the support of `ψ₁`. Suppose that
over the support of `ψ₁` the principal symbol `σ_d(P)` is symmetric for the fibre metric and
positive definite at the nonzero covectors. Let `R` be an open set of reciprocal parameters in a
sector `Re r ≤ c ‖r‖` with `c < 1`, and `N ≥ 1`.

Then the compression `u ↦ θ · t (P (t⁻¹ ((θ u) ∘ e))) ∘ e⁻¹` of `P` is the quantization of a
classical symbol `a`, and there are `r₀ > 0`, a symbol `p` of order `d` equal to `a` near the
support of `ψ` and parameter-elliptic on the parameters `r ∈ R` with `‖r‖ < r₀`, and symbols `τ(r)`
of order `d - N` with `Op(ψ τ(r)) : H^s → H^{s + N - d}` bounded uniformly in `r`, such that for
every smooth section `u` of `E`, with `uφ = φ · t(u ∘ e⁻¹)`, the function
`w = ψ₁ · Op(Bₙ(r)) uφ` is a Schwartz function, `Bₙ(r)` being the truncated right parametrix of
`1 - r p`, and the section `g = t⁻¹ ((θ w) ∘ e)` satisfies

`ψ(y) t((g - r P g)(e⁻¹ y)) = uφ(y) + r Op(ψ τ(r)) uφ (y)`

for every `y`. -/
theorem exists_isParameterElliptic_chartCutoffSection_sub_smul_eq_add
    [IsContinuousRiemannianBundle V E]
    (hI : ∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hsym : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ((sectionClassicalPrincipalSymbol d P (e.symm y) ξ).restrictScalars ℝ).IsSymmetric)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → ∀ v : E (e.symm y), v ≠ 0 →
        0 < ⟪sectionClassicalPrincipalSymbol d P (e.symm y) ξ v, v⟫_ℝ)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) {N : ℕ} (hN : N ≠ 0) :
    ∃ a : ClassicalSymbol n V V d,
      (∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue a.toSymbol.coefficient u y =
          θ y • t.continuousLinearMapAt ℂ (e.symm y)
            (P (t.chartCutoffSection he hE θ u) (e.symm y))) ∧
      ∃ (r₀ : ℝ) (_ : 0 < r₀) (p : Symbol n V V d)
        (hp : p.IsParameterElliptic (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ))
        (τ : (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ) → Symbol n V V (d - N)),
        (∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
        (∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
          (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (ψ.contDiff.smul contDiff_const)).comp
            (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) ∧
        ∀ (r : (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ))
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
          ∃ w : 𝓢(CoordinateSpace n, V),
            ⇑w = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
              (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ V) (ψ₁.contDiff.smul contDiff_const))).comp
                (WeakParameterSymbol.rightNormalizedResolventParametrix p hp N)).toSymbol
                  r.property).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
                    ((e.symm_image_tsupport_subset_source φ).trans hE) u) ∧
            ∀ y : CoordinateSpace n, (ψ y : ℂ) • t.continuousLinearMapAt ℂ (e.symm y)
                ((t.chartCutoffSection he hE θ w - (r : ℂ) • P (t.chartCutoffSection he hE θ w))
                  (e.symm y)) =
              e.sectionCutoffPushforwardSchwartz he t φ
                  ((e.symm_image_tsupport_subset_source φ).trans hE) u y +
                (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
                  (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (ψ.contDiff.smul contDiff_const)).comp
                    (τ r)).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
                      ((e.symm_image_tsupport_subset_source φ).trans hE) u) y := by
  obtain ⟨a, ha⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE hP t hE θ θ
  have hθψ : ∀ y ∈ tsupport ψ, θ y = 1 := fun y hy ↦ hψ₁θ y <| subset_tsupport _ <| by
    rw [Function.mem_support, hψψ₁.self_of_nhdsSet y hy]
    exact one_ne_zero
  obtain ⟨r₀, hr₀, p, hp, hpa⟩ :=
    exists_isParameterElliptic_eq_chartSymbol hI hP he hE hψψ₁ hψ₁θ hsym hpos ha hc hR
  set R' : Opens ℂ := R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ with hR'
  have hp' : p.IsParameterElliptic R' := by
    rwa [hR', Opens.coe_inf, Opens.coe_mk]
  -- The local parametrix identity of the weakly parametric calculus, read on the bundle.
  obtain ⟨τ, hτs, hτ⟩ :=
    WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add
      hp' hN ψ.contDiff ψ.hasCompactSupport ψ₁.contDiff ψ₁.hasCompactSupport hψψ₁
  refine ⟨a, ha, r₀, hr₀, p, hp', τ, hpa, hτs, fun r u ↦ ?_⟩
  set uφ := e.sectionCutoffPushforwardSchwartz he t φ
    ((e.symm_image_tsupport_subset_source φ).trans hE) u
  -- `ψ₁ · Op(Bₙ(r)) uφ` vanishes off the support of `ψ₁`, so it is a Schwartz function `w`.
  set B := ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
    (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ V) (ψ₁.contDiff.smul contDiff_const))).comp
      (WeakParameterSymbol.rightNormalizedResolventParametrix p hp' N)).toSymbol r.property
  have hBc : B.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport ψ₁, ψ₁.hasCompactSupport, fun x hx ξ ↦ by
      simp [B, WeakParameterSymbol.toSymbol_comp, WeakParameterSymbol.toSymbol_ofSymbol,
        image_eq_zero_of_notMem_tsupport hx]⟩
  set w := (hBc.hasCompactSupport_quantizeSchwartzValue uφ).toSchwartzMap
    (Symbol.contDiff_quantizeSchwartzValue B uφ)
  have hw : ⇑w = quantizeSchwartzValue B.coefficient uφ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  refine ⟨w, hw, fun y ↦ smul_continuousLinearMapAt_sub_smul_chartCutoffSection_apply_eq hφψ hθψ
    ha (fun y hy ↦ hpa.self_of_nhdsSet y hy) r u w y
    (fun h ↦ by simp [h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
    fun b hb ↦ hτ r hb uφ w hw y⟩

end TauCeti
