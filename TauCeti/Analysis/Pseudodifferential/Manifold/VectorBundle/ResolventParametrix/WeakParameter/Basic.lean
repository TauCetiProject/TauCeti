/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.LowerBound
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Pseudodifferential.Pseudolocality
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Classical
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Cutoff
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
Grubb and Seeley. This file reads that construction in one chart and one frame of `E`, and patches
the local parametrices over finitely many charts and frames of a compact base; it is the bundle form
of `Manifold/ResolventParametrix/WeakParameter/Basic.lean` for operators on functions.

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
(`TauCeti.HomogeneousSymbol.exists_isOpen_mul_le_re_inner_of_pos`). Hence near the support of `ψ`
the symbol `a` is `p + q`, with `p` homogeneous above the radius `2` and parameter-elliptic on every
sector `Re r ≤ c ‖r‖`, `c < 1`, and `q` of order `d - 1`
(`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_chartCutoffSection`), so that
`a` agrees near the support of `ψ` with a symbol that is parameter-elliptic for large spectral
parameters in a sector
(`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq_of_isSelfAdjoint_mul`). More
precisely, `q` is itself classical near the support of `ψ`: for every `k ≥ 1`,
`a = p + b₀ + ⋯ + b_{k-2} + q` there with `q` of order `d - k`, where the `bₗ` are homogeneous of
degree `d - (l + 1)` above the radius `2` and agree there with the homogeneous terms of `a`
(`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection`).
These are the expansions on which Seeley's construction of the powers of `P` runs: only `p` has to
be parameter-elliptic, on the whole sector.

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

**Over a compact base.** For finitely many charts `eᵢ` with sources in the base sets of
trivializations `tᵢ` and cutoffs `φᵢ` whose readings on `M` add up to `1`, the sum `G(r)` of the
local parametrices `gᵢ` (`TauCeti.sectionPatchedRightNormalizedResolventParametrix`) is a right
parametrix of `1 - r P` whose remainder gains `N - d` orders uniformly in the parameters `r ∈ R`
with `‖r‖ < r₀ᵢ` for all `i`: for every real `s`,

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + N - d}(M; E)} ≤ C ‖u‖_{H^s(M; E)}`

in the chart readings of any chart and frame data of `E` whose cutoffs add up to `1`
(`TauCeti.sectionChartReading`)
(in the namespace `TauCeti`,
`exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le`).
As for functions, the part of `gᵢ - r P gᵢ` away from the support of `ψᵢ` is what the local
identity leaves out. With a cutoff `χ` equal to `1` near the support of `φ` and `ψ = 1` near that of
`χ`, it is

`(1 - ψ) (1 - χ) g - r (1 - ψ) P (χ g) - r (1 - ψ) P ((1 - χ) g)`.

In the chart and the frame, `(1 - χ) g` is `t⁻¹ ((1 - χ) θ ψ₁ Op(Bₙ(r)) (φ · t(u ∘ e⁻¹))) ∘ e`,
an operator between cutoffs with disjoint supports, so it maps every `H^s` into every `H^q`
uniformly in `r`
(`TauCeti.Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le`). The
operator `(1 - ψ) P χ` has order `-∞` by pseudolocality
(`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`), and `P` itself loses
only `d` orders (`TauCeti.exists_norm_sectionChartReading_apply_le`). The chart sections
`t⁻¹ ((θ w) ∘ e)` of Schwartz functions `w` are bounded in the chart readings by `w`
(`TauCeti.exists_norm_sectionChartReading_chartCutoffSection_le`).

## Main definitions

* `TauCeti.sectionPatchedRightNormalizedResolventParametrix`: the sum of the local parametrices
  over finitely many charts and frames, a patched quantization
  (`TauCeti.sectionPatchedSymbolQuantization`).

## Main results

* `TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection`: in
  a chart and a frame, the symbol of a positive elliptic operator is a positive model,
  parameter-elliptic on every sector, plus its lower homogeneous terms up to any order.
* `TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_chartCutoffSection`: in a chart
  and a frame, the symbol of a positive elliptic operator is a positive model, parameter-elliptic
  on every sector, plus a symbol of lower order.
* `TauCeti.exists_isParameterElliptic_chartCutoffSection_sub_smul_eq_add`:
  the weakly parametric right parametrix of `1 - r P` in a chart and a frame of `E`, for large
  spectral parameters in a sector.
* `TauCeti.exists_norm_sectionChartReading_sectionPatchedRightNormalizedResolventParametrix_le`:
  the patched parametrix is bounded on every `H^s(M; E)`, uniformly in `r`.
* `exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le`
  (namespace `TauCeti`):
  over a finite atlas of a compact base, the patched parametrix is a right parametrix of `1 - r P`,
  with remainder gaining `N - d` orders uniformly in `r`.
* `TauCeti.exists_norm_sectionChartReading_sub_smul_sub_le_of_hasParameterDecay`: a local
  parametrix built from a symbol that decays in the parameter has an error on `M` controlled by its
  error in the chart, with no bound on `r`.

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
  refine ⟨fun y ↦ G₀ (e.symm y), hGc, fun y hy ↦ hG₀ _ (hx y hy),
    fun y hy ↦ t.re_inner_apply_eq_of_inner_apply_eq (hG₀ _ (hx y hy)),
    fun y hy ↦ t.isSelfAdjoint_of_inner_apply_eq (hI _) (hG₀ _ (hx y hy)), fun K hKt hK ↦ ?_⟩
  -- Bounds on `K` are bounds of `G₀` on the compact image `e⁻¹ K ⊆ t.baseSet`.
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hGc.mono hKt)
  obtain ⟨γ, hγ, hγK⟩ := t.exists_pos_mul_le_re_inner_of_inner_apply_eq hG₀c hG₀
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt))
    (image_subset_iff.2 fun y hy ↦ hx y (hKt hy))
  exact ⟨γ, B, hγ, fun y hy ↦ ⟨hB y hy, hγK _ (mem_image_of_mem _ hy)⟩⟩

/-- **The chart symbol of a positive operator as an expansion around a positive model.** If the
principal symbol of `P` is symmetric and positive definite for the fibre metric over the support of
`ψ₁`, with `ψ₁ = 1` near the support of `ψ` and `θ = 1` on the support of `ψ₁`, let `a` be the
symbol of the chart compression of `P` by `θ` in the frame `t`. Then there are a symbol `p` of order
`d`, homogeneous of degree `d` above the radius `2`, parameter-elliptic on every sector
`Re r ≤ c ‖r‖` with `c < 1`, and equal near the support of `ψ` to the principal symbol of `a` at
the frequencies of norm at least `2`, and symbols `bₗ` of orders `d - (l + 1)`, homogeneous of these
degrees above the radius `2`, where they are the homogeneous terms `a_{d - (l + 1)}` of `a`, such
that for every `k ≥ 1`

`a = p + b₀ + ⋯ + b_{k-2} + q`

near the support of `ψ`, for a symbol `q` of order `d - k` with compact spatial support. The frame
need not be orthonormal: `p` is positive for the fibre metric read in the frame.

These are the expansions whose parametrices invert `1 - r P` uniformly on the whole sector
(`TauCeti.exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add`),
with remainders gaining any prescribed number of orders as `k` grows. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection
    [IsContinuousRiemannianBundle V E]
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
        θ y • t.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE θ u) (e.symm y))) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, 2 ≤ ‖ξ‖ →
        p.coefficient (y, ξ) = a.principal.coefficient (y, ξ)) ∧
      ∃ b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)),
        (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        (∀ l y ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (y, ξ) = (a.term (l + 1)).coefficient (y, ξ)) ∧
        ∀ k : ℕ, k ≠ 0 → ∃ q : Symbol n V V (d - k), q.HasCompactSpatialSupport ∧
          ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, a.toSymbol.coefficient (y, ξ) =
            p.coefficient (y, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (y, ξ) +
              q.coefficient (y, ξ) := by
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
  refine a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_isSelfAdjoint_mul
    ψ.hasCompactSupport.isCompact hU' hKU' (fun y hy ↦ hGsa y (hU't y hy)) ?_ ?_ hμ hμU'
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

/-- **A positive model of the chart symbol.** If the principal symbol of `P` is symmetric and
positive definite for the fibre metric over the support of `ψ₁`, with `ψ₁ = 1` near the support of
`ψ` and `θ = 1` on the support of `ψ₁`, then near the support of `ψ` the symbol `a` of the chart
compression of `P` by `θ` in the frame `t` is `p + q`, where `p` is homogeneous of degree `d` above
the radius `2` and parameter-elliptic on every sector `Re r ≤ c ‖r‖` with `c < 1`, and `q` is a
symbol of order `d - 1` with compact spatial support. This is the case `k = 1` of
`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection`. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_chartCutoffSection
    [IsContinuousRiemannianBundle V E]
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
        θ y • t.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE θ u) (e.symm y))) :
    ∃ p : Symbol n V V d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      ∃ q : Symbol n V V (d - 1), q.HasCompactSpatialSupport ∧
        ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ,
          a.toSymbol.coefficient (y, ξ) = p.coefficient (y, ξ) + q.coefficient (y, ξ) := by
  obtain ⟨p, hph, hpe, -, b, -, -, he'⟩ :=
    exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection hI hP he hE
      hψψ₁ hψ₁θ hsym hpos ha
  obtain ⟨q, hq, hapq⟩ := he' 1 one_ne_zero
  have hord : d - ((1 : ℕ) : ℝ) ≤ d - 1 := by simp
  exact ⟨p, hph, hpe, Symbol.inclusion hord q, hq.inclusion hord,
    hapq.mono fun y hy ξ ↦ by simp [hy ξ, Symbol.coefficient_inclusion]⟩

/-- **A parameter-elliptic symbol agreeing with the chart symbol.** Under the hypotheses of
`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_chartCutoffSection`, the symbol
`a` of the chart compression of `P` by `θ` in the frame `t` agrees near the support of `ψ` with a
symbol which is parameter-elliptic for large spectral parameters in a sector. -/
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
  obtain ⟨p, -, hp, q, hq, hapq⟩ :=
    exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_chartCutoffSection hI hP he hE hψψ₁ hψ₁θ
      hsym hpos ha
  obtain ⟨r₀, hr₀, h⟩ := (hp hc hR).exists_pos_add_inclusion (by linarith : d - 1 < d) hq
  exact ⟨r₀, hr₀, _, h, hapq.mono fun x hx ξ ↦ by simp [hx ξ]⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **A local parametrix identity, read on the bundle.** Let `p` agree with the chart symbol `a`
of `P` over the support of `ψ`, where `θ = 1`, and let `w` be a Schwartz function. If the
quantization of the symbol `1 - r p` satisfies, at the point `y`,
`ψ · Op(1 - r p) w = ψ · uφ + T` for the reading `uφ = φ · t(u ∘ e⁻¹)` of the section `u`, then
the section `g = t⁻¹ ((θ w) ∘ e)` satisfies `ψ(y) t((g - r P g)(e⁻¹ y)) = uφ(y) + T`. -/
theorem smul_continuousLinearMapAt_sub_smul_chartCutoffSection_apply_eq
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {hE : e.source ⊆ t.baseSet}
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) {a : Symbol n V V d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        θ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ u) (e.symm y)))
    {p : Symbol n V V d}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) = a.coefficient (y, ξ))
    (r : ℂ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : 𝓢(CoordinateSpace n, V))
    (y : CoordinateSpace n) {T : V} (hT : ψ y = 0 → T = 0)
    (hid : ∀ {μ : ℝ} (b : Symbol n V V μ), b.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      (ψ y : ℂ) • quantizeSchwartzValue b.coefficient w y =
        (ψ y : ℂ) • e.sectionCutoffPushforwardSchwartz he t φ
          ((e.symm_image_tsupport_subset_source φ).trans hE) u y + T) :
    (ψ y : ℂ) • t.continuousLinearMapAt ℂ (e.symm y)
        ((t.chartCutoffSection he hE θ w - r • P (t.chartCutoffSection he hE θ w)) (e.symm y)) =
      e.sectionCutoffPushforwardSchwartz he t φ ((e.symm_image_tsupport_subset_source φ).trans hE)
        u y + T := by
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
    WeakParameterSymbol.hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp
      ψ₁.contDiff ψ₁.hasCompactSupport _ r.property
  set w := (hBc.hasCompactSupport_quantizeSchwartzValue uφ).toSchwartzMap
    (Symbol.contDiff_quantizeSchwartzValue B uφ)
  have hw : ⇑w = quantizeSchwartzValue B.coefficient uφ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  refine ⟨w, hw, fun y ↦ smul_continuousLinearMapAt_sub_smul_chartCutoffSection_apply_eq hφψ hθψ
    ha (fun y hy ↦ hpa.self_of_nhdsSet y hy) r u w y (T := (r : ℂ) • _)
    (fun h ↦ by simp [h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
    fun b hb ↦ hτ r hb uφ w hw y⟩

/-! ### The parametrix over a compact base -/

section Patching

variable {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)} {s₀ : κ → Trivialization V (π V E)}
  [∀ j, MemTrivializationAtlas (s₀ j)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet} {b₀ : Module.Basis ν ℂ V}

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **A chart-localized symbol of order `m` loses `m` orders on the bundle.** For a symbol `T` of
order `m` vanishing outside a compact set and cutoffs `φ`, `θ` in a chart `e` whose source lies in
the base set of `t`, the section `t⁻¹ ((θ · Op(T) (φ · t(u ∘ e⁻¹))) ∘ e)` has chart readings of
order `r - m` bounded by `C ‖Op(T)‖_{H^r → H^{r - m}}` times those of `u` of order `r`, where `C`
depends neither on `T` nor on `u`. -/
theorem exists_norm_sectionChartReading_chartCutoffSection_quantizeSchwartzValue_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    (φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m : ℝ} (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (T : Symbol n V V m) (hT : T.HasCompactSpatialSupport)
      (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : 𝓢(CoordinateSpace n, V)),
      ⇑w = quantizeSchwartzValue T.coefficient (e.sectionCutoffPushforwardSchwartz he t φ
        ((e.symm_image_tsupport_subset_source φ).trans hE) u) →
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (r - m) (t.chartCutoffSection he hE θ w)‖ ≤
        C * ‖T.quantizeSobolev hT r‖ * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ r u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_sectionChartReading_chartCutoffSection_le (he := hc)
    (ψ := Φ) (t := s₀) (ρ := ρ₀) (hρ := hρ₀) (b := b₀) he hE θ (r - m)
  obtain ⟨C₂, hC₂⟩ := exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le
    (t := s₀) (hρ := hρ₀) (b := b₀) hΦ hρΦ he t φ ((e.symm_image_tsupport_subset_source φ).trans hE)
    r
  refine ⟨C₁ * |C₂|, by positivity, fun T hT u w hw ↦ (hC₁ w).trans ?_⟩
  -- `‖w‖_{H^{r - m}} ≤ ‖Op(T)‖ ‖uφ‖_{H^r}`, and `uφ` is bounded by the chart readings of `u`.
  have hw' : w = (hT.hasCompactSupport_quantizeSchwartzValue _).toSchwartzMap
      (T.contDiff_quantizeSchwartzValue _) :=
    SchwartzMap.ext fun y ↦ by rw [hw, HasCompactSupport.toSchwartzMap_toFun]
  rw [hw', ← hT.quantizeSobolev_toBesselPotentialSpaceCLM]
  exact (mul_le_mul_of_nonneg_left (((T.quantizeSobolev hT r).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hC₂ u).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (norm_nonneg _))) (norm_nonneg _))) hC₁0).trans_eq (by ring)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **The local parametrix identity, read on the bundle.** If in the chart
`ψ · t((G - r P G) ∘ e⁻¹) = φ · t(u ∘ e⁻¹) + c w` for a Schwartz function `w` vanishing where
`ψ = 0`, and `θ = 1` on the support of `ψ`, then on `M`, with `ψ` and `φ` read on `M` through the
chart, `ψ (G - r P G) = φ u + c t⁻¹ ((θ w) ∘ e)`. -/
theorem complexCutoffPullback_one_smul_sub_smul_eq
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ y ∈ tsupport ψ, θ y = 1)
    {G u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {r c : ℂ} {w : 𝓢(CoordinateSpace n, V)}
    (hw : ∀ y, ψ y = 0 → w y = 0)
    (hid : ∀ y, (ψ y : ℂ) • t.continuousLinearMapAt ℂ (e.symm y) ((G - r • P G) (e.symm y)) =
      e.sectionCutoffPushforwardSchwartz he t φ ((e.symm_image_tsupport_subset_source φ).trans hE)
        u y + c • w y) :
    e.complexCutoffPullback he ψ 1 • (G - r • P G) =
      e.complexCutoffPullback he φ 1 • u + c • t.chartCutoffSection he hE θ w := by
  ext x
  by_cases hx : x ∈ e.source
  · have hxt : x ∈ t.baseSet := hE hx
    have h := congrArg (t.symmL ℂ x) (hid (e x))
    -- `e.symm (e x) = x` sits under the dependent section evaluations, so `simp` cannot use it.
    simp only [OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply, ← Complex.coe_smul,
      map_add, map_smul] at h
    rw [e.left_inv hx] at h
    simp only [t.symmL_continuousLinearMapAt hxt] at h
    simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply_of_normedAlgebra,
      ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply,
      t.chartCutoffSection_apply_of_mem he hE _ _ hx,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply,
      e.cutoffPullback_one_apply_of_mem he _ hx]
    refine h.trans ?_
    rw [← t.symmL_apply (R := ℂ) hxt]
    -- Where `ψ = 0`, `w = 0`; where `ψ ≠ 0`, `θ = 1`.
    by_cases hψx : ψ (e x) = 0
    · simp [hw _ hψx]
    · rw [hθψ _ (subset_tsupport _ hψx), one_smul]
  · simp [ContMDiffSection.smul_apply_of_normedAlgebra,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hx,
      t.chartCutoffSection_apply_of_notMem he hE _ _ hx]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **The error of a local parametrix, decomposed.** If `ψ (G - r P G) = φ u + c T` and `ψ = 1` on
the support of `χ` (`χ ψ = χ`), then
`G - r P G - φ u = c T + (1 - ψ) (1 - χ) G - r (1 - ψ) P (χ G) - r (1 - ψ) P ((1 - χ) G)`. -/
private theorem sub_smul_sub_eq {G T u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {ψ' χ' φ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {r c : ℂ}
    (ha : ψ' • (G - r • P G) = φ' • u + c • T) (hc : χ' * ψ' = χ') :
    G - r • P G - φ' • u = c • T + (1 - ψ') • ((1 - χ') • G) - r • ((1 - ψ') • P (χ' • G)) -
      r • ((1 - ψ') • P ((1 - χ') • G)) := by
  have hd : P G = P (χ' • G) + P ((1 - χ') • G) := by
    rw [← map_add, ← add_smul, add_sub_cancel, one_smul]
  ext x
  have hax := congrArg (· x) ha
  have hdx := congrArg (· x) hd
  have hcx := congrArg (· x) hc
  simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_add, Pi.sub_apply, Pi.add_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffSection.coe_smul_of_normedAlgebra,
    Pi.smul_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_one, Pi.mul_apply,
    Pi.one_apply] at hax hdx hcx ⊢
  linear_combination (norm := module) hax - (r * (1 - ψ' x)) • hdx - hcx • G x

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **A local quantization, read on the bundle.** For a weakly parameter-dependent symbol `A` of
frequency order `m` vanishing outside the support of `ψ₁`, the sections `t⁻¹ ((θ w(r, u)) ∘ e)` of
`w(r, u) = Op(A(r)) (φ · t(u ∘ e⁻¹))` lose `m` orders, uniformly in `r`. -/
theorem exists_norm_sectionChartReading_chartCutoffSection_toSymbol_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    (φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {R : Opens ℂ} {m : ℝ} (A : WeakParameterSymbol n R V V d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0) (s : ℝ) :
    ∃ C, ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : 𝓢(CoordinateSpace n, V)),
      ⇑w = quantizeSchwartzValue (A.toSymbol r.property).coefficient
        (e.sectionCutoffPushforwardSchwartz he t φ
          ((e.symm_image_tsupport_subset_source φ).trans hE) u) →
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s - m) (t.chartCutoffSection he hE θ w)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_sectionChartReading_chartCutoffSection_quantizeSchwartzValue_le (hρ₀ := hρ₀)
      (b₀ := b₀) hΦ hρΦ he hE φ θ (m := m) s
  obtain ⟨B, hB⟩ := Symbol.exists_forall_norm_quantizeSobolev_le
    (fun r : R ↦ A.toSymbol r.property) (K := ⟨_, ψ₁.hasCompactSupport.isCompact⟩) hA
    (fun α ↦ A.bddAbove_seminorm_toSymbol _ α []) s
  exact ⟨C * B, fun r u w hw ↦ (hC _ _ u _ hw).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB r) hC0) (norm_nonneg _))⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **Cutting off a local parametrix away from its input, in the chart.** Let
`w = Op(A) (φ · t(u ∘ e⁻¹))` for a symbol `A` vanishing outside the support of `ψ₁`, where
`θ = 1`, and let `κ = (1 - χ) θ` and `χ₂` be compactly supported Schwartz functions with disjoint
supports, `χ₂ = 1` on the support of `φ`. Then `(1 - χ) t⁻¹ ((θ w) ∘ e)` is the section
`t⁻¹ ((θ w') ∘ e)` of `w' = Op(R_K(κ A, χ₂)) (φ · t(u ∘ e⁻¹))`, the quantization of a composition
remainder between separated cutoffs. -/
private theorem one_sub_complexCutoffPullback_smul_chartCutoffSection_eq
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ χ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {κ χ₂ : 𝓢(CoordinateSpace n, ℂ)} (hκ : ∀ y, κ y = ((1 - χ y) * θ y : ℝ))
    (hχ₂c : HasCompactSupport χ₂) (hκχ₂ : Disjoint (tsupport κ) (tsupport χ₂))
    (hχ₂φ : ∀ y ∈ tsupport φ, χ₂ y = 1) {m : ℝ} {A : Symbol n V V m}
    (hA : ∀ x ∉ tsupport ψ₁, ∀ ξ, A.coefficient (x, ξ) = 0) (K : ℕ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {w w' : 𝓢(CoordinateSpace n, V)}
    (hw : ⇑w = quantizeSchwartzValue A.coefficient (e.sectionCutoffPushforwardSchwartz he t φ
      ((e.symm_image_tsupport_subset_source φ).trans hE) u))
    (hw' : ⇑w' = quantizeSchwartzValue ((Symbol.smulLeft (κ.smooth ⊤) A).sharpRemainder _
      (Symbol.hasCompactSpatialSupport_ofSpatial_smul_id (V := V) hχ₂c) K).coefficient
        (e.sectionCutoffPushforwardSchwartz he t φ
          ((e.symm_image_tsupport_subset_source φ).trans hE) u)) :
    (1 - e.complexCutoffPullback he χ 1) • t.chartCutoffSection he hE θ w =
      t.chartCutoffSection he hE θ w' := by
  set uφ := e.sectionCutoffPushforwardSchwartz he t φ
    ((e.symm_image_tsupport_subset_source φ).trans hE) u
  ext x
  by_cases hx : x ∈ e.source
  · have hxt : x ∈ t.baseSet := hE hx
    simp only [ContMDiffSection.smul_apply_of_normedAlgebra,
      t.chartCutoffSection_apply_of_mem he hE _ _ hx]
    rw [hw', Symbol.quantizeSchwartzValue_sharpRemainder_smulLeft_ofSpatial _ hχ₂c hκχ₂ K
        (v := uφ) (w := uφ) fun y ↦ ?_, hκ, ← hw]
    · -- Outside the support of `ψ₁` the quantization of `A` vanishes; on it `θ = 1`.
      by_cases hy : e x ∈ tsupport ψ₁
      · simp only [hψ₁θ _ hy, one_smul, mul_one, ContMDiffMap.coe_sub, ContMDiffMap.coe_one,
          Pi.sub_apply, Pi.one_apply, OpenPartialHomeomorph.complexCutoffPullback_one_apply,
          e.cutoffPullback_one_apply_of_mem he _ hx, Complex.ofReal_sub, Complex.ofReal_one,
          ← t.symmL_apply (R := ℂ) hxt, map_smul]
      · have hw0 : w (e x) = 0 := by
          rw [hw, quantizeSchwartzValue_congr_left (b := (0 : ℂ) • A.coefficient)
            (fun ξ ↦ by rw [Pi.smul_apply, zero_smul, hA _ hy ξ]), quantizeSchwartzValue_smul_left]
          simp
        simp [hw0, ← t.symmL_apply (R := ℂ) hxt]
    · rw [OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply]
      by_cases hφy : φ y = 0
      · simp [hφy]
      · rw [hχ₂φ y (subset_tsupport _ hφy), one_smul]
  · simp [ContMDiffSection.smul_apply_of_normedAlgebra,
      t.chartCutoffSection_apply_of_notMem he hE _ _ hx]

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **The part of a local parametrix away from its input is uniformly smoothing.** Let `w(r, u)` be
`Op(A(r)) (φ · t(u ∘ e⁻¹))` for a weakly parameter-dependent symbol `A` vanishing outside the
support of `ψ₁`, where `θ = 1`, and let `χ = 1` near the support of `φ`. Then
`u ↦ (1 - χ) t⁻¹ ((θ w(r, u)) ∘ e)` maps the chart readings of every order `s` into those of every
order `q`, uniformly in `r`: in the chart it is `(1 - χ) θ Op(A(r)) χ₂ φ` for a cutoff `χ₂ = 1` on
the support of `φ`, between separated cutoffs
(`TauCeti.Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le`). -/
private theorem exists_norm_sectionChartReading_one_sub_smul_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ χ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1) {R : Opens ℂ} {m : ℝ}
    (A : WeakParameterSymbol n R V V d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0)
    (w : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → 𝓢(CoordinateSpace n, V))
    (hw : ∀ r u, ⇑(w r u) = quantizeSchwartzValue (A.toSymbol r.property).coefficient
      (e.sectionCutoffPushforwardSchwartz he t φ ((e.symm_image_tsupport_subset_source φ).trans hE)
        u))
    (s q : ℝ) :
    ∃ C, ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ q
          ((1 - e.complexCutoffPullback he χ 1) • t.chartCutoffSection he hE θ (w r u))‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  -- Separated Schwartz cutoffs: `κ = (1 - χ) θ`, and `χ₂`, equal to `1` on the support of `φ`.
  obtain ⟨κ, χ₂, hκc, hχ₂c, hκχ₂, hκ, hχ₂φ⟩ :=
    TestFunction.exists_disjoint_tsupport_schwartzMap (θ := θ) hχφ
  set K : ℕ := ⌈q - s + m⌉₊
  obtain ⟨B, hB⟩ := Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le
    (a := fun r : R ↦ A.toSymbol r.property) (fun L α β ↦ A.bddAbove_seminorm_toSymbol L α β)
    hκc hχ₂c hκχ₂ K s
  choose hRc hRb using hB
  set uφ := e.sectionCutoffPushforwardSchwartz he t φ
    ((e.symm_image_tsupport_subset_source φ).trans hE)
  -- In the chart, `(1 - χ) θ Op(A(r)) = Op(R_K(κ A(r), χ₂))` on the readings `uφ u`.
  have hS (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :=
    one_sub_complexCutoffPullback_smul_chartCutoffSection_eq he hE hψ₁θ hκ hχ₂c hκχ₂ hχ₂φ
      (fun x hx ξ ↦ hA r x hx ξ) K u (hw r u)
      (funext (HasCompactSupport.toSchwartzMap_toFun
        ((hRc r).hasCompactSupport_quantizeSchwartzValue (uφ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)))
  obtain ⟨D, hD0, hD⟩ :=
    exists_norm_sectionChartReading_chartCutoffSection_quantizeSchwartzValue_le (hρ₀ := hρ₀)
      (b₀ := b₀) hΦ hρΦ he hE φ θ (m := m + 0 - K) s
  -- The remainder gains `K - m ≥ q - s` orders; lower the order with the identity.
  obtain ⟨C₀, hC₀⟩ := exists_norm_sectionChartReading_apply_le (t := s₀) (hρ := hρ₀) (b := b₀)
    (he' := hc) (φ := Φ) (t' := s₀) (χ := ρ₀) (hχ := hρ₀) (b' := b₀) (q := q)
    (s := s - (m + 0 - K))
    id_mem_sectionClassicalPseudodifferentialOperators hΦ hρΦ
    (by linarith [Nat.le_ceil (q - s + m)])
  refine ⟨|C₀| * (D * B), fun r u ↦ ?_⟩
  rw [hS]
  refine ((hC₀ _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hD _ (hRc r) u _ (funext fun y ↦ by
    rw [HasCompactSupport.toSchwartzMap_toFun])).trans ?_) (abs_nonneg _)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRb r) (norm_nonneg _)) hD0

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **The error of one local parametrix on the bundle, with a bounded coefficient.** Let
`G(r) u = t⁻¹ ((θ w(r, u)) ∘ e)` and `H(r) u = t⁻¹ ((θ w₂(r, u)) ∘ e)` for
`w(r, u) = Op(A(r)) (φ · t(u ∘ e⁻¹))` and `w₂(r, u) = Op(B(r)) (φ · t(u ∘ e⁻¹))`, with weakly
parameter-dependent symbols `A` and `B` of frequency orders `m` and `m₂` vanishing outside the
support of `ψ₁`, where `θ = 1`, and with `r G(r) = k(r) H(r)` for a bounded coefficient `k`.
Suppose that `ψ = 1` near the support of `φ` and that on `M`
`ψ (G(r) u - r P G(r) u) = φ u + k(r) T(r) u` with operators `T(r)` bounded from the chart readings
of order `s` to those of order `q` uniformly in `r`. Then so is `G(r) u - r P G(r) u - φ u`. Away
from the support of `ψ`, `G(r)` only contributes through its part away from the support of `φ`,
which is uniformly smoothing, and through `(1 - ψ) P χ`, which has order `-∞` for a cutoff `χ`
between `φ` and `ψ`; there the factor `r` is traded for `k(r)` by passing from `G` to `H`. -/
private theorem exists_norm_sectionChartReading_sub_smul_sub_le_of_smul_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1) {R : Opens ℂ} {m m₂ : ℝ}
    (A : WeakParameterSymbol n R V V d m) (B : WeakParameterSymbol n R V V d m₂)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0)
    (hB : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (B.toSymbol r.property).coefficient (x, ξ) = 0)
    (w w₂ : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → 𝓢(CoordinateSpace n, V))
    (hw : ∀ r u, ⇑(w r u) = quantizeSchwartzValue (A.toSymbol r.property).coefficient
      (e.sectionCutoffPushforwardSchwartz he t φ ((e.symm_image_tsupport_subset_source φ).trans hE)
        u))
    (hw₂ : ∀ r u, ⇑(w₂ r u) = quantizeSchwartzValue (B.toSymbol r.property).coefficient
      (e.sectionCutoffPushforwardSchwartz he t φ ((e.symm_image_tsupport_subset_source φ).trans hE)
        u))
    {ρ : ℝ} {k : R → ℂ} (hk : ∀ r, ‖k r‖ ≤ ρ)
    (hwk : ∀ (r : R) u, (r : ℂ) • t.chartCutoffSection he hE θ (w r u) =
      k r • t.chartCutoffSection he hE θ (w₂ r u))
    (T : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    {s q : ℝ} (hT : ∃ C, ∀ r u, ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ q (T r u)‖ ≤
      C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖)
    (hid : ∀ (r : R) u, e.complexCutoffPullback he ψ 1 • (t.chartCutoffSection he hE θ (w r u) -
      (r : ℂ) • P (t.chartCutoffSection he hE θ (w r u))) =
        e.complexCutoffPullback he φ 1 • u + k r • T r u) :
    ∃ C, ∀ (r : R) u, ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ q
        (t.chartCutoffSection he hE θ (w r u) - (r : ℂ) • P (t.chartCutoffSection he hE θ (w r u)) -
          e.complexCutoffPullback he φ 1 • u)‖ ≤
      C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  -- A cutoff `χ` with `χ = 1` near the support of `φ` and `ψ = 1` near the support of `χ`.
  obtain ⟨χ, hχφ, hχψ, hψχ⟩ := e.exists_complexCutoffPullback_mul_eq_and_disjoint he hφψ
  set ψ' := e.complexCutoffPullback he ψ 1
  set χ' := e.complexCutoffPullback he χ 1
  -- Bounds uniform in `(r, u)` are `O(‖u‖_s)` along `⊤`.
  set N := fun p : R × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ↦
    sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s p.2
  have hop {X : R × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
      {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
      {m' q' : ℝ} (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') (hq' : q ≤ q' - m')
      (hX : (fun p ↦ sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ q' (X p)) =O[⊤] N) :
      (fun p ↦ sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ q (Q (X p))) =O[⊤] N := by
    obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_apply_le (t := s₀) (hρ := hρ₀) (b := b₀)
      (he' := hc) (φ := Φ) (t' := s₀) (χ := ρ₀) (hχ := hρ₀) (b' := b₀) hQ hΦ hρΦ hq'
    exact (Asymptotics.isBigO_top.2 ⟨C, fun p ↦ hC (X p)⟩).trans hX
  have hk' {X : R × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →
      PiLp 2 fun _ : κ × ν ↦ BesselPotentialSpace (CoordinateSpace n) ℂ q 2} (hX : X =O[⊤] N) :
      (fun p ↦ k p.1 • X p) =O[⊤] N := by
    simpa using ((Asymptotics.isBigO_top.2 ⟨ρ, fun p ↦ by simpa using hk p.1⟩ :
      (fun p : R × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ↦ k p.1) =O[⊤] fun _ ↦ (1 : ℝ)).smul hX)
  -- `(1 - χ) G` and `(1 - χ) H` are uniformly smoothing, and `H` loses `m₂` orders.
  have hS := fun {m' : ℝ} (A' : WeakParameterSymbol n R V V d m') hA' w' hw' (q' : ℝ) ↦
    Asymptotics.isBigO_top.2 <| (exists_norm_sectionChartReading_one_sub_smul_le (hρ₀ := hρ₀)
      (b₀ := b₀) hΦ hρΦ he hE hχφ hψ₁θ A' hA' w' hw' s q').imp fun _ hC (p : R × _) ↦ hC p.1 p.2
  have hH : (fun p : R × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ↦
      sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s - m₂)
        (t.chartCutoffSection he hE θ (w₂ p.1 p.2))) =O[⊤] N :=
    Asymptotics.isBigO_top.2 <| (exists_norm_sectionChartReading_chartCutoffSection_toSymbol_le
      (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ he hE φ θ B hB s).imp fun _ hC p ↦ hC p.1 p.2 _ (hw₂ p.1 p.2)
  -- The remainder, `k T`, `(1 - ψ) (1 - χ) G`, `k (1 - ψ) P χ H` with `(1 - ψ) P χ` of order
  -- `-∞`, and `k (1 - ψ) P (1 - χ) H`.
  have hsm :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (s - m₂ - q) (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP hψχ)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_top.1
    ((((hk' (Asymptotics.isBigO_top.2 (hT.imp fun C hC p ↦ hC p.1 p.2))).add
      (hop (smul_mem_sectionClassicalPseudodifferentialOperators
        id_mem_sectionClassicalPseudodifferentialOperators (1 - ψ')) (by simp)
          (hS A hA w hw q))).sub
      (hk' (hop hsm (by linarith) hH))).sub
      (hk' (hop (smul_mem_sectionClassicalPseudodifferentialOperators hP (1 - ψ'))
        (add_sub_cancel_right q d).ge (hS B hB w₂ hw₂ (q + d)))))
  refine ⟨C, fun r u ↦ ?_⟩
  -- A scalar in front of `f P (g x)` moves onto `x`.
  have hsmul (a : ℂ) (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
      (x : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) : a • (f • P (g • x)) = f • P (g • (a • x)) := by
    rw [smul_comm a f, ← map_smul, smul_comm a g]
  -- The factor `r` in front of `P` becomes `k(r)` when `G` is replaced by `H`: move `r` onto `G`,
  -- trade `r G` for `k(r) H`, and move `k(r)` back out.
  have hQ (χ'' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      (r : ℂ) • ((1 - ψ') • P (χ'' • t.chartCutoffSection he hE θ (w r u))) =
        k r • ((1 - ψ') • P (χ'' • t.chartCutoffSection he hE θ (w₂ r u))) := by
    rw [hsmul, hwk, ← hsmul]
  rw [sub_smul_sub_eq (hid r u) hχψ, hQ, hQ]
  simpa [N, map_add, map_sub, map_smul] using hC (r, u)

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **The error of one local parametrix on the bundle, uniformly on an unbounded parameter set.**
Let `G(r) u = t⁻¹ ((θ w(r, u)) ∘ e)` for `w(r, u) = Op(A(r)) (φ · t(u ∘ e⁻¹))`, with a weakly
parameter-dependent symbol `A` of frequency order `m` which vanishes outside the support of `ψ₁`,
where `θ = 1`, and decays in the parameter. Suppose that `ψ = 1` near the support of `φ` and that
on `M`, for every `r ∈ R`, `ψ (G(r) u - r P G(r) u) = φ u + T(r) u`, with no factor `r`, for
operators `T(r)` bounded from the chart readings of order `s` to those of order `q` uniformly in
`r`. Then so is `G(r) u - r P G(r) u - φ u`. Unlike for the truncated parametrix of `1 - r p`, no
bound on `r` is needed: the decay of `A` makes `r G(r)` the section of the quantization of a weakly
parametric symbol of order `m - d`, which absorbs the factor `r` of the terms away from the
support of `ψ`. -/
theorem exists_norm_sectionChartReading_sub_smul_sub_le_of_hasParameterDecay
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1) {R : Opens ℂ} {m : ℝ}
    (A : WeakParameterSymbol n R V V d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0) (hAd : A.HasParameterDecay)
    (w : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → 𝓢(CoordinateSpace n, V))
    (hw : ∀ r u, ⇑(w r u) = quantizeSchwartzValue (A.toSymbol r.property).coefficient
      (e.sectionCutoffPushforwardSchwartz he t φ ((e.symm_image_tsupport_subset_source φ).trans hE)
        u))
    (T : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    {s q : ℝ} (hT : ∃ C, ∀ r u, ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ q (T r u)‖ ≤
      C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖)
    (hid : ∀ (r : R) u, e.complexCutoffPullback he ψ 1 • (t.chartCutoffSection he hE θ (w r u) -
      (r : ℂ) • P (t.chartCutoffSection he hE θ (w r u))) =
        e.complexCutoffPullback he φ 1 • u + T r u) :
    ∃ C, ∀ (r : R) u, ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ q
        (t.chartCutoffSection he hE θ (w r u) - (r : ℂ) • P (t.chartCutoffSection he hE θ (w r u)) -
          e.complexCutoffPullback he φ 1 • u)‖ ≤
      C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  -- `r A(r)` is a weakly parametric symbol `B(r)` of order `m - d`, which vanishes outside the
  -- support of `ψ₁` as `A` does; the coefficient is then `1`.
  obtain ⟨B, hB, hBA⟩ := hAd.exists_quantizeSchwartzValue_eq_smul hA
  exact exists_norm_sectionChartReading_sub_smul_sub_le_of_smul_eq hP hΦ hρΦ he hE hφψ hψ₁θ A B hA
    hB w (fun r u ↦ (r : ℂ) • w r u) hw
    (fun r u ↦ funext fun y ↦ by rw [smul_apply, hw, hBA, Pi.smul_apply])
    (k := fun _ ↦ 1) (fun _ ↦ norm_one.le)
    (fun r u ↦ by rw [Trivialization.chartCutoffSection_smul, one_smul]) T hT
    (fun r u ↦ by rw [one_smul]; exact hid r u)

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **A local remainder in the chart, read on the bundle.** Let `τ(r)` be symbols of order `m` whose
cutoffs `ψ τ(r)` have quantizations bounded on every `H^s` uniformly in `r`, let `θ = 1` on the
support of `ψ`, and let `G(r) u` be sections of `E` satisfying, in the chart and the frame,
`ψ · t((G(r) u - r P G(r) u) ∘ e⁻¹) = uφ + k(r) Op(ψ τ(r)) uφ`, where `uφ = φ · t(u ∘ e⁻¹)`. Then
on `M`, `ψ (G(r) u - r P G(r) u) = φ u + k(r) T(r) u` for operators `T(r)` mapping the chart
readings of order `s` to those of order `s - m`, uniformly in `r`. -/
theorem exists_norm_sectionChartReading_le_and_complexCutoffPullback_one_smul_sub_smul_eq
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) {R : Opens ℂ}
    {m : ℝ} (τ : R → Symbol n V V m)
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C)
    (G : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (k : R → ℂ)
    (hid : ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n),
      (ψ y : ℂ) • t.continuousLinearMapAt ℂ (e.symm y) ((G r u - (r : ℂ) • P (G r u)) (e.symm y)) =
        e.sectionCutoffPushforwardSchwartz he t φ ((e.symm_image_tsupport_subset_source φ).trans hE)
            u y +
          k r • quantizeSchwartzValue ((Symbol.ofSpatial
            (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (ψ.contDiff.smul contDiff_const)).comp
              (τ r)).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
                ((e.symm_image_tsupport_subset_source φ).trans hE) u) y)
    (s : ℝ) :
    ∃ T : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∃ C, ∀ r u, ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s - m) (T r u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖) ∧
      ∀ r u, e.complexCutoffPullback he ψ 1 • (G r u - (r : ℂ) • P (G r u)) =
        e.complexCutoffPullback he φ 1 • u + k r • T r u := by
  set uφ := e.sectionCutoffPushforwardSchwartz he t φ
    ((e.symm_image_tsupport_subset_source φ).trans hE)
  have hψτ (r : R) : ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
      (ψ.contDiff.smul contDiff_const)).comp (τ r)).HasCompactSpatialSupport :=
    ((Symbol.hasCompactSpatialSupport_ofSpatial_iff _).2
      (ψ.hasCompactSupport.mono fun x hx h ↦ hx (by simp [h]))).comp_right (τ r)
  -- The local remainders `wτ`, as Schwartz functions, and their sections `T`.
  set wτ := fun (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ↦
    ((hψτ r).hasCompactSupport_quantizeSchwartzValue (uφ u)).toSchwartzMap
      (Symbol.contDiff_quantizeSchwartzValue _ _)
  have hwτ (r : R) u : ⇑(wτ r u) = _ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  refine ⟨fun r u ↦ t.chartCutoffSection he hE θ (wτ r u), ?_, fun r u ↦
    -- The identity in the chart, read on `M`.
    complexCutoffPullback_one_smul_sub_smul_eq he hE hθψ
      (fun y h ↦ by simp [hwτ, h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
      fun y ↦ by rw [hid r u y, hwτ]⟩
  -- The local remainders lose `m` orders, uniformly in `r`.
  obtain ⟨D, hD0, hD⟩ :=
    exists_norm_sectionChartReading_chartCutoffSection_quantizeSchwartzValue_le (hρ₀ := hρ₀)
      (b₀ := b₀) hΦ hρΦ he hE φ θ (m := 0 + m) s
  obtain ⟨B, hB⟩ := hτ s
  refine ⟨D * B, fun r u ↦ ?_⟩
  have h := (hD _ (hψτ r) u _ (hwτ r u)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB r (hψτ r)) hD0) (norm_nonneg _))
  rwa [zero_add] at h

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **The error of one local parametrix, from its identity in the chart.** Suppose that for every
`r` in a bounded set `R` and every section `u`, with `uφ = φ · t(u ∘ e⁻¹)`, the section
`g = t⁻¹ ((θ w) ∘ e)` of `w = ψ₁ · Op(Bₙ(r)) uφ`, `Bₙ(r)` the truncated right parametrix of
`1 - r p`, satisfies `ψ · t((g - r P g) ∘ e⁻¹) = uφ + r Op(ψ τ(r)) uφ` in the chart, where the
`Op(ψ τ(r))` gain `N - d` orders uniformly in `r`. Then on `M` the error `g - r P g - φ u` gains
`N - d` orders uniformly in `r`, in the chart readings of any chart partition. -/
private theorem exists_norm_sectionChartReading_rightNormalizedResolventParametrix_sub_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {R : Opens ℂ} {ρ : ℝ} (hR : ∀ r ∈ R, ‖r‖ ≤ ρ) {p : Symbol n V V d}
    (hp : p.IsParameterElliptic R) {N : ℕ} (τ : R → Symbol n V V (d - N))
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C)
    (hid : ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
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
                  ((e.symm_image_tsupport_subset_source φ).trans hE) u) y)
    (s : ℝ) :
    ∃ C, ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : 𝓢(CoordinateSpace n, V)),
      ⇑w = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
        (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ V) (ψ₁.contDiff.smul contDiff_const))).comp
          (WeakParameterSymbol.rightNormalizedResolventParametrix p hp N)).toSymbol
            r.property).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
              ((e.symm_image_tsupport_subset_source φ).trans hE) u) →
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + N - d)
          (t.chartCutoffSection he hE θ w - (r : ℂ) • P (t.chartCutoffSection he hE θ w) -
            e.complexCutoffPullback he φ 1 • u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  have hθψ : ∀ y ∈ tsupport ψ, θ y = 1 := fun y hy ↦ hψ₁θ y <| subset_tsupport _ <| by
    rw [Function.mem_support, hψψ₁.self_of_nhdsSet y hy]
    exact one_ne_zero
  -- The local parametrices `w`, with their identities in the chart, read on `M` with local
  -- remainders `T` gaining `N - d` orders.
  choose w hw hid using hid
  obtain ⟨T, hT, hidT⟩ :=
    exists_norm_sectionChartReading_le_and_complexCutoffPullback_one_smul_sub_smul_eq (hρ₀ := hρ₀)
      (b₀ := b₀) hΦ hρΦ he hE hθψ τ hτ (fun r u ↦ t.chartCutoffSection he hE θ (w r u))
      (fun r ↦ (r : ℂ)) hid s
  have hA (r : R) (x : CoordinateSpace n) (hx : x ∉ tsupport ψ₁) (ξ : CoordinateSpace n) :=
    WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
      ψ₁.contDiff (WeakParameterSymbol.rightNormalizedResolventParametrix p hp N) r.property hx ξ
  -- The coefficient of the local remainder is `r` itself, bounded on `R`.
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_sub_smul_sub_le_of_smul_eq hP hΦ hρΦ he hE hφψ
    hψ₁θ _ _ hA hA w w hw hw (k := fun r ↦ (r : ℂ)) (fun r ↦ hR r r.property) (fun _ _ ↦ rfl) T hT
    hidT
  refine ⟨C, fun r u w' hw' ↦ ?_⟩
  obtain rfl : w' = w r u := SchwartzMap.ext fun y ↦ by rw [hw', hw]
  rw [show s + N - d = s - (d - N) by ring]
  exact hC r u

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **Sums of local quantizations of weakly parametric symbols lose `m` orders, uniformly in the
parameter.** Let `eᵢ` be finitely many charts whose sources lie in the base sets of trivializations
`tᵢ` of `E`, with cutoffs `φᵢ`, `θᵢ` in their targets, and let `Aᵢ` be weakly parameter-dependent
symbols of frequency order `m` on sets `Rᵢ`, vanishing outside the supports of cutoffs `ψ₁ᵢ`. Then
the sums `∑ᵢ tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of `wᵢ = Op(Aᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`, the patched
quantizations of the `Aᵢ(r)` (`TauCeti.sectionPatchedSymbolQuantization`), map the chart readings
of order `s` to those of order `s - m`, uniformly in the parameters `r` in every `Rᵢ`. -/
theorem exists_norm_sectionChartReading_sum_chartCutoffSection_toSymbol_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {ψ₁ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {R : ι → Opens ℂ} {m : ℝ}
    (A : ∀ i, WeakParameterSymbol n (R i) V V d m)
    (hA : ∀ i (r : R i) (x : CoordinateSpace n), x ∉ tsupport (ψ₁ i) → ∀ ξ,
      ((A i).toSymbol r.property).coefficient (x, ξ) = 0) (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (w : ι → 𝓢(CoordinateSpace n, V)),
      (∀ i, ⇑(w i) = quantizeSchwartzValue ((A i).toSymbol (hr i)).coefficient
        ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) →
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s - m)
          (∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i))‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  choose C hC using fun i ↦ exists_norm_sectionChartReading_chartCutoffSection_toSymbol_le
    (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ (he i) (hE i) (φ i) (θ i) (A i) (hA i) s
  refine ⟨∑ i, C i, fun r hr u w hw ↦ ?_⟩
  rw [map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i ⟨r, hr i⟩ u (w i) (hw i))

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **The error of a sum of local right parametrices.** If the readings `φᵢ ∘ eᵢ` on `M` of cutoffs
`φᵢ` in charts `eᵢ` add up to `1`, and the errors `gᵢ - r P gᵢ - φᵢ u` of sections `gᵢ` are bounded
by `Cᵢ N` in the chart readings, then the error `∑ᵢ gᵢ - r P (∑ᵢ gᵢ) - u` of their sum is bounded by
`(∑ᵢ Cᵢ) N`: it is the sum of the local errors. -/
theorem norm_sectionChartReading_sum_sub_smul_sub_le {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (g : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (r : ℂ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    {q N : ℝ} {C : ι → ℝ}
    (hg : ∀ i, ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ q
      (g i - r • P (g i) - (e i).complexCutoffPullback (he i) (φ i) 1 • u)‖ ≤ C i * N) :
    ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ q (∑ i, g i - r • P (∑ i, g i) - u)‖ ≤
      (∑ i, C i) * N := by
  have h : ∑ i, g i - r • P (∑ i, g i) - u =
      ∑ i, (g i - r • P (g i) - (e i).complexCutoffPullback (he i) (φ i) 1 • u) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sum_complexCutoffPullback_one_eq_one he φ hφ,
      one_smul, Finset.sum_sub_distrib, map_sum, Finset.smul_sum]
  rw [h, map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hg i)

end Patching

/-- **The patched weakly parametric resolvent parametrix on a bundle.** Let `eᵢ` be finitely many
charts whose sources lie in the base sets of trivializations `tᵢ` of `E`, with cutoffs `φᵢ`, `ψ₁ᵢ`
and `θᵢ` in their targets, and let `pᵢ` be symbols of order `d` with values in the operators on the
model fibre `V`, parameter-elliptic on open sets `Rᵢ` of reciprocal parameters. For `r` in every
`Rᵢ`, the complex-linear operator `G(r)` sends a smooth section `u` of `E` to the sum over `i` of
the sections `tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)`, extended by `0`, of the Schwartz functions
`wᵢ = ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`, where `Bₙ,ᵢ(r)` is the truncated right parametrix of
`1 - r pᵢ` (`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix`): the patched
quantization (`TauCeti.sectionPatchedSymbolQuantization`) of the symbols `ψ₁ᵢ Bₙ,ᵢ(r)`. For the
cutoffs and symbols of
`exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le` it is
a right parametrix of `1 - r P`. -/
def sectionPatchedRightNormalizedResolventParametrix {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ)
    (r : ℂ) (hr : ∀ i, r ∈ R i) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
  sectionPatchedSymbolQuantization he hE φ θ
    (fun i ↦ ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol (hr i))
    fun i ↦ WeakParameterSymbol.hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp
      (ψ₁ i).contDiff (ψ₁ i).hasCompactSupport _ (hr i)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- The patched parametrix `G(r) u` is the sum over the charts of the sections
`tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of the Schwartz functions `wᵢ = ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`. -/
theorem sectionPatchedRightNormalizedResolventParametrix_eq_sum {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ)
    (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (w : ι → 𝓢(CoordinateSpace n, V))
    (hw : ∀ i, ⇑(w i) = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol
          (hr i)).coefficient ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
            (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) :
    sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N r hr u =
      ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) :=
  sectionPatchedSymbolQuantization_eq_sum he hE φ θ _ _ u w hw

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- The patched parametrix `G(r) u` is a sum over the charts of sections `tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of
some Schwartz functions `wᵢ` with values `ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`. -/
theorem exists_sectionPatchedRightNormalizedResolventParametrix_eq_sum {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ)
    (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ w : ι → 𝓢(CoordinateSpace n, V),
      (∀ i, ⇑(w i) = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
        (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
          (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol
            (hr i)).coefficient ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
              (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
      sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N r hr u =
        ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) :=
  exists_sectionPatchedSymbolQuantization_eq_sum he hE φ θ _ _ u

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **The patched parametrix is bounded uniformly in the parameter.** For every real `s` the
operators `G(r)` of `TauCeti.sectionPatchedRightNormalizedResolventParametrix` are bounded on
`H^s(M; E)`, in the chart readings of any chart and frame data whose cutoffs add up to `1`,
uniformly in the parameters `r` in every `Rᵢ`: the truncated parametrices `Bₙ,ᵢ(r)` are weakly
parametric of frequency order `0`. -/
theorem exists_norm_sectionChartReading_sectionPatchedRightNormalizedResolventParametrix_le
    {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)) (s₀ : κ → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (s₀ j)] (ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet) (b₀ : Module.Basis ν ℂ V)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ)
    (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s
          (sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N r hr u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_sum_chartCutoffSection_toSymbol_le
    (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ he hE φ θ (ψ₁ := ψ₁)
    (fun i ↦ (WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N))
    (fun i r x hx ξ ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        (ψ₁ i).contDiff _ r.property hx ξ) s
  refine ⟨C, fun r hr u ↦ ?_⟩
  obtain ⟨w, hw, hG⟩ :=
    exists_sectionPatchedRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp N r hr u
  have h := hC r hr u w hw
  rw [hG]
  rwa [show s - (0 + 0) = s by ring] at h

/-- **The weakly parametric resolvent parametrix of a positive elliptic operator on a bundle over a
compact base.** Let the fibres of `E` carry real inner products depending continuously on the base
point and invariant under multiplication by `i`, and let `P : Γ(E) → Γ(E)` be a classical
pseudodifferential operator of order `d` whose principal symbol is symmetric for the fibre metric
and positive definite at every nonzero covector. Let `eᵢ` be finitely many charts whose sources lie
in the base sets of trivializations `tᵢ` of `E`, and `φᵢ` cutoffs in their targets whose readings
`φᵢ ∘ eᵢ` on `M` add up to `1`, which forces `M` to be compact, and `ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in the
same charts with `ψᵢ = 1` near the support of `φᵢ`, `ψ₁ᵢ = 1` near that of `ψᵢ` and `θᵢ = 1` on that
of `ψ₁ᵢ`. Let `R` be an open set of reciprocal parameters in a sector `Re r ≤ δ ‖r‖` with `δ < 1`,
and `N ≥ 1`.

Then there are radii `r₀ᵢ > 0` and symbols `pᵢ` of order `d`, equal near the support of `ψᵢ` to the
symbol of the compression `u ↦ θᵢ · tᵢ (P (tᵢ⁻¹ ((θᵢ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P` and
parameter-elliptic on the parameters `r ∈ R` with `‖r‖ < r₀ᵢ`, such that the sum `G(r)` of the
local parametrices of `TauCeti.exists_isParameterElliptic_chartCutoffSection_sub_smul_eq_add`
(`TauCeti.sectionPatchedRightNormalizedResolventParametrix`) is a right parametrix of `1 - r P`
whose remainder gains `N - d` orders uniformly in `r`: for the chart readings of any chart and
frame data whose cutoffs add up to `1` and every real `s` there is `C` with

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + N - d}(M; E)} ≤ C ‖u‖_{H^s(M; E)}`

for every smooth section `u` and every `r ∈ R` with `‖r‖ < r₀ᵢ` for all `i`. Since `r = 1 / λ`,
this is the right parametrix of the resolvent `(P - λ)⁻¹ = -r (1 - r P)⁻¹` for all large spectral
parameters `λ` in a sector. -/
theorem exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le
    [IsContinuousRiemannianBundle V E]
    (hI : ∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      ((sectionClassicalPrincipalSymbol d P x ξ).restrictScalars ℝ).IsSymmetric)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℝ)
    {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)) (s₀ : κ → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (s₀ j)] (ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet) (b₀ : Module.Basis ν ℂ V)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    {δ : ℝ} (hδ : δ < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ δ * ‖r‖) {N : ℕ} (hN : N ≠ 0) :
    ∃ (r₀ : ι → ℝ) (_ : ∀ i, 0 < r₀ i) (p : ι → Symbol n V V d)
      (hp : ∀ i, (p i).IsParameterElliptic
        (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)),
      (∀ i, ∃ a : ClassicalSymbol n V V d,
        (∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
            ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y))) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
          (p i).coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      ∀ s : ℝ, ∃ C, ∀ (r : ℂ)
        (hr : ∀ i, r ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ))
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + N - d)
          (sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N r hr u -
            r • P (sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N r hr u) -
              u)‖ ≤
          C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  choose a ha r₀ hr₀ p hp τ hpa hτs hid using fun i ↦
    exists_isParameterElliptic_chartCutoffSection_sub_smul_eq_add hI hP (he i) (hE i)
      (fun y hy ↦ (hφψ i).self_of_nhdsSet y hy) (hψψ₁ i) (hψ₁θ i) (fun y _ ξ ↦ hsym _ ξ)
      (fun y _ ξ hξ ↦ hpos _ ξ hξ) hδ hR hN
  refine ⟨r₀, hr₀, p, hp, fun i ↦ ⟨a i, ha i, hpa i⟩, fun s ↦ ?_⟩
  choose C hC using fun i ↦
    exists_norm_sectionChartReading_rightNormalizedResolventParametrix_sub_le (hρ₀ := hρ₀)
      (b₀ := b₀) hP hΦ hρΦ (he i) (hE i) (hφψ i) (hψψ₁ i) (hψ₁θ i)
      (R := R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩)
      (fun r hr ↦ (mem_ball_zero_iff.1 hr.2).le) (hp i) (τ i) (hτs i) (hid i) s
  refine ⟨∑ i, C i, fun r hr u ↦ ?_⟩
  obtain ⟨w, hw, hG⟩ :=
    exists_sectionPatchedRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp N r hr u
  -- Sum the errors of the charts; the `φᵢ ∘ eᵢ` add up to `1`.
  rw [hG]
  exact norm_sectionChartReading_sum_sub_smul_sub_le hφ _ r u fun i ↦ hC i ⟨r, hr i⟩ u (w i) (hw i)

end TauCeti
