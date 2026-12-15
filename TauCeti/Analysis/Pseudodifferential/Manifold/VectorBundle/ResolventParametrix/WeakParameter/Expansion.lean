/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.OperatorParametrix

/-!
# The weakly parametric parametrix of an expansion on a bundle, uniformly on a sector

Let `E` be a smooth complex vector bundle over a manifold `M` modelled on `ℝⁿ`, with model fibre a
finite-dimensional complex inner product space `V`, and let `P : Γ(E) → Γ(E)` be a classical
pseudodifferential operator of order `d`. The patched weakly parametric parametrix of `1 - r P`
(`TauCeti.sectionPatchedRightNormalizedResolventParametrix`) inverts, in each chart and frame, the
full chart symbol of `P`, which need not be parameter-elliptic at low frequencies. So it is a
parametrix only for small reciprocal parameters `r = 1 / λ`, that is for large spectral
parameters, and its remainder carries a factor `r`
(`exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le` in
the namespace `TauCeti`). Balakrishnan's formula for the negative powers of `P` integrates the
resolvent over the whole negative real axis of spectral parameters. As in Seeley's construction,
this file inverts only a parameter-elliptic leading part `p` of each chart symbol, and treats the
lower-order terms through the formal right parametrix of the expansion `1 - r (p + b₀ + b₁ + ⋯)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`).

**In one chart and one frame**
(`TauCeti.exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add`).
Let `e` be a chart whose source lies in the base set of a trivialization `t` of `E`, `a` the symbol
of the compression `u ↦ θ · t (P (t⁻¹ ((θ u) ∘ e))) ∘ e⁻¹` of `P`, and `φ`, `ψ`, `ψ₁`, `θ` cutoffs
in the chart target with `ψ = 1` on the support of `φ`, `ψ₁ = 1` near that of `ψ` and `θ = 1` on
that of `ψ`. If over the support of `ψ`

`a = p + b₀ + ⋯ + b_{K-2} + q`

with `p` of order `d` parameter-elliptic on an open set `R` of reciprocal parameters, `bₗ` of order
`d - (l + 1)` and `q` of order `d - min N K`, then the section `g = t⁻¹ ((θ w) ∘ e)` of
`w = ψ₁ · Op(Bₙ(r)) uφ`, `Bₙ` the truncated right parametrix of the expansion and
`uφ = φ · t(u ∘ e⁻¹)` the reading of a smooth section `u`, satisfies

`ψ · t((g - r P g) ∘ e⁻¹) = uφ + Op(ψ τ(r)) uφ`

with symbols `τ(r)` of order `-min N K` whose quantizations are bounded uniformly on all of `R`.
The remainder carries no factor `r`, by the Euclidean operator identity of the expansion
parametrix with a remainder bounded uniformly in the parameter (in the namespace
`TauCeti.WeakParameterSymbol`,
`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled`).
When the principal symbol of `P` is symmetric and positive definite for the fibre metric, the
chart symbol is `p + q` near any compact set of the chart, with `p` parameter-elliptic on every
sector `Re r ≤ δ ‖r‖`, `δ < 1`, and `q` of order `d - 1`
(`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_chartCutoffSection`), although
in a frame that is not orthonormal its principal symbol is positive only for the fibre metric
read in the frame, not for the inner product of `V`.

**Over a compact base.** For finitely many charts `eᵢ` with sources in the base sets of
trivializations `tᵢ` and cutoffs `φᵢ` whose readings on `M` add up to `1`, the sum `G(r)` of the
local parametrices of the expansions
(`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`) satisfies

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + min N K}(M; E)} ≤ C ‖u‖_{H^s(M; E)}`

for all `r` in every `Rᵢ`, with no bound on `r`, in the chart readings of any chart and frame data
of `E` whose cutoffs add up to `1`
(`exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
in the namespace `TauCeti`), and `r G(r)` maps `H^s(M; E)` to `H^{s + d}(M; E)` uniformly in `r`
(`exists_norm_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_le`
in the namespace `TauCeti`). The factor `r` disappears because the truncated parametrices decay in
the parameter
(`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`):
`r Bₙ(r)` is a weakly parametric symbol of frequency order `-d`, which absorbs the factor `r` in
front of `P` in the terms away from the supports of the `ψᵢ`
(`TauCeti.exists_norm_sectionChartReading_sub_smul_sub_le_of_hasParameterDecay`).

For a positive elliptic `P`, the expansions `pᵢ + qᵢ` exist on any sector, so `G(r)` is a right
parametrix of `1 - r P` gaining one order uniformly on any open subset of a sector `Re r ≤ δ ‖r‖`,
`δ < 1`, such as the open left half-plane
(`exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos` in the
namespace `TauCeti`). Expansions including the lower homogeneous terms of the chart symbols give
remainders gaining more orders.

## Main definitions

* `TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`: the sum of the local
  parametrices of the expansions over finitely many charts and frames.

## Main results

* `TauCeti.exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add`:
  the right parametrix of an expansion of `1 - r P` in a chart and a frame, with a remainder free of
  the factor `r`.
* `exists_norm_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_le`
  (namespace `TauCeti`): `r G(r)` gains `d` orders uniformly in `r`.
* `exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
  (namespace `TauCeti`): over a finite atlas of a compact base, `G(r)` is a right parametrix of
  `1 - r P` whose remainder gains `min N K` orders uniformly on the whole parameter sets.
* `exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos`
  (namespace `TauCeti`): for a positive elliptic `P`, a right parametrix of `1 - r P` gaining one
  order uniformly on a sector.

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
  RealInnerProductSpace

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

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **The right parametrix of an expansion of `1 - r P` in a chart and a frame, uniformly in the
parameter.** Let `e` be a chart of the maximal atlas whose source lies in the base set of a
trivialization `t` of `E`, in which the compression `u ↦ θ · t (P (t⁻¹ ((θ u) ∘ e))) ∘ e⁻¹` of `P`
is the quantization of a symbol `a` of order `d`, and `φ`, `ψ`, `ψ₁` cutoffs in its target
with `ψ = 1` on the support of `φ`, `ψ₁ = 1` near the support of `ψ` and `θ = 1` on the support of
`ψ`. Let `N, K ≥ 1`, and suppose that over the support of `ψ`

`a = p + b₀ + ⋯ + b_{K-2} + q`

with `p` of order `d` parameter-elliptic on an open set `R` of reciprocal parameters, `bₗ` of order
`d - (l + 1)` and `q` of order `d - min N K`, as for the homogeneous terms of `a` around a positive
model `p` of its principal symbol.

Then there are symbols `τ(r)` of order `-min N K` with `Op(ψ τ(r)) : H^s → H^{s + min N K}`
bounded uniformly in `r ∈ R`, such that for every smooth section `u` of `E`, with
`uφ = φ · t(u ∘ e⁻¹)`, and the Schwartz function `w = ψ₁ · Op(Bₙ(r)) uφ`, where `Bₙ(r)` is the
truncated right parametrix of the expansion `1 - r (p + b₀ + b₁ + ⋯)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`), the section
`g = t⁻¹ ((θ w) ∘ e)` satisfies

`ψ(y) t((g - r P g)(e⁻¹ y)) = uφ(y) + Op(ψ τ(r)) uφ (y)`

for every `y`. Unlike `TauCeti.exists_isParameterElliptic_chartCutoffSection_sub_smul_eq_add`, the
remainder carries no factor `r`, so the identity is uniform on all of `R`, which may contain
arbitrarily large `r`, that is spectral parameters `λ = 1 / r` near `0`. Only `p` has to be
parameter-elliptic on `R`. -/
theorem exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hθψ : ∀ y ∈ tsupport ψ, θ y = 1)
    {a : Symbol n V V d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        θ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ u) (e.symm y)))
    {R : Opens ℂ} {p : Symbol n V V d} (hp : p.IsParameterElliptic R)
    (b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0)
    {q : Symbol n V V (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient (y, ξ) + q.coefficient (y, ξ) =
        a.coefficient (y, ξ)) :
    ∃ τ : R → Symbol n V V (-((min N K : ℕ) : ℝ)),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
        (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (ψ.contDiff.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) ∧
      ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : 𝓢(CoordinateSpace n, V)),
        ⇑w = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ V) (ψ₁.contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)).toSymbol
              r.property).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
                ((e.symm_image_tsupport_subset_source φ).trans hE) u) →
        ∀ y : CoordinateSpace n, (ψ y : ℂ) • t.continuousLinearMapAt ℂ (e.symm y)
            ((t.chartCutoffSection he hE θ w - (r : ℂ) • P (t.chartCutoffSection he hE θ w))
              (e.symm y)) =
          e.sectionCutoffPushforwardSchwartz he t φ
              ((e.symm_image_tsupport_subset_source φ).trans hE) u y +
            quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) (ψ.contDiff.smul contDiff_const)).comp
                (τ r)).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
                  ((e.symm_image_tsupport_subset_source φ).trans hE) u) y := by
  open WeakParameterSymbol in
  obtain ⟨τ, hτs, hτ⟩ :=
    exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled
      hp b hN hK q ψ.contDiff ψ.hasCompactSupport ψ₁.contDiff ψ₁.hasCompactSupport hψψ₁
  -- The expansion `p + b₀ + ⋯ + b_{K-2} + q` as a single symbol of order `d`, equal to `a` over
  -- the support of `ψ`.
  set X : Symbol n V V d := p + ∑ l ∈ Finset.range (K - 1),
    Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) (b l) +
      Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) q
  have hX (z : CoordinateSpace n × CoordinateSpace n) : X.coefficient z = p.coefficient z +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient z + q.coefficient z := by
    simp [X, Symbol.coefficient_sum]
  exact ⟨τ, hτs, fun r u w hw y ↦ smul_continuousLinearMapAt_sub_smul_chartCutoffSection_apply_eq
    hφψ hθψ ha (p := X) (fun y hy ξ ↦ (hX _).trans (hpa y hy ξ)) r u w y
    (fun h ↦ by simp [h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
    fun c hc ↦ hτ r (hc.trans (funext fun z ↦ by rw [hX])) _ w hw y⟩

/-- **The patched right parametrix of an expansion on a bundle.** Let `eᵢ` be finitely many charts
whose sources lie in the base sets of trivializations `tᵢ` of `E`, with cutoffs `φᵢ`, `ψ₁ᵢ` and
`θᵢ` in their targets, `pᵢ` symbols of order `d` with values in the operators on the model fibre
`V`, parameter-elliptic on open sets `Rᵢ` of reciprocal parameters, and `bᵢₗ` symbols of orders
`d - (l + 1)`. For `r` in every `Rᵢ`, the complex-linear operator `G(r)` sends a smooth section `u`
of `E` to the sum over `i` of the sections `tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)`, extended by `0`, of the Schwartz
functions `wᵢ = ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`, where `Bₙ,ᵢ(r)` is the truncated right
parametrix of the expansion `1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`). When the
`pᵢ + bᵢ₀ + ⋯` are expansions of the chart symbols of `P`, it is a right parametrix of `1 - r P`
uniformly on the `Rᵢ`
(`exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
in the namespace `TauCeti`). -/
def sectionPatchedExpansionRightNormalizedResolventParametrix {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
  sectionPatchedSymbolQuantization he hE φ θ
    (fun i ↦ ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
          N)).toSymbol (hr i))
    fun i ↦ WeakParameterSymbol.hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp
      (ψ₁ i).contDiff (ψ₁ i).hasCompactSupport _ (hr i)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix of an expansion `G(r) u` is the sum over the charts of the sections
`tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of the Schwartz functions `wᵢ = ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`. -/
theorem sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (w : ι → 𝓢(CoordinateSpace n, V))
    (hw : ∀ i, ⇑(w i) = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
          N)).toSymbol (hr i)).coefficient ((e i).sectionCutoffPushforwardSchwartz (he i) (t i)
            (φ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) :
    sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r hr u =
      ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) :=
  sectionPatchedSymbolQuantization_eq_sum he hE φ θ _ _ u w hw

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix of an expansion `G(r) u` is a sum over the charts of sections
`tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of some Schwartz functions `wᵢ` with values
`ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`. -/
theorem exists_sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum {ι : Type*}
    [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ w : ι → 𝓢(CoordinateSpace n, V),
      (∀ i, ⇑(w i) = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
        (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
          (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
            N)).toSymbol (hr i)).coefficient ((e i).sectionCutoffPushforwardSchwartz (he i) (t i)
              (φ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
      sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r hr u =
        ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) :=
  exists_sectionPatchedSymbolQuantization_eq_sum he hE φ θ _ _ u

/-- **The patched parametrix of an expansion gains `d` orders after multiplication by `r`.** For
every real `s`, the operators `r G(r)`, `G(r)` the patched parametrix of an expansion on a bundle
(`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`), map `H^s(M; E)` to
`H^{s + d}(M; E)`, in the chart readings of any chart and frame data whose cutoffs add up to `1`,
with norm bounded uniformly in all parameters `r` in every `Rᵢ`. The truncated parametrices decay
in the parameter
(`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`), so
`r ψ₁ᵢ Bₙ,ᵢ(r)` is a weakly parametric symbol of frequency order `-d`. At `r = 1 / λ`, `-r G(r)` is
the corresponding parametrix of the resolvent `(P - λ)⁻¹`. -/
theorem exists_norm_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_le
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
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + d)
          (r • sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r hr
            u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  -- `r ψ₁ᵢ Bₙ,ᵢ(r)` is a weakly parametric symbol `Bᵢ(r)` of frequency order `-d`, vanishing
  -- outside the support of `ψ₁ᵢ`.
  choose B hB using fun i ↦ WeakParameterSymbol.hasParameterDecay_iff.1
    ((WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N).comp_right (WeakParameterSymbol.ofSymbol (R := R i) (d := d)
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V)
          ((ψ₁ i).contDiff.smul contDiff_const))))
  have hBA (i : ι) (r : R i) : ((B i).toSymbol r.property).coefficient = (r : ℂ) •
      (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
        (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
          (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
            N)).toSymbol r.property).coefficient :=
    funext fun z ↦ by
      simpa only [WeakParameterSymbol.coefficient_toSymbol, Pi.smul_apply] using hB i z r
  choose C hC using fun i ↦ exists_norm_sectionChartReading_chartCutoffSection_toSymbol_le
    (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ (he i) (hE i) (φ i) (θ i) (ψ₁ := ψ₁ i) (B i)
    (fun r x hx ξ ↦ by
      rw [hBA, Pi.smul_apply,
        WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
          (ψ₁ i).contDiff _ r.property hx ξ, smul_zero]) s
  refine ⟨∑ i, C i, fun r hr u ↦ ?_⟩
  obtain ⟨w, hw, hG⟩ :=
    exists_sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp b N r
      hr u
  rw [hG, Finset.smul_sum, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  -- `r wᵢ` is the quantization of `Bᵢ(r)`.
  have h := hC i ⟨r, hr i⟩ u (r • w i) (funext fun y ↦ by
    rw [smul_apply, hw, hBA, quantizeSchwartzValue_smul_left])
  rwa [Trivialization.chartCutoffSection_smul, show s - (0 + 0 - d) = s + d by ring] at h

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- **The error of one local parametrix of an expansion on the bundle.** In the setting of
`TauCeti.exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add`,
with `ψ = 1` near the support of `φ` and `θ = 1` on the support of `ψ₁`, the error
`g - r P g - φ u` of the section `g = t⁻¹ ((θ w) ∘ e)` of `w = ψ₁ · Op(Bₙ(r)) (φ · t(u ∘ e⁻¹))`
gains `min N K` orders on `M`, uniformly in all `r ∈ R`, in the chart readings of any chart
partition. -/
private theorem exists_norm_sectionChartReading_expansionRightNormalizedResolventParametrix_sub_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)} {s₀ : κ → Trivialization V (π V E)}
    [∀ j, MemTrivializationAtlas (s₀ j)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet} {b₀ : Module.Basis ν ℂ V}
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (hE : e.source ⊆ t.baseSet)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {a : Symbol n V V d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        θ y • t.continuousLinearMapAt ℂ (e.symm y) (P (t.chartCutoffSection he hE θ u) (e.symm y)))
    {R : Opens ℂ} {p : Symbol n V V d} (hp : p.IsParameterElliptic R)
    (b : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0)
    {q : Symbol n V V (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient (y, ξ) + q.coefficient (y, ξ) =
        a.coefficient (y, ξ))
    (s : ℝ) :
    ∃ C, ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : 𝓢(CoordinateSpace n, V)),
      ⇑w = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
        (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ V) (ψ₁.contDiff.smul contDiff_const))).comp
          (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)).toSymbol
            r.property).coefficient (e.sectionCutoffPushforwardSchwartz he t φ
              ((e.symm_image_tsupport_subset_source φ).trans hE) u) →
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + ((min N K : ℕ) : ℝ))
          (t.chartCutoffSection he hE θ w - (r : ℂ) • P (t.chartCutoffSection he hE θ w) -
            e.complexCutoffPullback he φ 1 • u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  -- `θ = 1` on the support of `ψ`, since `ψ₁ = 1` there.
  have hθψ : ∀ y ∈ tsupport ψ, θ y = 1 := fun y hy ↦
    hψ₁θ y (subset_tsupport _ (by simp [hψψ₁.self_of_nhdsSet y hy]))
  obtain ⟨τ, hτs, hid⟩ :=
    exists_expansionRightNormalizedResolventParametrix_chartCutoffSection_sub_smul_eq_add he hE
      (fun y hy ↦ hφψ.self_of_nhdsSet y hy) hψψ₁ hθψ ha hp b hN hK hpa
  set uφ := e.sectionCutoffPushforwardSchwartz he t φ
    ((e.symm_image_tsupport_subset_source φ).trans hE)
  set A := (WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
    (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ V) (ψ₁.contDiff.smul contDiff_const))).comp
      (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)
  have hψτ (r : R) : ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
      (ψ.contDiff.smul contDiff_const)).comp (τ r)).HasCompactSpatialSupport :=
    ((Symbol.hasCompactSpatialSupport_ofSpatial_iff _).2
      (ψ.hasCompactSupport.mono fun x hx h ↦ hx (by simp [h]))).comp_right (τ r)
  -- The local parametrices `wA` and the local remainders `wτ`, as Schwartz functions.
  set wA := fun (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ↦
    ((WeakParameterSymbol.hasCompactSpatialSupport_toSymbol_ofSymbol_ofSpatial_comp
      ψ₁.contDiff ψ₁.hasCompactSupport
        (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)
        r.property).hasCompactSupport_quantizeSchwartzValue (uφ u)).toSchwartzMap
      (Symbol.contDiff_quantizeSchwartzValue _ _)
  have hwA (r : R) u : ⇑(wA r u) = _ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  set wτ := fun (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ↦
    ((hψτ r).hasCompactSupport_quantizeSchwartzValue (uφ u)).toSchwartzMap
      (Symbol.contDiff_quantizeSchwartzValue _ _)
  have hwτ (r : R) u : ⇑(wτ r u) = _ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  -- The local remainders gain `min N K` orders.
  have hT : ∃ C, ∀ (r : R) u, ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀
      (s + ((min N K : ℕ) : ℝ)) (t.chartCutoffSection he hE θ (wτ r u))‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
    obtain ⟨D, hD0, hD⟩ :=
      exists_norm_sectionChartReading_chartCutoffSection_quantizeSchwartzValue_le (hρ₀ := hρ₀)
        (b₀ := b₀) hΦ hρΦ he hE φ θ (m := 0 + -((min N K : ℕ) : ℝ)) s
    obtain ⟨B, hB⟩ := hτs s
    refine ⟨D * B, fun r u ↦ ?_⟩
    have h := (hD _ (hψτ r) u _ (hwτ r u)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB r (hψτ r)) hD0) (norm_nonneg _))
    rwa [show s - (0 + -((min N K : ℕ) : ℝ)) = s + ((min N K : ℕ) : ℝ) by ring] at h
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_sub_smul_sub_le_of_hasParameterDecay hP hΦ
    hρΦ he hE hφψ hψ₁θ A (fun r x hx ξ ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        ψ₁.contDiff _ r.property hx ξ)
    ((WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      N).comp_right _) wA hwA (fun r u ↦ t.chartCutoffSection he hE θ (wτ r u))
    hT fun r u ↦ by
      -- The identity in the chart, read on `M`.
      simpa only [one_smul] using complexCutoffPullback_one_smul_sub_smul_eq he hE hθψ
        (G := t.chartCutoffSection he hE θ (wA r u)) (u := u) (r := r) (c := 1) (w := wτ r u)
        (fun y h ↦ by simp [hwτ, h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
        fun y ↦ by rw [hid r u (wA r u) (hwA r u) y, hwτ, one_smul]
  exact ⟨C, fun r u w hw ↦ (SchwartzMap.ext fun y ↦ by rw [hw, hwA] : w = wA r u) ▸ hC r u⟩

/-- **The patched right parametrix of an expansion inverts `1 - r P` uniformly on a sector.** Let
`P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `d`. Let `eᵢ` be finitely
many charts whose sources lie in the base sets of trivializations `tᵢ` of `E`, `φᵢ` cutoffs in
their targets whose readings `φᵢ ∘ eᵢ` on `M` add up to `1`, which forces `M` to be compact, and
`ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in the same charts with `ψᵢ = 1` near the support of `φᵢ`, `ψ₁ᵢ = 1` near
that of `ψᵢ` and `θᵢ = 1` on that of `ψ₁ᵢ`. Let `aᵢ` be a symbol whose quantization is
the compression `u ↦ θᵢ · tᵢ (P (tᵢ⁻¹ ((θᵢ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P`, and suppose that over the
support of `ψᵢ`

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ`

with `pᵢ` of order `d` parameter-elliptic on an open set `Rᵢ` of reciprocal parameters, `bᵢₗ` of
order `d - (l + 1)` and `qᵢ` of order `d - min N K`, for some `N, K ≥ 1`. Then the patched
parametrix `G(r)` of the expansions
(`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`) is a right parametrix of
`1 - r P` whose remainder gains `min N K` orders uniformly in the parameters: for the chart readings
of any chart and frame data whose cutoffs add up to `1` and every real `s` there is `C` with

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + min N K}(M; E)} ≤ C ‖u‖_{H^s(M; E)}`

for every smooth section `u` and every `r` in all the `Rᵢ`. Unlike
`exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le`, no
bound on `r` is required: the `Rᵢ` may be any open sets in a sector `Re r ≤ δ ‖r‖`, `δ < 1`, on
which positive models of the chart symbols are parameter-elliptic
(`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_chartCutoffSection`), such as the
open left half-plane, so that the spectral parameters `λ = 1 / r` range over the whole negative real
axis, as Balakrishnan's formula for the negative powers requires. -/
theorem exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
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
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n V V d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
        ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y)))
    {R : ι → Opens ℂ} {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0)
    (hK : K ≠ 0) {q : ι → Symbol n V V (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ))
    (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + ((min N K : ℕ) : ℝ))
          (sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r hr u -
            r • P (sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N
              r hr u) - u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  choose C hC using fun i ↦
    exists_norm_sectionChartReading_expansionRightNormalizedResolventParametrix_sub_le hP
      (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ (he i) (hE i) (hφψ i) (hψψ₁ i) (hψ₁θ i) (ha i) (hp i) (b i) hN
      hK (hpa i) s
  refine ⟨∑ i, C i, fun r hr u ↦ ?_⟩
  obtain ⟨w, hw, hG⟩ :=
    exists_sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp b N r
      hr u
  rw [hG]
  -- Sum the errors of the charts; the `φᵢ ∘ eᵢ` add up to `1`.
  have h : ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) -
      r • P (∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i)) - u =
      ∑ i, ((t i).chartCutoffSection (he i) (hE i) (θ i) (w i) -
        r • P ((t i).chartCutoffSection (he i) (hE i) (θ i) (w i)) -
          (e i).complexCutoffPullback (he i) (φ i) 1 • u) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul,
      sum_complexCutoffPullback_one_eq_one he φ hφ, one_smul,
      Finset.sum_sub_distrib, map_sum, Finset.smul_sum]
  rw [h, map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i ⟨r, hr i⟩ u (w i) (hw i))

/-- **A resolvent parametrix of a positive elliptic operator on a bundle, uniformly on a sector.**
Let the fibres of `E` carry real inner products depending continuously on the base point and
invariant under multiplication by `i`, and let `P : Γ(E) → Γ(E)` be a classical pseudodifferential
operator of order `d` whose principal symbol is symmetric for the fibre metric and positive definite
at every nonzero covector. Let `eᵢ` be finitely many charts whose sources lie in the base sets of
trivializations `tᵢ` of `E`, `φᵢ` cutoffs in their targets whose readings `φᵢ ∘ eᵢ` on `M` add up to
`1`, and `ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in the same charts with `ψᵢ = 1` near the support of `φᵢ`,
`ψ₁ᵢ = 1` near that of `ψᵢ` and `θᵢ = 1` on that of `ψ₁ᵢ`. Let `R` be an open set of reciprocal
parameters in a sector `Re r ≤ δ ‖r‖` with `δ < 1`.

Then there are symbols `pᵢ` of order `d`, parameter-elliptic on `R`, such that near the support of
`ψᵢ` the symbol of the compression `u ↦ θᵢ · tᵢ (P (tᵢ⁻¹ ((θᵢ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P` is `pᵢ`
plus a symbol of order `d - 1`, and such that the patched parametrix `G(r)` of the expansions with
leading terms `pᵢ` (`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`, with no
lower-order terms and `N = 1`) is a right parametrix of `1 - r P` gaining one order uniformly on
all of `R`: for the chart readings of any chart and frame data whose cutoffs add up to `1` and every
real `s` there is `C` with

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + 1}(M; E)} ≤ C ‖u‖_{H^s(M; E)}`

for every smooth section `u` and every `r ∈ R`. Unlike
`exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le`, the
set `R` need not be bounded, so the spectral parameters `λ = 1 / r` may approach `0`. Expansions
including the lower homogeneous terms of the chart symbols give remainders gaining more orders
(`TauCeti.exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`). -/
theorem exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos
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
    {δ : ℝ} (hδ : δ < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ δ * ‖r‖) :
    ∃ (p : ι → Symbol n V V d) (hp : ∀ i, (p i).IsParameterElliptic R),
      (∀ i, ∃ a : ClassicalSymbol n V V d,
        (∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
            ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y))) ∧
        ∃ q : Symbol n V V (d - 1), q.HasCompactSpatialSupport ∧
          ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
            a.toSymbol.coefficient (y, ξ) = (p i).coefficient (y, ξ) + q.coefficient (y, ξ)) ∧
      ∀ s : ℝ, ∃ C, ∀ (r : ℂ) (hr : r ∈ R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (s + 1)
          (sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp
              (fun _ _ ↦ 0) 1 r (fun _ ↦ hr) u -
            r • P (sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp
              (fun _ _ ↦ 0) 1 r (fun _ ↦ hr) u) - u)‖ ≤
          C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ s u‖ := by
  -- In each chart, the chart symbol is a positive model `pᵢ` plus a symbol `qᵢ` of order `d - 1`.
  choose a ha using fun i ↦
    exists_quantizeSchwartzValue_eq_apply_chartCutoffSection (he i) (t i) (hE i) hP (t i) (hE i)
      (θ i) (θ i)
  choose p _ hp q hq hapq using fun i ↦
    exists_isHomogeneousAbove_isParameterElliptic_eq_add_of_chartCutoffSection hI hP (he i) (hE i)
      (hψψ₁ i) (hψ₁θ i) (fun y _ ξ ↦ hsym _ ξ) (fun y _ ξ hξ ↦ hpos _ ξ hξ) (ha i)
  have hpR (i : ι) : (p i).IsParameterElliptic R := hp i hδ hR
  refine ⟨p, hpR, fun i ↦ ⟨a i, ha i, q i, hq i, hapq i⟩, fun s ↦ ?_⟩
  -- The expansion `pᵢ + qᵢ` with `K = 1`, so the remainder gains `min 1 1 = 1` order.
  have hord : d - 1 ≤ d - ((min 1 1 : ℕ) : ℝ) := by simp
  obtain ⟨C, hC⟩ := exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le
    hP hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ he hE hφ hφψ hψψ₁ hψ₁θ ha hpR (fun _ _ ↦ 0) one_ne_zero one_ne_zero
    (q := fun i ↦ Symbol.inclusion hord (q i))
    (fun i y hy ξ ↦ by simp [Symbol.coefficient_inclusion, (hapq i).self_of_nhdsSet y hy ξ]) s
  refine ⟨C, fun r hr u ↦ ?_⟩
  have h := hC r (fun _ ↦ hr) u
  rwa [show ((min 1 1 : ℕ) : ℝ) = 1 by simp] at h

end TauCeti
