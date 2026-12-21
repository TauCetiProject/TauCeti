/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Classical
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.ClassicalOperator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.ClassicalPower
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.NegativePower
import TauCeti.Analysis.InnerProductSpace.Positive.Relative
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Positivity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Positivity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.PrincipalSymbol
import TauCeti.Topology.VectorBundle.Riemannian.Induced.Basic

/-!
# The powers of a positive elliptic operator on a bundle and their principal symbols

Let `E` be a smooth complex vector bundle over a compact manifold `M` modelled on `ℝⁿ`, whose
fibres carry Hermitian inner products with continuous norms, `μ` a finite measure on `M` with a
smooth positive density, and `P : Γ(E) → Γ(E)` an elliptic classical pseudodifferential operator of
order `d`. Suppose that the realization `A` of `P` in `L²(E, μ)` with domain `H^d(M; E)` is
self-adjoint, strictly positive and has compact resolvent. Seeley's construction of the powers of
`A`, in the weakly parametric form of Grubb and Seeley, uses in finitely many charts `eᵢ` and frames
`tᵢ` of `E` an expansion of the chart symbol `aᵢ` of `P`, with values in the operators on the model
fibre `V`, around a leading part `pᵢ`: over the support of a cutoff `ψᵢ`, for every `K ≥ 1`,

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K`,

where `pᵢ` is parameter-elliptic on a set `Rᵢ` of reciprocal spectral parameters containing the
open negative real axis and homogeneous of degree `d` above a radius `ϱᵢ`, the `bᵢₗ` are
homogeneous of degree `d - (l + 1)` above `ϱᵢ`, and `qᵢ,K` has order `d - K`. This file shows that
these expansions make every real power of `A` classical, and that a principal symbol which is
Hermitian and positive definite at every nonzero covector provides them.

**The fractional negative powers.** For `0 < σ < 1`, two descriptions of `A^{-σ}` are combined.
The parametrices `G_z` of the expansions truncated to `K` terms, put on the Sobolev scale of `E`
(`TauCeti.sectionChartSobolevExpansionParametrix`), are right parametrices of `P - z` for all `z`
on the open negative real axis, with remainders gaining `K` orders
(`exists_sectionChartSobolevExtension_comp_sectionChartSobolevExpansionParametrix_sub_smul_eq_add`
in the namespace `TauCeti`). Read in `H^{-1}(M; E)`, `G_{-t}` is `t⁻¹` times the chart
quantization between the bundles of the truncated weakly parametric parametrices
`ψ₁ᵢ Bₖ,ᵢ(-t⁻¹)`
(`sectionChartSobolevInclusion_comp_sectionChartSobolevExpansionParametrix_eq_neg_inv_smul` in the
namespace `TauCeti`), and the Balakrishnan integral of these is the chart quantization of classical
symbols `cᵢ` of order `-d σ`, independent of `K`, modulo symbols of order `-K - d σ`
(`TauCeti.exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub`).
Comparing the two in `H^{-1}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_sub_of_integral_eq_sub`) gives

`A^{-σ} = Op(c) - S`

with `Op(c)` the chart quantization of the `cᵢ` and `S : L²(E, μ) → H^{s d}(M; E)` for every
`s ≥ 0` (`TauCeti.exists_negPow_eq_sectionChartSobolevQuantization_classicalSymbol_sub`). The
symbols `cᵢ` vanish outside the support of `ψ₁ᵢ` and, at nonzero frequencies of norm at least
`ϱᵢ`, have principal symbol `ψ₁ᵢ(x)` times the Balakrishnan integral of `(1 - r pᵢ)⁻¹`.

**Every real power.** Since `S` gains every order from `L²(E, μ)`, `A^{-σ}` is a classical
pseudodifferential operator of order `-d σ` on smooth sections
(`TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_quantization_sub`).
Every negative and every positive real power of `A` is then classical, by composition
(`TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_forall_lt_one`
and `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_forall_lt_one`):

* For every real `σ ≥ 0`, `A^{-σ}` is classical of order `-d σ` on smooth sections:
  `TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_expansion`.
* For every real `σ ≥ 0`, every smooth section lies in the domain of `A^σ`, and `A^σ` is classical
  of order `d σ` on smooth sections:
  `TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_expansion`.

**Positive principal symbols.** When the principal symbol `σ_d(P)(x, ξ)` is Hermitian and positive
definite for the fibre metric at every nonzero covector, the chart symbol of `P` in every chart
and frame is such an expansion to every order, near any compact set of the chart, with `pᵢ`
parameter-elliptic on the open left half-plane
(`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection`).
So for every finite atlas of charts `eᵢ` with sources in the base sets of frames `tᵢ` and cutoffs
`φᵢ` adding up to `1`, every real power of `A` is classical
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_re_inner_pos` and
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_re_inner_pos`).

**Principal symbols.** At a covector `ξ ∈ T*ₓM` where `σ_d(P)(x, ξ)` is a positive and injective
endomorphism of `E_x`, the operator `T` describing `A^{-σ}`, `0 < σ < 1`, differs from Seeley's
chart quantization `∑ᵢ θᵢ Op(cᵢ) φᵢ` by an operator of order `-∞`, so its principal symbol is the
real power `σ_d(P)(x, ξ) ^ (-σ)` of the continuous functional calculus of `E_x`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq_sectionSymbolRpow_neg`).
The fractional negative powers determine the principal symbols of all real powers
(`TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_forall_lt_one`,
`TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_forall_lt_one`). For a
Hermitian, positive definite principal symbol, `σ_d(P)(x, ξ)` is positive
(`LinearMap.IsSymmetric.isPositive_of_re_inner_pos`) and injective
(`TauCeti.isSectionClassicalElliptic_of_re_inner_apply_self_pos`) at every nonzero covector, so:

* `TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_re_inner_pos`:
  for every real `σ ≥ 0`, `A^{-σ}` has principal symbol `σ_d(P) ^ (-σ)`;
* `TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_re_inner_pos`:
  for every real `σ ≥ 0`, `A^σ` has principal symbol `σ_d(P) ^ σ`.

**Positive realizations.** When the real parts of the Hermitian fibre metrics form a smooth
Riemannian metric, the hypotheses on the principal symbol follow from those on `A` and the
ellipticity of `P`: a symmetric nonnegative realization has a Hermitian principal symbol
(`TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization`), positive
definite at nonzero covectors for elliptic `P`
(`TauCeti.IsSectionClassicalElliptic.re_inner_sectionClassicalPrincipalSymbol_pos_of_sectionChartSobolevRealization`).
So for every elliptic classical `P` of order `d > 0` whose realization `A` is self-adjoint,
strictly positive and has compact resolvent, every real power of `A` is classical, with principal
symbol the corresponding power of `σ_d(P)`.

This is the bundle form of
`TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.ClassicalOperator`,
for operators on functions, and the counterpart for operators of any positive order of the same
results for operators of Laplace type on bundles
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_sectionChartSobolevRealization`,
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_sectionChartSobolevRealization`).

## Main results

* `TauCeti.exists_negPow_eq_sectionChartSobolevQuantization_classicalSymbol_sub`: the fractional
  negative powers are chart quantizations between the bundles of classical symbols modulo
  operators gaining every order from `L²(E, μ)`.
* With chart expansions, the real powers are classical pseudodifferential operators:
  `TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_expansion`,
  `TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_expansion`.
* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_re_inner_pos`,
  `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_re_inner_pos`: for a
  Hermitian, positive definite principal symbol, the real powers are classical pseudodifferential
  operators.
* `TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_re_inner_pos`,
  `TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_re_inner_pos`: their
  principal symbols are the real powers `σ_d(P) ^ (-σ)` and `σ_d(P) ^ σ` of the principal symbol.
* `TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_negPow`,
  `TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_posPow`,
  `TauCeti.IsSectionClassicalElliptic.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow`,
  `TauCeti.IsSectionClassicalElliptic.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow`:
  for an elliptic operator with a self-adjoint, strictly positive realization with compact
  resolvent, the real powers are classical with principal symbols `σ_d(P) ^ (-σ)` and `σ_d(P) ^ σ`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §§10–11.
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Topology Distributions SchwartzMap NNReal InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E] {d : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)} {s₀ : κ → Trivialization V (π V E)}
  [∀ j, MemTrivializationAtlas (s₀ j)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet} {b₀ : Module.Basis ν ℂ V}
  (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
  (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet)
  {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- The realization of `P` in `L²(E, μ)`, with domain `H^d(M; E)` read through the chart and frame
data `c`, `Φ`, `s₀`, `ρ₀`, `b₀`. -/
local notation "𝒜" hd:max => sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀
  hρ₀ b₀ hΦ hρΦ P hd

/-! ### The fractional negative powers -/

/- The chart data: cutoffs `ψᵢ`, `ψ₁ᵢ`, `θᵢ` around the partition `φᵢ`, the chart symbols `aᵢ` of
`P`, and their expansions `aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K` over the support of `ψᵢ` for every
`K ≥ 1`. -/
variable (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
  (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
  (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
  (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n V V d}
  (ha : ∀ i (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
    quantizeSchwartzValue (a i).coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
      ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y)))
  {R : ι → Opens ℂ} (hRneg : ∀ i, ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R i) {p : ι → Symbol n V V d}
  (hp : ∀ i, (p i).IsParameterElliptic (R i)) {ϱ : ι → ℝ}
  (hpd : ∀ i, (p i).IsHomogeneousAbove d (ϱ i))
  {b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))}
  (hbd : ∀ i l, (b i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) (ϱ i))
  (hpa : ∀ K : ℕ, K ≠ 0 → ∃ q : ι → Symbol n V V (d - K), ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ,
    (p i).coefficient (y, ξ) + ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
      (q i).coefficient (y, ξ) = (a i).coefficient (y, ξ))

open WeakParameterSymbol in
include hφ hφψ hψψ₁ hψ₁θ ha hpd hbd hpa in
/-- **The fractional negative powers of a positive elliptic operator on a bundle with chart
expansions are chart quantizations of classical symbols.** Let `E` carry a Hermitian metric with
continuous fibre norms, `P : Γ(E) → Γ(E)` an elliptic classical pseudodifferential operator of
order `d ≥ 0`, `μ` a finite measure with a smooth positive density, and suppose that the
realization `A` of `P` in `L²(E, μ)` with domain `H^d(M; E)` is self-adjoint, strictly positive and
has compact resolvent. Let `φᵢ` be cutoffs in charts `eᵢ`, whose sources lie in the base sets of
trivializations `tᵢ` of `E`, with readings on `M` adding up to `1`, and `ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in
the same charts with `ψᵢ = 1` near the support of `φᵢ`, `ψ₁ᵢ = 1` near that of `ψᵢ` and `θᵢ = 1` on
that of `ψ₁ᵢ`. Let `aᵢ` be a symbol whose quantization is the compression
`u ↦ θᵢ · tᵢ (P (tᵢ⁻¹ ((θᵢ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P`, and suppose that over the support of `ψᵢ`, for
every `K ≥ 1`,

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K`

with `qᵢ,K` of order `d - K`, where `pᵢ` is parameter-elliptic on a set `Rᵢ` of reciprocal
parameters containing the open negative real axis and homogeneous of degree `d` above a radius
`ϱᵢ`, and `bᵢₗ` is homogeneous of degree `d - (l + 1)` above `ϱᵢ`. Let `ρ₁ᵢ` and `χ₁ᵢ` be cutoffs
on `M` supported in the base set of `tᵢ` and equal to `1` on `eᵢ⁻¹(supp φᵢ)` and on
`eᵢ⁻¹(supp θᵢ)` respectively, and let `0 < σ < 1`.

Then there are classical symbols `cᵢ` of order `-d σ`, vanishing at the positions outside the
support of `ψ₁ᵢ`, whose principal symbol at nonzero frequencies of norm at least `ϱᵢ` is `ψ₁ᵢ(x)`
times the Balakrishnan integral of the normalized resolvent `(1 - r pᵢ)⁻¹`, such that for every
`s ≥ 0` there is a bounded operator `S : L²(E, μ) → H^{s d}(M; E)` with

`A^{-σ} = Op(c) - S`,

where `Op(c) : H⁰(M; E) → H^{d σ}(M; E)` is the chart quantization between the bundles
(`TauCeti.sectionChartSobolevQuantization`) of the `cᵢ`, in the charts `eᵢ` and frames `tᵢ` with
the cutoffs `φᵢ` on the input and `θᵢ` on the output, read in `L²(E, μ)`. The symbols `cᵢ` do not
depend on `s`. -/
theorem exists_negPow_eq_sectionChartSobolevQuantization_classicalSymbol_sub
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hd : 0 ≤ d) (ρ₁ χ₁ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t i).baseSet) (hχ₁ : ∀ i, tsupport (χ₁ i) ⊆ (t i).baseSet)
    (hρ₁φ : ∀ i, ∀ y ∈ tsupport (φ i), ρ₁ i ((e i).symm y) = 1)
    (hχ₁θ : ∀ i, ∀ y ∈ tsupport (θ i), χ₁ i ((e i).symm y) = 1)
    (hA : IsSelfAdjoint (𝒜 hd)) (h : (𝒜 hd).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hd).domain, 0 ≤ RCLike.re ⟪(𝒜 hd) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hd).ker = ⊥) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ (q : ι → ClassicalSymbol n V V (0 - d * σ))
      (hq : ∀ i, (q i).toSymbol.HasCompactSpatialSupport),
      (∀ i x ξ, ϱ i ≤ ‖ξ‖ → ξ ≠ 0 → (q i).principal.coefficient (x, ξ) = ψ₁ i x •
        (balakrishnanIntegral (hRneg i) (NNReal.coe_pos.2 hσ) (NNReal.coe_lt_one.2 hσ1)
          (hasParameterDecay_normalizedResolvent (hp i))).coefficient (x, ξ)) ∧
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ, (q i).toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ s : ℝ≥0, ∃ S : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ (s * d),
        (𝒜 hd).negPow hA h σ =
          sectionChartSobolevToLpSection μ hc Φ s₀ ρ₀ hρ₀ b₀ hμ hΦ hρΦ
              (by nlinarith [σ.coe_nonneg]) ∘L
            sectionChartSobolevQuantization hc Φ s₀ ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀ he θ φ t ρ₁ hρ₁ t
              χ₁ hχ₁ (fun i ↦ (q i).toSymbol) hq 0 ∘L
            ((sectionChartSobolevSpaceZeroEquivLpSection μ hc Φ s₀ ρ₀ hρ₀ b₀ hμ hΦ hρΦ).symm :
              LpSection ℂ V E 2 μ →L[ℂ] _) -
          sectionChartSobolevToLpSection μ hc Φ s₀ ρ₀ hρ₀ b₀ hμ hΦ hρΦ
            (mul_nonneg s.coe_nonneg hd) ∘L S := by
  let _ : ∀ x, InnerProductSpace ℝ (E x) := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  -- The classical symbols `cᵢ` of the Balakrishnan integral of the parametrices.
  obtain ⟨q, hq, hprin, hq0, hqg⟩ :=
    exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub hc Φ s₀
      ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀ he θ φ ψ₁ t ρ₁ hρ₁ t χ₁ hχ₁ hRneg (NNReal.coe_pos.2 hσ)
      (NNReal.coe_lt_one.2 hσ1) hp b hpd hbd
  refine ⟨q, hq, hprin, hq0, fun s ↦ ?_⟩
  -- Expansions with `K > s d` terms, and parametrices with `N = K` terms.
  obtain ⟨K, hK⟩ := exists_nat_gt ((s : ℝ) * d)
  have hK0 : K ≠ 0 := by
    rintro rfl
    exact (mul_nonneg s.coe_nonneg hd).not_gt (by exact_mod_cast hK)
  obtain ⟨r, hr⟩ := hpa K hK0
  have hKK : (d - K : ℝ) ≤ d - ((min K K : ℕ) : ℝ) := by rw [min_self]
  have hr' : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
        (Symbol.inclusion hKK (r i)).coefficient (y, ξ) = (a i).coefficient (y, ξ) :=
    fun i y hy ξ ↦ by simpa only [Symbol.coefficient_inclusion] using hr i y hy ξ
  have hsK : (s : ℝ) * d < ((min K K : ℕ) : ℝ) := by rwa [min_self]
  -- The parametrices `G_z` of the expansions are right parametrices of `P - z` on the Sobolev
  -- scale, for every `z ≠ 0` with `z⁻¹` in every `Rᵢ`; these contain the open negative real axis.
  obtain ⟨V', C, hV⟩ :=
    exists_sectionChartSobolevExtension_comp_sectionChartSobolevExpansionParametrix_sub_smul_eq_add
      hc s₀ hρ₀ b₀ he hE hP hΦ hρΦ hφ hφψ hψψ₁ hψ₁θ ha hp b hK0 hK0 hr' hd
  have hz (τ : ℝ) (hτ : 0 < τ) : ∀ i, (-(τ : ℂ))⁻¹ ∈ R i := fun i ↦ by
    have hi := hRneg i (-τ⁻¹) (neg_neg_of_pos (inv_pos.2 hτ))
    rwa [Complex.ofReal_neg, Complex.ofReal_inv, neg_inv] at hi
  have hΛ (τ : ℝ) (hτ : 0 < τ) : -(τ : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} :=
    ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hτ.ne'), hz τ hτ⟩
  -- Read in `H^{-1}(M; E)`, `G_{-τ}` is `τ⁻¹` times the chart quantization of `ψ₁ᵢ Bₖ,ᵢ(-τ⁻¹)`.
  have hGX (τ : ℝ) (hτ : 0 < τ) := by
    have hG :=
      sectionChartSobolevInclusion_comp_sectionChartSobolevExpansionParametrix_eq_neg_inv_smul hc
        s₀ hρ₀ b₀ he hE φ ψ₁ θ hp b K hΦ hρΦ ρ₁ χ₁ hρ₁ hχ₁ hρ₁φ hχ₁θ zero_le_one
        (by linarith : -d ≤ 1) (hz τ hτ)
    simp only [inv_neg, neg_neg] at hG
    exact hG
  -- The Balakrishnan integral of these chart quantizations is `Op(c) - Op(gₖ)`.
  obtain ⟨g, hg, -, hcgK⟩ := hqg K
  have hX := hcgK one_pos (by linarith) 0
    (ContinuousLinearMap.id ℂ (sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ (0 - 1)))
    (ContinuousLinearMap.id ℂ (sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0))
  simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at hX
  exact hPe.exists_negPow_eq_sub_of_integral_eq_sub hA h hApos hP hker s hσ hσ1 le_rfl
    (by linarith : d - 1 ≤ d) (by linarith : d - 1 ≤ d) hsK hΛ
    (fun z hz ↦ (hV z hz.1 hz.2).1) (fun z hz ↦ (hV z hz.1 hz.2).2)
    (continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevExpansionParametrix
      hc s₀ hρ₀ b₀ he hE φ ψ₁ θ hp b K hΦ hρΦ (by linarith : d - 1 < d))
    (by norm_num : (0 : ℝ) - 1 ≤ 0) (by nlinarith [σ.coe_nonneg] : (0 : ℝ) ≤ 0 - (0 - d * σ))
    (by nlinarith [σ.coe_nonneg] : (s : ℝ) * d ≤ 0 - (-(K : ℝ) - d * σ)) hGX hX

/-! ### Every real power -/

namespace IsSectionClassicalElliptic

include hφ hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa in
/-- The fractional negative powers `A^{-σ}`, `0 < σ < 1`, of a positive elliptic operator on a
bundle with chart expansions are classical pseudodifferential operators of order `-d σ` on smooth
sections, with principal symbol `σ_d(P)(x, ξ) ^ (-σ)` at every covector `ξ` at which `σ_d(P)(x, ξ)`
is a positive and injective endomorphism of `E_x`. -/
private theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_lt_one
    [NeZero n] (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hPe : IsSectionClassicalElliptic d P) (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le))
    (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(d * σ)) ∧
      (∀ u, (𝒜 hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u)) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        (sectionClassicalPrincipalSymbol d P x ξ).IsPositive →
        Function.Injective (sectionClassicalPrincipalSymbol d P x ξ) →
        sectionClassicalPrincipalSymbol (-(d * σ)) T x ξ =
          sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) (-(σ : ℝ)) x ξ := by
  -- Frame cutoffs `ρ₁ᵢ`, supported in the chart sources and equal to `1` over the supports of
  -- `φᵢ` and `θᵢ`.
  choose ρ₁ hρ₁s hρ₁ using fun i ↦
    (e i).exists_tsupport_subset_source_and_eq_one (he i) (φ i) (θ i)
  have hρ₁t (i : ι) : tsupport (ρ₁ i) ⊆ (t i).baseSet := (hρ₁s i).trans (hE i)
  have hsupp (i : ι) {χ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} :
      (e i).symm '' tsupport χ ⊆ (t i).baseSet :=
    ((e i).symm_image_tsupport_subset_source χ).trans (hE i)
  -- The chart quantization `Op(c)` describing `A^{-σ}`, and its remainders gaining every order.
  obtain ⟨c', hc', hc'p, -, H⟩ :=
    exists_negPow_eq_sectionChartSobolevQuantization_classicalSymbol_sub hμ hΦ hρΦ he hE hφ hφψ
      hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa hP hPe hm.le ρ₁ ρ₁ hρ₁t hρ₁t
      (fun i y hy ↦ hρ₁ i y (Or.inl hy)) (fun i y hy ↦ hρ₁ i y (Or.inr hy)) hA h hApos hker hσ hσ1
  -- The operator `T` describing `A^{-σ}` differs from `Q = ∑ᵢ θᵢ Op(cᵢ) φᵢ` by order `-∞`.
  obtain ⟨T, hT, hTQ, hTu⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_quantization_sub
      hm hA h hApos hker hP hPe (zero_sub _) he hρ₁t hρ₁t (fun i ↦ hsupp i) (fun i ↦ hsupp i)
      (fun i y hy ↦ hρ₁ i y (Or.inl hy)) (fun i y hy ↦ hρ₁ i y (Or.inr hy)) hc' H
  refine ⟨T, hT, hTu, fun x ξ hPξ hPinj ↦ ?_⟩
  set Q := ∑ i, (e i).sectionChartQuantization (he i) (t i) (t i) (θ i) (φ i) (hsupp i) (hsupp i)
    (c' i)
  rw [← add_sub_cancel Q T, sectionClassicalPrincipalSymbol_add_of_mem_sub_one
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _
      hTQ)]
  -- Over the support of `φᵢ`, where the cutoffs `ψᵢ`, `ψ₁ᵢ` and `θᵢ` are `1`, the chart symbol is
  -- `aᵢ = pᵢ + qᵢ` with `qᵢ` of order `d - 1`: the expansion with `K = 1`.
  have hψ (i : ι) {y} (hy : y ∈ tsupport (φ i)) : y ∈ tsupport (ψ i) :=
    subset_tsupport _ (by simp [(hφψ i).self_of_nhdsSet y hy])
  have hψ₁ (i : ι) {y} (hy : y ∈ tsupport (φ i)) : ψ₁ i y = 1 :=
    (hψψ₁ i).self_of_nhdsSet y (hψ i hy)
  obtain ⟨q, hq⟩ := hpa 1 one_ne_zero
  have hpa₁ (i : ι) : ∃ k < d, ∃ q : Symbol n V V k, ∀ y ∈ tsupport (φ i), ∀ ξ,
      (p i).coefficient (y, ξ) + q.coefficient (y, ξ) = (a i).coefficient (y, ξ) :=
    ⟨d - 1, sub_one_lt d, Symbol.inclusion (by simp) (q i), fun y hy ξ ↦ by
      simpa [Symbol.coefficient_inclusion] using hq i y (hψ i hy) ξ⟩
  -- So `Q` has principal symbol `σ_d(P)(x, ξ) ^ (-σ)`, in the order `0 - d σ` of the `cᵢ`.
  have hQ := sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq_sectionSymbolRpow_neg
    hP he hE hφ (fun i y hy ↦ hψ₁θ i y (subset_tsupport _ (by simp [hψ₁ i hy]))) ha hRneg hp hpd
    hpa₁ (NNReal.coe_pos.2 hσ) (NNReal.coe_lt_one.2 hσ1) (zero_sub _)
    (fun i y hy η hη hη0 ↦ by rw [hc'p i y η hη hη0, hψ₁ i hy, one_smul]) hPξ hPinj
  rwa [← congrArg (fun k ↦ sectionClassicalPrincipalSymbol k Q x ξ) (zero_sub (d * σ))]

include hφ hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa in
/-- **The negative powers of a positive elliptic operator on a bundle with chart expansions are
classical.** Let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order
`d > 0` on a compact manifold of positive dimension, whose realization `A` in `L²(E, μ)` with domain
`H^d(M; E)` is self-adjoint, strictly positive and has compact resolvent, and whose chart symbols
`aᵢ` have expansions `aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K` for every `K ≥ 1` as in
`TauCeti.exists_negPow_eq_sectionChartSobolevQuantization_classicalSymbol_sub`. Then for every real
`σ ≥ 0` there is a classical pseudodifferential operator `T` of order `-d σ` which is `A^{-σ}` on
smooth sections: `A^{-σ} u = T u` for every smooth section `u`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_expansion
    [NeZero n] (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hPe : IsSectionClassicalElliptic d P) (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le))
    (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(d * σ)) ∧
      ∀ u, (𝒜 hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u) :=
  exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_forall_lt_one hm hA h hApos hker
    hP hPe (fun _ hτ hτ1 ↦
      (hPe.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_lt_one hμ hΦ hρΦ he hE
        hφ hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa hP hm hA h hApos hker hτ hτ1).imp
          fun _ hT ↦ ⟨hT.1, hT.2.1⟩) σ

include hφ hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa in
/-- **The positive powers of a positive elliptic operator on a bundle with chart expansions are
classical.** Let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order
`d > 0` on a compact manifold of positive dimension, whose realization `A` in `L²(E, μ)` with domain
`H^d(M; E)` is self-adjoint, strictly positive and has compact resolvent, and whose chart symbols
`aᵢ` have expansions `aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K` for every `K ≥ 1` as in
`TauCeti.exists_negPow_eq_sectionChartSobolevQuantization_classicalSymbol_sub`. Then for every real
`σ ≥ 0` there is a classical pseudodifferential operator `T` of order `d σ` which is `A^σ` on
smooth sections: every smooth section `u` lies in the domain of `A^σ`, and `A^σ u = T u`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_expansion
    [NeZero n] (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hPe : IsSectionClassicalElliptic d P) (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le))
    (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (d * σ) ∧
      ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 hm.le).posPow hA h σ).domain,
        (𝒜 hm.le).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u) :=
  exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_forall_lt_one hA h hApos hker hP
    (fun _ hτ hτ1 ↦
      (hPe.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_lt_one hμ hΦ hρΦ he hE
        hφ hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa hP hm hA h hApos hker hτ hτ1).imp
          fun _ hT ↦ ⟨hT.1, hT.2.1⟩) σ

end IsSectionClassicalElliptic

/-! ### Positive principal symbols -/

include hE hφ in
/-- The fractional negative powers `A^{-σ}`, `0 < σ < 1`, of an operator on a bundle with a
Hermitian, positive definite principal symbol are classical pseudodifferential operators of order
`-d σ` on smooth sections, with principal symbol `σ_d(P)(x, ξ) ^ (-σ)` wherever `σ_d(P)(x, ξ)` is
positive and injective: with Seeley's cutoffs around the partition `φᵢ`, the chart symbols have
the expansions of
`TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_expansion`,
with the open left half-plane as the set of reciprocal parameters. -/
private theorem exists_mem_negPow_of_re_inner_pos_of_lt_one
    [NeZero n] (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v w : E x),
      ⟪sectionClassicalPrincipalSymbol d P x ξ v, w⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol d P x ξ w⟫_ℂ)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℂ)
    (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le)) (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(d * σ)) ∧
      (∀ u, (𝒜 hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u)) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        (sectionClassicalPrincipalSymbol d P x ξ).IsPositive →
        Function.Injective (sectionClassicalPrincipalSymbol d P x ξ) →
        sectionClassicalPrincipalSymbol (-(d * σ)) T x ξ =
          sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) (-(σ : ℝ)) x ξ := by
  -- Seeley's cutoffs: `ψᵢ = 1` near the support of `φᵢ`, `ψ₁ᵢ = 1` near that of `ψᵢ` and
  -- `θᵢ = 1` on that of `ψ₁ᵢ`, all supported in the chart targets.
  have hT (i : ι) (χ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) :
      (e i).target ∈ 𝓝ˢ (tsupport χ) :=
    (e i).open_target.mem_nhdsSet.2 χ.tsupport_subset
  choose ψ _ hφψ _ using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (φ i).hasCompactSupport.isCompact (hT i (φ i))
    (φ i).tsupport_subset
  choose ψ₁ _ hψψ₁ _ using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (ψ i).hasCompactSupport.isCompact (hT i (ψ i))
    (ψ i).tsupport_subset
  choose θ _ hψ₁θ _ using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (ψ₁ i).hasCompactSupport.isCompact (hT i (ψ₁ i))
    (ψ₁ i).tsupport_subset
  have hψ₁θ' (i : ι) : ∀ y ∈ tsupport (ψ₁ i), θ i y = 1 := fun y hy ↦
    (hψ₁θ i).self_of_nhdsSet y hy
  let _ : ∀ x, InnerProductSpace ℝ (E x) := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  -- The fibre norms vary continuously, hence so do the real parts of the inner products.
  have : IsContinuousRiemannianBundle V E := ContinuousFiberNorm.isContinuousRiemannianBundle
  -- The real parts of the Hermitian inner products are invariant under `i`, and the symmetry and
  -- positivity of the principal symbol are read in them.
  have hI x (u w : E x) := real_inner_smul_smul_of_norm_eq_one Complex.norm_I u w
  have hpos' x ξ (hξ : ξ ≠ 0) (v : E x) (hv : v ≠ 0) :
      0 < ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ]
    exact hpos x ξ hξ v hv
  -- The chart symbols expand around positive models, parameter-elliptic on the open left
  -- half-plane, which lies in the sector `Re r ≤ 0 · ‖r‖` and contains the open negative real
  -- axis.
  obtain ⟨p, hp, b, hdat, -⟩ :=
    exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos hI hP
      (fun x ξ ↦ LinearMap.IsSymmetric.restrictScalars (hsym x ξ)) hpos' hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ
      he hE hφ hφψ hψψ₁ hψ₁θ' zero_lt_one
      (R := ⟨{r : ℂ | r.re < 0}, isOpen_lt Complex.continuous_re continuous_const⟩)
      (fun r hr ↦ by simpa using (Opens.mem_mk.1 hr).le)
  choose hpd hbd a ha _ _ hq using hdat
  -- A positive definite principal symbol is invertible at nonzero covectors.
  have hPe := isSectionClassicalElliptic_of_re_inner_apply_self_pos hpos
  refine hPe.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_lt_one
    hμ hΦ hρΦ he hE hφ hφψ hψψ₁ hψ₁θ' (a := fun i ↦ (a i).toSymbol) ha
    (fun _ τ hτ ↦ Opens.mem_mk.2 (by simpa using hτ)) hp hpd hbd (fun K hK ↦ ?_) hP hm hA h
    hApos hker hσ hσ1
  choose q _ hapq using fun i ↦ hq i K hK
  exact ⟨q, fun i y hy ξ ↦ ((hapq i).self_of_nhdsSet y hy ξ).symm⟩

include hE hφ in
/-- **The negative powers of an operator on a bundle with a positive principal symbol are
classical.** Let `E` carry a Hermitian metric with continuous fibre norms over a compact manifold
of positive dimension, and let `P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of
order `d > 0` whose principal symbol `σ_d(P)(x, ξ)` is Hermitian and positive definite at every
nonzero covector. Let `μ` be a finite measure with a smooth positive density, and suppose that the
realization `A` of `P` in `L²(E, μ)` with domain `H^d(M; E)` is self-adjoint, strictly positive and
has compact resolvent. Suppose that `M` has a finite atlas of charts `eᵢ` whose sources lie in the
base sets of trivializations `tᵢ` of `E`, with cutoffs `φᵢ` whose readings on `M` add up to `1`.
Then for every real `σ ≥ 0` there is a classical pseudodifferential operator `T` of order `-d σ`
which is `A^{-σ}` on smooth sections: `A^{-σ} u = T u` for every smooth section `u`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_re_inner_pos [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v w : E x),
      ⟪sectionClassicalPrincipalSymbol d P x ξ v, w⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol d P x ξ w⟫_ℂ)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℂ)
    (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le)) (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(d * σ)) ∧
      ∀ u, (𝒜 hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u) := by
  have hPe := isSectionClassicalElliptic_of_re_inner_apply_self_pos hpos
  exact hPe.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_forall_lt_one hm hA h
    hApos hker hP (fun _ hτ hτ1 ↦ (exists_mem_negPow_of_re_inner_pos_of_lt_one hμ hΦ hρΦ he hE hφ
      hP hsym hpos hm hA h hApos hker hτ hτ1).imp fun _ hT ↦ ⟨hT.1, hT.2.1⟩) σ

include hE hφ in
/-- **The positive powers of an operator on a bundle with a positive principal symbol are
classical.** Let `E`, `P`, `μ`, `A` and the atlas be as in
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_re_inner_pos`: `P` has
order `d > 0` and a Hermitian, positive definite principal symbol, and `A` is self-adjoint, strictly
positive and has compact resolvent. Then for every real `σ ≥ 0` there is a classical
pseudodifferential operator `T` of order `d σ` which is `A^σ` on smooth sections: every smooth
section `u` lies in the domain of `A^σ`, and `A^σ u = T u`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_re_inner_pos [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v w : E x),
      ⟪sectionClassicalPrincipalSymbol d P x ξ v, w⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol d P x ξ w⟫_ℂ)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℂ)
    (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le)) (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (d * σ) ∧
      ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 hm.le).posPow hA h σ).domain,
        (𝒜 hm.le).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u) :=
  exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_forall_lt_one hA h hApos hker hP
    (fun _ hτ hτ1 ↦ (exists_mem_negPow_of_re_inner_pos_of_lt_one hμ hΦ hρΦ he hE hφ hP hsym hpos
      hm hA h hApos hker hτ hτ1).imp fun _ hT ↦ ⟨hT.1, hT.2.1⟩) σ

/-! ### Principal symbols of the powers -/

include hE hφ in
/-- **The principal symbols of the negative powers of an operator on a bundle with a positive
principal symbol.** Let `E`, `P`, `μ`, `A` and the atlas be as in
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_re_inner_pos`: `P` has
order `d > 0` and a Hermitian, positive definite principal symbol, and `A` is self-adjoint, strictly
positive and has compact resolvent. Then for every real `σ ≥ 0`, every operator `T` on smooth
sections which is `A^{-σ}` there has principal symbol `σ_d(P)(x, ξ) ^ (-σ)` of order `-d σ`
(`TauCeti.sectionSymbolRpow`). At every nonzero covector `ξ ∈ T*ₓM` this is the real power of the
positive endomorphism `σ_d(P)(x, ξ)` of `E_x` in the continuous functional calculus; at `ξ = 0`
both sides vanish, by the convention of `TauCeti.sectionSymbolRpow`. -/
theorem sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_re_inner_pos
    [NeZero n] (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v w : E x),
      ⟪sectionClassicalPrincipalSymbol d P x ξ v, w⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol d P x ξ w⟫_ℂ)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℂ)
    (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le)) (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) {σ : ℝ≥0} {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, (𝒜 hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
      ContMDiffSection.toLp 2 μ (T u))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (-(d * σ)) T x ξ =
      sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) (-(σ : ℝ)) x ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector]
  -- The fractional negative powers have the principal symbols `σ_d(P)(x, ξ) ^ (-τ)`, and these
  -- determine those of all negative powers.
  have hPξ := LinearMap.IsSymmetric.isPositive_of_re_inner_pos (hsym x ξ) (hpos x ξ hξ)
  have hPinj := (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1
    (isSectionClassicalElliptic_of_re_inner_apply_self_pos hpos) x) ξ hξ).1
  exact sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_forall_lt_one hA h
    hApos hPξ (fun _ hτ hτ1 ↦ (exists_mem_negPow_of_re_inner_pos_of_lt_one hμ hΦ hρΦ he hE hφ hP
      hsym hpos hm hA h hApos hker hτ hτ1).imp fun _ hS ↦ ⟨hS.1, hS.2.1, hS.2.2 x ξ hPξ hPinj⟩) hT

include hE hφ in
/-- **The principal symbols of the positive powers of an operator on a bundle with a positive
principal symbol.** Let `E`, `P`, `μ`, `A` and the atlas be as in
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_re_inner_pos`: `P` has
order `d > 0` and a Hermitian, positive definite principal symbol, and `A` is self-adjoint, strictly
positive and has compact resolvent. Then for every real `σ ≥ 0`, every operator `T` on smooth
sections which is `A^σ` there, as in
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_re_inner_pos`, has
principal symbol `σ_d(P)(x, ξ) ^ σ` of order `d σ` (`TauCeti.sectionSymbolRpow`). At every
nonzero covector `ξ ∈ T*ₓM` this is the real power of the positive endomorphism `σ_d(P)(x, ξ)` of
`E_x` in the continuous functional calculus; at `ξ = 0` both sides vanish, by the convention of
`TauCeti.sectionSymbolRpow`. -/
theorem sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_re_inner_pos
    [NeZero n] (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v w : E x),
      ⟪sectionClassicalPrincipalSymbol d P x ξ v, w⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol d P x ξ w⟫_ℂ)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℂ)
    (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le)) (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) {σ : ℝ≥0} {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 hm.le).posPow hA h σ).domain,
      (𝒜 hm.le).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (d * σ) T x ξ =
      sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) σ x ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector]
  -- The fractional negative powers have the principal symbols `σ_d(P)(x, ξ) ^ (-τ)`, and these
  -- determine those of all positive powers.
  have hPξ := LinearMap.IsSymmetric.isPositive_of_re_inner_pos (hsym x ξ) (hpos x ξ hξ)
  have hPinj := (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1
    (isSectionClassicalElliptic_of_re_inner_apply_self_pos hpos) x) ξ hξ).1
  exact sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_forall_lt_one hA h hApos
    hker hPξ hPinj (fun _ hτ hτ1 ↦ (exists_mem_negPow_of_re_inner_pos_of_lt_one hμ hΦ hρΦ he hE hφ
      hP hsym hpos hm hA h hApos hker hτ hτ1).imp
        fun _ hS ↦ ⟨hS.1, hS.2.1, hS.2.2 x ξ hPξ hPinj⟩) hT

/-! ### Positive realizations -/

namespace IsSectionClassicalElliptic

include hE hφ in
/-- **The negative powers of a positive elliptic operator on a bundle are classical.** Let `E`
carry a Hermitian metric whose real part is a smooth Riemannian metric, over a compact manifold of
positive dimension, and let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator
of order `d > 0`. Let `μ` be a finite measure with a smooth positive density, and suppose that the
realization `A` of `P` in `L²(E, μ)` with domain `H^d(M; E)` is self-adjoint, strictly positive and
has compact resolvent. Suppose that `M` has a finite atlas of charts `eᵢ` whose sources lie in the
base sets of trivializations `tᵢ` of `E`, with cutoffs `φᵢ` whose readings on `M` add up to `1`.
Then for every real `σ ≥ 0` there is a classical pseudodifferential operator `T` of order `-d σ`
which is `A^{-σ}` on smooth sections: `A^{-σ} u = T u` for every smooth section `u`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow [NeZero n]
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le)) (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(d * σ)) ∧
      ∀ u, (𝒜 hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u) := by
  -- `A` is symmetric and nonnegative, so the principal symbol of `P` is Hermitian and positive
  -- definite at every nonzero covector.
  have hsym x ξ :=
    (isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization hμ hG hm.le hP
      hA.isFormalAdjoint hApos x ξ).isSymmetric
  exact exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_re_inner_pos hμ hΦ hρΦ he
    hE hφ hP hsym (fun x _ hξ _ hv ↦
      re_inner_sectionClassicalPrincipalSymbol_pos_of_sectionChartSobolevRealization hμ hG hP hPe
        hA.isFormalAdjoint hApos x hξ hv) hm hA h hApos hker σ

include hE hφ in
/-- **The positive powers of a positive elliptic operator on a bundle are classical.** Let `E`,
`P`, `μ`, `A` and the atlas be as in
`TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_negPow`:
`P` is elliptic of order `d > 0`, and `A` is self-adjoint, strictly positive and has compact
resolvent. Then for every real `σ ≥ 0` there is a classical pseudodifferential operator `T` of order
`d σ` which is `A^σ` on smooth sections: every smooth section `u` lies in the domain of `A^σ`, and
`A^σ u = T u`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_posPow [NeZero n]
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le)) (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (d * σ) ∧
      ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 hm.le).posPow hA h σ).domain,
        (𝒜 hm.le).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u) := by
  -- `A` is symmetric and nonnegative, so the principal symbol of `P` is Hermitian and positive
  -- definite at every nonzero covector.
  have hsym x ξ :=
    (isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization hμ hG hm.le hP
      hA.isFormalAdjoint hApos x ξ).isSymmetric
  exact exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_re_inner_pos hμ hΦ hρΦ he
    hE hφ hP hsym (fun x _ hξ _ hv ↦
      re_inner_sectionClassicalPrincipalSymbol_pos_of_sectionChartSobolevRealization hμ hG hP hPe
        hA.isFormalAdjoint hApos x hξ hv) hm hA h hApos hker σ

include hE hφ in
/-- **The principal symbols of the negative powers of a positive elliptic operator on a bundle.**
Let `E`, `P`, `μ`, `A` and the atlas be as in
`TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_negPow`:
`P` is elliptic of order `d > 0`, and `A` is self-adjoint, strictly positive and has compact
resolvent. Then for every real `σ ≥ 0`, every operator `T` on smooth sections which is `A^{-σ}`
there has principal symbol `σ_d(P)(x, ξ) ^ (-σ)` of order `-d σ`
(`TauCeti.sectionSymbolRpow`). At every nonzero covector `ξ ∈ T*ₓM` this is the real power of the
positive endomorphism `σ_d(P)(x, ξ)` of `E_x` in the continuous functional calculus; at `ξ = 0`
both sides vanish, by the convention of `TauCeti.sectionSymbolRpow`. -/
theorem sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow [NeZero n]
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le)) (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) {σ : ℝ≥0} {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, (𝒜 hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
      ContMDiffSection.toLp 2 μ (T u))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (-(d * σ)) T x ξ =
      sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) (-(σ : ℝ)) x ξ := by
  -- `A` is symmetric and nonnegative, so the principal symbol of `P` is Hermitian and positive
  -- definite at every nonzero covector.
  have hsym x ξ :=
    (isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization hμ hG hm.le hP
      hA.isFormalAdjoint hApos x ξ).isSymmetric
  exact sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_re_inner_pos hμ hΦ hρΦ
    he hE hφ hP hsym (fun x _ hξ _ hv ↦
      re_inner_sectionClassicalPrincipalSymbol_pos_of_sectionChartSobolevRealization hμ hG hP hPe
        hA.isFormalAdjoint hApos x hξ hv) hm hA h hApos hker hT x ξ

include hE hφ in
/-- **The principal symbols of the positive powers of a positive elliptic operator on a bundle.**
Let `E`, `P`, `μ`, `A` and the atlas be as in
`TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_negPow`:
`P` is elliptic of order `d > 0`, and `A` is self-adjoint, strictly positive and has compact
resolvent. Then for every real `σ ≥ 0`, every operator `T` on smooth sections which is `A^σ` there,
as in
`TauCeti.IsSectionClassicalElliptic.exists_mem_sectionClassicalPseudodifferentialOperators_posPow`,
has principal symbol `σ_d(P)(x, ξ) ^ σ` of order `d σ` (`TauCeti.sectionSymbolRpow`). At every
nonzero covector `ξ ∈ T*ₓM` this is the real power of the positive endomorphism `σ_d(P)(x, ξ)` of
`E_x` in the continuous functional calculus; at `ξ = 0` both sides vanish, by the convention of
`TauCeti.sectionSymbolRpow`. -/
theorem sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow [NeZero n]
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hm : 0 < d) (hA : IsSelfAdjoint (𝒜 hm.le)) (h : (𝒜 hm.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 hm.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hm.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hm.le).ker = ⊥) {σ : ℝ≥0} {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hT : ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 hm.le).posPow hA h σ).domain,
      (𝒜 hm.le).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (d * σ) T x ξ =
      sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) σ x ξ := by
  -- `A` is symmetric and nonnegative, so the principal symbol of `P` is Hermitian and positive
  -- definite at every nonzero covector.
  have hsym x ξ :=
    (isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization hμ hG hm.le hP
      hA.isFormalAdjoint hApos x ξ).isSymmetric
  exact sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_re_inner_pos hμ hΦ hρΦ he
    hE hφ hP hsym (fun x _ hξ _ hv ↦
      re_inner_sectionClassicalPrincipalSymbol_pos_of_sectionChartSobolevRealization hμ hG hP hPe
        hA.isFormalAdjoint hApos x hξ hv) hm hA h hApos hker hT x ξ

end IsSectionClassicalElliptic

end TauCeti
