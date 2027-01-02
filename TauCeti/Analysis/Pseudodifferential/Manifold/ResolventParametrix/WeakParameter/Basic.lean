/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.OperatorParametrix
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.WeakParameter
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
import TauCeti.Analysis.Pseudodifferential.Pseudolocality
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Classical
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Cutoff
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The weakly parametric resolvent parametrix of a positive elliptic operator

Let `P` be a classical pseudodifferential operator of order `d` on a manifold `M` modelled on
`ℝⁿ` (`TauCeti.classicalPseudodifferentialOperators`) whose principal symbol `σ_d(P)` is positive
at every nonzero covector, as for a strictly positive self-adjoint elliptic operator
(`TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_pos`). Seeley's construction of the complex
powers of `P` approximates the normalized resolvent `(1 - r P)⁻¹ = -λ (P - λ)⁻¹`, `r = 1 / λ`, by
parametrices built in the weakly parametric calculus of Grubb and Seeley, whose remainders are
controlled uniformly in the spectral parameter. This file reads that construction in one chart,
and patches the local parametrices over a finite atlas of a compact manifold.

Let `e` be a chart of the maximal atlas and `φ`, `ψ`, `ψ₁`, `θ` cutoffs in its target, with `ψ = 1`
on the support of `φ`, `ψ₁ = 1` near that of `ψ` and `θ = 1` on that of `ψ₁`. Let `a` be the
symbol of the chart compression `u ↦ θ · (P ((θ u) ∘ e)) ∘ e⁻¹`. Its principal symbol is
`σ_d(P)` read in the chart (`TauCeti.coefficient_principal_eq_classicalPrincipalSymbol`), hence
positive near the support of `ψ`. For a sector `R` of reciprocal parameters, `Re r ≤ c ‖r‖` with
`c < 1`, there are then `r₀ > 0` and a symbol `p` of order `d`, equal to `a` near the support of
`ψ`, which is parameter-elliptic on the parameters `r ∈ R` with `‖r‖ < r₀`
(`TauCeti.ClassicalSymbol.exists_isParameterElliptic_inter_ball_eq_of_pos`). With `Bₙ(r)` the
truncated right parametrix of `1 - r p`
(`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix`) and `g` the pullback through
`θ` of `ψ₁ · Op(Bₙ(r)) (φ · (u ∘ e⁻¹))`, for every smooth `u` on `M`

`ψ · ((g - r P g) ∘ e⁻¹) = φ · (u ∘ e⁻¹) + r Op(ψ τ(r)) (φ · (u ∘ e⁻¹))`

on the chart target, where the symbols `τ(r)` of order `d - N` give operators
`H^s → H^{s + N - d}` bounded uniformly in `r`
(`TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`). Since
`r = 1 / λ`, the local parametrix thus inverts `1 - r P` near the support of `φ`, up to an error
of size `O(‖λ‖⁻¹)` from `H^s` to `H^{s + N - d}`, for all large spectral parameters in the sector.

Unlike a differential operator, `P` is not local, so the identity is stated after multiplication
by `ψ`.

**On a compact manifold.** For finitely many charts `eᵢ` with cutoffs `φᵢ` whose readings on `M`
add up to `1`, the sum `G(r)` of the local parametrices `gᵢ`
(`TauCeti.patchedRightNormalizedResolventParametrix`) is a right parametrix of `1 - r P`
whose remainder gains `N - d` orders uniformly in the parameters `r ∈ R` with `‖r‖ < r₀ᵢ` for all
`i`: for every real `s`,

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + N - d}(M)} ≤ C ‖u‖_{H^s(M)}`

in the chart Sobolev norms (`TauCeti.chartReading`)
(`TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`).
The part of `gᵢ - r P gᵢ` away from the support of `ψᵢ` is what the local identity leaves out. Take
a cutoff `χ` with `χ = 1` near the support of `φ` and `ψ = 1` near that of `χ`, and split
`g = χ g + (1 - χ) g`. Then `g - r P g - φ u` is

`r Op(ψ τ(r)) φ u + (1 - ψ) (1 - χ) g - r (1 - ψ) P (χ g) - r (1 - ψ) P ((1 - χ) g)`.

In the chart, `(1 - χ) g` is `(1 - χ) θ Op(Bₙ(r)) φ`, an operator between cutoffs with disjoint
supports, so it maps every `H^s` into every `H^t` uniformly in `r`: the weakly parametric symbols
have seminorms bounded uniformly in `r`, and between separated cutoffs a quantization is that of a
composition remainder of arbitrarily low order
(`TauCeti.Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le`,
`TauCeti.Symbol.quantizeSchwartzValue_sharpRemainder_smulLeft_ofSpatial`). The operator
`(1 - ψ) P χ` has order `-∞` by pseudolocality
(`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`), and `P` itself
loses only `d` orders.

**Expansions, uniformly on a sector.** The parametrices above invert `1 - r P` only for small `r`,
that is for large spectral parameters `λ = 1 / r`, since the full chart symbol need not be
parameter-elliptic at low frequencies, and their remainders carry a factor `r`. Balakrishnan's
formula for the negative powers integrates over the whole negative real axis of spectral
parameters. As in Seeley's construction, one therefore inverts only a parameter-elliptic leading
part `p` of the chart symbol and treats the lower-order terms through the formal parametrix of the
expansion `1 - r (p + b₀ + b₁ + ⋯)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`). If over the support
of `ψᵢ` the chart symbol is `pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ`, with `pᵢ` parameter-elliptic on `Rᵢ` and
`qᵢ` of order `d - min N K`, then the patched parametrix `G(r)` of these expansions
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix`) satisfies

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + min N K}(M)} ≤ C ‖u‖_{H^s(M)}`

for all `r` in every `Rᵢ`, with no bound on `r`
(`exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le` in
the namespace `TauCeti`), and `r G(r)` maps `H^s(M)` to `H^{s + d}(M)` uniformly in `r`
(`TauCeti.exists_norm_chartReading_smul_patchedExpansionRightNormalizedResolventParametrix_le`).
The factor `r` disappears because the truncated parametrices decay in the parameter: `r Bₙ(r)` is
a weakly parametric symbol of frequency order `-d`, which absorbs the factor `r` in front of `P`
in the terms away from the support of `ψᵢ`.

When the principal symbol of `P` is positive, such expansions exist in every chart, to any order,
on the whole sector: near the support of `ψ` the chart symbol is `p + b₀ + ⋯ + b_{k-2} + q` for
every `k ≥ 1`, with `p` homogeneous of degree `d` above the radius `2`, parameter-elliptic on every
sector `Re r ≤ c ‖r‖`, `c < 1`, and equal there to the principal symbol of `a` at large frequencies,
the `bₗ` the lower homogeneous terms of `a` cut off at low frequencies, and `q` of order `d - k`
(`exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression` in the
namespace `TauCeti`). So for every `K` the patched parametrix of the expansions truncated to `K`
terms gains `K` orders uniformly on any open subset of such a sector, such as the open left
half-plane
(`TauCeti.exists_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos`).

## Main results

* `TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression`:
  in a chart, the symbol of an operator with positive principal symbol is a positive model,
  parameter-elliptic on every sector, plus its lower homogeneous terms, up to any order.
* `TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`: the
  weakly parametric right parametrix of `1 - r P` in one chart, for large spectral parameters in a
  sector.
* `TauCeti.patchedRightNormalizedResolventParametrix`: the sum of these local parametrices over
  finitely many charts.
* `TauCeti.exists_norm_chartReading_patchedRightNormalizedResolventParametrix_le`: the patched
  parametrix is bounded on every `H^s(M)`, uniformly in `r`.
* `TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`:
  over a finite atlas, the patched parametrix is a right parametrix of `1 - r P` on a compact
  manifold, with remainder gaining `N - d` orders uniformly in `r`.
* `exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression` in the
  namespace `TauCeti`: in one chart, the symbol of an operator with positive principal symbol is a
  positive model, parameter-elliptic on every sector, plus its lower homogeneous terms up to any
  order.
* `TauCeti.exists_expansionRightNormalizedResolventParametrix_sub_smul_eq_add`: the right
  parametrix of an expansion of `1 - r P` in one chart, with a remainder free of the factor `r`.
* `TauCeti.patchedExpansionRightNormalizedResolventParametrix`: the sum of these local
  parametrices over finitely many charts.
* `exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le` in
  the namespace `TauCeti`: it is a right parametrix of `1 - r P` whose remainder gains `min N K`
  orders uniformly on the whole parameter sets.
* `TauCeti.exists_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos`: for a
  positive principal symbol, right parametrices of `1 - r P` gaining any number of orders uniformly
  on a sector.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §11.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology Distributions SchwartzMap ComplexOrder

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {d : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- The symbol of a chart compression of an operator with positive principal symbol has a positive
principal symbol where both cutoffs are `1`. -/
private theorem coefficient_principal_pos_of_classicalPrincipalSymbol_pos
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {y : CoordinateSpace n} (hy : y ∈ e.target) (hθ : θ y = 1)
    (hpos : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {η : CoordinateSpace n} (hη : η ≠ 0) :
    0 < a.principal.coefficient (y, η) 1 := by
  have hx : e.symm y ∈ e.source := e.map_target hy
  have h := coefficient_principal_eq_classicalPrincipalSymbol hP he θ θ ha hx η
  rw [e.right_inv hy, hθ] at h
  rw [h]
  simpa using hpos _ fun h0 ↦ hη <|
    (innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx).1 h0

/-- The symbol of the chart compression of an operator whose principal symbol is positive over the
support of `ψ₁`, with `ψ₁ = 1` near the support of `ψ` and `θ = 1` on the support of `ψ₁`, has a
positive principal symbol over an open set containing the support of `ψ`. -/
private theorem exists_isOpen_tsupport_subset_and_coefficient_principal_pos
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) :
    ∃ U : Set (CoordinateSpace n), IsOpen U ∧ tsupport ψ ⊆ U ∧
      ∀ y ∈ U, ∀ η, η ≠ 0 → 0 < a.principal.coefficient (y, η) 1 := by
  -- The open set where `ψ₁ = 1` contains the support of `ψ`.
  have hUψ₁ : ∀ y ∈ interior {y | ψ₁ y = 1}, y ∈ tsupport ψ₁ := fun y hy ↦
    subset_tsupport _ (by rw [Function.mem_support, interior_subset hy]; exact one_ne_zero)
  exact ⟨_, isOpen_interior,
    fun y hy ↦ mem_interior_iff_mem_nhds.2 (hψψ₁.filter_mono (nhds_le_nhdsSet hy)),
    fun y hy η hη ↦ coefficient_principal_pos_of_classicalPrincipalSymbol_pos hP he ha
      (ψ₁.tsupport_subset (hUψ₁ y hy)) (hψ₁θ y (hUψ₁ y hy)) (hpos y (hUψ₁ y hy)) hη⟩

/-- **A parameter-elliptic symbol agreeing with the chart symbol.** If the principal symbol of `P`
is positive over the support of `ψ₁`, with `ψ₁ = 1` near the support of `ψ` and `θ = 1` on the
support of `ψ₁`, then the symbol `a` of the chart compression of `P` by `θ` agrees near the support
of `ψ` with a symbol which is parameter-elliptic for large spectral parameters in a sector. -/
private theorem exists_isParameterElliptic_eq_chartSymbol
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {c : ℝ} (hc : c < 1) {R : Set ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ p : Symbol n ℂ ℂ d, p.IsParameterElliptic (R ∩ Metric.ball 0 r₀) ∧
      ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ) := by
  obtain ⟨U, hU, hKU, hUa⟩ :=
    exists_isOpen_tsupport_subset_and_coefficient_principal_pos hP he hψψ₁ hψ₁θ hpos ha
  exact a.exists_isParameterElliptic_inter_ball_eq_of_pos ψ.hasCompactSupport.isCompact hU hKU hUa
    hc hR

/-- **The chart symbol of a positive operator as an expansion around a positive model.** Let `P`
be a classical pseudodifferential operator of order `d` whose principal symbol is positive at the
nonzero covectors over the support of `ψ₁`, with `ψ₁ = 1` near the support of `ψ` and `θ = 1` on
the support of `ψ₁`, and let `a` be the symbol of the chart compression of `P` by `θ`. Then there
are a symbol `p` of order `d`, homogeneous of degree `d` above the radius `2`, parameter-elliptic on
every set of reciprocal parameters in a sector `Re r ≤ c ‖r‖` with `c < 1`, and equal near the
support of `ψ` to the principal symbol of `a` at the frequencies of norm at least `2`, and symbols
`bₗ` of orders `d - (l + 1)`, homogeneous of these degrees above the radius `2`, where they are the
homogeneous terms `a_{d - (l + 1)}` of `a`, such that for every `k ≥ 1`

`a = p + b₀ + ⋯ + b_{k-2} + q`

near the support of `ψ`, for a symbol `q` of order `d - k` with compact spatial support.

These are the expansions whose parametrices invert `1 - r P` uniformly on the whole sector
(`TauCeti.exists_expansionRightNormalizedResolventParametrix_sub_smul_eq_add`), and whose
Balakrishnan integrals are classical
(`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`), with
remainders gaining any prescribed number of orders as `k` grows. Unlike the full chart symbol `a`,
which need not be parameter-elliptic at low frequencies, only the leading part `p` is inverted. -/
theorem exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {a : ClassicalSymbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) :
    ∃ p : Symbol n ℂ ℂ d, p.IsHomogeneousAbove d 2 ∧
      (∀ {c : ℝ} {R : Set ℂ}, c < 1 → (∀ r ∈ R, r.re ≤ c * ‖r‖) → p.IsParameterElliptic R) ∧
      (∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, 2 ≤ ‖ξ‖ →
        p.coefficient (y, ξ) = a.principal.coefficient (y, ξ)) ∧
      ∃ b : (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ)),
        (∀ l, (b l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
        (∀ l y ξ, 2 ≤ ‖ξ‖ → (b l).coefficient (y, ξ) = (a.term (l + 1)).coefficient (y, ξ)) ∧
        ∀ k : ℕ, k ≠ 0 → ∃ q : Symbol n ℂ ℂ (d - k), q.HasCompactSpatialSupport ∧
          ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, a.toSymbol.coefficient (y, ξ) =
            p.coefficient (y, ξ) + ∑ l ∈ Finset.range (k - 1), (b l).coefficient (y, ξ) +
              q.coefficient (y, ξ) := by
  obtain ⟨U, hU, hKU, hUa⟩ :=
    exists_isOpen_tsupport_subset_and_coefficient_principal_pos hP he hψψ₁ hψ₁θ hpos ha
  exact a.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_pos
    ψ.hasCompactSupport.isCompact hU hKU hUa

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **A local parametrix identity, read on `M`.** Let `p` agree with the chart symbol `a` of `P`
over the support of `ψ`, where `θ = 1`, and let `B` be a symbol vanishing at the positions where
`ψ₁ = 0`. If the quantization of the symbol `1 - r p` satisfies, at the point `y`,
`ψ · Op(1 - r p) w = ψ · (φ · (u ∘ e⁻¹)) + T` for `w = Op(B) (φ · (u ∘ e⁻¹))`, then the
pullback `g` of `w` through `θ` satisfies `ψ(y) (g - r P g)(e⁻¹ y) = φ(y) u(e⁻¹ y) + T`. -/
private theorem smul_sub_smul_complexCutoffPullback_apply_eq
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) {a : Symbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {p : Symbol n ℂ ℂ d}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) = a.coefficient (y, ξ))
    {m : ℝ} {B : Symbol n ℂ ℂ m} (hB : ∀ x, ψ₁ x = 0 → ∀ ξ, B.coefficient (x, ξ) = 0)
    (r : ℂ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n) {T : ℂ}
    (hT : ψ y = 0 → T = 0)
    (hid : ∀ {μ : ℝ} (b : Symbol n ℂ ℂ μ), b.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
      ∀ w : 𝓢(CoordinateSpace n, ℂ),
        ⇑w = quantizeSchwartzValue B.coefficient (e.cutoffPushforwardSchwartz he φ u) →
        (ψ y : ℂ) • quantizeSchwartzValue b.coefficient w y =
          (ψ y : ℂ) • e.cutoffPushforwardSchwartz he φ u y + T) :
    (ψ y : ℂ) • (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue B.coefficient (e.cutoffPushforwardSchwartz he φ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) -
      r • P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue B.coefficient (e.cutoffPushforwardSchwartz he φ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)))) (e.symm y) =
      e.cutoffPushforwardSchwartz he φ u y + T := by
  set uφ := e.cutoffPushforwardSchwartz he φ u
  -- `Op(B) uφ` is supported in the support of `ψ₁`, hence a Schwartz function `w`.
  have hwc : HasCompactSupport (quantizeSchwartzValue B.coefficient uφ) :=
    ψ₁.hasCompactSupport.mono fun x hx h ↦ hx <| by
      rw [quantizeSchwartzValue_congr_left (b := (0 : ℂ) • B.coefficient)
        (fun ξ ↦ by simp [hB x h ξ]), quantizeSchwartzValue_smul_left, zero_smul]
  set w : 𝓢(CoordinateSpace n, ℂ) := hwc.toSchwartzMap (Symbol.contDiff_quantizeSchwartzValue B uφ)
  have hw : ⇑w = quantizeSchwartzValue B.coefficient uφ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨b, hb, hOpb⟩ := p.exists_coefficient_eq_one_sub_smul r
  have hψuφ : (ψ y : ℂ) • uφ y = uφ y := by
    rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]
    by_cases hφy : φ y = 0
    · simp [hφy]
    · simp [hφψ y (subset_tsupport _ hφy)]
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.complex_smul_apply, smul_eq_mul]
  by_cases hψy : ψ y = 0
  · -- Outside the support of `ψ` both sides vanish, since `ψ = 1` on the support of `φ`.
    have hφy : φ y = 0 := by
      by_contra h
      exact one_ne_zero ((hφψ y (subset_tsupport _ h)).symm.trans hψy)
    simp [hψy, hT hψy, uφ, hφy]
  have hy : y ∈ tsupport ψ := subset_tsupport _ hψy
  have hyt : y ∈ e.target := ψ.tsupport_subset hy
  -- On the chart, `g = w ∘ e` and `P g = Op(a) w = Op(p) w`, since `p = a` at `y`.
  have hg : ContMDiffMap.ofContDiff (quantizeSchwartzValue B.coefficient uφ)
      (Symbol.contDiff_quantizeSchwartzValue _ _) = ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext x
    simp [hw]
  have hgy : e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) (e.symm y) =
      w y := by
    rw [e.complexCutoffPullback_apply_of_mem he θ _ (e.map_target hyt), e.right_inv hyt, hθψ y hy]
    simp
  have hPg : P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff w (w.smooth ⊤)))
      (e.symm y) = quantizeSchwartzValue p.coefficient w y := by
    rw [quantizeSchwartzValue_congr_left (hpa y hy) w, ha w y, e.complexChartCompression_apply he,
      hθψ y hy, one_smul]
  rw [hg, hgy, hPg]
  have := hid b hb w hw
  rw [hOpb, hψuφ] at this
  simpa [smul_eq_mul, mul_sub] using this

/-- **The weakly parametric right parametrix of `1 - r P` in a chart.** Let `P` be a classical
pseudodifferential operator of order `d` on `M`, `e` a chart of the maximal atlas and `φ`,
`ψ`, `ψ₁`, `θ` cutoffs in its target with `ψ = 1` on the support of `φ`, `ψ₁ = 1` near the
support of `ψ` and `θ = 1` on the support of `ψ₁`, and suppose that the principal symbol of `P`
is positive at the nonzero covectors over the support of `ψ₁`. Let `R` be an open set of
reciprocal parameters in a sector `Re r ≤ c ‖r‖` with `c < 1`, and `N ≥ 1`.

Then the chart compression of `P` by `θ` is the quantization of a classical symbol `a`, and there
are `r₀ > 0`, a symbol `p` of order `d` equal to `a` near the support of `ψ` and parameter-elliptic
on the parameters `r ∈ R` with `‖r‖ < r₀`, and symbols `τ(r)` of order `d - N` with
`Op(ψ τ(r)) : H^s → H^{s + N - d}` bounded uniformly in `r`, such that for every smooth `u` on
`M`, with `g` the pullback through `θ` of `ψ₁ · Op(Bₙ(r)) (φ · (u ∘ e⁻¹))`, `Bₙ(r)` the truncated
right parametrix of `1 - r p`,

`ψ(y) (g - r P g)(e⁻¹ y) = φ(y) u(e⁻¹ y) + r Op(ψ τ(r)) (φ · (u ∘ e⁻¹)) (y)`

for every `y`. -/
theorem exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    (hpos : ∀ y ∈ tsupport ψ₁, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (e.symm y) →L[ℝ] ℝ,
      ξ ≠ 0 → 0 < classicalPrincipalSymbol d P (e.symm y) ξ)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) {N : ℕ} (hN : N ≠ 0) :
    ∃ a : ClassicalSymbol n ℂ ℂ d,
      (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
        quantizeSchwartzValue a.toSymbol.coefficient u y =
          e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
      ∃ (r₀ : ℝ) (_ : 0 < r₀) (p : Symbol n ℂ ℂ d)
        (hp : p.IsParameterElliptic (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ))
        (τ : (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ) → Symbol n ℂ ℂ (d - N)),
        (∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ ξ, p.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
        (∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
          (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
            (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) ∧
        ∀ (r : (R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ : Opens ℂ))
          (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
          (ψ y : ℂ) • (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
              (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
                (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                  (WeakParameterSymbol.rightNormalizedResolventParametrix p hp N)).toSymbol
                    r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
              (Symbol.contDiff_quantizeSchwartzValue _ _)) -
            (r : ℂ) • P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
              (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
                (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                  (WeakParameterSymbol.rightNormalizedResolventParametrix p hp N)).toSymbol
                    r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
              (Symbol.contDiff_quantizeSchwartzValue _ _)))) (e.symm y) =
            e.cutoffPushforwardSchwartz he φ u y + (r : ℂ) • quantizeSchwartzValue
              ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
                (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
              (e.cutoffPushforwardSchwartz he φ u) y := by
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e he θ θ
  have hθψ : ∀ y ∈ tsupport ψ, θ y = 1 := fun y hy ↦ hψ₁θ y <| subset_tsupport _ <| by
    rw [Function.mem_support, hψψ₁.self_of_nhdsSet y hy]
    exact one_ne_zero
  obtain ⟨r₀, hr₀, p, hp, hpa⟩ :=
    exists_isParameterElliptic_eq_chartSymbol hP he hψψ₁ hψ₁θ hpos ha hc hR
  set R' : Opens ℂ := R ⊓ ⟨Metric.ball 0 r₀, Metric.isOpen_ball⟩ with hR'
  have hp' : p.IsParameterElliptic R' := by
    rwa [hR', Opens.coe_inf, Opens.coe_mk]
  -- The local parametrix identity of the weakly parametric calculus, read on `M`.
  obtain ⟨τ, hτs, hτ⟩ :=
    WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add
      hp' hN ψ.contDiff ψ.hasCompactSupport ψ₁.contDiff ψ₁.hasCompactSupport hψψ₁
  refine ⟨a, ha, r₀, hr₀, p, hp', τ, hpa, hτs, fun r u y ↦
    smul_sub_smul_complexCutoffPullback_apply_eq (ψ₁ := ψ₁) he hφψ hθψ ha
      (fun y hy ↦ hpa.self_of_nhdsSet y hy) (fun x hx ξ ↦ by
        simp [WeakParameterSymbol.toSymbol_comp, WeakParameterSymbol.toSymbol_ofSymbol, hx]) r u y
      (T := (r : ℂ) • _) (fun h ↦ by simp [h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
      fun b hb w hw ↦ hτ r hb _ w hw y⟩

/-! ### The parametrix on a compact manifold -/

section Patching

variable {κ : Type*} [Fintype κ] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Uniform bounds in the chart Sobolev norms compose with a bounded operator. -/
private theorem exists_norm_chartReading_comp_le {X : Type*}
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {f : X → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {s t t' : ℝ}
    (hQ : ∃ C, ∀ v, ‖chartReading hc Φ t (Q v)‖ ≤ C * ‖chartReading hc Φ t' v‖)
    (hf : ∃ C, ∀ x u, ‖chartReading hc Φ t' (f x u)‖ ≤ C * ‖chartReading hc Φ s u‖) :
    ∃ C, ∀ x u, ‖chartReading hc Φ t (Q (f x u))‖ ≤ C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨C, hC⟩ := hQ
  obtain ⟨C', hC'⟩ := hf
  refine ⟨|C| * C', fun x u ↦ (hC _).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hC' x u) (abs_nonneg _))

/-- Uniform bounds survive the combination `r f₁ + f₂ - r f₃ - r f₄` for bounded scalars `r`. -/
private theorem exists_norm_smul_add_sub_smul_sub_smul_le {X Y F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] {ρ : ℝ} {r : X → ℂ} (hr : ∀ x, ‖r x‖ ≤ ρ)
    {ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y) {f₁ f₂ f₃ f₄ : X → Y → F}
    (h₁ : ∃ C, ∀ x y, ‖f₁ x y‖ ≤ C * ν y) (h₂ : ∃ C, ∀ x y, ‖f₂ x y‖ ≤ C * ν y)
    (h₃ : ∃ C, ∀ x y, ‖f₃ x y‖ ≤ C * ν y) (h₄ : ∃ C, ∀ x y, ‖f₄ x y‖ ≤ C * ν y) :
    ∃ C, ∀ x y, ‖r x • f₁ x y + f₂ x y - r x • f₃ x y - r x • f₄ x y‖ ≤ C * ν y := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  obtain ⟨C₃, h₃⟩ := h₃
  obtain ⟨C₄, h₄⟩ := h₄
  refine ⟨|ρ| * |C₁| + |C₂| + |ρ| * |C₃| + |ρ| * |C₄|, fun x y ↦ ?_⟩
  have habs (C : ℝ) {f : F} (hf : ‖f‖ ≤ C * ν y) : ‖f‖ ≤ |C| * ν y :=
    hf.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hν y))
  have hsmul (C : ℝ) {f : F} (hf : ‖f‖ ≤ C * ν y) : ‖r x • f‖ ≤ |ρ| * |C| * ν y := by
    rw [norm_smul, mul_assoc]
    exact mul_le_mul ((hr x).trans (le_abs_self ρ)) (habs C hf) (norm_nonneg _) (abs_nonneg _)
  have := add_le_add (add_le_add (add_le_add (hsmul _ (h₁ x y)) (habs _ (h₂ x y)))
    (hsmul _ (h₃ x y))) (hsmul _ (h₄ x y))
  calc _ ≤ ‖r x • f₁ x y‖ + ‖f₂ x y‖ + ‖r x • f₃ x y‖ + ‖r x • f₄ x y‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ _ := by linarith

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The error of a local parametrix, decomposed.** If on `M` the function `G` satisfies
`ψ (G - r P G) = φ u + c T`, and `ψ = 1` on the support of `χ` (`χ ψ = χ`), then
`G - r P G - φ u = c T + (1 - ψ) (1 - χ) G - r (1 - ψ) P (χ G) - r (1 - ψ) P ((1 - χ) G)`. -/
private theorem sub_smul_sub_eq
    {G T ψ' χ' φ' u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {r c : ℂ}
    (ha : ∀ x, ψ' x * (G - r • P G) x = φ' x * u x + c * T x) (hc : χ' * ψ' = χ') :
    G - r • P G - φ' * u = c • T + (1 - ψ') * ((1 - χ') * G) - r • ((1 - ψ') * P (χ' * G)) -
      r • ((1 - ψ') * P ((1 - χ') * G)) := by
  have hd : P G = P (χ' * G) + P ((1 - χ') * G) := by
    rw [← map_add]
    congr 1
    ring
  ext x
  have hax := ha x
  have hdx := congrArg (fun f ↦ f x) hd
  have hcx := congrArg (fun f ↦ f x) hc
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_one, Pi.sub_apply, Pi.add_apply,
    Pi.mul_apply, Pi.one_apply] at hax hdx hcx ⊢
  linear_combination hax - r * (1 - ψ' x) * hdx - G x * hcx

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The local parametrix identity, read on all of `M`.** If in the chart
`ψ (G - r P G) ∘ e⁻¹ = φ (u ∘ e⁻¹) + c Op(ψ T) (φ (u ∘ e⁻¹))`, and `θ = 1` on the support of `ψ`,
then on `M`, with functions on the chart pulled back through `θ`,
`ψ (G - r P G) = φ u + c Op(ψ T) (φ (u ∘ e⁻¹))`. -/
private theorem complexCutoffPullback_one_mul_sub_smul_apply
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ y ∈ tsupport ψ, θ y = 1)
    {G u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {r c : ℂ} {m' : ℝ}
    {T : Symbol n ℂ ℂ m'}
    (hid : ∀ y, (ψ y : ℂ) • (G - r • P G) (e.symm y) = e.cutoffPushforwardSchwartz he φ u y +
      c • quantizeSchwartzValue ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
        (ψ.contDiff.smul contDiff_const)).comp T).coefficient
        (e.cutoffPushforwardSchwartz he φ u) y)
    (x : M) :
    e.complexCutoffPullback he ψ 1 x * (G - r • P G) x = e.complexCutoffPullback he φ 1 x * u x +
      c * e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff (quantizeSchwartzValue
        ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
          (ψ.contDiff.smul contDiff_const)).comp T).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)) x := by
  by_cases hx : x ∈ e.source
  · have h := hid (e x)
    rw [e.left_inv hx, e.cutoffPushforwardSchwartz_apply_eq_of_mem he φ u hx] at h
    rw [OpenPartialHomeomorph.complexCutoffPullback_one_apply,
      OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hx,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← smul_eq_mul,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hx]
    -- Where `ψ ≠ 0`, `θ = 1`; where `ψ = 0`, the quantization of `ψ T` vanishes.
    by_cases hψx : ψ (e x) = 0
    · simp_all [Symbol.quantizeSchwartzValue_ofSpatial_comp]
    · simp only [hθψ _ (subset_tsupport _ hψx), ContMDiffMap.coe_ofContDiff, one_smul]
      exact_mod_cast h
  · simp [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hx]

/-- **The part of a local parametrix away from its input is uniformly smoothing.** Let `g(r) u`
be the pullback through `θ` of `Op(A(r)) (φ · (u ∘ e⁻¹))` for a weakly parameter-dependent symbol
`A` vanishing outside the support of `ψ₁`, where `θ = 1`, and let `χ = 1` near the support of
`φ`. Then `(1 - χ) g(r)` maps every `H^s(M)` into every `H^t(M)`, uniformly in `r`: in the chart
it is `(1 - χ) θ Op(A(r)) χ₂ φ` for a cutoff `χ₂ = 1` on the support of `φ`, between separated
cutoffs (`TauCeti.Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le`). -/
private theorem exists_norm_chartReading_one_sub_mul_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ χ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1)
    (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1) {R : Opens ℂ} {m : ℝ}
    (A : WeakParameterSymbol n R ℂ ℂ d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0) (s t : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ t ((1 - e.complexCutoffPullback he χ 1) *
        e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
          (quantizeSchwartzValue (A.toSymbol r.property).coefficient
            (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨κs, χ₂s, hκc, hχ₂c, hκχ₂, hκs, hχ₂φ⟩ :=
    TestFunction.exists_disjoint_tsupport_schwartzMap (θ := θ) hχφ
  set K : ℕ := ⌈t - s + m⌉₊
  have hb := Symbol.hasCompactSpatialSupport_ofSpatial_smul_id (V := ℂ) hχ₂c
  -- In the chart, `(1 - χ) θ Op(A(r)) = Op(R_K(κ A(r), χ₂))` on the inputs `φ (u ∘ e⁻¹)`.
  have hS (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      (1 - e.complexCutoffPullback he χ 1) * e.complexCutoffPullback he θ
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (A.toSymbol r.property).coefficient
          (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff (quantizeSchwartzValue
        ((Symbol.smulLeft (κs.smooth ⊤) (A.toSymbol r.property)).sharpRemainder _ hb K).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
    ext x
    by_cases hx : x ∈ e.source
    · simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_one, Pi.mul_apply,
        Pi.sub_apply, Pi.one_apply, ContMDiffMap.coe_ofContDiff,
        OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hx]
      rw [Symbol.quantizeSchwartzValue_sharpRemainder_smulLeft_ofSpatial _ hχ₂c hκχ₂ K
        (fun y ↦ ?_), hκs]
      · -- Outside the support of `ψ₁` the quantization of `A(r)` vanishes; on it `θ = 1`.
        by_cases hy : e x ∈ tsupport ψ₁
        · simp only [hψ₁θ _ hy, one_smul, Complex.real_smul, mul_one]
          push_cast
          ring
        · rw [quantizeSchwartzValue_congr_left
            (b := (0 : ℂ) • (A.toSymbol r.property).coefficient)
            (fun ξ ↦ by rw [Pi.smul_apply, zero_smul, hA r _ hy ξ]),
            quantizeSchwartzValue_smul_left]
          simp
      · rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]
        by_cases hφy : φ y = 0
        · simp [hφy]
        · rw [hχ₂φ y (subset_tsupport _ hφy), one_smul]
    · simp [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hx]
  obtain ⟨B, hB⟩ := Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le
    (a := fun r : R ↦ A.toSymbol r.property) (fun L α β ↦ A.bddAbove_seminorm_toSymbol L α β)
    hκc hχ₂c hκχ₂ K s
  choose hRc hRb using hB
  obtain ⟨D, hD0, hD⟩ := exists_norm_chartReading_complexCutoffPullback_quantizeSchwartzValue_le
    hc hΦ he φ θ (m := m + 0 - K) s
  -- The remainder gains `K - m ≥ t - s` orders; lower the order with the identity.
  obtain ⟨C₀, hC₀⟩ := exists_norm_chartReading_apply_le (c' := c) (hc' := hc) (φ := Φ) (t := t)
    (s := s - (m + 0 - K)) id_mem_classicalPseudodifferentialOperators hΦ
    (by linarith [Nat.le_ceil (t - s + m)])
  simp_rw [hS]
  exact exists_norm_chartReading_comp_le (Q := LinearMap.id) ⟨C₀, by simpa using hC₀⟩
    ⟨D * B, fun r u ↦ (hD _ (hRc r) u).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRb r) (norm_nonneg _)) hD0)⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The local remainder, read on `M`.** If the quantizations of the symbols `ψ τ(r)` of order
`m'` are bounded `H^s → H^{s - m'}` uniformly in `r`, so are the operators
`u ↦ (θ · Op(ψ τ(r)) (φ · (u ∘ e⁻¹))) ∘ e` in the chart Sobolev norms of `M`. -/
private theorem exists_norm_chartReading_complexCutoffPullback_ofSpatial_comp_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {X : Type*}
    {m' : ℝ} (τ : X → Symbol n ℂ ℂ m')
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) (s : ℝ) :
    ∃ C, ∀ r (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s - m') (e.complexCutoffPullback he θ
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue ((Symbol.ofSpatial
          (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
            (τ r)).coefficient (e.cutoffPushforwardSchwartz he φ u))
          (Symbol.contDiff_quantizeSchwartzValue _ _)))‖ ≤ C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨B, hB⟩ := hτ s
  obtain ⟨D, hD0, hD⟩ := exists_norm_chartReading_complexCutoffPullback_quantizeSchwartzValue_le
    hc hΦ he φ θ (m := 0 + m') s
  refine ⟨D * B, fun r u ↦ ?_⟩
  have hψτ : ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
      (ψ.contDiff.smul contDiff_const)).comp (τ r)).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, ψ.hasCompactSupport.isCompact,
      fun x hx ξ ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩
  have h := (hD _ hψτ u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB r hψτ) hD0) (norm_nonneg _))
  rwa [← sub_sub, sub_zero] at h

/-- **The error of one local parametrix on `M`, with a bounded coefficient.** Let `g(r) u` and
`h(r) u` be the pullbacks through `θ` of `Op(A(r)) (φ · (u ∘ e⁻¹))` and `Op(B(r)) (φ · (u ∘ e⁻¹))`
for weakly parameter-dependent symbols `A` and `B` of frequency orders `m` and `m₂` vanishing
outside the support of `ψ₁`, where `θ = 1`, with `r g(r) = w(r) h(r)` for a bounded coefficient
`w`. Suppose that near the support of `φ`, where `ψ = 1`, `g(r)` inverts `1 - r P` up to
`w(r) Op(ψ τ(r))` with `τ(r)` of order `m'`. Then on all of `M`, for every `r ∈ R`,

`g(r) u - r P (g(r) u) = (φ ∘ e) u + E(r) u`

with `E(r)` gaining `-m'` orders uniformly in `r`. Away from the support of `ψ`, `g(r)` only
contributes through its part away from the support of `φ`, which is uniformly smoothing, and
through `(1 - ψ) P χ`, which has order `-∞` for a cutoff `χ` between `φ` and `ψ`; there the
factor `r` is traded for `w(r)` by passing from `g` to `h`. -/
private theorem exists_norm_chartReading_sub_smul_sub_le_of_smul_eq
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {R : Opens ℂ} {m m₂ : ℝ} (A : WeakParameterSymbol n R ℂ ℂ d m)
    (B : WeakParameterSymbol n R ℂ ℂ d m₂)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0)
    (hB : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (B.toSymbol r.property).coefficient (x, ξ) = 0)
    (g h : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hg : ∀ r u, g r u = e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
      (quantizeSchwartzValue (A.toSymbol r.property).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))
    (hh : ∀ r u, h r u = e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
      (quantizeSchwartzValue (B.toSymbol r.property).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))
    {ρ : ℝ} {w : R → ℂ} (hw : ∀ r, ‖w r‖ ≤ ρ) (hgh : ∀ (r : R) u, (r : ℂ) • g r u = w r • h r u)
    {m' : ℝ} (τ : R → Symbol n ℂ ℂ m')
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C)
    (hid : ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
      (ψ y : ℂ) • (g r u - (r : ℂ) • P (g r u)) (e.symm y) =
        e.cutoffPushforwardSchwartz he φ u y + w r • quantizeSchwartzValue
          ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
            (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
          (e.cutoffPushforwardSchwartz he φ u) y)
    (s : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s - m')
          (g r u - (r : ℂ) • P (g r u) - e.complexCutoffPullback he φ 1 * u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  -- A cutoff `χ` with `χ = 1` near the support of `φ` and `ψ = 1` near the support of `χ`.
  obtain ⟨χ, hχφ, hχψ, hψχ⟩ := e.exists_complexCutoffPullback_mul_eq_and_disjoint he hφψ
  set ψ' := e.complexCutoffPullback he ψ 1
  set χ' := e.complexCutoffPullback he χ 1
  -- `(1 - χ) g` and `(1 - χ) h` are uniformly smoothing, and `h` loses `m₂` orders.
  have hS (t : ℝ) : ∃ C, ∀ (r : R) u,
      ‖chartReading hc Φ t ((1 - χ') * g r u)‖ ≤ C * ‖chartReading hc Φ s u‖ := by
    simpa only [← hg] using exists_norm_chartReading_one_sub_mul_le hΦ he hχφ hψ₁θ A hA s t
  have hS' (t : ℝ) : ∃ C, ∀ (r : R) u,
      ‖chartReading hc Φ t ((1 - χ') * h r u)‖ ≤ C * ‖chartReading hc Φ s u‖ := by
    simpa only [← hh] using exists_norm_chartReading_one_sub_mul_le hΦ he hχφ hψ₁θ B hB s t
  have hh' : ∃ C, ∀ (r : R) u,
      ‖chartReading hc Φ (s - m₂) (h r u)‖ ≤ C * ‖chartReading hc Φ s u‖ := by
    simpa only [← hh] using exists_norm_chartReading_complexCutoffPullback_toSymbol_le hΦ he φ θ B s
  -- The error is `w Op(ψ τ) + (1 - ψ) (1 - χ) g - w (1 - ψ) P χ h - w (1 - ψ) P (1 - χ) h`,
  -- with `(1 - ψ) P χ` of order `-∞`.
  obtain ⟨C, hC⟩ := exists_norm_smul_add_sub_smul_sub_smul_le hw
    (fun _ ↦ norm_nonneg (chartReading hc Φ s _))
    (exists_norm_chartReading_complexCutoffPullback_ofSpatial_comp_le hΦ he φ θ τ hτ s)
    (exists_norm_chartReading_comp_le (Q := LinearMap.mulLeft ℂ (1 - ψ'))
      (exists_norm_chartReading_apply_le (c' := c) (hc' := hc) (φ := Φ)
        (mulLeft_mem_classicalPseudodifferentialOperators _) hΦ (sub_zero _).ge) (hS _))
    (exists_norm_chartReading_comp_le
      (Q := LinearMap.mulLeft ℂ (1 - ψ') ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ χ')
      (exists_norm_chartReading_apply_le (c' := c) (hc' := hc) (φ := Φ) (t := s - m')
        (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators
          (s - m₂ - (s - m'))
          (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP hψχ))
        hΦ (by linarith)) hh')
    (exists_norm_chartReading_comp_le (Q := LinearMap.mulLeft ℂ (1 - ψ') ∘ₗ P)
      (exists_norm_chartReading_apply_le (c' := c) (hc' := hc) (φ := Φ) (t := s - m')
        (s := s - m' + d) (mulLeft_comp_mem_classicalPseudodifferentialOperators hP _) hΦ
        (by linarith))
      (hS' _))
  refine ⟨C, fun r u ↦ ?_⟩
  -- The factor `r` in front of `P` becomes `w(r)` when `g` is replaced by `h`.
  have hQ (χ'' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      (r : ℂ) • ((1 - ψ') * P (χ'' * g r u)) = w r • ((1 - ψ') * P (χ'' * h r u)) := by
    simpa only [mul_smul_comm, map_smul] using
      congrArg (fun v ↦ (1 - ψ') * P (χ'' * v)) (hgh r u)
  rw [sub_smul_sub_eq (complexCutoffPullback_one_mul_sub_smul_apply he hθψ (hid r u)) hχψ, hQ, hQ]
  simpa only [map_sub, map_add, map_smul, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    using hC r u

/-- **The error of one local parametrix on `M`.** Let `g(r) u` be the pullback through `θ` of
`Op(A(r)) (φ · (u ∘ e⁻¹))` for a weakly parameter-dependent symbol `A` of frequency order `m`
vanishing outside the support of `ψ₁`, where `θ = 1`, and suppose that near the support of `φ`,
where `ψ = 1`, it inverts `1 - r P` up to `r Op(ψ τ(r))` with `τ(r)` of order `d - N`. Then on
all of `M`, for `r` in a bounded set,

`g(r) u - r P (g(r) u) = (φ ∘ e) u + E(r) u`

with `E(r)` gaining `N - d` orders uniformly in `r`. This is
`exists_norm_chartReading_sub_smul_sub_le_of_smul_eq` with the coefficient `r` and `h = g`. -/
private theorem exists_norm_chartReading_sub_smul_sub_le
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {R : Opens ℂ} {ρ : ℝ} (hR : ∀ r ∈ R, ‖r‖ ≤ ρ) {m : ℝ} (A : WeakParameterSymbol n R ℂ ℂ d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0)
    (g : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hg : ∀ r u, g r u = e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
      (quantizeSchwartzValue (A.toSymbol r.property).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))
    {N : ℕ} (τ : R → Symbol n ℂ ℂ (d - N))
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C)
    (hid : ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
      (ψ y : ℂ) • (g r u - (r : ℂ) • P (g r u)) (e.symm y) =
        e.cutoffPushforwardSchwartz he φ u y + (r : ℂ) • quantizeSchwartzValue
          ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
            (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
          (e.cutoffPushforwardSchwartz he φ u) y)
    (s : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s + N - d)
          (g r u - (r : ℂ) • P (g r u) - e.complexCutoffPullback he φ 1 * u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  rw [← sub_sub_eq_add_sub]
  exact exists_norm_chartReading_sub_smul_sub_le_of_smul_eq hP hΦ he hφψ hθψ hψ₁θ A A hA hA g g
    hg hg (w := fun r : R ↦ (r : ℂ)) (fun r ↦ hR r r.property) (fun _ _ ↦ rfl) τ hτ hid s

/-- **The error of one local parametrix on `M`, uniformly on an unbounded parameter set.** Let
`g(r) u` be the pullback through `θ` of `Op(A(r)) (φ · (u ∘ e⁻¹))` for a weakly
parameter-dependent symbol `A` of frequency order `m` which vanishes outside the support of `ψ₁`,
where `θ = 1`, and decays in the parameter. Suppose that near the support of `φ`, where `ψ = 1`, it
inverts `1 - r P` up to `Op(ψ τ(r))`, with `τ(r)` of order `m'` and no factor `r`. Then on all of
`M`, for every `r ∈ R`,

`g(r) u - r P (g(r) u) = (φ ∘ e) u + E(r) u`

with `E(r)` gaining `-m'` orders uniformly in `r`. This is
`exists_norm_chartReading_sub_smul_sub_le` without a bound on `r`: the decay of `A` makes
`r g(r)` the pullback of the quantization of a weakly parametric symbol of order `m - d`, which
absorbs the factor `r` of the terms away from the support of `ψ`. -/
private theorem exists_norm_chartReading_sub_smul_sub_le_of_hasParameterDecay
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1)
    (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) (hψ₁θ : ∀ y ∈ tsupport ψ₁, θ y = 1)
    {R : Opens ℂ} {m : ℝ} (A : WeakParameterSymbol n R ℂ ℂ d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ tsupport ψ₁ → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0) (hAd : A.HasParameterDecay)
    (g : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hg : ∀ r u, g r u = e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
      (quantizeSchwartzValue (A.toSymbol r.property).coefficient
        (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))
    {m' : ℝ} (τ : R → Symbol n ℂ ℂ m')
    (hτ : ∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
      (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
        (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C)
    (hid : ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
      (ψ y : ℂ) • (g r u - (r : ℂ) • P (g r u)) (e.symm y) =
        e.cutoffPushforwardSchwartz he φ u y + quantizeSchwartzValue
          ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
            (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
          (e.cutoffPushforwardSchwartz he φ u) y)
    (s : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s - m')
          (g r u - (r : ℂ) • P (g r u) - e.complexCutoffPullback he φ 1 * u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  -- `r g(r)` is the pullback of the quantization of a symbol `B(r)` of order `m - d`, which
  -- vanishes outside the support of `ψ₁` as `A` does; the coefficient is then `1`.
  obtain ⟨B, hBA, hB⟩ := exists_smul_complexCutoffPullback_eq_of_hasParameterDecay he φ θ hAd
  exact exists_norm_chartReading_sub_smul_sub_le_of_smul_eq hP hΦ he hφψ hθψ hψ₁θ A B hA
    (fun r x hx ξ ↦ by rw [hBA, Pi.smul_apply, hA r x hx ξ, smul_zero]) g
    (fun r u ↦ (r : ℂ) • g r u) hg (fun r u ↦ by rw [hg, hB]) (w := fun _ ↦ 1)
    (fun _ ↦ norm_one.le) (fun _ _ ↦ (one_smul _ _).symm) τ hτ
    (fun r u y ↦ by rw [one_smul]; exact hid r u y) s

end Patching

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The error `∑ᵢ Gᵢ - r P (∑ᵢ Gᵢ) - u` of a sum of local parametrices is the sum of the local
errors `Gᵢ - r P Gᵢ - (φᵢ ∘ eᵢ) u`, when the `φᵢ ∘ eᵢ` add up to `1`. -/
private theorem norm_chartReading_sum_sub_smul_sum_sub_le {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (G : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (r : ℂ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (t : ℝ) :
    ‖chartReading he φ t (∑ i, G i - r • P (∑ i, G i) - u)‖ ≤
      ∑ i, ‖chartReading he φ t
        (G i - r • P (G i) - (e i).complexCutoffPullback (he i) (φ i) 1 * u)‖ := by
  have h : ∑ i, G i - r • P (∑ i, G i) - u =
      ∑ i, (G i - r • P (G i) - (e i).complexCutoffPullback (he i) (φ i) 1 * u) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_complexCutoffPullback_one_eq_one he φ hφ,
      one_mul, Finset.sum_sub_distrib, map_sum, Finset.smul_sum]
  rw [h, map_sum]
  exact norm_sum_le _ _

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The patched weakly parametric resolvent parametrix.** Let `φᵢ`, `ψ₁ᵢ` and `θᵢ` be cutoffs
in finitely many charts `eᵢ`, and `pᵢ` symbols of order `d` parameter-elliptic on open sets `Rᵢ` of
reciprocal parameters. For `r` in every `Rᵢ`, the complex-linear operator `G(r)` sends a smooth
function `u` on `M` to the sum over `i` of the pullbacks through `θᵢ` of
`ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · (u ∘ eᵢ⁻¹))`, where `Bₙ,ᵢ(r)` is the truncated right parametrix of
`1 - r pᵢ` (`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix`). For the cutoffs and
symbols of
`TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le` it
is a right parametrix of `1 - r P`. -/
def patchedRightNormalizedResolventParametrix {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
    (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
      (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol (hr i)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix is the patched quantization of the symbols `ψ₁ᵢ Bₙ,ᵢ`. -/
theorem patchedRightNormalizedResolventParametrix_def {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr =
      patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol
              (hr i) :=
  (rfl)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix `G(r) u` is the sum over the charts of the pullbacks through `θᵢ` of
`ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · (u ∘ eᵢ⁻¹))`. -/
@[simp]
theorem patchedRightNormalizedResolventParametrix_apply {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr u =
      ∑ i, (e i).complexCutoffPullback (he i) (θ i) (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol
              (hr i)).coefficient ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  rw [patchedRightNormalizedResolventParametrix_def, patchedSymbolQuantization_apply]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The patched parametrix is bounded uniformly in the parameter.** For every real `s` the
operators `G(r)` of `TauCeti.patchedRightNormalizedResolventParametrix` are bounded on `H^s(M)`,
in the chart Sobolev norms of any finite atlas, uniformly in the parameters `r` in every `Rᵢ`: the
truncated parametrices `Bₙ,ᵢ(r)` are weakly parametric of frequency order `0`. -/
theorem exists_norm_chartReading_patchedRightNormalizedResolventParametrix_le
    {κ : Type*} [Fintype κ] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)}
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ s (patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_chartReading_patchedSymbolQuantization_toSymbol_le hc hΦ he φ θ
    (fun i ↦ (WeakParameterSymbol.ofSymbol (R := R i) (d := d) (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)) s
  refine ⟨C, fun r hr u ↦ ?_⟩
  have h := hC r hr u
  rwa [← sub_sub, sub_zero, sub_zero, ← patchedRightNormalizedResolventParametrix_def] at h

/-- **The weakly parametric resolvent parametrix of a positive elliptic operator on a compact
manifold.** Let `P` be a classical pseudodifferential operator of order `d` on `M` whose principal
symbol is positive at every nonzero covector. Let `φᵢ` be finitely many cutoffs in charts `eᵢ`
whose readings `φᵢ ∘ eᵢ` on `M` add up to `1`, which forces `M` to be compact, and `ψᵢ`, `ψ₁ᵢ`,
`θᵢ` cutoffs in the same charts with `ψᵢ = 1` near the support of `φᵢ`, `ψ₁ᵢ = 1` near that of
`ψᵢ` and `θᵢ = 1` on that of `ψ₁ᵢ`. Let `R` be an open set of reciprocal parameters in a sector
`Re r ≤ c ‖r‖` with `c < 1`, and `N ≥ 1`.

Then there are radii `r₀ᵢ > 0` and symbols `pᵢ` of order `d`, equal near the support of `ψᵢ` to
the symbol of the chart compression of `P` by `θᵢ` and parameter-elliptic on the parameters
`r ∈ R` with `‖r‖ < r₀ᵢ`, such that the sum `G(r)` of the local parametrices of
`TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`, the
pullbacks through `θᵢ` of `ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · (u ∘ eᵢ⁻¹))`
(`TauCeti.patchedRightNormalizedResolventParametrix`), is a right parametrix of `1 - r P`
whose remainder gains `N - d` orders uniformly in `r`: for every real `s` there is `C` with

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + N - d}(M)} ≤ C ‖u‖_{H^s(M)}`

for every smooth `u` and every `r ∈ R` with `‖r‖ < r₀ᵢ` for all `i`, in the chart Sobolev norms
defined by the `φᵢ`. Since `r = 1 / λ`, this is the right parametrix of the resolvent
`(P - λ)⁻¹ = -r (1 - r P)⁻¹` for all large spectral parameters `λ` in a sector. -/
theorem exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) {N : ℕ} (hN : N ≠ 0) :
    ∃ (r₀ : ι → ℝ) (_ : ∀ i, 0 < r₀ i) (p : ι → Symbol n ℂ ℂ d)
      (hp : ∀ i, (p i).IsParameterElliptic
        (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)),
      (∀ i, ∃ a : ClassicalSymbol n ℂ ℂ d,
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = (e i).complexChartCompression (he i)
            (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
          (p i).coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      ∀ s : ℝ, ∃ C, ∀ (r : ℂ)
        (hr : ∀ i, r ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ))
        (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
        ‖chartReading he φ (s + N - d)
          (patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr u -
            r • P (patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr u) - u)‖ ≤
          C * ‖chartReading he φ s u‖ := by
  choose a ha r₀ hr₀ p hp τ hpa hτs hid using fun i ↦
    exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add hP (he i)
      (fun y hy ↦ (hφψ i).self_of_nhdsSet y hy) (hψψ₁ i) (hψ₁θ i)
      (fun y _ ξ hξ ↦ hpos _ ξ hξ) hc hR hN
  refine ⟨r₀, hr₀, p, hp, fun i ↦ ⟨a i, ha i, hpa i⟩, fun s ↦ ?_⟩
  -- `θᵢ = 1` on the support of `ψᵢ`, since `ψ₁ᵢ = 1` there.
  have hθψ (i : ι) : ∀ y ∈ tsupport (ψ i), θ i y = 1 := fun y hy ↦ hψ₁θ i y <|
    subset_tsupport _ <| by
      rw [Function.mem_support, (hψψ₁ i).self_of_nhdsSet y hy]
      exact one_ne_zero
  choose C hC using fun i ↦ exists_norm_chartReading_sub_smul_sub_le hP hφ (he i) (hφψ i)
    (hθψ i) (hψ₁θ i) (R := R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩)
    (fun r hr ↦ (mem_ball_zero_iff.1 hr.2).le) _
    (fun r x hx ξ ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        (ψ₁ i).contDiff _ r.property hx ξ)
    _ (fun _ _ ↦ rfl) (τ i) (hτs i) (hid i) s
  refine ⟨∑ i, C i, fun r hr u ↦ ?_⟩
  -- Sum the errors of the charts; the `φᵢ ∘ eᵢ` add up to `1`.
  rw [patchedRightNormalizedResolventParametrix_apply]
  refine (norm_chartReading_sum_sub_smul_sum_sub_le he hφ _ r u _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hC i ⟨r, hr i⟩ u

/-! ### The parametrix of an expansion, uniformly on a sector -/

section Expansion

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The right parametrix of an expansion of `1 - r P` in a chart, uniformly in the parameter.**
Let `e` be a chart of the maximal atlas in which the compression of `P` by `θ` is the quantization
of a symbol `a` of order `d`, and `φ`, `ψ`, `ψ₁` cutoffs in its target with `ψ = 1` on
the support of `φ`, `ψ₁ = 1` near the support of `ψ` and `θ = 1` on the support of `ψ`. Let
`N, K ≥ 1`, and suppose that over the support of `ψ`

`a = p + b₀ + ⋯ + b_{K-2} + q`

with `p` of order `d` parameter-elliptic on an open set `R` of reciprocal parameters, `bₗ` of order
`d - (l + 1)` and `q` of order `d - min N K`, as for the homogeneous terms of a classical symbol.

Then there are symbols `τ(r)` of order `-min N K` with `Op(ψ τ(r)) : H^s → H^{s + min N K}`
bounded uniformly in `r ∈ R`, such that for every smooth `u` on `M`, with `g` the pullback through
`θ` of `ψ₁ · Op(Bₙ(r)) (φ · (u ∘ e⁻¹))`, where `Bₙ(r)` is the truncated right parametrix of the
expansion `1 - r (p + b₀ + b₁ + ⋯)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`),

`ψ(y) (g - r P g)(e⁻¹ y) = φ(y) u(e⁻¹ y) + Op(ψ τ(r)) (φ · (u ∘ e⁻¹)) (y)`

for every `y`. Unlike
`TauCeti.exists_isParameterElliptic_rightNormalizedResolventParametrix_sub_smul_eq_add`, the
remainder carries no factor `r`, so the identity is uniform on all of `R`, which may contain
arbitrarily large `r`, that is spectral parameters `λ = 1 / r` near `0`. Only `p` has to be
parameter-elliptic on `R`. -/
theorem exists_expansionRightNormalizedResolventParametrix_sub_smul_eq_add
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ y ∈ tsupport φ, ψ y = 1)
    (hψψ₁ : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ψ₁ y = 1) (hθψ : ∀ y ∈ tsupport ψ, θ y = 1)
    {a : Symbol n ℂ ℂ d}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        e.complexChartCompression he θ θ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {R : Opens ℂ} {p : Symbol n ℂ ℂ d} (hp : p.IsParameterElliptic R)
    (b : (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0)
    {q : Symbol n ℂ ℂ (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ y ∈ tsupport ψ, ∀ ξ, p.coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient (y, ξ) + q.coefficient (y, ξ) =
        a.coefficient (y, ξ)) :
    ∃ τ : R → Symbol n ℂ ℂ (-((min N K : ℕ) : ℝ)),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hτ : ((Symbol.ofSpatial
        (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ) (ψ.contDiff.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hτ s‖ ≤ C) ∧
      ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n),
        (ψ y : ℂ) • (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
            (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
              (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)).toSymbol
                  r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
            (Symbol.contDiff_quantizeSchwartzValue _ _)) -
          (r : ℂ) • P (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
            (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
              (fun x ↦ ψ₁ x • ContinuousLinearMap.id ℂ ℂ) (ψ₁.contDiff.smul contDiff_const))).comp
                (WeakParameterSymbol.expansionRightNormalizedResolventParametrix p hp b N)).toSymbol
                  r.property).coefficient (e.cutoffPushforwardSchwartz he φ u))
            (Symbol.contDiff_quantizeSchwartzValue _ _)))) (e.symm y) =
          e.cutoffPushforwardSchwartz he φ u y + quantizeSchwartzValue
            ((Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ ℂ)
              (ψ.contDiff.smul contDiff_const)).comp (τ r)).coefficient
            (e.cutoffPushforwardSchwartz he φ u) y := by
  open WeakParameterSymbol in
  obtain ⟨τ, hτs, hτ⟩ :=
    exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled
      hp b hN hK q ψ.contDiff ψ.hasCompactSupport ψ₁.contDiff ψ₁.hasCompactSupport hψψ₁
  -- The expansion `p + b₀ + ⋯ + b_{K-2} + q` as a single symbol of order `d`, equal to `a` over
  -- the support of `ψ`.
  set X : Symbol n ℂ ℂ d := p + ∑ l ∈ Finset.range (K - 1),
    Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) (b l) +
      Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) q
  have hX (z : CoordinateSpace n × CoordinateSpace n) : X.coefficient z = p.coefficient z +
      ∑ l ∈ Finset.range (K - 1), (b l).coefficient z + q.coefficient z := by
    simp [X, Symbol.coefficient_sum]
  exact ⟨τ, hτs, fun r u y ↦ smul_sub_smul_complexCutoffPullback_apply_eq (ψ₁ := ψ₁) he hφψ hθψ ha
    (p := X) (fun y hy ξ ↦ (hX _).trans (hpa y hy ξ)) (fun x hx ξ ↦ by
      simp [WeakParameterSymbol.toSymbol_comp, WeakParameterSymbol.toSymbol_ofSymbol, hx]) r u y
    (fun h ↦ by simp [h, Symbol.quantizeSchwartzValue_ofSpatial_comp])
    fun c hc w hw ↦ hτ r (hc.trans (funext fun z ↦ by rw [hX])) _ w hw y⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The patched right parametrix of an expansion.** Let `φᵢ`, `ψ₁ᵢ` and `θᵢ` be cutoffs in
finitely many charts `eᵢ`, `pᵢ` symbols of order `d` parameter-elliptic on open sets `Rᵢ` of
reciprocal parameters, and `bᵢₗ` symbols of orders `d - (l + 1)`. For `r` in every `Rᵢ`, the
complex-linear operator `G(r)` sends a smooth function `u` on `M` to the sum over `i` of the
pullbacks through `θᵢ` of `ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · (u ∘ eᵢ⁻¹))`, where `Bₙ,ᵢ(r)` is the truncated
right parametrix of the expansion `1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`). When the `pᵢ + bᵢ₀ + ⋯`
are expansions of the chart symbols of `P`, it is a right parametrix of `1 - r P` uniformly on the
`Rᵢ`
(`exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
in the namespace `TauCeti`). -/
def patchedExpansionRightNormalizedResolventParametrix {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
    (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
      (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
        N)).toSymbol (hr i)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix of an expansion is the patched quantization of the symbols
`ψ₁ᵢ Bₙ,ᵢ`. -/
theorem patchedExpansionRightNormalizedResolventParametrix_def {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr =
      patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
              N)).toSymbol (hr i) :=
  (rfl)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched parametrix of an expansion `G(r) u` is the sum over the charts of the pullbacks
through `θᵢ` of `ψ₁ᵢ · Op(Bₙ,ᵢ(r)) (φᵢ · (u ∘ eᵢ⁻¹))`. -/
@[simp]
theorem patchedExpansionRightNormalizedResolventParametrix_apply {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr u =
      ∑ i, (e i).complexCutoffPullback (he i) (θ i) (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
              N)).toSymbol (hr i)).coefficient ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  rw [patchedExpansionRightNormalizedResolventParametrix_def, patchedSymbolQuantization_apply]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The patched parametrix of a one-term expansion.** Without lower-order terms, the patched
parametrix of the expansions `1 - r (pᵢ + 0 + 0 + ⋯)` is the patched parametrix
(`TauCeti.patchedRightNormalizedResolventParametrix`) of the `1 - r pᵢ`. -/
@[simp]
theorem patchedExpansionRightNormalizedResolventParametrix_zero_right {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ) (r : ℂ)
    (hr : ∀ i, r ∈ R i) :
    patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp (fun _ _ ↦ 0) N r hr =
      patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr := by
  simp only [patchedExpansionRightNormalizedResolventParametrix_def,
    patchedRightNormalizedResolventParametrix_def,
    WeakParameterSymbol.expansionRightNormalizedResolventParametrix_zero_right]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The patched parametrix of an expansion times the parameter is a patched quantization.** For
the patched parametrix `G(r)` of expansions `1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)`
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix`), there are weakly parametric symbols
`Bᵢ` on `Rᵢ`, of frequency order `0 + 0 - d = -d`, such that `r G(r)` is the patched quantization
of the `Bᵢ(r)`, for every `r` in every `Rᵢ`. The truncated parametrices decay in the parameter
(`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`), so
`Bᵢ(r) = r ψ₁ᵢ Bₙ,ᵢ(r)` is weakly parametric. -/
theorem exists_smul_patchedExpansionRightNormalizedResolventParametrix_eq {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) :
    ∃ B : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d (0 + 0 - d),
      ∀ (r : ℂ) (hr : ∀ i, r ∈ R i),
        r • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr =
          patchedSymbolQuantization he φ θ fun i ↦ (B i).toSymbol (hr i) := by
  choose B _ hB using fun i ↦ exists_smul_complexCutoffPullback_eq_of_hasParameterDecay (he i)
    (φ i) (θ i) ((WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N).comp_right (WeakParameterSymbol.ofSymbol (R := R i) (d := d)
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))))
  refine ⟨B, fun r hr ↦ LinearMap.ext fun u ↦ ?_⟩
  rw [LinearMap.smul_apply, patchedExpansionRightNormalizedResolventParametrix_apply,
    patchedSymbolQuantization_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hB i ⟨r, hr i⟩ u

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The patched parametrix of an expansion gains `d` orders after multiplication by `r`.** For
every real `s`, the operators `r G(r)`, `G(r)` the patched parametrix of an expansion
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix`), map `H^s(M)` to `H^{s + d}(M)`, in
the chart Sobolev norms of any finite atlas, with norm bounded uniformly in all parameters `r` in
every `Rᵢ`. The truncated parametrices decay in the parameter
(`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`), so
`r ψ₁ᵢ Bₙ,ᵢ(r)` is a weakly parametric symbol of frequency order `-d`. At `r = 1 / λ`, `-r G(r)` is
the corresponding parametrix of the resolvent `(P - λ)⁻¹`. -/
theorem exists_norm_chartReading_smul_patchedExpansionRightNormalizedResolventParametrix_le
    {κ : Type*} [Fintype κ] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)}
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s + d)
          (r • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  -- `r G(r)` is the patched quantization of symbols `Bᵢ(r)` of frequency order `-d`.
  obtain ⟨B, hB⟩ :=
    exists_smul_patchedExpansionRightNormalizedResolventParametrix_eq he φ ψ₁ θ hp b N
  obtain ⟨C, hC⟩ := exists_norm_chartReading_patchedSymbolQuantization_toSymbol_le hc hΦ he φ θ B s
  refine ⟨C, fun r hr u ↦ ?_⟩
  have h := hC r hr u
  rwa [sub_sub_eq_add_sub, ← sub_sub, sub_zero, sub_zero, ← hB r hr, LinearMap.smul_apply] at h

/-- **The patched right parametrix of an expansion inverts `1 - r P` uniformly on a sector.** Let
`P` be a classical pseudodifferential operator of order `d` on `M`. Let `φᵢ` be finitely many
cutoffs in charts `eᵢ` whose readings `φᵢ ∘ eᵢ` on `M` add up to `1`, and `ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs
in the same charts with `ψᵢ = 1` near the support of `φᵢ`, `ψ₁ᵢ = 1` near that of `ψᵢ` and
`θᵢ = 1` on that of `ψ₁ᵢ`. Let `aᵢ` be a symbol whose quantization is the chart compression of
`P` by `θᵢ`, and suppose that over the support of `ψᵢ`

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ`

with `pᵢ` of order `d` parameter-elliptic on an open set `Rᵢ` of reciprocal parameters, `bᵢₗ` of
order `d - (l + 1)` and `qᵢ` of order `d - min N K`, for some `N, K ≥ 1`. Then the patched
parametrix `G(r)` of the expansions
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix`) is a right parametrix of `1 - r P`
whose remainder gains `min N K` orders uniformly in the parameters: for every real `s` there is
`C` with

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + min N K}(M)} ≤ C ‖u‖_{H^s(M)}`

for every smooth `u` and every `r` in all the `Rᵢ`, in the chart Sobolev norms defined by the `φᵢ`.
Unlike
`TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`, no
bound on `r` is required: the `Rᵢ` may be any open sets in a sector `Re r ≤ c ‖r‖`, `c < 1`, on
which a positive model of the principal symbol is parameter-elliptic
(`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`), such as the open
left half-plane, so that the spectral parameters `λ = 1 / r` range over the whole negative real
axis, as Balakrishnan's formula for the negative powers requires. -/
theorem exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le
    (hP : P ∈ classicalPseudodifferentialOperators d)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n ℂ ℂ d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
        (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {R : ι → Opens ℂ} {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0)
    (hK : K ≠ 0) {q : ι → Symbol n ℂ ℂ (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ))
    (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading he φ (s + ((min N K : ℕ) : ℝ))
          (patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr u -
            r • P (patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r hr u) -
              u)‖ ≤
        C * ‖chartReading he φ s u‖ := by
  -- `θᵢ = 1` on the support of `ψᵢ`, since `ψ₁ᵢ = 1` there.
  have hθψ (i : ι) : ∀ y ∈ tsupport (ψ i), θ i y = 1 := fun y hy ↦ hψ₁θ i y <|
    subset_tsupport _ <| by
      rw [Function.mem_support, (hψψ₁ i).self_of_nhdsSet y hy]
      exact one_ne_zero
  choose τ hτs hid using fun i ↦ exists_expansionRightNormalizedResolventParametrix_sub_smul_eq_add
    (he i) (fun y hy ↦ (hφψ i).self_of_nhdsSet y hy) (hψψ₁ i) (hθψ i) (ha i) (hp i) (b i) hN hK
    (hpa i)
  choose C hC using fun i ↦ exists_norm_chartReading_sub_smul_sub_le_of_hasParameterDecay hP hφ
    (he i) (hφψ i) (hθψ i) (hψ₁θ i) ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i) N))
    (fun r x hx ξ ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        (ψ₁ i).contDiff _ r.property hx ξ)
    ((WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      N).comp_right _) _ (fun _ _ ↦ rfl) (τ i) (hτs i) (hid i) s
  refine ⟨∑ i, C i, fun r hr u ↦ ?_⟩
  -- Sum the errors of the charts; the `φᵢ ∘ eᵢ` add up to `1`.
  rw [patchedExpansionRightNormalizedResolventParametrix_apply]
  refine (norm_chartReading_sum_sub_smul_sum_sub_le he hφ _ r u _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := hC i ⟨r, hr i⟩ u
  rwa [sub_neg_eq_add] at h

/-- **A resolvent parametrix of a positive elliptic operator, uniformly on a sector and to any
order.** Let `P` be a classical pseudodifferential operator of order `d` on `M` whose principal
symbol is positive at every nonzero covector. Let `φᵢ` be finitely many cutoffs in charts `eᵢ` whose
readings `φᵢ ∘ eᵢ` on `M` add up to `1`, and `ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in the same charts with
`ψᵢ = 1` near the support of `φᵢ`, `ψ₁ᵢ = 1` near that of `ψᵢ` and `θᵢ = 1` on that of `ψ₁ᵢ`. Let
`R` be an open set of reciprocal parameters in a sector `Re r ≤ c ‖r‖` with `c < 1`.

Then there are symbols `pᵢ` of order `d`, homogeneous of degree `d` above the radius `2` and
parameter-elliptic on `R`, and symbols `bᵢₗ` of orders `d - (l + 1)`, homogeneous of these degrees
above the radius `2`, with the following properties. Near the support of `ψᵢ`, the symbol `aᵢ` of
the chart compression of `P` by `θᵢ` is, for every `K ≥ 1`, the expansion
`pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2` plus a symbol of order `d - K`, where `pᵢ` is the principal symbol of `aᵢ`
and `bᵢₗ` its homogeneous term of degree `d - (l + 1)` at the frequencies of norm at least `2`. For
every `K ≥ 1`, the patched parametrix `G_K(r)` of these expansions truncated to `K` terms
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix`) is a right parametrix of `1 - r P`
gaining `K` orders uniformly on all of `R`: for every real `s` there is `C` with

`‖G_K(r) u - r P (G_K(r) u) - u‖_{H^{s + K}(M)} ≤ C ‖u‖_{H^s(M)}`

for every smooth `u` and every `r ∈ R`, in the chart Sobolev norms defined by the `φᵢ`. Unlike
`TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`, the
set `R` need not be bounded, so the spectral parameters `λ = 1 / r` may approach `0`; for instance
`R` may be the open left half-plane, whose reciprocals `λ = 1 / r` again form the open left
half-plane, which contains the whole negative real axis. -/
theorem exists_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) :
    ∃ (p : ι → Symbol n ℂ ℂ d) (hp : ∀ i, (p i).IsParameterElliptic R)
      (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))),
      (∀ i, (p i).IsHomogeneousAbove d 2) ∧
      (∀ i l, (b i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
      (∀ i, ∃ a : ClassicalSymbol n ℂ ℂ d,
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = (e i).complexChartCompression (he i)
            (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
        (∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, 2 ≤ ‖ξ‖ →
          (p i).coefficient (y, ξ) = a.principal.coefficient (y, ξ)) ∧
        (∀ l y ξ, 2 ≤ ‖ξ‖ → (b i l).coefficient (y, ξ) = (a.term (l + 1)).coefficient (y, ξ)) ∧
        ∀ K : ℕ, K ≠ 0 → ∃ q : Symbol n ℂ ℂ (d - K), q.HasCompactSpatialSupport ∧
          ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, a.toSymbol.coefficient (y, ξ) =
            (p i).coefficient (y, ξ) + ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
              q.coefficient (y, ξ)) ∧
      ∀ K : ℕ, K ≠ 0 → ∀ s : ℝ, ∃ C, ∀ (r : ℂ) (hr : r ∈ R)
        (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
        ‖chartReading he φ (s + K)
          (patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b K r (fun _ ↦ hr) u -
            r • P (patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b K r
              (fun _ ↦ hr) u) - u)‖ ≤
          C * ‖chartReading he φ s u‖ := by
  -- In each chart, the chart symbol is an expansion around a positive model `pᵢ`.
  choose a ha using fun i ↦ (mem_classicalPseudodifferentialOperators_iff.1 hP).2 (e i) (he i)
    (θ i) (θ i)
  choose p hph hp hpσ b hbh hba hexp using fun i ↦
    exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression hP
      (he i) (hψψ₁ i) (hψ₁θ i) (fun y _ ξ hξ ↦ hpos _ ξ hξ) (ha i)
  have hpR (i : ι) : (p i).IsParameterElliptic R := hp i hc hR
  refine ⟨p, hpR, b, hph, hbh, fun i ↦ ⟨a i, ha i, hpσ i, hba i, hexp i⟩, fun K hK s ↦ ?_⟩
  -- The expansions with `K` terms and `N = K`, so that the remainder gains `min K K = K` orders.
  choose q _ hapq using fun i ↦ hexp i K hK
  have hord : d - (K : ℝ) ≤ d - ((min K K : ℕ) : ℝ) := by simp
  obtain ⟨C, hC⟩ :=
    exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le hP
      he hφ hφψ hψψ₁ hψ₁θ (a := fun i ↦ (a i).toSymbol) ha hpR b hK hK
      (q := fun i ↦ Symbol.inclusion hord (q i))
      (fun i y hy ξ ↦ by simp [Symbol.coefficient_inclusion, (hapq i).self_of_nhdsSet y hy ξ]) s
  refine ⟨C, fun r hr u ↦ ?_⟩
  have h := hC r (fun _ ↦ hr) u
  rwa [min_self] at h

end Expansion

end TauCeti
