/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Classical
public import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Remainder
public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.ClassicalPower
public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.NegativePower
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.Positivity

/-!
# The powers of a positive elliptic operator are classical

Let `P` be an elliptic classical pseudodifferential operator of order `d` on a compact manifold
`M` modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive density, and `A` the
realization of `P` in `L²(M, μ)` with domain `H^d(M)`, assumed self-adjoint, strictly positive and
with compact resolvent. Seeley's construction of the powers of `A`, in the weakly parametric form
of Grubb and Seeley, uses in finitely many charts `eᵢ` an expansion of the chart symbol `aᵢ` of
`P` around a leading part `pᵢ`: over the support of a cutoff `ψᵢ`, for every `K ≥ 1`,

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K`,

where `pᵢ` is parameter-elliptic on a set `Rᵢ` of reciprocal spectral parameters containing the
open negative real axis and homogeneous of degree `d` above a radius `ρᵢ`, the `bᵢₗ` are homogeneous
of degree `d - (l + 1)` above `ρᵢ`, and `qᵢ,K` has order `d - K`. The leading part and the
homogeneous terms are the same for every `K`. This file shows that these expansions make every
real power of `A` classical.

**The fractional negative powers.** For `0 < σ < 1`, two descriptions of `A^{-σ}` are combined.
The patched parametrices `G_z` of the expansions truncated to `K` terms describe `A^{-σ}` as
Balakrishnan's integral `(sin (π σ) / π) ∫₀^∞ t ^ (-σ) G_{-t} dt`, read in `L²(M, μ)`, modulo an
operator `L²(M, μ) → H^{s d}(M)` for `s d < K`
(`TauCeti.exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub`).
Read in `H^{-1}(M)`, `G_{-t}` is `t⁻¹` times the chart quantization of the truncated weakly
parametric parametrices `ψ₁ᵢ Bₙ,ᵢ(-t⁻¹)`
(`TauCeti.chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`), and the
Balakrishnan integral of these is the chart quantization `∑ᵢ θᵢ Op(cᵢ) φᵢ` of classical symbols
`cᵢ` of order `-d σ`, independent of `N`, modulo symbols of order `-N - d σ`
(`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`). The
integrand is integrable in `L²(M, μ)`
(`TauCeti.IsClassicalElliptic.integrableOn_rpow_neg_smul_of_sub_smul_eq_add`), so the inclusion
`L²(M, μ) ⊆ H^{-1}(M)` passes through the integral, and since it is injective,

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`

with `S : L²(M, μ) → H^{s d}(M)` for every `s ≥ 0`
(`TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`). The symbols `cᵢ` vanish
outside the support of `ψ₁ᵢ` and, at nonzero frequencies of norm at least `ρᵢ`, have principal
symbol `ψ₁ᵢ(x)` times the Balakrishnan integral of `(1 - r pᵢ)⁻¹`, which is `ψ₁ᵢ(x) pᵢ(x, ξ) ^ (-σ)`
where `pᵢ(x, ξ)` is positive.

**Every real power.** Since `S` gains every order from `L²(M, μ)`, `A^{-σ}` is a classical
pseudodifferential operator of order `-d σ` on smooth functions
(`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_sub`).
Every negative and every positive real power of `A` is then classical, by composition
(`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one` and
`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_of_forall_lt_one`):

* `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_expansion`:
  for every real `σ ≥ 0`, `A^{-σ}` is classical of order `-d σ` on smooth functions;
* `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_expansion`:
  for every real `σ ≥ 0`, every smooth function lies in the domain of `A^σ`, and `A^σ` is classical
  of order `d σ` on smooth functions.

**Positive elliptic operators.** The expansions exist for every such `P`. Its principal symbol is
positive off the zero section
(`TauCeti.IsClassicalElliptic.classicalPrincipalSymbol_pos_of_chartSobolevRealization`), so in
every chart its symbol expands around a positive model, homogeneous above the radius `2` and
parameter-elliptic on the open left half-plane of reciprocal parameters
(`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression`).
Hence every real power of `A` is classical, with no hypothesis on the chart symbols:

* `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow`,
  `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow`.

This is the weakly parametric counterpart, for operators of any positive order, of the same
results for operators of Laplace type
(`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`,
`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`).

## Main results

* `TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`: the fractional negative
  powers are chart quantizations of classical symbols modulo operators gaining every order from
  `L²(M, μ)`.
* `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_expansion`,
  `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_expansion`:
  the real powers are classical pseudodifferential operators.
* `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow`,
  `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow`: the real
  powers of every positive elliptic operator of positive order are classical.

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

open Set Filter TopologicalSpace MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Topology Distributions SchwartzMap NNReal ComplexOrder

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {d : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-! ### The fractional negative powers -/

/- The chart data: cutoffs `ψᵢ`, `ψ₁ᵢ`, `θᵢ` around the partition `φᵢ`, the chart symbols `aᵢ` of
`P`, and their expansions `aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K` over the support of `ψᵢ` for every
`K ≥ 1`. -/
variable (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
  (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
  (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n ℂ ℂ d}
  (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
    quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
      (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
  {R : ι → Opens ℂ} (hRneg : ∀ i, ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R i) {p : ι → Symbol n ℂ ℂ d}
  (hp : ∀ i, (p i).IsParameterElliptic (R i)) {ρ : ι → ℝ}
  (hpd : ∀ i, (p i).IsHomogeneousAbove d (ρ i))
  {b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))}
  (hbd : ∀ i l, (b i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) (ρ i))
  (hpa : ∀ K : ℕ, K ≠ 0 → ∃ q : ι → Symbol n ℂ ℂ (d - K), ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ,
    (p i).coefficient (y, ξ) + ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
      (q i).coefficient (y, ξ) = (a i).coefficient (y, ξ))

/-- **Comparison in `H^{-1}(M)`.** Let `T = r I - S` for operators `T`, `I` on `L²(M, μ)` and
`S : L²(M, μ) → H^z(M)`, and suppose that `r I`, read in `H^{-1}(M)` through the inclusion
`L²(M, μ) = H⁰(M) ⊆ H^{-1}(M)`, is `C - G` for operators `C : H⁰(M) → H^x(M)` and
`G : H⁰(M) → H^y(M)`, with `x ≥ 0` and `y ≥ z ≥ 0`. Since the inclusion is injective,
`T = C - (G + S)` on `L²(M, μ)`, with `G + S` taking values in `H^z(M)`. The identities on
`L²(M, μ)` and on `H^{-1}(M)` match the forms of `ContinuousLinearMap.integral_comp_comp` and of
`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`. -/
private theorem eq_chartSobolevToLp_comp_sub_of_chartSobolevInclusion_comp_eq {x y z r : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hzy : z ≤ y) {T I : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {C : chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ x}
    {G : chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ y}
    {S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ z}
    (hT : T = r • I - chartSobolevToLp μ he φ hμ hφ hz ∘L S)
    (hI : r • ((chartSobolevInclusion he φ (by norm_num : (0 : ℝ) - 1 ≤ 0) ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm :
          Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0)) ∘L I ∘L ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) =
      ContinuousLinearMap.id ℂ (chartSobolevSpace he φ (0 - 1)) ∘L
        (chartSobolevInclusion he φ (by linarith : (0 : ℝ) - 1 ≤ x) ∘L C -
          chartSobolevInclusion he φ (by linarith : (0 : ℝ) - 1 ≤ y) ∘L G) ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm :
          Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0)) :
    T = chartSobolevToLp μ he φ hμ hφ hx ∘L C ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm :
          Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0) -
      chartSobolevToLp μ he φ hμ hφ hz ∘L (chartSobolevInclusion he φ hzy ∘L G ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm :
          Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0) + S) := by
  set ι' : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (0 - 1) :=
    chartSobolevInclusion he φ (by norm_num : (0 : ℝ) - 1 ≤ 0) ∘L
      ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm :
        Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0)
  have hinj : Function.Injective ι' :=
    chartSobolevInclusion_comp_chartSobolevSpaceZeroEquivLp_symm_injective he φ hμ hφ _
  refine ContinuousLinearMap.ext fun f ↦ hinj ?_
  have hIf := congrArg (fun L ↦ L f) hI
  have hsmul (y : Lp ℂ 2 μ) : ι' (r • y) = r • ι' y := ι'.map_smul_of_tower r y
  simp only [ι', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hsmul
  rw [hT]
  simp only [ι', ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_id, sub_apply, map_sub, map_add, add_apply,
    ContinuousLinearEquiv.coe_coe, smul_apply] at hIf ⊢
  rw [hsmul, hIf]
  simp only [chartSobolevSpaceZeroEquivLp_symm_chartSobolevToLp,
    chartSobolevInclusion_chartSobolevInclusion_apply]
  abel

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsFiniteMeasure μ] [Fintype ι] in
include hRneg in
/-- For `t > 0` the reciprocal of the spectral parameter `-t` lies in every parameter set. -/
private theorem inv_neg_ofReal_mem {t : ℝ} (ht : 0 < t) (i : ι) : (-(t : ℂ))⁻¹ ∈ R i := by
  rw [inv_neg, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
  exact hRneg i _ (neg_neg_iff_pos.2 (inv_pos.2 ht))

include hφψ hψψ₁ hψ₁θ ha hRneg in
/-- With the chart expansions truncated to `K ≥ 1` terms, the integrand `t ^ (-σ) G_{-t}` of
Balakrishnan's integral of the resolvent parametrices of the expansions, read in `L²(M, μ)`, is
integrable on `(0, ∞)` in operator norm. -/
private theorem integrableOn_rpow_neg_smul_chartSobolevExpansionResolventParametrix
    (hd : 0 ≤ d) (hPe : IsClassicalElliptic d P)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hd))
    (h : (chartSobolevRealization hμ he φ hφ P hd).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hd).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hd u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hd).ker = ⊥) {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ < 1) {K : ℕ} (hK : K ≠ 0) {q : ι → Symbol n ℂ ℂ (d - ((min K K : ℕ) : ℝ))}
    (hq : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) •
      (chartSobolevToLp μ he φ hμ hφ (hd.trans le_rfl) ∘L
        chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b K (-t) ∘L
          ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) (Ioi 0) := by
  obtain ⟨V, C, hV⟩ :=
    exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add he φ
      ψ₁ θ (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)) hφ hφψ hψψ₁
      hψ₁θ ha hp b hK hK hq hd
  exact hPe.integrableOn_rpow_neg_smul_of_sub_smul_eq_add hA h hpos hker hσ hσ1 le_rfl
    (by linarith : d - 1 ≤ d) (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [min_self])))
    (Λ := {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i})
    (fun t ht ↦ ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 ht.ne'),
      inv_neg_ofReal_mem hRneg ht⟩)
    (fun z hz ↦ (hV z hz.1 hz.2).1) (C := C) (fun z hz ↦ (hV z hz.1 hz.2).2)
    (continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp
      b K hφ (by linarith : d - 1 < d))

open WeakParameterSymbol in
include hRneg in
/-- **The integrand read in `H^{-1}(M)`.** Read in `H^{-1}(M)` through the inclusion
`L²(M, μ) = H⁰(M) ⊆ H^{-1}(M)`, the integrand `t ^ (-σ) G_{-t}` of Balakrishnan's integral of the
resolvent parametrices of an expansion is `t ^ (-σ - 1)` times the chart quantization of the
truncated parametrices `ψ₁ᵢ Bₖ,ᵢ(-t⁻¹)`. The identities on `L²(M, μ)` and on `H^{-1}(M)` match the
forms of `ContinuousLinearMap.integral_comp_comp` and of
`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`. -/
private theorem chartSobolevInclusion_comp_rpow_smul_chartSobolevExpansionResolventParametrix
    (hd : 0 ≤ d) (K : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    (chartSobolevInclusion he φ (by norm_num : (0 : ℝ) - 1 ≤ 0) ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm :
          Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0)) ∘L
        (t ^ (-σ) • (chartSobolevToLp μ he φ hμ hφ (hd.trans le_rfl) ∘L
          chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b K (-t) ∘L
            ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) ∘L
          ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) =
      t ^ (-σ - 1) • (ContinuousLinearMap.id ℂ (chartSobolevSpace he φ (0 - 1)) ∘L
        chartSobolevQuantization he φ θ φ
          (fun i ↦ Symbol.inclusion (by norm_num : (0 + 0 : ℝ) ≤ 1)
            (((ofSymbol (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
              ((ψ₁ i).contDiff.smul contDiff_const))).comp
                (expansionRightNormalizedResolventParametrix (p i) (hp i) (b i) K)).eval
                  (-(t : ℂ)⁻¹)))
          (fun i ↦ (hasCompactSpatialSupport_eval _ (ψ₁ i).hasCompactSupport.isCompact
            (fun _ hx ξ r ↦ coefficient_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
              (ψ₁ i).contDiff _ hx ξ r) _).inclusion (by norm_num)) 0 ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm :
          Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0)) := by
  have hG := chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b K
    hφ zero_le_one (by linarith) (inv_neg_ofReal_mem hRneg ht)
  rw [inv_neg] at hG
  have hι := chartSobolevInclusion_comp_chartSobolevSpaceZeroEquivLp_symm_comp_chartSobolevToLp he
    φ hμ hφ (by norm_num : (0 : ℝ) - 1 ≤ 0) (hd.trans le_rfl)
  -- The scalars: `t ^ (-σ) t⁻¹ = t ^ (-σ - 1)`.
  have hscalar (L : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (0 - 1)) :
      t ^ (-σ) • ((t : ℂ)⁻¹ • L) = t ^ (-σ - 1) • L := by
    rw [Real.rpow_sub_one ht.ne']
    module
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_smul]
  rw [← ContinuousLinearMap.comp_assoc, hι, ← ContinuousLinearMap.comp_assoc, hG, neg_neg,
    ContinuousLinearMap.smul_comp, hscalar]

open WeakParameterSymbol in
include hφψ hψψ₁ hψ₁θ ha hpd hbd hpa in
/-- **The fractional negative powers of a positive elliptic operator with chart expansions are
chart quantizations of classical symbols.** Let `P` be an elliptic classical pseudodifferential
operator of order `d ≥ 0` on a compact manifold, `μ` a finite measure with a smooth positive
density, and suppose that the realization `A` of `P` in `L²(M, μ)` with domain `H^d(M)` is
self-adjoint, strictly positive and has compact resolvent. Let `φᵢ` be cutoffs in charts `eᵢ` whose
readings on `M` add up to `1`, and `ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in the same charts with `ψᵢ = 1` near
the support of `φᵢ`, `ψ₁ᵢ = 1` near that of `ψᵢ` and `θᵢ = 1` on that of `ψ₁ᵢ`. Let `aᵢ` be a
symbol whose quantization is the chart compression of `P` by `θᵢ`, and suppose that over the
support of `ψᵢ`, for every `K ≥ 1`,

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K`

with `qᵢ,K` of order `d - K`, where `pᵢ` is parameter-elliptic on a set `Rᵢ` of reciprocal
parameters containing the open negative real axis and homogeneous of degree `d` above a radius
`ρᵢ`, and `bᵢₗ` is homogeneous of degree `d - (l + 1)` above `ρᵢ`. Let `0 < σ < 1`.

Then there are classical symbols `cᵢ` of order `-d σ`, vanishing at the positions outside the
support of `ψ₁ᵢ`, whose principal symbol at nonzero frequencies of norm at least `ρᵢ` is `ψ₁ᵢ(x)`
times the Balakrishnan integral of the normalized resolvent `(1 - r pᵢ)⁻¹`, such that for every
`s ≥ 0` there is a bounded operator `S : L²(M, μ) → H^{s d}(M)` with

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`,

the chart quantization `H⁰(M) → H^{d σ}(M)` of the `cᵢ` read in `L²(M, μ)`. The symbols `cᵢ` do not
depend on `s`. -/
theorem exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub (hd : 0 ≤ d)
    (hPe : IsClassicalElliptic d P) (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hd))
    (h : (chartSobolevRealization hμ he φ hφ P hd).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hd).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hd u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hd).ker = ⊥)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ (c : ι → ClassicalSymbol n ℂ ℂ (0 - d * σ))
      (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport),
      (∀ i x ξ, ρ i ≤ ‖ξ‖ → ξ ≠ 0 → (c i).principal.coefficient (x, ξ) = ψ₁ i x •
        (balakrishnanIntegral (hRneg i) (NNReal.coe_pos.2 hσ) (NNReal.coe_lt_one.2 hσ1)
          (hasParameterDecay_normalizedResolvent (hp i))).coefficient (x, ξ)) ∧
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * d),
        (chartSobolevRealization hμ he φ hφ P hd).negPow hA h σ =
          chartSobolevToLp μ he φ hμ hφ (by nlinarith [σ.coe_nonneg]) ∘L
              chartSobolevQuantization he φ θ φ (fun i ↦ (c i).toSymbol) hc 0 ∘L
                ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
            chartSobolevToLp μ he φ hμ hφ (mul_nonneg s.coe_nonneg hd) ∘L S := by
  have hσ' : (0 : ℝ) < σ := hσ
  have hσ1' : (σ : ℝ) < 1 := hσ1
  -- The classical symbols `cᵢ` of the Balakrishnan integral of the parametrices.
  obtain ⟨c, hc, hprin, hc0, hcg⟩ :=
    exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub he φ θ φ ψ₁
      hRneg hσ' hσ1' hp b hφ hpd hbd
  refine ⟨c, hc, hprin, hc0, fun s ↦ ?_⟩
  -- Expansions with `K > s d` terms, and parametrices with `N = K` terms.
  obtain ⟨K, hK⟩ := exists_nat_gt ((s : ℝ) * d)
  have hK0 : K ≠ 0 := by
    rintro rfl
    exact (mul_nonneg s.coe_nonneg hd).not_gt (by exact_mod_cast hK)
  obtain ⟨q, hq⟩ := hpa K hK0
  have hKK : (d - K : ℝ) ≤ d - ((min K K : ℕ) : ℝ) := by rw [min_self]
  set q' : ι → Symbol n ℂ ℂ (d - ((min K K : ℕ) : ℝ)) := fun i ↦ Symbol.inclusion hKK (q i)
  have hq' : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q' i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ) := fun i y hy ξ ↦ by
    simpa only [q', Symbol.coefficient_inclusion] using hq i y hy ξ
  obtain ⟨S, hS⟩ := exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub he hμ hφ
    hd (ψ₁ := ψ₁) hPe hφψ hψψ₁ hψ₁θ ha hRneg hp b hK0 hK0 (q := q') hq' hA h hpos hker s
    (by rwa [min_self]) hσ hσ1
  -- Read in `H^{-1}(M)`, the Balakrishnan integral of the parametrices is that of the chart
  -- quantizations of the truncated parametrices, which is `∑ᵢ θᵢ Op(cᵢ) φᵢ - ∑ᵢ θᵢ Op(gᵢ) φᵢ`.
  have hI := ContinuousLinearMap.integral_comp_comp
    (chartSobolevInclusion he φ (by norm_num : (0 : ℝ) - 1 ≤ 0) ∘L
      ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm :
        Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0))
    (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ))
    (integrableOn_rpow_neg_smul_chartSobolevExpansionResolventParametrix hμ he hφ hφψ hψψ₁ hψ₁θ ha
      hRneg hp hd hPe hA h hpos hker hσ' hσ1' hK0 (q := q') hq')
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    chartSobolevInclusion_comp_rpow_smul_chartSobolevExpansionResolventParametrix hμ he hφ hRneg hp
      hd K σ ht] at hI
  obtain ⟨g, hg, -, hcgK⟩ := hcg K
  have key := hcgK one_pos (by linarith) 0
    (ContinuousLinearMap.id ℂ (chartSobolevSpace he φ (0 - 1)))
    ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0)
  rw [hI] at key
  -- Compare the two descriptions in `H^{-1}(M)`.
  exact ⟨_, eq_chartSobolevToLp_comp_sub_of_chartSobolevInclusion_comp_eq hμ he hφ _ _
    (by nlinarith [σ.coe_nonneg] : (s : ℝ) * d ≤ 0 - (-(K : ℝ) - d * σ)) hS key⟩

/-! ### Every real power -/

include hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa in
/-- The fractional negative powers `A^{-σ}`, `0 < σ < 1`, of a positive elliptic operator with
chart expansions are classical pseudodifferential operators of order `-d σ` on smooth functions. -/
private theorem IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_lt_one
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(d * σ)) ∧
      ∀ u, (chartSobolevRealization hμ he φ hφ P hm.le).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u) := by
  -- The chart quantization `Q = ∑ᵢ θᵢ Op(cᵢ) φᵢ` describing `A^{-σ}`.
  obtain ⟨c, hc, -, -, H⟩ := exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
    hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa hm.le hPe hA h hpos hker hσ hσ1
  -- Its remainders gain every order from `L²(M, μ)`.
  obtain ⟨T, hTmem, -, hT⟩ :=
    hPe.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_chartSobolevQuantization_sub
      hm hA h hpos hker (zero_sub _) hc H
  exact ⟨T, hTmem, hT⟩

include hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa in
/-- **The negative powers of a positive elliptic operator with chart expansions are classical.**
Let `P` be an elliptic classical pseudodifferential operator of order `d > 0` on a compact
manifold of positive dimension, whose realization `A` in `L²(M, μ)` with domain `H^d(M)` is
self-adjoint, strictly positive and has compact resolvent, and whose chart symbols `aᵢ` have
expansions `aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K` for every `K ≥ 1` as in
`TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`. Then for every real
`σ ≥ 0` there is a classical pseudodifferential operator `T` of order `-d σ` which is `A^{-σ}` on
smooth functions: `A^{-σ} u = T u` for every smooth `u`. -/
theorem IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_expansion
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(d * σ)) ∧
      ∀ u, (chartSobolevRealization hμ he φ hφ P hm.le).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u) :=
  exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one hA h hpos
    (fun _ hτ hτ1 ↦ hPe.exists_mem_classicalPseudodifferentialOperators_negPow_of_lt_one hμ he hφ
      hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa hm hA h hpos hker hτ hτ1) σ

include hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa in
/-- **The positive powers of a positive elliptic operator with chart expansions are classical.**
Let `P` be an elliptic classical pseudodifferential operator of order `d > 0` on a compact
manifold of positive dimension, whose realization `A` in `L²(M, μ)` with domain `H^d(M)` is
self-adjoint, strictly positive and has compact resolvent, and whose chart symbols `aᵢ` have
expansions `aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K` for every `K ≥ 1` as in
`TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`. Then for every real
`σ ≥ 0` there is a classical pseudodifferential operator `T` of order `d σ` which is `A^σ` on
smooth functions: every smooth `u` lies in the domain of `A^σ`, and `A^σ u = T u`. -/
theorem IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_expansion
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (d * σ) ∧
      ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
          ((chartSobolevRealization hμ he φ hφ P hm.le).posPow hA h σ).domain,
        (chartSobolevRealization hμ he φ hφ P hm.le).posPow hA h σ ⟨_, hu⟩ =
          ContMDiffMap.toL2 μ (T u) :=
  exists_mem_classicalPseudodifferentialOperators_posPow_of_forall_lt_one hA h hpos hker
    (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P))
    (fun _ hτ hτ1 ↦ hPe.exists_mem_classicalPseudodifferentialOperators_negPow_of_lt_one hμ he hφ
      hφψ hψψ₁ hψ₁θ ha hRneg hp hpd hbd hpa hm hA h hpos hker hτ hτ1) σ

/-! ### Positive elliptic operators -/

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- Cutoffs `ψᵢ` equal to `1` near the support of `φᵢ`, `ψ₁ᵢ` equal to `1` near the support of
`ψᵢ`, and `θᵢ` equal to `1` on the support of `ψ₁ᵢ`: the cutoffs of the chart expansions. -/
private theorem exists_nested_cutoffs :
    ∃ ψ' ψ₁' θ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ),
      (∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ' i y = 1) ∧
      (∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ' i)), ψ₁' i y = 1) ∧
      ∀ i, ∀ y ∈ tsupport (ψ₁' i), θ' i y = 1 := by
  choose ψ' hψ' using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (φ i).hasCompactSupport.isCompact (φ i).tsupport_subset
  choose ψ₁' hψ₁' using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (ψ' i).hasCompactSupport.isCompact (ψ' i).tsupport_subset
  obtain ⟨θ', hθ'⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ₁'
  exact ⟨ψ', ψ₁', θ', fun i ↦ (hψ' i).1, fun i ↦ (hψ₁' i).1, hθ'⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- **Chart expansions of an operator with positive principal symbol.** If the principal symbol of
`P` is positive at every nonzero covector, then in every chart `eᵢ` its chart symbol `aᵢ` (by
`θᵢ`) is, over the support of `ψᵢ` and for every `K ≥ 1`, an expansion
`pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ,K` as in
`TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`, with `pᵢ`
parameter-elliptic on the open left half-plane `R` of reciprocal parameters, which contains the
negative real axis, and `pᵢ`, `bᵢₗ` homogeneous above the radius `2`. -/
private theorem exists_expansion_of_classicalPrincipalSymbol_pos
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hσ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) :
    ∃ (a : ι → Symbol n ℂ ℂ d) (R : Opens ℂ) (p : ι → Symbol n ℂ ℂ d)
      (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))),
      (∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
        quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
          (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
      (∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) ∧ (∀ i, (p i).IsParameterElliptic R) ∧
      (∀ i, (p i).IsHomogeneousAbove d 2) ∧
      (∀ i l, (b i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) 2) ∧
      ∀ K : ℕ, K ≠ 0 → ∃ q : ι → Symbol n ℂ ℂ (d - K), ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ,
        (p i).coefficient (y, ξ) + ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
          (q i).coefficient (y, ξ) = (a i).coefficient (y, ξ) := by
  choose a ha using fun i ↦ (mem_classicalPseudodifferentialOperators_iff.1 hP).2 (e i) (he i)
    (θ i) (θ i)
  choose p hph hp _ b hbh _ hexp using fun i ↦
    exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_complexChartCompression hP
      (he i) (hψψ₁ i) (hψ₁θ i) (fun y _ ξ hξ ↦ hσ _ ξ hξ) (ha i)
  -- The open left half-plane lies in the sector `Re r ≤ 0 * ‖r‖`.
  let R : Opens ℂ := ⟨{r | r.re < 0}, isOpen_lt Complex.continuous_re continuous_const⟩
  have hR : ∀ r ∈ R, r.re ≤ 0 * ‖r‖ := fun r hr ↦ by
    rw [zero_mul]
    exact (show r.re < 0 from hr).le
  refine ⟨fun i ↦ (a i).toSymbol, R, p, b, ha, fun t ht ↦ by simpa [R] using ht,
    fun i ↦ hp i zero_lt_one hR, hph, hbh, fun K hK ↦ ?_⟩
  choose q _ hq using fun i ↦ hexp i K hK
  exact ⟨q, fun i y hy ξ ↦ ((hq i).self_of_nhdsSet y hy ξ).symm⟩

/-- **The negative powers of a positive elliptic operator are classical.** Let `P` be an elliptic
classical pseudodifferential operator of order `d > 0` on a compact manifold of positive dimension,
whose realization `A` in `L²(M, μ)` with domain `H^d(M)` is self-adjoint, strictly positive and has
compact resolvent. Then for every real `σ ≥ 0` there is a classical pseudodifferential operator `T`
of order `-d σ` which is `A^{-σ}` on smooth functions: `A^{-σ} u = T u` for every smooth `u`. -/
theorem IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(d * σ)) ∧
      ∀ u, (chartSobolevRealization hμ he φ hφ P hm.le).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u) := by
  -- The principal symbol of `P` is positive off the zero section, so in charts around the
  -- partition `φᵢ` its chart symbols expand around parameter-elliptic positive models, which is
  -- the input of Seeley's construction.
  obtain ⟨ψ', ψ₁', θ', hφψ', hψψ₁', hψ₁θ'⟩ := exists_nested_cutoffs (e := e) (φ := φ)
  obtain ⟨a', R', p', b', ha', hRneg', hp', hpd', hbd', hpa'⟩ :=
    exists_expansion_of_classicalPrincipalSymbol_pos he
      (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P))
      (fun x _ hξ ↦ hPe.classicalPrincipalSymbol_pos_of_chartSobolevRealization hμ
        hA.isFormalAdjoint hpos x hξ) hψψ₁' hψ₁θ'
  exact hPe.exists_mem_classicalPseudodifferentialOperators_negPow_of_expansion hμ he hφ hφψ'
    hψψ₁' hψ₁θ' ha' (R := fun _ ↦ R') (fun _ ↦ hRneg') hp' (ρ := fun _ ↦ 2) hpd' hbd' hpa' hm hA
    h hpos hker σ

/-- **The positive powers of a positive elliptic operator are classical.** Let `P` be an elliptic
classical pseudodifferential operator of order `d > 0` on a compact manifold of positive dimension,
whose realization `A` in `L²(M, μ)` with domain `H^d(M)` is self-adjoint, strictly positive and has
compact resolvent. Then for every real `σ ≥ 0` there is a classical pseudodifferential operator `T`
of order `d σ` which is `A^σ` on smooth functions: every smooth `u` lies in the domain of `A^σ`,
and `A^σ u = T u`. -/
theorem IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow
    [NeZero n] (hPe : IsClassicalElliptic d P) (hm : 0 < d)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hm.le u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (d * σ) ∧
      ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
          ((chartSobolevRealization hμ he φ hφ P hm.le).posPow hA h σ).domain,
        (chartSobolevRealization hμ he φ hφ P hm.le).posPow hA h σ ⟨_, hu⟩ =
          ContMDiffMap.toL2 μ (T u) := by
  -- The principal symbol of `P` is positive off the zero section, so in charts around the
  -- partition `φᵢ` its chart symbols expand around parameter-elliptic positive models, which is
  -- the input of Seeley's construction.
  obtain ⟨ψ', ψ₁', θ', hφψ', hψψ₁', hψ₁θ'⟩ := exists_nested_cutoffs (e := e) (φ := φ)
  obtain ⟨a', R', p', b', ha', hRneg', hp', hpd', hbd', hpa'⟩ :=
    exists_expansion_of_classicalPrincipalSymbol_pos he
      (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P))
      (fun x _ hξ ↦ hPe.classicalPrincipalSymbol_pos_of_chartSobolevRealization hμ
        hA.isFormalAdjoint hpos x hξ) hψψ₁' hψ₁θ'
  exact hPe.exists_mem_classicalPseudodifferentialOperators_posPow_of_expansion hμ he hφ hφψ'
    hψψ₁' hψ₁θ' ha' (R := fun _ ↦ R') (fun _ ↦ hRneg') hp' (ρ := fun _ ↦ 2) hpd' hbd' hpa' hm hA
    h hpos hker σ

end TauCeti
