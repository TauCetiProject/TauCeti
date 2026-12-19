/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic

/-!
# Negative powers from the parametrix of an expansion, on the whole negative axis

Let `P` be a classical pseudodifferential operator of order `d ≥ 0` on a compact manifold `M`
modelled on `ℝⁿ`, and let `A` be its realization in `L²(M, μ)` with domain `H^d(M)`
(`TauCeti.chartSobolevRealization`), assumed self-adjoint, strictly positive and with compact
resolvent. Balakrishnan's formula

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) (A + t)⁻¹ dt`, `0 < σ < 1`,

integrates the resolvent over the whole negative real axis of spectral parameters. Seeley's
construction of the powers replaces the resolvent by parametrices built from the chart symbols
of `P`. The patched parametrix of the full chart symbols inverts `1 - r P` only for small
reciprocal parameters `r = 1 / λ`, so it describes `A^{-σ}` up to a combination of integer powers
of `A`
(`TauCeti.exists_negPow_eq_integral_Ioi_chartSobolevExpansionResolventParametrix_add_sum_sub`,
for the expansions without lower-order terms). This file uses instead the patched parametrix
`G(r)` of expansions `pᵢ + bᵢ₀ + bᵢ₁ + ⋯` of the chart symbols around leading parts `pᵢ` which
are parameter-elliptic on sets `Rᵢ` of reciprocal parameters
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix`). It inverts `1 - r P` uniformly
on all of the `Rᵢ`
(`exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le` in
the namespace `TauCeti`), so when the `Rᵢ` contain the open negative real axis, Balakrishnan's
integral over all `t > 0` applies to it directly.

**The parametrix on the Sobolev scale.** Since `(P - z) (-r G(r)) = G(r) - r P G(r)` for
`r = z⁻¹`, the operators `-z⁻¹ G(z⁻¹)` are right parametrices of `P - z`. They gain `d` orders,
since the truncated parametrices decay in the parameter
(`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`). So
`-z⁻¹ G(z⁻¹)` extends to a bounded operator `H⁰(M) → H^d(M)`
(`TauCeti.chartSobolevExpansionResolventParametrix`), which on smooth functions is
`-z⁻¹ G(z⁻¹)` (`TauCeti.chartSobolevExpansionResolventParametrix_toChartSobolevSpace`) and which,
read in a lower Sobolev space, is `-z⁻¹` times the chart quantization of the symbols
`ψ₁ᵢ Bₙ,ᵢ(z⁻¹)` of `G(z⁻¹)`
(`TauCeti.chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`), and which is
minus a chart quantization of symbols of order `-d`
(`TauCeti.exists_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix_eq_neg`).
Followed by the inclusion into `H^ρ(M)`, `ρ < d`, it depends continuously on `z`
(`TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`).
Without lower-order terms, `bᵢₗ = 0`, `G(r)` is the patched parametrix of the `1 - r pᵢ`
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix_zero_right`), the parametrix for
large spectral parameters used in
`TauCeti.exists_negPow_eq_integral_Ioi_chartSobolevExpansionResolventParametrix_add_sum_sub`.
When the expansions agree with the chart symbols of `P` up to symbols of order `d - min N K`, on
the Sobolev scale

`(P - z) G_z = 1 + V(z)`, `V(z) : H⁰(M) → H^{min N K}(M)` bounded uniformly in `z`,

for all spectral parameters `z ≠ 0` with `z⁻¹` in every `Rᵢ`
(`exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add` in
the namespace `TauCeti`).

**Negative powers.** When the `Rᵢ` contain the open negative real axis, these are all `z = -t`,
`t > 0`. For `0 < σ < 1` and `s ≥ 0` with `s d < min N K`, the abstract
`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add` then describes
`A^{-σ}` as Balakrishnan's integral of these parametrices over all `t > 0`, with no integer powers
of `A`, modulo an operator `L²(M, μ) → H^{s d}(M)`
(`TauCeti.exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub`).

## Main definitions

* `TauCeti.chartSobolevExpansionResolventParametrix`: the resolvent parametrix of `P - z` from the
  patched parametrix of an expansion, on the Sobolev scale, `H⁰(M) → H^d(M)`.

## Main results

* `TauCeti.chartSobolevExpansionResolventParametrix_toChartSobolevSpace`: on smooth functions it
  is `-z⁻¹ G(z⁻¹)`.
* `TauCeti.chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`: it is `-z⁻¹`
  times the chart quantization of the symbols `ψ₁ᵢ Bₙ,ᵢ(z⁻¹)`.
* `TauCeti.exists_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix_eq_neg`: it
  is minus the chart quantization of weakly parametric symbols `Bᵢ(z⁻¹)` of order `-d`.
* `TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`: it is
  continuous in `z` into `H^ρ(M)`, `ρ < d`.
* `exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add`:
  it is a right parametrix of `P - z` on the Sobolev scale with remainders bounded uniformly
  in `z`.
* `TauCeti.exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub`: the negative
  powers `A^{-σ}`, `0 < σ < 1`, as Balakrishnan's integral of these parametrices over all `t > 0`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §§9–10.
* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by
  them*, Pacific J. Math. 10 (1960), 419–437.
-/

public section

noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology Distributions SchwartzMap ComplexOrder NNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {d : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-! ### The parametrix on the Sobolev scale -/

section Parametrix

variable (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
  {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
  (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ)

open scoped Classical in
/-- **The resolvent parametrix of an expansion on the Sobolev scale.** For a spectral parameter
`z` whose reciprocal `r = z⁻¹` lies in every parameter set `Rᵢ`, the continuous extension
`H⁰(M) → H^d(M)` of the operator `-r G(r)` on smooth functions, where `G(r)` is the patched
parametrix of the expansions `1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)`
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix`); and `0` for the other `z`. Since
`(P - z) (-r G(r)) = G(r) - r P G(r)`, it is a right parametrix of `P - z` when `G(r)` is one of
`1 - r P`
(`exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add` in
the namespace `TauCeti`). On smooth functions it is `-r G(r)`
(`TauCeti.chartSobolevExpansionResolventParametrix_toChartSobolevSpace`). -/
def chartSobolevExpansionResolventParametrix (z : ℂ) :
    chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ d :=
  if hz : ∀ i, z⁻¹ ∈ R i then
    chartSobolevExtension he φ he φ
      ((-z⁻¹) • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N z⁻¹ hz) 0 d
  else 0

/-- For a spectral parameter `z` whose reciprocal lies outside one of the parameter sets, the
resolvent parametrix of an expansion on the Sobolev scale is `0`. -/
theorem chartSobolevExpansionResolventParametrix_of_exists_notMem {z : ℂ}
    (hz : ∃ i, z⁻¹ ∉ R i) : chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z = 0 := by
  rw [chartSobolevExpansionResolventParametrix, dite_eq_right (not_forall.2 hz)]

/-- **The resolvent parametrix of an expansion on smooth functions.** For a spectral parameter `z`
whose reciprocal `r = z⁻¹` lies in every parameter set, the resolvent parametrix of an expansion
on the Sobolev scale sends a smooth function `u` to `-r G(r) u`, where `G(r)` is the patched
parametrix of the expansions. -/
@[simp]
theorem chartSobolevExpansionResolventParametrix_toChartSobolevSpace
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {z : ℂ} (hz : ∀ i, z⁻¹ ∈ R i)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z (toChartSobolevSpace he φ 0 u) =
      toChartSobolevSpace he φ d
        ((-z⁻¹) • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N z⁻¹ hz
          u) := by
  -- `r G(r)` gains `d` orders, which is the a priori estimate of the extension.
  obtain ⟨C, hC⟩ :=
    exists_norm_chartReading_smul_patchedExpansionRightNormalizedResolventParametrix_le he hφ he φ
      ψ₁ θ hp b N 0
  have hest : ∃ C, ∀ v, ‖chartReading he φ d
      (((-z⁻¹) • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N z⁻¹ hz) v)‖ ≤
        C * ‖chartReading he φ 0 v‖ := by
    refine ⟨C, fun v ↦ ?_⟩
    have h := hC z⁻¹ hz v
    rw [zero_add] at h
    rwa [LinearMap.smul_apply, neg_smul, map_neg, norm_neg]
  rw [chartSobolevExpansionResolventParametrix, dite_eq_left hz]
  exact LinearMap.rangeClosureExtension_toRangeClosure hest u

/-- **The resolvent parametrix of an expansion is a chart quantization.** For a spectral parameter
`z` whose reciprocal lies in every parameter set, the resolvent parametrix of an expansion on the
Sobolev scale, read in `H^{-m'}(M)` for `m' ≥ 0` with `-d ≤ m'`, is `-z⁻¹` times the chart
quantization `H⁰(M) → H^{-m'}(M)` of the symbols `ψ₁ᵢ Bₙ,ᵢ(z⁻¹)` of the patched parametrix
`G(z⁻¹)`, viewed as symbols of order `m'`. -/
theorem chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {m' : ℝ} (hm : 0 + 0 ≤ m')
    (hmd : 0 - m' ≤ d) {z : ℂ} (hz : ∀ i, z⁻¹ ∈ R i)
    (hT : ∀ i, (Symbol.inclusion hm (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
        (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
          N)).eval z⁻¹)).HasCompactSpatialSupport) :
    chartSobolevInclusion he φ hmd ∘L chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z =
      (-z⁻¹) • chartSobolevQuantization he φ θ φ (fun i ↦ Symbol.inclusion hm
        (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
              N)).eval z⁻¹)) hT 0 := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, smul_apply,
    chartSobolevExpansionResolventParametrix_toChartSobolevSpace he φ ψ₁ θ hp b N hφ hz,
    chartSobolevQuantization_toChartSobolevSpace he θ φ hφ,
    patchedExpansionRightNormalizedResolventParametrix_def]
  simp only [LinearMap.rangeClosureMap_toRangeClosure, map_smul,
    WeakParameterSymbol.eval_eq_toSymbol _ (hz _)]
  congr 3
  exact LinearMap.ext fun v ↦ by simp only [patchedSymbolQuantization_apply,
    Symbol.coefficient_inclusion]

/-- **The resolvent parametrix of an expansion is a chart quantization of symbols of order
`-d`.** There are weakly parametric symbols `Bᵢ` of frequency order `-d`, vanishing at the
positions outside the support of `ψ₁ᵢ`, such that for every spectral parameter `z` whose
reciprocal lies in every parameter set, the resolvent parametrix of an expansion on the Sobolev
scale is minus the chart quantization `H⁰(M) → H^d(M)` of the symbols `Bᵢ(z⁻¹)`. The inclusion on
the left only identifies the Sobolev orders `d` and `0 - (0 + 0 - d)`. -/
theorem exists_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix_eq_neg
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) :
    ∃ B : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d (0 + 0 - d),
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ r, (B i).coefficient (x, ξ) r = 0) ∧
      ∀ (z : ℂ) (_ : ∀ i, z⁻¹ ∈ R i) (hB : ∀ i, ((B i).eval z⁻¹).HasCompactSpatialSupport),
        chartSobolevInclusion he φ (by linarith : (0 : ℝ) - (0 + 0 - d) ≤ d) ∘L
            chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z =
          -chartSobolevQuantization he φ θ φ (fun i ↦ (B i).eval z⁻¹) hB 0 := by
  -- The truncated parametrices of the expansions decay in the parameter, so `r ψ₁ᵢ Bₙ,ᵢ(r)` is
  -- a weakly parametric symbol `Bᵢ` of frequency order `-d`, vanishing outside `tsupport ψ₁ᵢ`.
  obtain ⟨B, hBK, hB⟩ := exists_chartSobolevQuantization_eval_toChartSobolevSpace_eq_smul he hφ θ φ
    (fun i ↦ (WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N).comp_right (WeakParameterSymbol.ofSymbol (R := R i) (d := d)
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))))
    (K := fun i ↦ tsupport (ψ₁ i)) fun i x hx ξ r hr ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        (ψ₁ i).contDiff _ hr hx ξ
  refine ⟨B, hBK, fun z hz hBc ↦ LinearMap.rangeClosure_ext _ fun u ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    chartSobolevExpansionResolventParametrix_toChartSobolevSpace he φ ψ₁ θ hp b N hφ hz,
    hB z⁻¹ hz hBc 0 u, patchedExpansionRightNormalizedResolventParametrix_def,
    LinearMap.rangeClosureMap_toRangeClosure, neg_smul, map_neg]

/-- **Continuity in the spectral parameter.** For `ρ < d`, the resolvent parametrix of an
expansion on the Sobolev scale, followed by the inclusion `H^d(M) ⊆ H^ρ(M)`, depends continuously
in operator norm on the spectral parameters `z ≠ 0` whose reciprocals lie in every parameter
set. -/
theorem continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {ρ : ℝ} (hρ : ρ < d) :
    ContinuousOn (fun z ↦ chartSobolevInclusion he φ hρ.le ∘L
      chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z)
      {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
  obtain ⟨B, hBK, hB⟩ :=
    exists_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix_eq_neg he φ ψ₁ θ hp
      b N hφ
  have hlt : 0 + 0 - d < -ρ := by linarith
  have hK (i : ι) : IsCompact (tsupport (ψ₁ i)) := (ψ₁ i).hasCompactSupport.isCompact
  have hBc (z : ℂ) (i : ι) : ((B i).eval z⁻¹).HasCompactSpatialSupport :=
    (B i).hasCompactSpatialSupport_eval (hK i) (hBK i) _
  have hT (z : ℂ) (i : ι) : (Symbol.inclusion hlt.le ((B i).eval z⁻¹)).HasCompactSpatialSupport :=
    (hBc z i).inclusion hlt.le
  -- On the spectral parameters considered, the operator is minus the chart quantization of the
  -- `Bᵢ(z⁻¹)` as symbols of order `-ρ`, followed by the inclusion `H^{0 - (-ρ)}(M) ⊆ H^ρ(M)`.
  have heq : EqOn (fun z ↦ chartSobolevInclusion he φ hρ.le ∘L
      chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z)
      (fun z ↦ -(chartSobolevInclusion he φ (by linarith : ρ ≤ 0 - -ρ) ∘L
        chartSobolevQuantization he φ θ φ (fun i ↦ Symbol.inclusion hlt.le ((B i).eval z⁻¹))
          (hT z) 0)) {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
    intro z hz
    dsimp only
    rw [← chartSobolevInclusion_comp_chartSobolevQuantization he θ φ hφ hlt.le _ (hBc z) (hT z),
      ← ContinuousLinearMap.comp_assoc, chartSobolevInclusion_comp_chartSobolevInclusion,
      ← ContinuousLinearMap.comp_neg, ← hB z hz.2 (hBc z), ← ContinuousLinearMap.comp_assoc,
      chartSobolevInclusion_comp_chartSobolevInclusion]
  exact ((continuousOn_const.clm_comp (continuousOn_chartSobolevQuantization_inclusion_eval_inv he
    φ θ φ B hlt (K := fun i ↦ ⟨_, hK i⟩) hBK hT 0)).neg).congr heq

end Parametrix

/-! ### The parametrix identity on the Sobolev scale -/

section Identity

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- **The resolvent parametrix of an expansion inverts `P - z` uniformly on the parameter sets.**
Let `P` be a classical pseudodifferential operator of order `d ≥ 0`, `φᵢ` cutoffs in charts `eᵢ`
whose readings on `M` add up to `1`, and `ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in the same charts with
`ψᵢ = 1` near the support of `φᵢ`, `ψ₁ᵢ = 1` near that of `ψᵢ` and `θᵢ = 1` on that of `ψ₁ᵢ`. Let
`aᵢ` be a symbol whose quantization is the chart compression of `P` by `θᵢ`, and suppose that over
the support of `ψᵢ`

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ`

with `pᵢ` of order `d` parameter-elliptic on an open set `Rᵢ` of reciprocal parameters, `bᵢₗ` of
order `d - (l + 1)` and `qᵢ` of order `d - min N K`, for some `N, K ≥ 1`. Then the resolvent
parametrices `G_z : H⁰(M) → H^d(M)` of the expansions
(`TauCeti.chartSobolevExpansionResolventParametrix`) are right parametrices of `P - z`:

`(P - z) G_z = 1 + V(z)`

with remainders `V(z) : H⁰(M) → H^{min N K}(M)` bounded uniformly in all spectral parameters
`z ≠ 0` with `z⁻¹` in every `Rᵢ`. -/
theorem exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators d)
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
    (hd : 0 ≤ d) :
    ∃ (V : ℂ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ ((min N K : ℕ) : ℝ))
      (C : ℝ), ∀ z : ℂ, z ≠ 0 → (∀ i, z⁻¹ ∈ R i) →
        chartSobolevExtension he φ he φ P d 0 ∘L
            chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z -
          z • (chartSobolevInclusion he φ hd ∘L
            chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z) =
        1 + chartSobolevInclusion he φ (Nat.cast_nonneg _) ∘L V z ∧ ‖V z‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le hP
      he hφ hφψ hψψ₁ hψ₁θ ha hp b hN hK hpa 0
  -- The patched parametrix `G(z⁻¹)` of the expansions, and `0` where it is not defined.
  classical
  obtain ⟨V, C', hV⟩ :=
    exists_chartSobolevExtension_comp_sub_smul_eq_add_of_norm_chartReading_sub_smul_sub_le hP hφ hd
      (Nat.cast_nonneg _) (Λ := {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i}) (fun z hz ↦ hz.1)
      (G := fun z ↦ if hz : ∀ i, z⁻¹ ∈ R i then
        patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N z⁻¹ hz else 0)
      (fun z hz u ↦ by
        have h := hC z⁻¹ hz.2 u
        rw [zero_add] at h
        rwa [dite_eq_left hz.2])
      (G' := chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N) fun z hz u ↦ by
        rw [dite_eq_left hz.2]
        exact chartSobolevExpansionResolventParametrix_toChartSobolevSpace he φ ψ₁ θ hp b N hφ hz.2
          u
  exact ⟨V, C', fun z hz0 hz ↦ hV z ⟨hz0, hz⟩⟩

end Identity

/-! ### Negative powers -/

section NegativePower

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (hd : 0 ≤ d)

/-- **Negative powers from the parametrix of an expansion, on the whole negative axis.** Let `P`
be an elliptic classical pseudodifferential operator of order `d ≥ 0` on a compact manifold, `μ` a
finite measure with a smooth positive density, and suppose that the realization `A` of `P` in
`L²(M, μ)` with domain `H^d(M)` is self-adjoint, strictly positive and has compact resolvent. Let
the charts, cutoffs and expansions `aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ` of the chart symbols be as in
`exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add` in the
namespace `TauCeti`, with each parameter set `Rᵢ` containing the open negative real axis. Let
`0 < σ < 1` and `s ≥ 0` real with `s d < min N K`.

Then there is a bounded operator `S : L²(M, μ) → H^{s d}(M)` such that, with `G_z` the resolvent
parametrices of the expansions on the Sobolev scale
(`TauCeti.chartSobolevExpansionResolventParametrix`) read in `L²(M, μ)`,

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) G_{-t} dt - S`. -/
theorem exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub
    (hPe : IsClassicalElliptic d P)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hd))
    (h : (chartSobolevRealization hμ he φ hφ P hd).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hd).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hd u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hd).ker = ⊥) {a : ι → Symbol n ℂ ℂ d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
        (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {R : ι → Opens ℂ} (hRneg : ∀ i, ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R i)
    {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ}
    {q : ι → Symbol n ℂ ℂ (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ))
    (s : ℝ≥0) (hs : s * d < ((min N K : ℕ) : ℝ)) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * d),
      (chartSobolevRealization hμ he φ hφ P hd).negPow hA h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) •
          (chartSobolevToLp μ he φ hμ hφ hd ∘L
            chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N (-t) ∘L
              ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) -
          chartSobolevToLp μ he φ hμ hφ (mul_nonneg s.coe_nonneg hd) ∘L S := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- The remainders gain `min N K > s d ≥ 0` orders, so `N` and `K` are nonzero.
  have hNK : min N K ≠ 0 := by
    rintro h0
    rw [h0, Nat.cast_zero] at hs
    exact hs.not_ge (mul_nonneg s.coe_nonneg hd)
  obtain ⟨V, C, hV⟩ :=
    exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add he
      hP hφ hφψ hψψ₁ hψ₁θ ha hp b (fun hN ↦ hNK (by simp [hN]))
      (fun hK ↦ hNK (by simp [hK])) hpa hd
  -- The spectral parameters `-t`, `t > 0`, have reciprocals `-t⁻¹` in every parameter set.
  have hΛ (t : ℝ) (ht : 0 < t) : -(t : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
    refine ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 ht.ne'), fun i ↦ ?_⟩
    rw [← Complex.ofReal_neg, ← Complex.ofReal_inv]
    exact hRneg i _ (inv_lt_zero.2 (neg_neg_iff_pos.2 ht))
  exact hPe.exists_negPow_eq_integral_sub_of_sub_smul_eq_add hA h hpos hker s hσ hσ1 le_rfl
    (by linarith : d - 1 ≤ d) hs hΛ (G := chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N)
    (V := V) (fun z hz ↦ (hV z hz.1 hz.2).1) (C := C) (fun z hz ↦ (hV z hz.1 hz.2).2)
    (continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp
      b N hφ (by linarith : d - 1 < d))

end NegativePower

end TauCeti
