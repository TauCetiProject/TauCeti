/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.NegativePower

/-!
# Negative powers of a positive elliptic operator from the weakly parametric parametrix

Let `P` be a classical pseudodifferential operator of order `d ≥ 0` on a compact manifold `M`
modelled on `ℝⁿ` whose principal symbol is positive at every nonzero covector, and let `A` be its
realization in `L²(M, μ)` with domain `H^d(M)` (`TauCeti.chartSobolevRealization`), assumed
self-adjoint, strictly positive and with compact resolvent. Seeley's construction of the powers
of `A` integrates parametrices of its resolvent. For operators of Laplace type these come from
the strongly parametric calculus
(`TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`). For
an operator of arbitrary order they come from the weakly parametric calculus of Grubb and Seeley:
the patched right parametrix `G(r)` of `1 - r P`
(`TauCeti.patchedRightNormalizedResolventParametrix`), built from the truncated parametrices
`Bₙ,ᵢ(r)` of `1 - r pᵢ` in finitely many charts, inverts `1 - r P` up to a remainder gaining
`N - d` orders, uniformly in the reciprocal spectral parameters `r = 1 / z` of a sector with
`‖r‖ < r₀`
(`exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le` in the
namespace `TauCeti`).
This file moves that parametrix to the Sobolev scale and feeds it into Balakrishnan's formula.

**The parametrix on the Sobolev scale.** Since `(P - z) (-r G(r)) = G(r) - r P G(r)` for
`r = z⁻¹`, the operators `-z⁻¹ G(z⁻¹)` are right parametrices of `P - z`. They gain `d` orders:
`r Bₙ,ᵢ(r)` is a weakly parametric symbol of order `-d`, since the truncated parametrices decay
in the parameter
(`TauCeti.WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix`).
So `-z⁻¹ G(z⁻¹)` extends to a bounded operator `H⁰(M) → H^d(M)`
(`TauCeti.chartSobolevResolventParametrix`), which on smooth functions is `-z⁻¹ G(z⁻¹)`
(`TauCeti.chartSobolevResolventParametrix_toChartSobolevSpace`) and is minus a chart quantization
of symbols of order `-d`
(`TauCeti.exists_chartSobolevInclusion_comp_chartSobolevResolventParametrix_eq_neg`). Followed
by the inclusion into `H^ρ(M)`, `ρ < d`, it depends continuously on `z`
(`TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevResolventParametrix`), by the
continuity of weakly parametric symbols in the parameter
(`TauCeti.WeakParameterSymbol.continuousOn_inclusion_eval`). On the Sobolev scale

`(P - z) G_z = 1 + V(z)`, `V(z) : H⁰(M) → H^{N - d}(M)` bounded uniformly in `z`

for the spectral parameters `z ≠ 0` with `z⁻¹` in every parameter set
(`TauCeti.exists_chartSobolevExtension_comp_chartSobolevResolventParametrix_sub_smul_eq_add`).

**Negative powers.** These spectral parameters contain the half-line `{-t | t > T}` for
`T = ∑ᵢ r₀ᵢ⁻¹`. For `0 < σ < 1`, `s ≥ 0` and `(s + 1) d < N`, the abstract
`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add` then
describes `A^{-σ}` as Balakrishnan's integral of these parametrices over `t > T`, plus a
combination of integer powers `A^{-(k + 1)}` replacing the missing part of the integral, modulo an
operator `L²(M, μ) → H^{s d}(M)`
(`TauCeti.exists_negPow_eq_integral_Ioi_chartSobolevResolventParametrix_add_sum_sub`).

## Main definitions

* `TauCeti.chartSobolevResolventParametrix`: the weakly parametric resolvent parametrix of
  `P - z` on the Sobolev scale, `H⁰(M) → H^d(M)`.

## Main results

* `TauCeti.chartSobolevResolventParametrix_toChartSobolevSpace`: on smooth functions it is
  `-z⁻¹ G(z⁻¹)`.
* `TauCeti.exists_chartSobolevInclusion_comp_chartSobolevResolventParametrix_eq_neg`: it is minus
  the chart quantization of weakly parametric symbols `bᵢ(z⁻¹)` of order `-d`.
* `TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevResolventParametrix`: it is
  continuous in `z` into `H^ρ(M)`, `ρ < d`.
* `TauCeti.exists_chartSobolevExtension_comp_chartSobolevResolventParametrix_sub_smul_eq_add`: it
  is a right parametrix of `P - z` on the Sobolev scale with remainders bounded uniformly in `z`.
* `TauCeti.exists_negPow_eq_integral_Ioi_chartSobolevResolventParametrix_add_sum_sub`:
  the negative powers `A^{-σ}`, `0 < σ < 1`, from these parametrices.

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
  {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ)

open scoped Classical in
/-- **The weakly parametric resolvent parametrix on the Sobolev scale.** For a spectral parameter
`z` whose reciprocal `r = z⁻¹` lies in every parameter set `Rᵢ`, the continuous extension
`H⁰(M) → H^d(M)` of the operator `-r G(r)` on smooth functions, where `G(r)` is the patched
weakly parametric parametrix of `1 - r P`
(`TauCeti.patchedRightNormalizedResolventParametrix`) built from the parameter-elliptic symbols
`pᵢ` of order `d`; and `0` for the other `z`. Since `(P - z) (-r G(r)) = G(r) - r P G(r)`, it is
a right parametrix of `P - z` when `G(r)` is one of `1 - r P`
(`TauCeti.exists_chartSobolevExtension_comp_chartSobolevResolventParametrix_sub_smul_eq_add`). On
smooth functions it is `-r G(r)`
(`TauCeti.chartSobolevResolventParametrix_toChartSobolevSpace`). -/
def chartSobolevResolventParametrix (z : ℂ) :
    chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ d :=
  if hz : ∀ i, z⁻¹ ∈ R i then
    chartSobolevExtension he φ he φ
      ((-z⁻¹) • patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N z⁻¹ hz) 0 d
  else 0

/-- For a spectral parameter `z` whose reciprocal lies outside one of the parameter sets, the
resolvent parametrix on the Sobolev scale is `0`. -/
theorem chartSobolevResolventParametrix_of_exists_notMem {z : ℂ} (hz : ∃ i, z⁻¹ ∉ R i) :
    chartSobolevResolventParametrix he φ ψ₁ θ hp N z = 0 := by
  rw [chartSobolevResolventParametrix, dite_eq_right (not_forall.2 hz)]

/-- **The parametrix gains `d` orders.** The truncated parametrices decay in the parameter, so
`r ψ₁ᵢ Bₙ,ᵢ(r)` is a weakly parametric symbol `bᵢ` of frequency order `-d`; it vanishes at the
positions outside the support of `ψ₁ᵢ`. The chart quantizations of the symbols `bᵢ(z⁻¹)`,
`H⁰(M) → H^d(M)`, are `z⁻¹ G(z⁻¹)` on smooth functions. -/
private theorem exists_chartSobolevQuantization_eq
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) :
    ∃ b : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d (0 + 0 - d),
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ r, (b i).coefficient (x, ξ) r = 0) ∧
      ∀ (z : ℂ) (hz : ∀ i, z⁻¹ ∈ R i) (hb : ∀ i, ((b i).eval z⁻¹).HasCompactSpatialSupport) u,
        chartSobolevQuantization he φ θ φ (fun i ↦ (b i).eval z⁻¹) hb 0
            (toChartSobolevSpace he φ 0 u) =
          toChartSobolevSpace he φ (0 - (0 + 0 - d))
            (z⁻¹ • patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N z⁻¹ hz u) := by
  choose b hb using fun i ↦ WeakParameterSymbol.hasParameterDecay_iff.1
    ((WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix (hp i) N).comp_right
      (WeakParameterSymbol.ofSymbol (R := R i) (d := d) (Symbol.ofSpatial
        (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))))
  refine ⟨b, fun i x hx ξ r ↦ ?_, fun z hz hbc u ↦ ?_⟩
  · rw [hb]
    by_cases hr : r ∈ R i
    · simp [hr, image_eq_zero_of_notMem_tsupport hx]
    · rw [WeakParameterSymbol.coefficient_of_notMem _ _ _ hr, smul_zero]
  rw [chartSobolevQuantization_toChartSobolevSpace he θ φ hφ,
    patchedRightNormalizedResolventParametrix_apply, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← map_smul]
  refine congrArg _ (ContMDiffMap.ext fun y ↦ ?_)
  -- The symbol `bᵢ(z⁻¹)` is `z⁻¹` times the symbol `ψ₁ᵢ Bₙ,ᵢ(z⁻¹)` of the parametrix.
  have hcoef : ((b i).eval z⁻¹).coefficient =
      z⁻¹ • (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
        (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
          (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol
            (hz i)).coefficient :=
    funext fun q ↦ by
      rw [WeakParameterSymbol.coefficient_eval, hb, Pi.smul_apply,
        WeakParameterSymbol.coefficient_toSymbol]
  rw [ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff,
    hcoef, quantizeSchwartzValue_smul_left, smul_eq_mul]

/-- **The resolvent parametrix on smooth functions.** For a spectral parameter `z` whose reciprocal
`r = z⁻¹` lies in every parameter set, the resolvent parametrix on the Sobolev scale sends a smooth
function `u` to `-r G(r) u`, where `G(r)` is the patched parametrix of `1 - r P`. -/
@[simp]
theorem chartSobolevResolventParametrix_toChartSobolevSpace
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {z : ℂ} (hz : ∀ i, z⁻¹ ∈ R i)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevResolventParametrix he φ ψ₁ θ hp N z (toChartSobolevSpace he φ 0 u) =
      toChartSobolevSpace he φ d
        ((-z⁻¹) • patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N z⁻¹ hz u) := by
  obtain ⟨b, hbK, hb⟩ := exists_chartSobolevQuantization_eq he φ ψ₁ θ hp N hφ
  have hbc (i : ι) : ((b i).eval z⁻¹).HasCompactSpatialSupport :=
    (b i).hasCompactSpatialSupport_eval (ψ₁ i).hasCompactSupport.isCompact (hbK i) _
  -- The operator `-r G(r)` satisfies the a priori estimate `H⁰(M) → H^d(M)` of the chart
  -- quantization of the symbols `bᵢ(z⁻¹)` of order `-d`.
  have hest : ∃ C, ∀ v, ‖chartReading he φ d
      (((-z⁻¹) • patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N z⁻¹ hz) v)‖ ≤
        C * ‖chartReading he φ 0 v‖ := by
    refine ⟨‖chartSobolevQuantization he φ θ φ (fun i ↦ (b i).eval z⁻¹) hbc 0‖, fun v ↦ ?_⟩
    have h := (chartSobolevQuantization he φ θ φ _ hbc 0).le_opNorm (toChartSobolevSpace he φ 0 v)
    rw [hb z hz hbc v, LinearMap.norm_toRangeClosure, LinearMap.norm_toRangeClosure] at h
    have hd : ‖chartReading he φ d
        (z⁻¹ • patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N z⁻¹ hz v)‖ =
        ‖chartReading he φ (0 - (0 + 0 - d))
          (z⁻¹ • patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N z⁻¹ hz v)‖ := by
      rw [show (0 : ℝ) - (0 + 0 - d) = d by ring]
    rw [LinearMap.smul_apply, neg_smul, map_neg, norm_neg, hd]
    exact h
  rw [chartSobolevResolventParametrix, dite_eq_left hz]
  exact LinearMap.rangeClosureExtension_toRangeClosure hest u

/-- **The resolvent parametrix is a chart quantization of symbols of order `-d`.** There are
weakly parametric symbols `bᵢ` of frequency order `-d`, vanishing at the positions outside the
support of `ψ₁ᵢ`, such that for every spectral parameter `z` whose reciprocal lies in every
parameter set, the resolvent parametrix on the Sobolev scale is minus the chart quantization
`H⁰(M) → H^d(M)` of the symbols `bᵢ(z⁻¹)`. The inclusion on the left only identifies the Sobolev
orders `d` and `0 - (0 + 0 - d)`. -/
theorem exists_chartSobolevInclusion_comp_chartSobolevResolventParametrix_eq_neg
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) :
    ∃ b : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d (0 + 0 - d),
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ r, (b i).coefficient (x, ξ) r = 0) ∧
      ∀ (z : ℂ) (_ : ∀ i, z⁻¹ ∈ R i) (hb : ∀ i, ((b i).eval z⁻¹).HasCompactSpatialSupport),
        chartSobolevInclusion he φ (by linarith : (0 : ℝ) - (0 + 0 - d) ≤ d) ∘L
            chartSobolevResolventParametrix he φ ψ₁ θ hp N z =
          -chartSobolevQuantization he φ θ φ (fun i ↦ (b i).eval z⁻¹) hb 0 := by
  obtain ⟨b, hbK, hb⟩ := exists_chartSobolevQuantization_eq he φ ψ₁ θ hp N hφ
  refine ⟨b, hbK, fun z hz hbc ↦ LinearMap.rangeClosure_ext _ fun u ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, neg_apply,
    chartSobolevResolventParametrix_toChartSobolevSpace he φ ψ₁ θ hp N hφ hz, hb z hz hbc u]
  simp only [LinearMap.rangeClosureMap_toRangeClosure, neg_smul, map_neg]

/-- **Continuity in the spectral parameter.** For `ρ < d`, the resolvent parametrix on the Sobolev
scale, followed by the inclusion `H^d(M) ⊆ H^ρ(M)`, depends continuously in operator norm on the
spectral parameters `z ≠ 0` whose reciprocals lie in every parameter set. -/
theorem continuousOn_chartSobolevInclusion_comp_chartSobolevResolventParametrix
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {ρ : ℝ} (hρ : ρ < d) :
    ContinuousOn (fun z ↦ chartSobolevInclusion he φ hρ.le ∘L
      chartSobolevResolventParametrix he φ ψ₁ θ hp N z) {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
  obtain ⟨b, hbK, hG⟩ :=
    exists_chartSobolevInclusion_comp_chartSobolevResolventParametrix_eq_neg he φ ψ₁ θ hp N hφ
  have hlt : 0 + 0 - d < -ρ := by linarith
  have hK (i : ι) : IsCompact (tsupport (ψ₁ i)) := (ψ₁ i).hasCompactSupport.isCompact
  -- The symbols `bᵢ(z⁻¹)`, viewed as symbols of order `-ρ`, vanish outside `tsupport ψ₁ᵢ`.
  have hTK (i : ι) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ (⟨_, hK i⟩ : Compacts _))
      (ξ : CoordinateSpace n) :
      (Symbol.inclusion hlt.le ((b i).eval z⁻¹)).coefficient (x, ξ) = 0 := by
    rw [Symbol.coefficient_inclusion, WeakParameterSymbol.coefficient_eval]
    exact hbK i x hx ξ _
  have hT (z : ℂ) (i : ι) : (Symbol.inclusion hlt.le ((b i).eval z⁻¹)).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, hK i, hTK i z⟩
  have hbc (z : ℂ) (i : ι) : ((b i).eval z⁻¹).HasCompactSpatialSupport :=
    (b i).hasCompactSpatialSupport_eval (hK i) (hbK i) _
  -- On the spectral parameters considered, the operator is minus the chart quantization of the
  -- `bᵢ(z⁻¹)` as symbols of order `-ρ`, followed by the inclusion `H^{0 - (-ρ)}(M) ⊆ H^ρ(M)`.
  have heq : EqOn (fun z ↦ chartSobolevInclusion he φ hρ.le ∘L
      chartSobolevResolventParametrix he φ ψ₁ θ hp N z)
      (fun z ↦ -(chartSobolevInclusion he φ (by linarith : ρ ≤ 0 - -ρ) ∘L
        chartSobolevQuantization he φ θ φ (fun i ↦ Symbol.inclusion hlt.le ((b i).eval z⁻¹))
          (hT z) 0)) {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
    intro z hz
    dsimp only
    rw [← chartSobolevInclusion_comp_chartSobolevQuantization he θ φ hφ hlt.le _ (hbc z) (hT z),
      ← ContinuousLinearMap.comp_assoc, chartSobolevInclusion_comp_chartSobolevInclusion,
      ← ContinuousLinearMap.comp_neg, ← hG z hz.2 (hbc z), ← ContinuousLinearMap.comp_assoc,
      chartSobolevInclusion_comp_chartSobolevInclusion]
  refine ContinuousOn.congr (continuousOn_const.clm_comp
    (continuousOn_chartSobolevQuantization he φ θ φ hT fun i ↦ ?_)).neg heq
  -- Each `bᵢ(z⁻¹)` is continuous in `z`, by the continuity of `bᵢ` in the parameter.
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous fun z : {z : ℂ | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} ↦
      Symbol.inclusion hlt.le ((b i).eval (z : ℂ)⁻¹) :=
    ((b i).continuousOn_inclusion_eval hlt).comp_continuous
      (continuous_subtypeVal.inv₀ fun z ↦ z.property.1) fun z ↦ z.property.2 i
  exact Symbol.continuous_quantizeSobolev hcont (fun z ↦ hTK i z) 0

end Parametrix

/-! ### The parametrix identity on the Sobolev scale -/

section Identity

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- **The weakly parametric resolvent parametrix on the Sobolev scale of a compact manifold.** Let
`P` be a classical pseudodifferential operator of order `d ≥ 0` whose principal symbol is positive
at every nonzero covector, `φᵢ` cutoffs in charts `eᵢ` whose readings on `M` add up to `1`, and
`ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in the same charts with `ψᵢ = 1` near the support of `φᵢ`, `ψ₁ᵢ = 1`
near that of `ψᵢ` and `θᵢ = 1` on that of `ψ₁ᵢ`. Let `R` be an open set of reciprocal parameters
in a sector `Re r ≤ c ‖r‖` with `c < 1`, and `N ≥ d` with `N ≠ 0`.

Then there are radii `r₀ᵢ > 0` and symbols `pᵢ` of order `d`, equal near the support of `ψᵢ` to the
symbol of the chart compression of `P` by `θᵢ` and parameter-elliptic on the parameters `r ∈ R`
with `‖r‖ < r₀ᵢ`, such that the resolvent parametrices `G_z : H⁰(M) → H^d(M)` they define
(`TauCeti.chartSobolevResolventParametrix`) are right parametrices of `P - z`:

`(P - z) G_z = 1 + V(z)`

with remainders `V(z) : H⁰(M) → H^{N - d}(M)` bounded uniformly in the spectral parameters `z ≠ 0`
with `z⁻¹ ∈ R` and `‖z⁻¹‖ < r₀ᵢ` for all `i`. -/
theorem exists_chartSobolevExtension_comp_chartSobolevResolventParametrix_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hsymb : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) (hd : 0 ≤ d) {N : ℕ}
    (hN : N ≠ 0) (hdN : d ≤ N) :
    ∃ (r₀ : ι → ℝ) (_ : ∀ i, 0 < r₀ i) (p : ι → Symbol n ℂ ℂ d)
      (hp : ∀ i, (p i).IsParameterElliptic
        (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)),
      (∀ i, ∃ a : ClassicalSymbol n ℂ ℂ d,
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = (e i).complexChartCompression (he i)
            (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
          (p i).coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      ∃ (V : ℂ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ (N - d)) (C : ℝ),
        ∀ z : ℂ, z ≠ 0 →
          (∀ i, z⁻¹ ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)) →
          chartSobolevExtension he φ he φ P d 0 ∘L
              chartSobolevResolventParametrix he φ ψ₁ θ hp N z -
            z • (chartSobolevInclusion he φ hd ∘L
              chartSobolevResolventParametrix he φ ψ₁ θ hp N z) =
          1 + chartSobolevInclusion he φ (sub_nonneg.2 hdN) ∘L V z ∧ ‖V z‖ ≤ C := by
  obtain ⟨r₀, hr₀, p, hp, hpa, hest⟩ :=
    exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le hP hsymb
      he hφ hφψ hψψ₁ hψ₁θ hc hR hN
  refine ⟨r₀, hr₀, p, hp, hpa, ?_⟩
  obtain ⟨C, hC⟩ := hest 0
  -- The remainder `E(r) = G(r) - r P G(r) - 1` of the parametrix of `1 - r P` on smooth functions,
  -- and its extension `H⁰(M) → H^{N - d}(M)`.
  set Rᵢ : ι → Opens ℂ := fun i ↦ R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩
  classical
  set E : ℂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun r ↦
    if hr : ∀ i, r ∈ Rᵢ i then patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr -
      r • (P ∘ₗ patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r hr) - LinearMap.id
    else 0 with hE
  have hEest (r : ℂ) (hr : ∀ i, r ∈ Rᵢ i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ‖chartReading he φ (N - d) (E r u)‖ ≤ max C 0 * ‖chartReading he φ 0 u‖ := by
    have h := hC r hr u
    rw [zero_add] at h
    simp only [hE, dite_eq_left hr, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨fun z ↦ chartSobolevExtension he φ he φ (E z⁻¹) 0 (N - d), max C 0,
    fun z hz0 hz ↦ ⟨?_, ?_⟩⟩
  · -- On smooth functions, with `r = z⁻¹` and `g = -r G(r) u`, this is
    -- `P g - z g = G(r) u - r P G(r) u = u + E(r) u`.
    refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
      one_apply_eq_self]
    rw [chartSobolevResolventParametrix_toChartSobolevSpace he φ ψ₁ θ hp N hφ hz,
      chartSobolevExtension_toChartSobolevSpace_of_mem hP hφ (by linarith),
      LinearMap.rangeClosureExtension_toRangeClosure ⟨_, hEest z⁻¹ hz⟩]
    have hz' : ∀ i, z⁻¹ ∈ Rᵢ i := hz
    have key : P ((-z⁻¹) • patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N z⁻¹ hz u) -
        z • ((-z⁻¹) • patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N z⁻¹ hz u) =
        u + E z⁻¹ u := by
      simp only [hE, dite_eq_left hz', LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.id_apply, map_smul, smul_smul, mul_neg,
        mul_inv_cancel₀ hz0]
      module
    simp only [LinearMap.rangeClosureMap_toRangeClosure]
    rw [← map_add, ← key, map_sub]
    exact congrArg _ (map_smul _ z _).symm
  · -- The extensions of the `E(r)` satisfy one a priori estimate.
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun x ↦ ?_
    exact LinearMap.norm_rangeClosureExtension_apply_le (hEest z⁻¹ hz) x

end Identity

/-! ### Negative powers -/

section NegativePower

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (hd : 0 ≤ d)

/-- **Negative powers of a positive elliptic operator from the weakly parametric parametrix.** Let
`P` be a classical pseudodifferential operator of order `d ≥ 0` on a compact manifold whose
principal symbol is positive at every nonzero covector, `μ` a finite measure with a smooth positive
density, and suppose that the realization `A` of `P` in `L²(M, μ)` with domain `H^d(M)` is
self-adjoint, strictly positive and has compact resolvent. Let the charts and cutoffs be as in
`TauCeti.exists_chartSobolevExtension_comp_chartSobolevResolventParametrix_sub_smul_eq_add`, and
`R` an open set of reciprocal parameters in a sector `Re r ≤ c ‖r‖`, `c < 1`, containing the open
negative real axis. Let `0 < σ < 1`, `s ≥ 0` real, `K ≥ s` natural and `N` with `(s + 1) d < N`.

Then there are radii `r₀ᵢ > 0`, symbols `pᵢ` of order `d` agreeing near the supports of the `ψᵢ`
with the chart symbols of `P` and parameter-elliptic on `R` near `0`, a threshold `T ≥ 0` and a
bounded operator `S : L²(M, μ) → H^{s d}(M)` such that, with `G_z` the resolvent parametrices on
the Sobolev scale (`TauCeti.chartSobolevResolventParametrix`) read in `L²(M, μ)`,

`A^{-σ} = (sin (π σ) / π) (∫_{t > T} t ^ (-σ) G_{-t} dt + ∑_{k < K} c_k A^{-(k + 1)}) - S`,

`c_k = (-1) ^ k T ^ (k + 1 - σ) / (k + 1 - σ)`. -/
theorem exists_negPow_eq_integral_Ioi_chartSobolevResolventParametrix_add_sum_sub
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hsymb : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hd))
    (h : (chartSobolevRealization hμ he φ hφ P hd).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hd).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hd u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hd).ker = ⊥)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖)
    (hRneg : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (s : ℝ≥0) {K : ℕ} (hsK : s ≤ K) {N : ℕ}
    (hN : (s + 1) * d < N) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ (r₀ : ι → ℝ) (_ : ∀ i, 0 < r₀ i) (p : ι → Symbol n ℂ ℂ d)
      (hp : ∀ i, (p i).IsParameterElliptic
        (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)),
      (∀ i, ∃ a : ClassicalSymbol n ℂ ℂ d,
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = (e i).complexChartCompression (he i)
            (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
          (p i).coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      ∃ T : ℝ, 0 ≤ T ∧ ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * d),
        (chartSobolevRealization hμ he φ hφ P hd).negPow hA h σ =
          (Real.sin (Real.pi * σ) / Real.pi) • ((∫ t in Ioi T, t ^ (-(σ : ℝ)) •
            (chartSobolevToLp μ he φ hμ hφ hd ∘L
              chartSobolevResolventParametrix he φ ψ₁ θ hp N (-t) ∘L
                ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) +
            ∑ k ∈ Finset.range K, ((-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
              (chartSobolevRealization hμ he φ hφ P hd).negPow hA h (k + 1)) -
          chartSobolevToLp μ he φ hμ hφ (mul_nonneg s.coe_nonneg hd) ∘L S := by
  have hPe : IsClassicalElliptic d P :=
    isClassicalElliptic_iff.2 fun x ↦ isClassicalEllipticAt_iff.2 fun ξ hξ ↦ (hsymb x ξ hξ).ne'
  have hsd : d ≤ (s + 1) * d := le_mul_of_one_le_left hd (by linarith [s.coe_nonneg])
  have hdN : d ≤ N := (hsd.trans_lt hN).le
  have hN0 : N ≠ 0 := (Nat.cast_pos.1 (hd.trans_lt (hsd.trans_lt hN))).ne'
  obtain ⟨r₀, hr₀, p, hp, hpa, V, C, hV⟩ :=
    exists_chartSobolevExtension_comp_chartSobolevResolventParametrix_sub_smul_eq_add he φ ψ₁ θ hP
      hsymb hφ hφψ hψψ₁ hψ₁θ hc hR hd hN0 hdN
  refine ⟨r₀, hr₀, p, hp, hpa, ?_⟩
  -- Beyond `T = ∑ᵢ r₀ᵢ⁻¹` the spectral parameters `-t` have reciprocals `-t⁻¹` in every
  -- parameter set.
  set T : ℝ := ∑ i, (r₀ i)⁻¹
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ (inv_pos.2 (hr₀ i)).le
  set Λ : Set ℂ := {z | z ≠ 0 ∧
    ∀ i, z⁻¹ ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)}
  have hΛ (t : ℝ) (ht : T < t) : -(t : ℂ) ∈ Λ := by
    have ht0 : 0 < t := hT.trans_lt ht
    refine ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 ht0.ne'), fun i ↦ ?_⟩
    rw [← SetLike.mem_coe, Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Opens.coe_mk]
    refine ⟨?_, ?_⟩
    · rw [← Complex.ofReal_neg, ← Complex.ofReal_inv]
      exact hRneg _ (inv_neg_iff.2 (neg_neg_iff_pos.2 ht0))
    · simp only [Metric.mem_ball, dist_zero_right, inv_neg, norm_neg, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg ht0.le]
      refine (inv_lt_comm₀ ht0 (hr₀ i)).2 (lt_of_le_of_lt ?_ ht)
      exact Finset.single_le_sum (fun j _ ↦ (inv_pos.2 (hr₀ j)).le) (Finset.mem_univ i)
  obtain ⟨S, hS⟩ := hPe.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add hA h hpos hP
    hker s hsK hσ hσ1 hT le_rfl (sub_nonneg.2 hdN) (by linarith : d - 1 ≤ d)
    (by linarith : d - 1 ≤ d) (by nlinarith) hΛ
    (G := chartSobolevResolventParametrix he φ ψ₁ θ hp N) (V := V)
    (fun z hz ↦ (hV z hz.1 hz.2).1) (C := C) (fun z hz ↦ (hV z hz.1 hz.2).2)
    (continuousOn_chartSobolevInclusion_comp_chartSobolevResolventParametrix he φ ψ₁ θ hp N hφ
      (by linarith : d - 1 < d))
  exact ⟨T, hT, S, hS⟩

end NegativePower

end TauCeti
