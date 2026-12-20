/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.ApproximateResolvent
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.Expansion
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Positivity
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.NegativePower
import TauCeti.Topology.VectorBundle.Riemannian.Induced

/-!
# Negative powers of a positive elliptic operator on a bundle from the weakly parametric parametrix

Let `E` be a smooth complex vector bundle over a compact manifold `M` modelled on `ℝⁿ`, and let
`P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `d ≥ 0` whose principal
symbol `σ_d(P)(x, ξ)` is symmetric and positive definite for the fibre metric at every nonzero
covector. Seeley's construction of the powers of the realization `A` of `P` in `L²(E, μ)`
integrates parametrices of its resolvent. For an operator of arbitrary order they come from the
weakly parametric calculus of Grubb and Seeley: the patched right parametrix `G(r)` of `1 - r P`
(`TauCeti.sectionPatchedRightNormalizedResolventParametrix`), built from the truncated parametrices
`Bₙ,ᵢ(r)` of `1 - r pᵢ` in finitely many charts and frames of `E`, inverts `1 - r P` up to a
remainder gaining `N - d` orders, uniformly in the reciprocal spectral parameters `r = 1 / z` of a
sector with `‖r‖ < r₀`
(`exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le` in
the namespace `TauCeti`). This file moves that parametrix to the Sobolev scale of `E` and feeds it
into Balakrishnan's formula. It is the bundle form of
`TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.NegativePower`,
for operators on functions, and follows it.

The Sobolev spaces `H^s(M; E)` are read through chart and frame data whose cutoffs add up to `1`
(`TauCeti.sectionChartSobolevSpace`), independent of the charts and frames of the parametrix.

**The parametrix on the Sobolev scale.** Since `(P - z) (-r G(r)) = G(r) - r P G(r)` for
`r = z⁻¹`, the operators `-z⁻¹ G(z⁻¹)` are right parametrices of `P - z`. They gain `d` orders:
`r Bₙ,ᵢ(r)` is a weakly parametric symbol of order `-d`, since the truncated parametrices decay
in the parameter
(`TauCeti.WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix`).
So `-z⁻¹ G(z⁻¹)` extends to a bounded operator `H⁰(M; E) → H^d(M; E)`
(`TauCeti.sectionChartSobolevResolventParametrix`), which on smooth sections is `-z⁻¹ G(z⁻¹)`
(`TauCeti.sectionChartSobolevResolventParametrix_toSectionChartSobolevSpace`). Followed by the
inclusion into `H^ρ(M; E)`, `ρ < d`, it depends continuously on `z`
(`TauCeti.continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevResolventParametrix`):
on smooth sections the difference of two parametrices is a sum over the charts of the sections
`tᵢ⁻¹ ((θᵢ · Op(bᵢ(z⁻¹) - bᵢ(z₀⁻¹)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))) ∘ eᵢ)`, bounded by the operator norms
`H⁰(ℝⁿ) → H^ρ(ℝⁿ)` of the differences of the chart quantizations
(`TauCeti.exists_norm_sectionChartReading_chartCutoffSection_quantizeSchwartzValue_le`), which
tend to `0` by the continuity of weakly parametric symbols in the parameter
(`TauCeti.WeakParameterSymbol.continuousOn_inclusion_eval`). On the Sobolev scale

`(P - z) G_z = 1 + V(z)`, `V(z) : H⁰(M; E) → H^{N - d}(M; E)` bounded uniformly in `z`

for the spectral parameters `z ≠ 0` with `z⁻¹` in every parameter set
(`exists_sectionChartSobolevExtension_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add`).

**Negative powers.** These spectral parameters contain the half-line `{-t | t > T}` for
`T = ∑ᵢ r₀ᵢ⁻¹`. For `0 < σ < 1`, `s ≥ 0` and `(s + 1) d < N`, the abstract
`TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add`
then describes `A^{-σ}` as Balakrishnan's integral of these parametrices over `t > T`, plus a
combination of integer powers `A^{-(k + 1)}` replacing the missing part of the integral, modulo an
operator `L²(E, μ) → H^{s d}(M; E)`
(`TauCeti.exists_negPow_eq_integral_Ioi_sectionChartSobolevResolventParametrix_add_sum_sub`).
Here the fibres carry Hermitian inner products, and the symmetry and positivity of the principal
symbol are read in them; the parametrix only uses their real parts
(`InnerProductSpace.rclikeToReal`).

**The parametrix of an expansion, over the whole negative real axis.** The patched parametrix of the
expansions `1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)` of the chart symbols of `P`
(`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`), in which only the leading
terms `pᵢ` have to be parameter-elliptic, is a right parametrix of `1 - r P` on all of the
parameter sets, with no bound on `r`. The same construction moves it to the Sobolev scale
(`TauCeti.sectionChartSobolevExpansionParametrix`), where it is a right parametrix of
`P - z` gaining `min N K` orders for all the spectral parameters `z ≠ 0` with `z⁻¹` in every
parameter set
(`exists_sectionChartSobolevExtension_comp_sectionChartSobolevExpansionParametrix_sub_smul_eq_add`).
Read in a Sobolev space `H^{-m'}(M; E)` with `m' ≥ max 0 (-d)`, it is `-z⁻¹` times the chart
quantization between the bundles (`TauCeti.sectionChartSobolevQuantization`) of the symbols
`ψ₁ᵢ Bₙ,ᵢ(z⁻¹)` of the patched parametrix
(`sectionChartSobolevInclusion_comp_sectionChartSobolevExpansionParametrix_eq_neg_inv_smul`).
For `0 < m'` and `pᵢ`, `bᵢₗ` homogeneous above a radius, this is the form of the integrand whose
Balakrishnan integral is computed by
`TauCeti.exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub`.
When the parameter sets contain the open negative real axis, so do these spectral parameters, and
for `s d < min N K` the abstract
`TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add` describes
`A^{-σ}` as Balakrishnan's integral of these parametrices over the whole half-line `t > 0`, with no
integer powers of `A`, modulo an operator `L²(E, μ) → H^{s d}(M; E)`
(`TauCeti.exists_negPow_eq_integral_sectionChartSobolevExpansionParametrix_sub`).

## Main definitions

* `TauCeti.sectionChartSobolevResolventParametrix`: the weakly parametric resolvent parametrix of
  `P - z` on the Sobolev scale, `H⁰(M; E) → H^d(M; E)`.
* `TauCeti.sectionChartSobolevExpansionParametrix`: the resolvent parametrix of the
  expansions on the Sobolev scale, `H⁰(M; E) → H^d(M; E)`.

## Main results

* `TauCeti.sectionChartSobolevResolventParametrix_toSectionChartSobolevSpace`: on smooth sections
  it is `-z⁻¹ G(z⁻¹)`.
* `TauCeti.continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevResolventParametrix`:
  it is continuous in `z` into `H^ρ(M; E)`, `ρ < d`.
* `exists_sectionChartSobolevExtension_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add`:
  it is a right parametrix of `P - z` on the Sobolev scale with remainders bounded uniformly
  in `z`.
* `TauCeti.exists_negPow_eq_integral_Ioi_sectionChartSobolevResolventParametrix_add_sum_sub`: the
  negative powers `A^{-σ}`, `0 < σ < 1`, from these parametrices.
* `TauCeti.sectionChartSobolevExpansionParametrix_toSectionChartSobolevSpace`,
  `TauCeti.continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevExpansionParametrix`
  and
  `exists_sectionChartSobolevExtension_comp_sectionChartSobolevExpansionParametrix_sub_smul_eq_add`:
  the same for the parametrix of the expansions, now for all `z ≠ 0` with `z⁻¹` in every parameter
  set.
* `sectionChartSobolevInclusion_comp_sectionChartSobolevExpansionParametrix_eq_neg_inv_smul`:
  read in `H^{-m'}(M; E)`, `m' ≥ max 0 (-d)`, the parametrix of the expansions is `-z⁻¹` times
  the chart quantization of the symbols `ψ₁ᵢ Bₙ,ᵢ(z⁻¹)`.
* `TauCeti.exists_negPow_eq_integral_sectionChartSobolevExpansionParametrix_sub`: the
  negative powers `A^{-σ}`, `0 < σ < 1`, as Balakrishnan's integral of these parametrices over the
  whole half-line.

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

open Bundle Set Filter TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology Distributions SchwartzMap NNReal InnerProductSpace

namespace TauCeti

/-! ### The parametrix on the Sobolev scale -/

section Real

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {d : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)) (s₀ : κ → Trivialization V (π V E))
  [∀ j, MemTrivializationAtlas (s₀ j)] (ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet) (b₀ : Module.Basis ν ℂ V)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet)

section Parametrix

variable (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
  {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i)) (N : ℕ)

open scoped Classical in
/-- **The weakly parametric resolvent parametrix on the Sobolev scale of a bundle.** For a spectral
parameter `z` whose reciprocal `r = z⁻¹` lies in every parameter set `Rᵢ`, the continuous
extension `H⁰(M; E) → H^d(M; E)` of the operator `-r G(r)` on smooth sections, where `G(r)` is the
patched weakly parametric parametrix of `1 - r P`
(`TauCeti.sectionPatchedRightNormalizedResolventParametrix`) built from the parameter-elliptic
symbols `pᵢ` of order `d`; and `0` for the other `z`. Since `(P - z) (-r G(r)) = G(r) - r P G(r)`,
it is a right parametrix of `P - z` when `G(r)` is one of `1 - r P`
(`exists_sectionChartSobolevExtension_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add`).
On smooth sections it is `-r G(r)`
(`TauCeti.sectionChartSobolevResolventParametrix_toSectionChartSobolevSpace`). -/
def sectionChartSobolevResolventParametrix (z : ℂ) :
    sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 →L[ℂ]
      sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ d :=
  if hz : ∀ i, z⁻¹ ∈ R i then
    sectionChartSobolevExtension hc Φ s₀ ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀
      ((-z⁻¹) • sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N z⁻¹ hz) 0 d
  else 0

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- For a spectral parameter `z` whose reciprocal lies outside one of the parameter sets, the
resolvent parametrix on the Sobolev scale is `0`. -/
theorem sectionChartSobolevResolventParametrix_of_exists_notMem {z : ℂ} (hz : ∃ i, z⁻¹ ∉ R i) :
    sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N z = 0 := by
  rw [sectionChartSobolevResolventParametrix, dite_eq_right (not_forall.2 hz)]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Patched parametrices decaying in the parameter as sums of chart sections of symbols of order
`-d`.** Let `L(r)`, for `r` in every parameter set, send a smooth section `u` to the sum over the
charts of the sections `tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of the Schwartz functions
`wᵢ = Op(ψ₁ᵢ Cᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`, for weakly parametric symbols `Cᵢ` decaying in the
parameter. Then `r ψ₁ᵢ Cᵢ(r)` is a weakly parametric symbol `bᵢ` of frequency order `-d`, vanishing
at the positions outside the support of `ψ₁ᵢ`, and `r L(r) u` is the sum of the chart sections of
the Schwartz functions `Op(bᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`. -/
private theorem exists_smul_eq_sum_of_hasParameterDecay
    {C : ∀ i, WeakParameterSymbol n (R i) V V d 0} (hC : ∀ i, (C i).HasParameterDecay)
    (L : ∀ r : ℂ, (∀ i, r ∈ R i) →
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hL : ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ w : ι → 𝓢(CoordinateSpace n, V),
        (∀ i, ⇑(w i) = quantizeSchwartzValue (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (C i)).toSymbol (hr i)).coefficient ((e i).sectionCutoffPushforwardSchwartz (he i)
              (t i) (φ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
        L r hr u = ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i)) :
    ∃ b : ∀ i, WeakParameterSymbol n (R i) V V d (0 + 0 - d),
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ r, (b i).coefficient (x, ξ) r = 0) ∧
      ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ∃ w : ι → 𝓢(CoordinateSpace n, V),
          (∀ i, ⇑(w i) = quantizeSchwartzValue ((b i).eval r).coefficient
            ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
              (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
          r • L r hr u = ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) := by
  choose b hbK hbq using fun i ↦ ((hC i).comp_right (WeakParameterSymbol.ofSymbol (R := R i)
    (d := d) (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V)
      ((ψ₁ i).contDiff.smul contDiff_const)))).exists_quantizeSchwartzValue_eq_smul
    (K := tsupport (ψ₁ i)) fun r x hx ξ ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        (ψ₁ i).contDiff _ r.property hx ξ
  refine ⟨b, fun i x hx ξ r ↦ ?_, fun r hr u ↦ ?_⟩
  · by_cases hr : r ∈ R i
    · simpa using hbK i ⟨r, hr⟩ x hx ξ
    · exact (b i).coefficient_of_notMem _ r hr
  obtain ⟨w, hw, hG⟩ := hL r hr u
  refine ⟨fun i ↦ r • w i, fun i ↦ ?_, ?_⟩
  · funext y
    rw [smul_apply, hw i, (b i).eval_eq_toSymbol (hr i), hbq i ⟨r, hr i⟩, Pi.smul_apply]
  · rw [hG, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ((t i).chartCutoffSection_smul (he i) (hE i) _ r _).symm

variable {Φ ρ₀} in
/-- **The resolvent parametrix on smooth sections.** For a spectral parameter `z` whose reciprocal
`r = z⁻¹` lies in every parameter set, the resolvent parametrix on the Sobolev scale sends a smooth
section `u` to `-r G(r) u`, where `G(r)` is the patched parametrix of `1 - r P`. -/
@[simp]
theorem sectionChartSobolevResolventParametrix_toSectionChartSobolevSpace
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {z : ℂ} (hz : ∀ i, z⁻¹ ∈ R i)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N z
        (toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 u) =
      toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ d
        ((-z⁻¹) • sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N z⁻¹ hz u) := by
  obtain ⟨b, hbK, hb⟩ := exists_smul_eq_sum_of_hasParameterDecay he hE φ ψ₁ θ
    (fun i ↦ WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix (hp i) N) _
    (exists_sectionPatchedRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp N)
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_sum_chartCutoffSection_toSymbol_le
    (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ he hE φ θ b
    (fun i r x hx ξ ↦ by rw [WeakParameterSymbol.coefficient_toSymbol, hbK i x hx]) 0
  rw [sectionChartSobolevResolventParametrix, dite_eq_left hz]
  refine LinearMap.rangeClosureExtension_toRangeClosure ⟨C, fun v ↦ ?_⟩ u
  obtain ⟨w, hw, hG⟩ := hb z⁻¹ hz v
  have h := hC z⁻¹ hz v w fun i ↦ by rw [hw i, (b i).eval_eq_toSymbol (hz i)]
  rw [show (0 : ℝ) - (0 + 0 - d) = d by ring] at h
  rwa [LinearMap.smul_apply, neg_smul, map_neg, norm_neg, hG]

variable {Φ ρ₀} in
/-- **Differences of two parametrices.** Suppose that on smooth sections, the operators
`G z : H⁰(M; E) → H^d(M; E)` at the spectral parameters `z ∈ Λ`, followed by the inclusion into
`H^ρ(M; E)`, are minus the sums of the chart sections
`tᵢ⁻¹ ((θᵢ · Op(Tᵢ(z)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))) ∘ eᵢ)` for symbols `Tᵢ(z)` of order `-ρ`. Then the
operator norm of the difference of two of them is bounded by the operator norms
`H⁰(ℝⁿ) → H^ρ(ℝⁿ)` of the differences of the chart quantizations. -/
private theorem exists_norm_sectionChartSobolevInclusion_comp_sub_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {ρ : ℝ} (hρ : ρ ≤ d) {Λ : Set ℂ}
    {G : ℂ → sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 →L[ℂ]
      sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ d}
    {T : ℂ → ι → Symbol n V V (-ρ)} (hT : ∀ z i, (T z i).HasCompactSpatialSupport)
    (happ : ∀ z ∈ Λ, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ w : ι → 𝓢(CoordinateSpace n, V),
        (∀ i, ⇑(w i) = quantizeSchwartzValue (T z i).coefficient
          ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
            (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
        (sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ ∘L G z)
            (toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 u) =
          toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ ρ
            (-∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i))) :
    ∃ C : ι → ℝ, ∀ z ∈ Λ, ∀ z₀ ∈ Λ,
      ‖sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ ∘L G z -
        sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ ∘L G z₀‖ ≤
        ∑ i, C i * ‖(T z i).quantizeSobolev (hT z i) 0 - (T z₀ i).quantizeSobolev (hT z₀ i) 0‖ := by
  choose C hC0 hC using fun i ↦
    exists_norm_sectionChartReading_chartCutoffSection_quantizeSchwartzValue_le (hc := hc)
      (Φ := Φ) (s₀ := s₀) (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ (he i) (hE i) (φ i) (θ i)
      (m := -ρ) 0
  refine ⟨C, fun z hz z₀ hz₀ ↦ ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC0 i) (norm_nonneg _)) fun x ↦ ?_⟩
  refine (denseRange_toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0).induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) fun u ↦ ?_
  obtain ⟨w, hw, hwz⟩ := happ z hz u
  obtain ⟨w₀, hw₀, hwz₀⟩ := happ z₀ hz₀ u
  rw [sub_apply, hwz, hwz₀, ← map_sub, LinearMap.norm_toRangeClosure,
    LinearMap.norm_toRangeClosure, neg_sub_neg, ← neg_sub, map_neg, norm_neg,
    ← Finset.sum_sub_distrib, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  -- In each chart, `wᵢ - w₀ᵢ` is the quantization of `Tᵢ(z) - Tᵢ(z₀)`.
  have hdw : ⇑(w i - w₀ i) = quantizeSchwartzValue (T z i - T z₀ i).coefficient
      ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u) := by
    funext y
    rw [sub_apply, hw i, hw₀ i, Symbol.coefficient_sub,
      Symbol.quantizeSchwartzValue_coefficient_sub]
  rw [← (t i).chartCutoffSection_sub (he i) (hE i), ← Symbol.quantizeSobolev_sub (hT z i)
    (hT z₀ i) ((hT z i).sub (hT z₀ i))]
  have hd : ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ ρ
      ((t i).chartCutoffSection (he i) (hE i) (θ i) (w i - w₀ i))‖ =
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (0 - -ρ)
        ((t i).chartCutoffSection (he i) (hE i) (θ i) (w i - w₀ i))‖ := by
    rw [show (0 : ℝ) - -ρ = ρ by ring]
  exact hd ▸ hC i (T z i - T z₀ i) ((hT z i).sub (hT z₀ i)) u (w i - w₀ i) hdw

variable {Φ ρ₀} in
/-- **Continuity in the spectral parameter of parametrices decaying in the parameter.** Let
`G z : H⁰(M; E) → H^d(M; E)` be operators which, at the spectral parameters `z ≠ 0` whose
reciprocals lie in every parameter set, send each smooth section `u` to minus the sum over the
charts of the sections `tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of the Schwartz functions
`wᵢ = Op(bᵢ(z⁻¹)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`, for weakly parametric symbols `bᵢ` of frequency order `-d`
vanishing outside the support of `ψ₁ᵢ`. For `ρ < d`, followed by the inclusion
`H^d(M; E) ⊆ H^ρ(M; E)`, they depend continuously in operator norm on these `z`. -/
private theorem continuousOn_sectionChartSobolevInclusion_comp_of_eq_neg_sum
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {ρ : ℝ} (hρ : ρ < d)
    {G : ℂ → sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 →L[ℂ]
      sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ d}
    {b : ∀ i, WeakParameterSymbol n (R i) V V d (0 + 0 - d)}
    (hbK : ∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ r, (b i).coefficient (x, ξ) r = 0)
    (hG : ∀ z : ℂ, z ≠ 0 → ∀ (_ : ∀ i, z⁻¹ ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ w : ι → 𝓢(CoordinateSpace n, V),
        (∀ i, ⇑(w i) = quantizeSchwartzValue ((b i).eval z⁻¹).coefficient
          ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
            (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
        G z (toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 u) =
          toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ d
            (-∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i))) :
    ContinuousOn (fun z ↦ sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ.le ∘L G z)
      {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
  have hlt : 0 + 0 - d < -ρ := by linarith
  have hK (i : ι) : IsCompact (tsupport (ψ₁ i)) := (ψ₁ i).hasCompactSupport.isCompact
  set Λ : Set ℂ := {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i}
  -- The symbols `bᵢ(z⁻¹)`, viewed as symbols of order `-ρ`, vanish outside `tsupport ψ₁ᵢ`.
  set T : ℂ → ι → Symbol n V V (-ρ) := fun z i ↦ Symbol.inclusion hlt.le ((b i).eval z⁻¹)
  have hTK (z : ℂ) (i : ι) (x : CoordinateSpace n) (hx : x ∉ (⟨_, hK i⟩ : Compacts _))
      (ξ : CoordinateSpace n) : (T z i).coefficient (x, ξ) = 0 := by
    rw [Symbol.coefficient_inclusion, WeakParameterSymbol.coefficient_eval]
    exact hbK i x hx ξ _
  have hT (z : ℂ) (i : ι) : (T z i).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, hK i, hTK z i⟩
  -- Each chart quantization `Op(Tᵢ(z)) : H⁰(ℝⁿ) → H^ρ(ℝⁿ)` is continuous in `z ∈ Λ`.
  have hQ (i : ι) : ContinuousOn (fun z ↦ (T z i).quantizeSobolev (hT z i) 0) Λ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun z : Λ ↦ T z i :=
      ((b i).continuousOn_inclusion_eval hlt).comp_continuous
        (continuous_subtypeVal.inv₀ fun z ↦ z.property.1) fun z ↦ z.property.2 i
    exact Symbol.continuous_quantizeSobolev hcont (fun z ↦ hTK z i) 0
  -- On smooth sections, the operator at `z ∈ Λ` is minus the sum of the chart sections of the
  -- quantizations of the `Tᵢ(z)`.
  obtain ⟨C, hC⟩ := exists_norm_sectionChartSobolevInclusion_comp_sub_le hc s₀ hρ₀ b₀ he hE φ θ
    hΦ hρΦ hρ.le (Λ := Λ) (G := G) hT fun z hz u ↦ by
      obtain ⟨w, hw, hGu⟩ := hG z hz.1 hz.2 u
      refine ⟨w, fun i ↦ by rw [hw i, Symbol.coefficient_inclusion], ?_⟩
      rw [ContinuousLinearMap.comp_apply, hGu]
      simp
  refine fun z₀ hz₀ ↦ ContinuousLinearMap.tendsto_of_norm_sub_le
    (eventually_nhdsWithin_of_forall fun z hz ↦ hC z hz z₀ hz₀) ?_
  simpa using (continuousOn_finsetSum Finset.univ (fun i _ ↦ (continuousOn_const (c := C i)).mul
    ((hQ i).sub (continuousOn_const (c := (T z₀ i).quantizeSobolev (hT z₀ i) 0))).norm)
      z₀ hz₀).tendsto

variable {Φ ρ₀} in
/-- **Continuity in the spectral parameter.** For `ρ < d`, the resolvent parametrix on the Sobolev
scale, followed by the inclusion `H^d(M; E) ⊆ H^ρ(M; E)`, depends continuously in operator norm on
the spectral parameters `z ≠ 0` whose reciprocals lie in every parameter set. -/
theorem continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevResolventParametrix
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {ρ : ℝ} (hρ : ρ < d) :
    ContinuousOn (fun z ↦ sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ.le ∘L
      sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N z)
      {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
  obtain ⟨b, hbK, hb⟩ := exists_smul_eq_sum_of_hasParameterDecay he hE φ ψ₁ θ
    (fun i ↦ WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix (hp i) N) _
    (exists_sectionPatchedRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp N)
  refine continuousOn_sectionChartSobolevInclusion_comp_of_eq_neg_sum hc s₀ hρ₀ b₀ he hE φ ψ₁ θ
    hΦ hρΦ hρ hbK fun z _ hz u ↦ ?_
  obtain ⟨w, hw, hG⟩ := hb z⁻¹ hz u
  refine ⟨w, hw, ?_⟩
  rw [sectionChartSobolevResolventParametrix_toSectionChartSobolevSpace hc s₀ hρ₀ b₀ he hE φ ψ₁ θ
    hp N hΦ hρΦ hz, neg_smul, hG]

end Parametrix

/-! ### The parametrix of an expansion on the Sobolev scale -/

section Expansion

variable (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
  {p : ι → Symbol n V V d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
  (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ)

open scoped Classical in
/-- **The resolvent parametrix of an expansion on the Sobolev scale of a bundle.** For a spectral
parameter `z` whose reciprocal `r = z⁻¹` lies in every parameter set `Rᵢ`, the continuous
extension `H⁰(M; E) → H^d(M; E)` of the operator `-r G(r)` on smooth sections, where `G(r)` is the
patched parametrix of the expansions `1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)`
(`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`); and `0` for the other `z`.
Since `(P - z) (-r G(r)) = G(r) - r P G(r)`, it is a right parametrix of `P - z` for all these `z`
when the `pᵢ + bᵢ₀ + bᵢ₁ + ⋯` are expansions of the chart symbols of `P`
(`exists_sectionChartSobolevExtension_comp_sectionChartSobolevExpansionParametrix_sub_smul_eq_add`
in the namespace `TauCeti`). On smooth sections it is `-r G(r)`
(`TauCeti.sectionChartSobolevExpansionParametrix_toSectionChartSobolevSpace`). -/
def sectionChartSobolevExpansionParametrix (z : ℂ) :
    sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 →L[ℂ]
      sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ d :=
  if hz : ∀ i, z⁻¹ ∈ R i then
    sectionChartSobolevExtension hc Φ s₀ ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀
      ((-z⁻¹) • sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N z⁻¹
        hz) 0 d
  else 0

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- For a spectral parameter `z` whose reciprocal lies outside one of the parameter sets, the
resolvent parametrix of an expansion on the Sobolev scale is `0`. -/
theorem sectionChartSobolevExpansionParametrix_of_exists_notMem {z : ℂ}
    (hz : ∃ i, z⁻¹ ∉ R i) :
    sectionChartSobolevExpansionParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp b N z = 0 := by
  rw [sectionChartSobolevExpansionParametrix, dite_eq_right (not_forall.2 hz)]

variable {Φ ρ₀} in
/-- **The resolvent parametrix of an expansion on smooth sections.** For a spectral parameter `z`
whose reciprocal `r = z⁻¹` lies in every parameter set, the resolvent parametrix of an expansion on
the Sobolev scale sends a smooth section `u` to `-r G(r) u`, where `G(r)` is the patched parametrix
of the expansions. -/
@[simp]
theorem sectionChartSobolevExpansionParametrix_toSectionChartSobolevSpace
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {z : ℂ} (hz : ∀ i, z⁻¹ ∈ R i)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevExpansionParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp b N z
        (toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 u) =
      toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ d
        ((-z⁻¹) • sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N
          z⁻¹ hz u) := by
  obtain ⟨C, hC⟩ := exists_norm_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_le
    hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ he hE φ ψ₁ θ hp b N 0
  rw [zero_add] at hC
  rw [sectionChartSobolevExpansionParametrix, dite_eq_left hz]
  exact LinearMap.rangeClosureExtension_toRangeClosure
    ⟨C, fun v ↦ by simpa [LinearMap.smul_apply, neg_smul, norm_neg] using hC z⁻¹ hz v⟩ u

variable {Φ ρ₀} in
/-- **Continuity in the spectral parameter.** For `ρ < d`, the resolvent parametrix of an
expansion on the Sobolev scale, followed by the inclusion `H^d(M; E) ⊆ H^ρ(M; E)`, depends
continuously in operator norm on the spectral parameters `z ≠ 0` whose reciprocals lie in every
parameter set. -/
theorem continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevExpansionParametrix
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {ρ : ℝ} (hρ : ρ < d) :
    ContinuousOn (fun z ↦ sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ.le ∘L
      sectionChartSobolevExpansionParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp b N z)
      {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
  obtain ⟨B, hBK, hB⟩ := exists_smul_eq_sum_of_hasParameterDecay he hE φ ψ₁ θ
    (fun i ↦ WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N) _
    (exists_sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp b N)
  refine continuousOn_sectionChartSobolevInclusion_comp_of_eq_neg_sum hc s₀ hρ₀ b₀ he hE φ ψ₁ θ
    hΦ hρΦ hρ hBK fun z _ hz u ↦ ?_
  obtain ⟨w, hw, hG⟩ := hB z⁻¹ hz u
  refine ⟨w, hw, ?_⟩
  rw [sectionChartSobolevExpansionParametrix_toSectionChartSobolevSpace hc s₀ hρ₀ b₀ he hE
    φ ψ₁ θ hp b N hΦ hρΦ hz, neg_smul, hG]

variable {Φ ρ₀} in
/-- **The resolvent parametrix of an expansion as a chart quantization.** Let `ρ₁ᵢ` and `χ₁ᵢ` be
cutoffs on `M` supported in the base set of `tᵢ` and equal to `1` on `eᵢ⁻¹(supp φᵢ)` and on
`eᵢ⁻¹(supp θᵢ)` respectively. For a spectral parameter `z` whose reciprocal lies in every
parameter set and an order `m'` with `0 ≤ m'` and `-d ≤ m'`, the resolvent parametrix of an
expansion on the Sobolev scale, followed by the inclusion `H^d(M; E) ⊆ H^{-m'}(M; E)`, is `-z⁻¹`
times the chart quantization `H⁰(M; E) → H^{-m'}(M; E)` between the bundles
(`TauCeti.sectionChartSobolevQuantization`), in the charts `eᵢ` and frames `tᵢ` with the cutoffs
`φᵢ` on the input and `θᵢ` on the output, of the symbols `ψ₁ᵢ Bₙ,ᵢ(z⁻¹)` viewed with order `m'`.
Here `Bₙ,ᵢ` is the truncated parametrix of `1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)`. For `0 < m'` and `pᵢ`,
`bᵢₗ` homogeneous above a radius, the Balakrishnan integral of the parametrices in this form along
the negative real axis is computed by
`TauCeti.exists_classicalSymbol_forall_integral_comp_sectionChartSobolevQuantization_comp_eq_sub`.
-/
theorem sectionChartSobolevInclusion_comp_sectionChartSobolevExpansionParametrix_eq_neg_inv_smul
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    (ρ₁ χ₁ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t i).baseSet)
    (hχ₁ : ∀ i, tsupport (χ₁ i) ⊆ (t i).baseSet)
    (hρ₁φ : ∀ i, ∀ y ∈ tsupport (φ i), ρ₁ i ((e i).symm y) = 1)
    (hχ₁θ : ∀ i, ∀ y ∈ tsupport (θ i), χ₁ i ((e i).symm y) = 1) {m' : ℝ} (hm' : 0 ≤ m')
    (hdm' : -d ≤ m') {z : ℂ} (hz : ∀ i, z⁻¹ ∈ R i) :
    sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ (by linarith : (0 : ℝ) - m' ≤ d) ∘L
        sectionChartSobolevExpansionParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp b N z =
      (-z⁻¹) • sectionChartSobolevQuantization hc Φ s₀ ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀ he θ φ t ρ₁ hρ₁
        t χ₁ hχ₁
        (fun i ↦ Symbol.inclusion (by linarith : (0 + 0 : ℝ) ≤ m')
          (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
            (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V)
              ((ψ₁ i).contDiff.smul contDiff_const))).comp
                (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
                  N)).eval z⁻¹))
        (fun i ↦ (WeakParameterSymbol.hasCompactSpatialSupport_eval _
          (ψ₁ i).hasCompactSupport.isCompact (fun _ hx ξ r ↦
            WeakParameterSymbol.coefficient_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
              (ψ₁ i).contDiff _ hx ξ r) _).inclusion (by linarith)) 0 := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  -- On a smooth section both sides are sums over the charts of the same chart cut-off sections.
  obtain ⟨w, hw, hG⟩ := exists_sectionPatchedExpansionRightNormalizedResolventParametrix_eq_sum he
    hE φ ψ₁ θ hp b N z⁻¹ hz u
  rw [ContinuousLinearMap.comp_apply, smul_apply,
    sectionChartSobolevExpansionParametrix_toSectionChartSobolevSpace hc s₀ hρ₀ b₀ he hE φ ψ₁ θ
      hp b N hΦ hρΦ hz,
    sectionChartSobolevQuantization_toSectionChartSobolevSpace_eq_sum_chartCutoffSection hc s₀ hρ₀
      b₀ hc Φ s₀ ρ₀ hρ₀ b₀ he θ φ t ρ₁ hρ₁ t χ₁ hχ₁ hΦ hρΦ hE
      (fun i ↦ ((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) hρ₁φ hχ₁θ _ _ 0 u w
      fun i ↦ by rw [hw i, Symbol.coefficient_inclusion,
        WeakParameterSymbol.eval_eq_toSymbol _ (hz i)],
    hG]
  simp

end Expansion

/-! ### The parametrix identity on the Sobolev scale -/

omit [Fintype ι] in
variable {Φ ρ₀} in
/-- **Right parametrices of `1 - r P` give right parametrices of `P - z` on the Sobolev scale.**
Let `L(r)`, for `r` in every parameter set `Rᵢ`, be operators on smooth sections inverting `1 - r P`
up to remainders gaining `r'` orders, bounded uniformly in `r`, and let
`G z : H⁰(M; E) → H^d(M; E)` agree with `-z⁻¹ L(z⁻¹)` on smooth sections. Then `(P - z) G z` is
`1 + V(z)` with remainders `V(z) : H⁰(M; E) → H^{r'}(M; E)` bounded uniformly in the spectral
parameters `z ≠ 0` whose reciprocals lie in every `Rᵢ`. -/
private theorem exists_sectionChartSobolevExtension_comp_sub_smul_eq_add_of_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) (hd : 0 ≤ d) {r' : ℝ}
    (hr' : 0 ≤ r') {R : ι → Opens ℂ}
    (L : ∀ r : ℂ, (∀ i, r ∈ R i) →
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    {G : ℂ → sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 →L[ℂ]
      sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ d}
    (hG : ∀ (z : ℂ) (hz : ∀ i, z⁻¹ ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      G z (toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 u) =
        toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ d ((-z⁻¹) • L z⁻¹ hz u))
    {C : ℝ} (hL : ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ r' (L r hr u - r • P (L r hr u) - u)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ 0 u‖) :
    ∃ (V' : ℂ → sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 →L[ℂ]
        sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ r') (C' : ℝ),
      ∀ z : ℂ, z ≠ 0 → (∀ i, z⁻¹ ∈ R i) →
        sectionChartSobolevExtension hc Φ s₀ ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀ P d 0 ∘L G z -
            z • (sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hd ∘L G z) =
          1 + sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hr' ∘L V' z ∧ ‖V' z‖ ≤ C' := by
  classical
  -- The remainder `E(r) = L(r) - r P L(r) - 1` of the parametrix of `1 - r P` on smooth sections,
  -- and its extension `H⁰(M; E) → H^{r'}(M; E)`.
  set Er : ℂ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ := fun r ↦
    if hr : ∀ i, r ∈ R i then L r hr - r • (P ∘ₗ L r hr) - LinearMap.id else 0 with hEr
  have hEest (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ r' (Er r u)‖ ≤
        max C 0 * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ 0 u‖ := by
    simp only [hEr, dite_eq_left hr, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.id_apply]
    exact (hL r hr u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨fun z ↦ sectionChartSobolevExtension hc Φ s₀ ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀ (Er z⁻¹) 0 r',
    max C 0, fun z hz0 hz ↦ ⟨?_, ?_⟩⟩
  · -- On smooth sections, with `r = z⁻¹` and `g = -r L(r) u`, this is
    -- `P g - z g = L(r) u - r P L(r) u = u + E(r) u`.
    refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
      one_apply_eq_self]
    rw [hG z hz u, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hΦ hρΦ
        (by linarith),
      LinearMap.rangeClosureExtension_toRangeClosure ⟨_, hEest z⁻¹ hz⟩]
    have key : P ((-z⁻¹) • L z⁻¹ hz u) - z • ((-z⁻¹) • L z⁻¹ hz u) = u + Er z⁻¹ u := by
      simp only [hEr, dite_eq_left hz, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.id_apply, map_smul, smul_smul, mul_neg,
        mul_inv_cancel₀ hz0]
      module
    simp only [LinearMap.rangeClosureMap_toRangeClosure]
    rw [← map_add, ← key, map_sub]
    exact congrArg _ (map_smul _ z _).symm
  · -- The extensions of the `E(r)` satisfy one a priori estimate.
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun x ↦ ?_
    exact LinearMap.norm_rangeClosureExtension_apply_le (hEest z⁻¹ hz) x

variable {Φ ρ₀} in
/-- **The resolvent parametrix of an expansion on the Sobolev scale of a bundle over a compact
base.** Let `P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `d ≥ 0`. Let `φᵢ`
be cutoffs in charts `eᵢ`, whose sources lie in the base sets of trivializations `tᵢ` of `E`, with
readings on `M` adding up to `1`, and `ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in the same charts with `ψᵢ = 1`
near the support of `φᵢ`, `ψ₁ᵢ = 1` near that of `ψᵢ` and `θᵢ = 1` on that of `ψ₁ᵢ`. Let `aᵢ` be a
symbol whose quantization is the compression `u ↦ θᵢ · tᵢ (P (tᵢ⁻¹ ((θᵢ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P`,
and suppose that over the support of `ψᵢ`

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ`

with `pᵢ` of order `d` parameter-elliptic on an open set `Rᵢ` of reciprocal parameters, `bᵢₗ` of
order `d - (l + 1)` and `qᵢ` of order `d - min N K`, for some `N, K ≥ 1`.

Then the resolvent parametrices `G_z : H⁰(M; E) → H^d(M; E)` of the expansions
(`TauCeti.sectionChartSobolevExpansionParametrix`) are right parametrices of `P - z`:

`(P - z) G_z = 1 + V(z)`

with remainders `V(z) : H⁰(M; E) → H^{min N K}(M; E)` bounded uniformly in all the spectral
parameters `z ≠ 0` whose reciprocals lie in every `Rᵢ`. Unlike
`exists_sectionChartSobolevExtension_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add`,
no bound on `z⁻¹` is required: when the `Rᵢ` contain the open negative real axis, these spectral
parameters contain the whole open negative real axis. -/
theorem
    exists_sectionChartSobolevExtension_comp_sectionChartSobolevExpansionParametrix_sub_smul_eq_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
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
    (hd : 0 ≤ d) :
    ∃ (V' : ℂ → sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 →L[ℂ]
        sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ ((min N K : ℕ) : ℝ)) (C : ℝ),
      ∀ z : ℂ, z ≠ 0 → (∀ i, z⁻¹ ∈ R i) →
        sectionChartSobolevExtension hc Φ s₀ ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀ P d 0 ∘L
            sectionChartSobolevExpansionParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp b N z -
          z • (sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hd ∘L
            sectionChartSobolevExpansionParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp b N z) =
          1 + sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ (Nat.cast_nonneg _) ∘L V' z ∧
            ‖V' z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le
    hP hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ he hE hφ hφψ hψψ₁ hψ₁θ ha hp b hN hK hpa 0
  exact exists_sectionChartSobolevExtension_comp_sub_smul_eq_add_of_le hc s₀ hρ₀ b₀ hP hΦ hρΦ hd
    (Nat.cast_nonneg _) _
    (fun _ ↦ sectionChartSobolevExpansionParametrix_toSectionChartSobolevSpace hc s₀ hρ₀ b₀ he hE φ
      ψ₁ θ hp b N hΦ hρΦ) fun r hr u ↦ by
      have h := hC r hr u
      rwa [zero_add] at h

variable [∀ x, IsScalarTower ℝ ℂ (E x)]

variable {Φ ρ₀} in
/-- **The weakly parametric resolvent parametrix on the Sobolev scale of a bundle over a compact
base.** Let the fibres of `E` carry real inner products depending continuously on the base point
and invariant under multiplication by `i`, and let `P : Γ(E) → Γ(E)` be a classical
pseudodifferential operator of order `d ≥ 0` whose principal symbol is symmetric for the fibre
metric and positive definite at every nonzero covector. Let `φᵢ` be cutoffs in charts `eᵢ`, whose
sources lie in the base sets of trivializations `tᵢ` of `E`, with readings on `M` adding up to
`1`, and `ψᵢ`, `ψ₁ᵢ`, `θᵢ` cutoffs in the same charts with `ψᵢ = 1` near the support of `φᵢ`,
`ψ₁ᵢ = 1` near that of `ψᵢ` and `θᵢ = 1` on that of `ψ₁ᵢ`. Let `R` be an open set of reciprocal
parameters in a sector `Re r ≤ δ ‖r‖` with `δ < 1`, and `N ≥ d` with `N ≠ 0`.

Then there are radii `r₀ᵢ > 0` and symbols `pᵢ` of order `d`, equal near the support of `ψᵢ` to the
symbol of the compression `u ↦ θᵢ · tᵢ (P (tᵢ⁻¹ ((θᵢ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P` and
parameter-elliptic on the parameters `r ∈ R` with `‖r‖ < r₀ᵢ`, such that the resolvent
parametrices `G_z : H⁰(M; E) → H^d(M; E)` they define
(`TauCeti.sectionChartSobolevResolventParametrix`) are right parametrices of `P - z`:

`(P - z) G_z = 1 + V(z)`

with remainders `V(z) : H⁰(M; E) → H^{N - d}(M; E)` bounded uniformly in the spectral parameters
`z ≠ 0` with `z⁻¹ ∈ R` and `‖z⁻¹‖ < r₀ᵢ` for all `i`. -/
theorem
    exists_sectionChartSobolevExtension_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add
    [IsContinuousRiemannianBundle V E]
    (hI : ∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      ((sectionClassicalPrincipalSymbol d P x ξ).restrictScalars ℝ).IsSymmetric)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℝ)
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
    {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    {δ : ℝ} (hδ : δ < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ δ * ‖r‖) (hd : 0 ≤ d) {N : ℕ}
    (hN : N ≠ 0) (hdN : d ≤ N) :
    ∃ (r₀ : ι → ℝ) (_ : ∀ i, 0 < r₀ i) (p : ι → Symbol n V V d)
      (hp : ∀ i, (p i).IsParameterElliptic
        (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)),
      (∀ i, ∃ a : ClassicalSymbol n V V d,
        (∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
            ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y))) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
          (p i).coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      ∃ (V' : ℂ → sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 →L[ℂ]
          sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ (N - d)) (C : ℝ),
        ∀ z : ℂ, z ≠ 0 →
          (∀ i, z⁻¹ ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)) →
          sectionChartSobolevExtension hc Φ s₀ ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀ P d 0 ∘L
              sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N z -
            z • (sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hd ∘L
              sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N z) =
          1 + sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ (sub_nonneg.2 hdN) ∘L V' z ∧
            ‖V' z‖ ≤ C := by
  obtain ⟨r₀, hr₀, p, hp, hpa, hest⟩ :=
    exists_isParameterElliptic_sectionPatchedRightNormalizedResolventParametrix_sub_smul_sub_le hI
      hP hsym hpos hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ he hE hφ hφψ hψψ₁ hψ₁θ hδ hR hN
  refine ⟨r₀, hr₀, p, hp, hpa, ?_⟩
  obtain ⟨C, hC⟩ := hest 0
  exact exists_sectionChartSobolevExtension_comp_sub_smul_eq_add_of_le hc s₀ hρ₀ b₀ hP hΦ hρΦ hd
    (sub_nonneg.2 hdN) _
    (fun _ ↦ sectionChartSobolevResolventParametrix_toSectionChartSobolevSpace hc s₀ hρ₀ b₀ he hE φ
      ψ₁ θ hp N hΦ hρΦ) fun r hr u ↦ by
      have h := hC r hr u
      rwa [zero_add] at h

end Real

/-! ### Negative powers -/

section NegativePower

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
  (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) (hd : 0 ≤ d)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet)
  {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E] in
/-- **A Hermitian positive principal symbol, read in the real parts of the inner products.** With
the real inner products `re ⟪u, w⟫` on the fibres of `E` (`InnerProductSpace.rclikeToReal`),
multiplication by `i` preserves them, and a principal symbol `σ_d(P)(x, ξ)` that is Hermitian and
positive definite at every nonzero covector is symmetric and positive definite for them. These are
the hypotheses on the fibre metric and on `σ_d(P)` of the weakly parametric chart expansions
(`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection`). -/
theorem inner_I_smul_and_isSymmetric_and_pos_of_re_inner_pos
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v w : E x),
      ⟪sectionClassicalPrincipalSymbol d P x ξ v, w⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol d P x ξ w⟫_ℂ)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℂ) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    (∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ) ∧
      (∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        ((sectionClassicalPrincipalSymbol d P x ξ).restrictScalars ℝ).IsSymmetric) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        ∀ v : E x, v ≠ 0 → 0 < ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℝ := by
  let _ : ∀ x, InnerProductSpace ℝ (E x) := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  refine ⟨fun x u w ↦ ?_, fun x ξ ↦ LinearMap.IsSymmetric.restrictScalars (hsym x ξ),
    fun x ξ hξ v hv ↦ ?_⟩
  · simp [real_inner_eq_re_inner ℂ, inner_smul_left, inner_smul_right, ← mul_assoc]
  · rw [real_inner_eq_re_inner ℂ]
    exact hpos x ξ hξ v hv

/-- **Negative powers of a positive elliptic operator on a bundle from the weakly parametric
parametrix.** Let `E` carry a Hermitian metric with continuous fibre norms, and let
`P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `d ≥ 0` whose principal
symbol is Hermitian and positive definite at every nonzero covector. Let `μ` be a finite measure
with a smooth positive density, and suppose that the realization `A` of `P` in `L²(E, μ)` with
domain `H^d(M; E)` is self-adjoint, strictly positive and has compact resolvent. Let the charts,
frames and cutoffs be as in
`exists_sectionChartSobolevExtension_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add`,
and `R` an open set of reciprocal parameters in a sector `Re r ≤ δ ‖r‖`, `δ < 1`, containing the
open negative real axis. Let `0 < σ < 1`, `s ≥ 0` real, `K ≥ s` natural and `N` with
`(s + 1) d < N`.

Then there are radii `r₀ᵢ > 0`, symbols `pᵢ` of order `d` agreeing near the supports of the `ψᵢ`
with the chart symbols of `P` and parameter-elliptic on `R` near `0`, a threshold `T ≥ 0` and a
bounded operator `S : L²(E, μ) → H^{s d}(M; E)` such that, with `G_z` the resolvent parametrices on
the Sobolev scale (`TauCeti.sectionChartSobolevResolventParametrix`) read in `L²(E, μ)`,

`A^{-σ} = (sin (π σ) / π) (∫_{t > T} t ^ (-σ) G_{-t} dt + ∑_{k < K} c_k A^{-(k + 1)}) - S`,

`c_k = (-1) ^ k T ^ (k + 1 - σ) / (k + 1 - σ)`. The parametrices only use the real parts of the
fibre inner products (`InnerProductSpace.rclikeToReal`). -/
theorem exists_negPow_eq_integral_Ioi_sectionChartSobolevResolventParametrix_add_sum_sub
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v w : E x),
      ⟪sectionClassicalPrincipalSymbol d P x ξ v, w⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol d P x ξ w⟫_ℂ)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℂ)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ P hd))
    (h : (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ P
      hd).HasCompactResolvent)
    (hApos : ∀ u : (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀
        hΦ hρΦ P hd).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀
        hΦ hρΦ P hd u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ P
      hd).ker = ⊥)
    {δ : ℝ} (hδ : δ < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ δ * ‖r‖)
    (hRneg : ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R) (s : ℝ≥0) {K : ℕ} (hsK : s ≤ K) {N : ℕ}
    (hN : (s + 1) * d < N) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    ∃ (r₀ : ι → ℝ) (_ : ∀ i, 0 < r₀ i) (p : ι → Symbol n V V d)
      (hp : ∀ i, (p i).IsParameterElliptic
        (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)),
      (∀ i, ∃ a : ClassicalSymbol n V V d,
        (∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
            ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y))) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
          (p i).coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      ∃ T : ℝ, 0 ≤ T ∧
        ∃ S : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ (s * d),
          (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ P
              hd).negPow hA h σ =
            (Real.sin (Real.pi * σ) / Real.pi) • ((∫ τ in Ioi T, τ ^ (-(σ : ℝ)) •
              (sectionChartSobolevToLpSection μ hc Φ s₀ ρ₀ hρ₀ b₀ hμ hΦ hρΦ hd ∘L
                sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N (-τ) ∘L
                  ((sectionChartSobolevSpaceZeroEquivLpSection μ hc Φ s₀ ρ₀ hρ₀ b₀ hμ hΦ hρΦ).symm :
                    LpSection ℂ V E 2 μ →L[ℂ] _))) +
              ∑ k ∈ Finset.range K, ((-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
                (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ
                  P hd).negPow hA h (k + 1)) -
            sectionChartSobolevToLpSection μ hc Φ s₀ ρ₀ hρ₀ b₀ hμ hΦ hρΦ
              (mul_nonneg s.coe_nonneg hd) ∘L S := by
  let _ : ∀ x, InnerProductSpace ℝ (E x) := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  -- The fibre norms vary continuously, hence so do the real parts of the inner products.
  have : IsContinuousRiemannianBundle V E := ContinuousFiberNorm.isContinuousRiemannianBundle
  -- The real parts of the Hermitian inner products are invariant under `i`, and the symmetry and
  -- positivity of the principal symbol are read in them.
  obtain ⟨hI, hsym', hpos'⟩ := inner_I_smul_and_isSymmetric_and_pos_of_re_inner_pos hsym hpos
  -- A positive definite principal symbol is invertible at nonzero covectors.
  have hPe := isSectionClassicalElliptic_of_re_inner_apply_self_pos hpos
  have hsd : d ≤ (s + 1) * d := le_mul_of_one_le_left hd (by linarith [s.coe_nonneg])
  have hdN : d ≤ N := (hsd.trans_lt hN).le
  have hN0 : N ≠ 0 := (Nat.cast_pos.1 (hd.trans_lt (hsd.trans_lt hN))).ne'
  obtain ⟨r₀, hr₀, p, hp, hpa, V', C, hV⟩ :=
    exists_sectionChartSobolevExtension_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add
      hc s₀ hρ₀ b₀ he hE hI hP hsym' hpos' hΦ hρΦ hφ hφψ hψψ₁ hψ₁θ hδ hR hd hN0 hdN
  refine ⟨r₀, hr₀, p, hp, hpa, ?_⟩
  -- Beyond `T = ∑ᵢ r₀ᵢ⁻¹` the spectral parameters `-t` have reciprocals `-t⁻¹` in every
  -- parameter set.
  set T : ℝ := ∑ i, (r₀ i)⁻¹
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ (inv_pos.2 (hr₀ i)).le
  obtain ⟨S, hS⟩ := hPe.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add hA h hApos hP
    hker s hsK hσ hσ1 hT le_rfl (sub_nonneg.2 hdN) (by linarith : d - 1 ≤ d)
    (by linarith : d - 1 ≤ d) (by nlinarith)
    (Λ := {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)})
    (fun τ hτ ↦ neg_ofReal_ne_zero_and_inv_mem_of_sum_inv_lt hr₀ hRneg hτ)
    (G := sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N) (T := V')
    (fun z hz ↦ (hV z hz.1 hz.2).1) (C := C) (fun z hz ↦ (hV z hz.1 hz.2).2)
    (continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevResolventParametrix hc s₀
      hρ₀ b₀ he hE φ ψ₁ θ hp N hΦ hρΦ (by linarith : d - 1 < d))
  exact ⟨T, hT, S, hS⟩

/-- **Negative powers of a positive elliptic operator on a bundle from the parametrix of an
expansion, over the whole negative real axis.** Let `E` carry a Hermitian metric with continuous
fibre norms, and let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of
order `d ≥ 0`. Let `μ` be a finite measure with a smooth positive density, and suppose that the
realization `A` of `P` in `L²(E, μ)` with domain `H^d(M; E)` is self-adjoint, strictly positive and
has compact resolvent. Let the charts, frames, cutoffs and expansions
`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ` of the chart symbols of `P` be as in
`exists_sectionChartSobolevExtension_comp_sectionChartSobolevExpansionParametrix_sub_smul_eq_add`
(namespace `TauCeti`), with parameter sets `Rᵢ` containing the open negative real axis. Let
`0 < σ < 1` and `s ≥ 0` real with `s d < min N K`.

Then there is a bounded operator `S : L²(E, μ) → H^{s d}(M; E)` such that, with `G_z` the resolvent
parametrices of the expansions on the Sobolev scale
(`TauCeti.sectionChartSobolevExpansionParametrix`) read in `L²(E, μ)`,

`A^{-σ} = (sin (π σ) / π) ∫_{t > 0} t ^ (-σ) G_{-t} dt - S`.

Unlike `TauCeti.exists_negPow_eq_integral_Ioi_sectionChartSobolevResolventParametrix_add_sum_sub`,
Balakrishnan's integral runs over the whole half-line `t > 0`, with no integer powers of `A`
replacing a missing part of it. The parametrices only use the real parts of the fibre inner
products (`InnerProductSpace.rclikeToReal`). -/
theorem exists_negPow_eq_integral_sectionChartSobolevExpansionParametrix_sub
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n V V d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = θ i y • (t i).continuousLinearMapAt ℂ
        ((e i).symm y) (P ((t i).chartCutoffSection (he i) (hE i) (θ i) u) ((e i).symm y)))
    {R : ι → Opens ℂ} (hRneg : ∀ i, ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R i) {p : ι → Symbol n V V d}
    (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0)
    (hK : K ≠ 0) {q : ι → Symbol n V V (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ))
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ P hd))
    (h : (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ P
      hd).HasCompactResolvent)
    (hApos : ∀ u : (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀
        hΦ hρΦ P hd).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀
        hΦ hρΦ P hd u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ P
      hd).ker = ⊥)
    (s : ℝ≥0) (hsNK : s * d < (min N K : ℕ)) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    ∃ S : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ (s * d),
      (sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ P
          hd).negPow hA h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • (∫ τ in Ioi (0 : ℝ), τ ^ (-(σ : ℝ)) •
          (sectionChartSobolevToLpSection μ hc Φ s₀ ρ₀ hρ₀ b₀ hμ hΦ hρΦ hd ∘L
            sectionChartSobolevExpansionParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp b N (-τ) ∘L
            ((sectionChartSobolevSpaceZeroEquivLpSection μ hc Φ s₀ ρ₀ hρ₀ b₀ hμ hΦ hρΦ).symm :
              LpSection ℂ V E 2 μ →L[ℂ] _))) -
          sectionChartSobolevToLpSection μ hc Φ s₀ ρ₀ hρ₀ b₀ hμ hΦ hρΦ
            (mul_nonneg s.coe_nonneg hd) ∘L S := by
  let _ : ∀ x, InnerProductSpace ℝ (E x) := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  obtain ⟨V', C, hV⟩ :=
    exists_sectionChartSobolevExtension_comp_sectionChartSobolevExpansionParametrix_sub_smul_eq_add
      hc s₀ hρ₀ b₀ he hE hP hΦ hρΦ hφ hφψ hψψ₁ hψ₁θ ha hp b hN hK hpa hd
  -- Every spectral parameter `-τ`, `τ > 0`, has its reciprocal `-τ⁻¹` in every parameter set.
  have hΛ (τ : ℝ) (hτ : 0 < τ) : -(τ : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
    refine ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hτ.ne'), fun i ↦ ?_⟩
    have hi := hRneg i (-τ⁻¹) (neg_neg_of_pos (inv_pos.2 hτ))
    rwa [Complex.ofReal_neg, Complex.ofReal_inv, neg_inv] at hi
  exact hPe.exists_negPow_eq_integral_sub_of_sub_smul_eq_add hA h hApos hP hker s hσ hσ1 le_rfl
    (Nat.cast_nonneg _) (by linarith : d - 1 ≤ d) (by linarith : d - 1 ≤ d) hsNK hΛ
    (fun z hz ↦ (hV z hz.1 hz.2).1) (fun z hz ↦ (hV z hz.1 hz.2).2)
    (continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevExpansionParametrix
      hc s₀ hρ₀ b₀ he hE φ ψ₁ θ hp b N hΦ hρΦ (by linarith : d - 1 < d))

end NegativePower

end TauCeti
