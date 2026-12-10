/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.ApproximateResolvent
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.Basic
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
(`TauCeti.exists_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add`).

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

## Main definitions

* `TauCeti.sectionChartSobolevResolventParametrix`: the weakly parametric resolvent parametrix of
  `P - z` on the Sobolev scale, `H⁰(M; E) → H^d(M; E)`.

## Main results

* `TauCeti.sectionChartSobolevResolventParametrix_toSectionChartSobolevSpace`: on smooth sections
  it is `-z⁻¹ G(z⁻¹)`.
* `TauCeti.continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevResolventParametrix`:
  it is continuous in `z` into `H^ρ(M; E)`, `ρ < d`.
* `TauCeti.exists_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add`: it is a right
  parametrix of `P - z` on the Sobolev scale with remainders bounded uniformly in
  `z`.
* `TauCeti.exists_negPow_eq_integral_Ioi_sectionChartSobolevResolventParametrix_add_sum_sub`: the
  negative powers `A^{-σ}`, `0 < σ < 1`, from these parametrices.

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
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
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
(`TauCeti.exists_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add`).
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
/-- **The parametrix as a sum of chart sections of symbols of order `-d`.** The truncated
parametrices decay in the parameter, so `r ψ₁ᵢ Bₙ,ᵢ(r)` is a weakly parametric symbol `bᵢ` of
frequency order `-d`, vanishing at the positions outside the support of `ψ₁ᵢ`. For `r` in every
parameter set, `r G(r) u` is the sum over the charts of the sections
`tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of the Schwartz functions `wᵢ = Op(bᵢ(r)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`. -/
private theorem exists_smul_sectionPatchedRightNormalizedResolventParametrix_eq_sum :
    ∃ b : ∀ i, WeakParameterSymbol n (R i) V V d (0 + 0 - d),
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ r, (b i).coefficient (x, ξ) r = 0) ∧
      ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ∃ w : ι → 𝓢(CoordinateSpace n, V),
          (∀ i, ⇑(w i) = quantizeSchwartzValue ((b i).eval r).coefficient
            ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
              (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
          r • sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N r hr u =
            ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) := by
  choose b hb using fun i ↦ WeakParameterSymbol.hasParameterDecay_iff.1
    ((WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix (hp i) N).comp_right
      (WeakParameterSymbol.ofSymbol (R := R i) (d := d) (Symbol.ofSpatial
        (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))))
  refine ⟨b, fun i x hx ξ r ↦ ?_, fun r hr u ↦ ?_⟩
  · rw [hb]
    by_cases hr : r ∈ R i
    · simp [hr, image_eq_zero_of_notMem_tsupport hx]
    · rw [WeakParameterSymbol.coefficient_of_notMem _ _ _ hr, smul_zero]
  obtain ⟨w, hw, hG⟩ :=
    exists_sectionPatchedRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp N r hr u
  refine ⟨fun i ↦ r • w i, fun i ↦ ?_, ?_⟩
  · -- The symbol `bᵢ(r)` is `r` times the symbol `ψ₁ᵢ Bₙ,ᵢ(r)` of the parametrix.
    have hcoef : ((b i).eval r).coefficient = r • (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
        (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ V) ((ψ₁ i).contDiff.smul contDiff_const))).comp
          (WeakParameterSymbol.rightNormalizedResolventParametrix (p i) (hp i) N)).toSymbol
            (hr i)).coefficient :=
      funext fun q ↦ by
        rw [WeakParameterSymbol.coefficient_eval, hb, Pi.smul_apply,
          WeakParameterSymbol.coefficient_toSymbol]
    funext y
    rw [smul_apply, hw i, hcoef, quantizeSchwartzValue_smul_left]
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
  obtain ⟨b, hbK, hb⟩ :=
    exists_smul_sectionPatchedRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp N
  have hbc (i : ι) : ((b i).eval z⁻¹).HasCompactSpatialSupport :=
    (b i).hasCompactSpatialSupport_eval (ψ₁ i).hasCompactSupport.isCompact (hbK i) _
  choose C _ hC using fun i ↦
    exists_norm_sectionChartReading_chartCutoffSection_quantizeSchwartzValue_le (hc := hc)
      (Φ := Φ) (s₀ := s₀) (hρ₀ := hρ₀) (b₀ := b₀) hΦ hρΦ (he i) (hE i) (φ i) (θ i)
      (m := 0 + 0 - d) 0
  -- The operator `-r G(r)` satisfies the a priori estimate `H⁰(M; E) → H^d(M; E)` of the chart
  -- quantizations of the symbols `bᵢ(z⁻¹)` of order `-d`.
  have hest : ∃ C, ∀ v, ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ d
      (((-z⁻¹) • sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N z⁻¹ hz) v)‖ ≤
        C * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ 0 v‖ := by
    refine ⟨∑ i, C i * ‖((b i).eval z⁻¹).quantizeSobolev (hbc i) 0‖, fun v ↦ ?_⟩
    obtain ⟨w, hw, hG⟩ := hb z⁻¹ hz v
    rw [LinearMap.smul_apply, neg_smul, map_neg, norm_neg, hG, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hd : ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ d
        ((t i).chartCutoffSection (he i) (hE i) (θ i) (w i))‖ =
        ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (0 - (0 + 0 - d))
          ((t i).chartCutoffSection (he i) (hE i) (θ i) (w i))‖ := by
      rw [show (0 : ℝ) - (0 + 0 - d) = d by ring]
    exact hd ▸ hC i _ (hbc i) v (w i) (hw i)
  rw [sectionChartSobolevResolventParametrix, dite_eq_left hz]
  exact LinearMap.rangeClosureExtension_toRangeClosure hest u

/-- **Continuity from bounds on differences.** A family of operators `F z` with
`‖F z - F z₀‖ ≤ g z z₀` on a set `Λ`, where `g z₀ z₀ = 0` and `g · z₀` is continuous within `Λ`
at `z₀`, is continuous on `Λ`. The spaces are variables because unifying the topologies of the
spaces of operators between Sobolev spaces of sections is slow. -/
private theorem continuousOn_of_norm_sub_le {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] {F : ℂ → X →L[ℂ] Y}
    {Λ : Set ℂ} {g : ℂ → ℂ → ℝ} (hg : ∀ z₀ ∈ Λ, ContinuousWithinAt (g · z₀) Λ z₀)
    (hg₀ : ∀ z₀ ∈ Λ, g z₀ z₀ = 0) (hF : ∀ z ∈ Λ, ∀ z₀ ∈ Λ, ‖F z - F z₀‖ ≤ g z z₀) :
    ContinuousOn F Λ := fun z₀ hz₀ ↦
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun z hz ↦ hF z hz z₀ hz₀)
    (by simpa [hg₀ z₀ hz₀] using (hg z₀ hz₀).tendsto))

variable {Φ ρ₀} in
/-- **Differences of two parametrices.** Suppose that on smooth sections, the resolvent
parametrices at the spectral parameters `z ∈ Λ`, followed by the inclusion into `H^ρ(M; E)`, are
minus the sums of the chart sections `tᵢ⁻¹ ((θᵢ · Op(Tᵢ(z)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))) ∘ eᵢ)` for symbols
`Tᵢ(z)` of order `-ρ`. Then the operator norm of the difference of two of them is bounded by the
operator norms `H⁰(ℝⁿ) → H^ρ(ℝⁿ)` of the differences of the chart quantizations. -/
private theorem exists_norm_sectionChartSobolevInclusion_comp_sub_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {ρ : ℝ} (hρ : ρ ≤ d) {Λ : Set ℂ}
    {T : ℂ → ι → Symbol n V V (-ρ)} (hT : ∀ z i, (T z i).HasCompactSpatialSupport)
    (happ : ∀ z ∈ Λ, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ w : ι → 𝓢(CoordinateSpace n, V),
        (∀ i, ⇑(w i) = quantizeSchwartzValue (T z i).coefficient
          ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
            (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
        (sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ ∘L
          sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N z)
            (toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ 0 u) =
          toSectionChartSobolevSpace hc Φ s₀ ρ₀ hρ₀ b₀ ρ
            (-∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i))) :
    ∃ C : ι → ℝ, ∀ z ∈ Λ, ∀ z₀ ∈ Λ,
      ‖sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ ∘L
          sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N z -
        sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ ∘L
          sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N z₀‖ ≤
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
/-- **Continuity in the spectral parameter.** For `ρ < d`, the resolvent parametrix on the Sobolev
scale, followed by the inclusion `H^d(M; E) ⊆ H^ρ(M; E)`, depends continuously in operator norm on
the spectral parameters `z ≠ 0` whose reciprocals lie in every parameter set. -/
theorem continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevResolventParametrix
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1) {ρ : ℝ} (hρ : ρ < d) :
    ContinuousOn (fun z ↦ sectionChartSobolevInclusion hc Φ s₀ ρ₀ hρ₀ b₀ hρ.le ∘L
      sectionChartSobolevResolventParametrix hc Φ s₀ ρ₀ hρ₀ b₀ he hE φ ψ₁ θ hp N z)
      {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
  obtain ⟨b, hbK, hb⟩ :=
    exists_smul_sectionPatchedRightNormalizedResolventParametrix_eq_sum he hE φ ψ₁ θ hp N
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
  obtain ⟨C, hC⟩ := exists_norm_sectionChartSobolevInclusion_comp_sub_le hc s₀ hρ₀ b₀ he hE φ ψ₁ θ
    hp N hΦ hρΦ hρ.le (Λ := Λ) hT fun z hz u ↦ by
      obtain ⟨w, hw, hG⟩ := hb z⁻¹ hz.2 u
      refine ⟨w, fun i ↦ by rw [hw i, Symbol.coefficient_inclusion], ?_⟩
      rw [ContinuousLinearMap.comp_apply,
        sectionChartSobolevResolventParametrix_toSectionChartSobolevSpace hc s₀ hρ₀ b₀ he hE φ ψ₁
          θ hp N hΦ hρΦ hz.2, neg_smul, ← hG]
      simp
  exact continuousOn_of_norm_sub_le (fun z₀ hz₀ ↦ continuousOn_finsetSum _ (fun i _ ↦
    continuousOn_const.mul ((hQ i).sub continuousOn_const).norm) z₀ hz₀) (fun z₀ _ ↦ by simp) hC

end Parametrix

/-! ### The parametrix identity on the Sobolev scale -/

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
theorem exists_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add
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
  -- The remainder `E(r) = G(r) - r P G(r) - 1` of the parametrix of `1 - r P` on smooth sections,
  -- and its extension `H⁰(M; E) → H^{N - d}(M; E)`.
  set Rᵢ : ι → Opens ℂ := fun i ↦ R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩
  classical
  set Er : ℂ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ := fun r ↦
    if hr : ∀ i, r ∈ Rᵢ i then
      sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N r hr -
        r • (P ∘ₗ sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N r hr) -
          LinearMap.id
    else 0 with hEr
  have hEest (r : ℂ) (hr : ∀ i, r ∈ Rᵢ i) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ (N - d) (Er r u)‖ ≤
        max C 0 * ‖sectionChartReading hc Φ s₀ ρ₀ hρ₀ b₀ 0 u‖ := by
    have h := hC r hr u
    rw [zero_add] at h
    simp only [hEr, dite_eq_left hr, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.id_apply]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨fun z ↦ sectionChartSobolevExtension hc Φ s₀ ρ₀ hρ₀ b₀ hc Φ s₀ ρ₀ hρ₀ b₀ (Er z⁻¹) 0
    (N - d), max C 0, fun z hz0 hz ↦ ⟨?_, ?_⟩⟩
  · -- On smooth sections, with `r = z⁻¹` and `g = -r G(r) u`, this is
    -- `P g - z g = G(r) u - r P G(r) u = u + E(r) u`.
    refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
      one_apply_eq_self]
    rw [sectionChartSobolevResolventParametrix_toSectionChartSobolevSpace hc s₀ hρ₀ b₀ he hE φ ψ₁ θ
        hp N hΦ hρΦ hz,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hΦ hρΦ (by linarith),
      LinearMap.rangeClosureExtension_toRangeClosure ⟨_, hEest z⁻¹ hz⟩]
    have hz' : ∀ i, z⁻¹ ∈ Rᵢ i := hz
    have key : P ((-z⁻¹) • sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N z⁻¹
          hz u) -
        z • ((-z⁻¹) • sectionPatchedRightNormalizedResolventParametrix he hE φ ψ₁ θ hp N z⁻¹ hz u) =
        u + Er z⁻¹ u := by
      simp only [hEr, dite_eq_left hz', LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.id_apply, map_smul, smul_smul, mul_neg,
        mul_inv_cancel₀ hz0]
      module
    simp only [LinearMap.rangeClosureMap_toRangeClosure]
    rw [← map_add, ← key, map_sub]
    exact congrArg _ (map_smul _ z _).symm
  · -- The extensions of the `E(r)` satisfy one a priori estimate.
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun x ↦ ?_
    exact LinearMap.norm_rangeClosureExtension_apply_le (hEest z⁻¹ hz) x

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

/-- **Negative powers of a positive elliptic operator on a bundle from the weakly parametric
parametrix.** Let `E` carry a Hermitian metric with continuous fibre norms, and let
`P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `d ≥ 0` whose principal
symbol is Hermitian and positive definite at every nonzero covector. Let `μ` be a finite measure
with a smooth positive density, and suppose that the realization `A` of `P` in `L²(E, μ)` with
domain `H^d(M; E)` is self-adjoint, strictly positive and has compact resolvent. Let the charts,
frames and cutoffs be as in
`TauCeti.exists_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add`, and `R` an open set
of reciprocal parameters in a sector `Re r ≤ δ ‖r‖`, `δ < 1`, containing the open negative real
axis. Let `0 < σ < 1`, `s ≥ 0` real, `K ≥ s` natural and `N` with `(s + 1) d < N`.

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
  have hI (x : M) (u w : E x) : ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ := by
    simp [real_inner_eq_re_inner ℂ, inner_smul_left, inner_smul_right, ← mul_assoc]
  have hsym' (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      ((sectionClassicalPrincipalSymbol d P x ξ).restrictScalars ℝ).IsSymmetric := fun v w ↦ by
    simp [real_inner_eq_re_inner ℂ, hsym x ξ v w]
  have hpos' (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E x)
      (hv : v ≠ 0) : 0 < ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ]
    exact hpos x ξ hξ v hv
  -- The principal symbol is injective at nonzero covectors, so bijective on the
  -- finite-dimensional fibres.
  have hPe : IsSectionClassicalElliptic d P :=
    isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
      have := VectorBundle.finiteDimensional ℂ V E x
      have hinj : Function.Injective (sectionClassicalPrincipalSymbol d P x ξ) :=
        (injective_iff_map_eq_zero _).2 fun v hv ↦ by
          by_contra hv0
          simpa [hv] using hpos x ξ hξ v hv0
      exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hsd : d ≤ (s + 1) * d := le_mul_of_one_le_left hd (by linarith [s.coe_nonneg])
  have hdN : d ≤ N := (hsd.trans_lt hN).le
  have hN0 : N ≠ 0 := (Nat.cast_pos.1 (hd.trans_lt (hsd.trans_lt hN))).ne'
  obtain ⟨r₀, hr₀, p, hp, hpa, V', C, hV⟩ :=
    exists_comp_sectionChartSobolevResolventParametrix_sub_smul_eq_add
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

end NegativePower

end TauCeti
