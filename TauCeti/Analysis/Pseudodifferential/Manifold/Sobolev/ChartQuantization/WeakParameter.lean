/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Continuity

/-!
# Chart quantizations of weakly parametric symbols on the Sobolev spaces of a manifold

Let `M` be a manifold modelled on `ℝⁿ`, with the chart Sobolev norms `‖chartReading Φ s u‖` of a
finite atlas. For a weakly parameter-dependent symbol `A` of frequency order `m` on an open set `R`
of reciprocal parameters (`TauCeti.WeakParameterSymbol`) and cutoffs `φ`, `θ` in a chart `e`, the
operators `u ↦ (θ · Op(A(r)) (φ · (u ∘ e⁻¹))) ∘ e` lose `m` orders on the Sobolev scale of `M`,
uniformly in `r ∈ R`, and so do their sums over finitely many charts, the patched quantizations
(`TauCeti.patchedSymbolQuantization`). If `A` decays in the parameter, multiplying these operators
by `r` gives the operators of a weakly parametric symbol of frequency order `m - d`. These are
the estimates behind the weakly parametric resolvent parametrices of elliptic operators on a
compact manifold. On the Sobolev scale, the chart quantizations of the values `A(z⁻¹)` depend
continuously on the spectral parameter `z`, after a loss of any positive order.

## Main results

* `TauCeti.exists_norm_chartReading_complexCutoffPullback_toSymbol_le`: a chart quantization of a
  weakly parametric symbol of frequency order `m` loses `m` orders, uniformly in the parameter.
* `TauCeti.exists_norm_chartReading_patchedSymbolQuantization_toSymbol_le`: the same for the
  patched quantization over finitely many charts.
* `TauCeti.exists_smul_complexCutoffPullback_eq_of_hasParameterDecay`: `r` times the chart
  quantization of a decaying symbol of frequency order `m` is the chart quantization of a weakly
  parametric symbol of frequency order `m - d`.
* `TauCeti.exists_chartSobolevQuantization_eval_toChartSobolevSpace_eq_smul`: the same for the
  patched quantization, read on the Sobolev scale.
* `TauCeti.continuousOn_chartSobolevQuantization_inclusion_eval_inv`: on the Sobolev scale, the
  chart quantizations of the values `Aᵢ(z⁻¹)` depend continuously on `z`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}

section Local

variable {κ : Type*} [Fintype κ] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)}

/-- The case of `TauCeti.exists_norm_chartReading_complexCutoffPullback_toSymbol_le` where `A`
vanishes outside a compact set `K`, so that its values have uniformly bounded quantizations. -/
private theorem exists_norm_chartReading_complexCutoffPullback_toSymbol_le_of_isCompact
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    {R : Opens ℂ} {d m : ℝ} (A : WeakParameterSymbol n R ℂ ℂ d m)
    (hA : ∀ (r : R) (x : CoordinateSpace n), x ∉ K → ∀ ξ,
      (A.toSymbol r.property).coefficient (x, ξ) = 0) (s : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s - m) (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue (A.toSymbol r.property).coefficient
          (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨D, hD0, hD⟩ :=
    exists_norm_chartReading_complexCutoffPullback_quantizeSchwartzValue_le hc hΦ he φ θ (m := m) s
  obtain ⟨E, hE⟩ := Symbol.exists_forall_norm_quantizeSobolev_le (fun r : R ↦ A.toSymbol r.property)
    (K := ⟨K, hK⟩) hA (fun α ↦ A.bddAbove_seminorm_toSymbol ⟨K, hK⟩ α []) s
  refine ⟨D * E, fun r u ↦ (hD _ (Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, hA r⟩) u).trans ?_⟩
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hE r) (norm_nonneg _)) hD0

/-- **A local quantization of weakly parametric symbols, read on `M`.** For a weakly
parameter-dependent symbol `A` of frequency order `m` and cutoffs `φ`, `θ` in a chart `e`, the
operators `u ↦ (θ · Op(A(r)) (φ · (u ∘ e⁻¹))) ∘ e` lose `m` orders in the chart Sobolev norms of
`M`, uniformly in `r`. No support condition on `A` is needed: `θ Op(A(r)) = θ Op(χ A(r))` for a
cutoff `χ = 1` on the support of `θ`, and `χ A` vanishes outside a compact set. -/
theorem exists_norm_chartReading_complexCutoffPullback_toSymbol_le
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {R : Opens ℂ} {d m : ℝ}
    (A : WeakParameterSymbol n R ℂ ℂ d m) (s : ℝ) :
    ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s - m) (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue (A.toSymbol r.property).coefficient
          (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)))‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  obtain ⟨χ, -, hχθ, -⟩ := θ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) univ_mem
  obtain ⟨C, hC⟩ := exists_norm_chartReading_complexCutoffPullback_toSymbol_le_of_isCompact hΦ he
    φ θ χ.hasCompactSupport.isCompact ((WeakParameterSymbol.ofSymbol (R := R) (d := d)
      (Symbol.ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ ℂ)
        (χ.contDiff.smul contDiff_const))).comp A)
    (fun r x hx ξ ↦
      WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
        χ.contDiff _ r.property hx ξ) s
  refine ⟨C, fun r u ↦ ?_⟩
  have h := hC r u
  rw [← sub_sub, sub_zero] at h
  refine le_of_eq_of_le (congrArg (‖chartReading hc Φ (s - m) ·‖) ?_) h
  -- Where `θ ≠ 0`, `χ = 1`, so `θ Op(A(r)) = θ Op(χ A(r))`.
  ext x
  by_cases hx : x ∈ e.source
  · rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hx,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hx,
      ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff, WeakParameterSymbol.toSymbol_comp,
      WeakParameterSymbol.toSymbol_ofSymbol, Symbol.quantizeSchwartzValue_ofSpatial_comp]
    by_cases hθ : θ (e x) = 0
    · simp [hθ]
    · simp [hχθ.self_of_nhdsSet _ (subset_tsupport _ hθ)]
  · simp [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hx]

end Local

/-- **The patched quantization of weakly parametric symbols loses the frequency order, uniformly
in the parameter.** If each `Aᵢ` is a weakly parameter-dependent symbol of frequency order `m` on
an open set `Rᵢ` of reciprocal parameters, then for every real `s` the patched quantization of
the values `Aᵢ(r)` maps `H^s(M)` to `H^{s - m}(M)`, in the chart Sobolev norms of any finite atlas,
with norm bounded uniformly in the parameters `r` in every `Rᵢ`. No support condition on the `Aᵢ`
is needed. -/
theorem exists_norm_chartReading_patchedSymbolQuantization_toSymbol_le
    {κ : Type*} [Fintype κ] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)}
    (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ} {d m : ℝ}
    (A : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d m) (s : ℝ) :
    ∃ C, ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading hc Φ (s - m)
          (patchedSymbolQuantization he φ θ (fun i ↦ (A i).toSymbol (hr i)) u)‖ ≤
        C * ‖chartReading hc Φ s u‖ := by
  choose C hC using fun i ↦ exists_norm_chartReading_complexCutoffPullback_toSymbol_le hΦ (he i)
    (φ i) (θ i) (A i) s
  refine ⟨∑ i, C i, fun r hr u ↦ ?_⟩
  rw [patchedSymbolQuantization_apply, map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i ⟨r, hr i⟩ u)

/-- **A decaying local quantization times the parameter.** If the weakly parameter-dependent
symbol `A` of frequency order `m` decays in the parameter, there is a weakly parameter-dependent
symbol `B` of frequency order `m - d` with `B(r) = r A(r)`, so that `r` times the pullback through
`θ` of `Op(A(r)) (φ · (u ∘ e⁻¹))` is the pullback through `θ` of `Op(B(r)) (φ · (u ∘ e⁻¹))`, for
every `r ∈ R`. -/
theorem exists_smul_complexCutoffPullback_eq_of_hasParameterDecay
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {R : Opens ℂ} {d m : ℝ}
    {A : WeakParameterSymbol n R ℂ ℂ d m} (hAd : A.HasParameterDecay) :
    ∃ B : WeakParameterSymbol n R ℂ ℂ d (m - d),
      (∀ r : R,
        (B.toSymbol r.property).coefficient = (r : ℂ) • (A.toSymbol r.property).coefficient) ∧
      ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
        (r : ℂ) • e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
          (quantizeSchwartzValue (A.toSymbol r.property).coefficient
            (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)) =
        e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
          (quantizeSchwartzValue (B.toSymbol r.property).coefficient
            (e.cutoffPushforwardSchwartz he φ u)) (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  obtain ⟨B, hB⟩ := WeakParameterSymbol.hasParameterDecay_iff.1 hAd
  have hBA (r : R) :
      (B.toSymbol r.property).coefficient = (r : ℂ) • (A.toSymbol r.property).coefficient :=
    funext fun z ↦ by
      simp only [WeakParameterSymbol.coefficient_toSymbol, Pi.smul_apply]
      exact hB z r
  refine ⟨B, hBA, fun r u ↦ ?_⟩
  rw [← map_smul]
  refine congrArg _ (ContMDiffMap.ext fun y ↦ ?_)
  rw [ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff,
    hBA, quantizeSchwartzValue_smul_left, smul_eq_mul]

/-- **A decaying patched quantization times the parameter, on the Sobolev scale.** Let `Aᵢ` be
weakly parameter-dependent symbols of frequency order `m` on open sets `Rᵢ` of reciprocal
parameters which decay in the parameter and vanish at the positions outside sets `Kᵢ`. Then there
are weakly parameter-dependent symbols `Bᵢ` of frequency order `m - d`, vanishing at the positions
outside the `Kᵢ` at every parameter, such that for every `r` in every `Rᵢ` and every real `s` the
chart quantization `H^s(M) → H^{s - (m - d)}(M)` of the values `Bᵢ(r)`
(`TauCeti.chartSobolevQuantization`) sends a smooth function `u` to `r` times the patched
quantization of the values `Aᵢ(r)` applied to `u`. -/
theorem exists_chartSobolevQuantization_eval_toChartSobolevSpace_eq_smul {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (θ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ} {d m : ℝ}
    {A : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d m} (hA : ∀ i, (A i).HasParameterDecay)
    {K : ι → Set (CoordinateSpace n)}
    (hAK : ∀ i, ∀ x ∉ K i, ∀ ξ r (hr : r ∈ R i), ((A i).toSymbol hr).coefficient (x, ξ) = 0) :
    ∃ B : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d (m - d),
      (∀ i, ∀ x ∉ K i, ∀ ξ r, (B i).coefficient (x, ξ) r = 0) ∧
      ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (hB : ∀ i, ((B i).eval r).HasCompactSpatialSupport) (s : ℝ)
        (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
        chartSobolevQuantization he φ θ ψ (fun i ↦ (B i).eval r) hB s
            (toChartSobolevSpace he φ s u) =
          toChartSobolevSpace he φ (s - (m - d))
            (r • patchedSymbolQuantization he ψ θ (fun i ↦ (A i).toSymbol (hr i)) u) := by
  choose B hBA hB using fun i ↦
    exists_smul_complexCutoffPullback_eq_of_hasParameterDecay (he i) (ψ i) (θ i) (hA i)
  refine ⟨B, fun i x hx ξ r ↦ ?_, fun r hr hBc s u ↦ ?_⟩
  · by_cases hr : r ∈ R i
    · rw [← WeakParameterSymbol.coefficient_toSymbol _ hr, hBA i ⟨r, hr⟩, Pi.smul_apply,
        hAK i x hx ξ r hr, smul_zero]
    · rw [WeakParameterSymbol.coefficient_of_notMem _ _ _ hr]
  rw [chartSobolevQuantization_toChartSobolevSpace he θ ψ hφ, patchedSymbolQuantization_apply,
    patchedSymbolQuantization_apply, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [WeakParameterSymbol.eval_eq_toSymbol _ (hr i)]
  exact (hB i ⟨r, hr i⟩ u).symm

/-- **Continuity of chart quantizations in the spectral parameter.** Let `Aᵢ` be weakly
parameter-dependent symbols of frequency order `m` on open sets `Rᵢ` of reciprocal parameters,
vanishing at the positions outside compact sets `Kᵢ`. For `m < m'` and every real `s`, the chart
quantizations `H^s(M) → H^{s - m'}(M)` of the values `Aᵢ(z⁻¹)`, viewed as symbols of order `m'`
(`TauCeti.chartSobolevQuantization`), depend continuously in operator norm on the spectral
parameters `z ≠ 0` whose reciprocals lie in every `Rᵢ`. -/
theorem continuousOn_chartSobolevQuantization_inclusion_eval_inv {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ} {d m m' : ℝ}
    (A : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d m) (h : m < m')
    {K : ι → Compacts (CoordinateSpace n)}
    (hAK : ∀ i, ∀ x ∉ K i, ∀ ξ r, (A i).coefficient (x, ξ) r = 0)
    (hT : ∀ (z : ℂ) i, (Symbol.inclusion h.le ((A i).eval z⁻¹)).HasCompactSpatialSupport) (s : ℝ) :
    ContinuousOn (fun z ↦ chartSobolevQuantization he φ θ ψ
      (fun i ↦ Symbol.inclusion h.le ((A i).eval z⁻¹)) (hT z) s) {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
  -- The values `Aᵢ(z⁻¹)`, viewed as symbols of order `m'`, vanish outside `Kᵢ`.
  have hTK (i : ι) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) :
      (Symbol.inclusion h.le ((A i).eval z⁻¹)).coefficient (x, ξ) = 0 := by
    rw [Symbol.coefficient_inclusion, WeakParameterSymbol.coefficient_eval]
    exact hAK i x hx ξ _
  refine continuousOn_chartSobolevQuantization he φ θ ψ hT fun i ↦ ?_
  -- Each `Aᵢ(z⁻¹)` is continuous in `z`, by the continuity of `Aᵢ` in the parameter.
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous fun z : {z : ℂ | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} ↦
      Symbol.inclusion h.le ((A i).eval (z : ℂ)⁻¹) :=
    ((A i).continuousOn_inclusion_eval h).comp_continuous
      (continuous_subtypeVal.inv₀ fun z ↦ z.property.1) fun z ↦ z.property.2 i
  exact Symbol.continuous_quantizeSobolev hcont (fun z ↦ hTK i z) s

end TauCeti
