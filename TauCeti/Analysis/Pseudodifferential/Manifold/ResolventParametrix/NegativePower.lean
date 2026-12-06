/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic

/-!
# Negative powers from Seeley's resolvent parametrix on a compact manifold

Let `D` be a real differential operator of order at most `2` on a compact manifold `M` modelled on
`ℝⁿ`, whose geometric principal symbol is negative definite (an operator of Laplace type such as
`1 - Δ`), and `P` its complexification. Seeley's resolvent parametrix of `P - z`
(`TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add`) is a sum
`G(z) u = ∑ᵢ (θᵢ · Op(Qᵢ(z)) (φᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ` of local parametrices in charts `eᵢ`, with
`(P - z) G(z) = 1 + V(z)` on smooth functions and remainders `V(z)` gaining `N` orders, uniformly
in the spectral parameter `z` down to `z = 0`. This file extends these operators to the Sobolev
spaces of `M`, as chart quantizations on the Sobolev scale (`TauCeti.chartSobolevQuantization`),
and uses them to describe the negative powers `A^{-σ}`, `0 < σ < 1`, of the realization `A` of `P`
in `L²(M, μ)` by Balakrishnan's integral.

**The parametrix on the Sobolev scale.** Seeley's parametrix `G(z) : H^r(M) → H^{r + 2}(M)` and
its remainder `V(z) : H^r(M) → H^{r + N}(M)` satisfy `(P - z) G(z) = 1 + V(z)` for every real `r`,
by density of the smooth functions. The remainders are bounded uniformly in `z`, and `G(z)`, as an
operator `H^r(M) → H^{r + 1}(M)`, depends continuously on `z`
(`TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`).

**Negative powers.** If `A` is self-adjoint, strictly positive and has compact resolvent, then for
`0 < σ < 1` and `2 s < N`,

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) G(-t) dt - S`

with `G(-t)` read in `L²(M, μ)` and `S : L²(M, μ) → H^{2 s}(M)` bounded
(`TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`). This is
the abstract statement
`TauCeti.IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub` applied to
these approximate resolvents, through its form for right parametrices on the Sobolev scale
(`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`). The remainders
`V(-t)` are continuous in `t` as operators into `H^{-1}(M)`, by the parametrix identity and the
continuity of `G`, and bounded into `H^N(M)`. Since the inclusion `H^N(M) ⊆ H^{2 s}(M)` is compact,
Ehrling's inequality makes them continuous into `H^{2 s}(M)`
(`TauCeti.continuousOn_chartSobolevInclusion_comp_of_sub_smul_eq_add`).

**Seeley's classical symbols.** Balakrishnan's integral passes inside the chart quantization: for
parameter-dependent symbols `bᵢ` with compact spatial support, the integral of the chart
quantizations of the `bᵢ(-t)` is the chart quantization of the Balakrishnan integrals `B_σ(bᵢ)`
of the symbols, read in `L²(M, μ)`
(`TauCeti.chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral_comp`). Applied to
the local Seeley parametrices `Qᵢ(z) = ψᵢ Bₙ,ᵢ(z)`, this writes `A^{-σ}` modulo `S` as the chart
quantization of the symbols `B_σ(ψᵢ Bₙ,ᵢ)` of order `-2 σ`. Each `Bₙ,ᵢ` is the truncation to `N`
terms of an asymptotic sum `Bᵢ` of Seeley's resolvent symbol, whose Balakrishnan integral is a
classical symbol `cᵢ` of order `-2 σ` with principal symbol `qᵢ(x, ξ) ^ (-σ)`, where `qᵢ` is the
principal symbol of the operator of Laplace type that agrees with `P` near the support of `ψᵢ`
(`TauCeti.ParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_cutoffExpansion`). The
difference `Bᵢ - Bₙ,ᵢ` has order `-2 - N`, so its Balakrishnan integral has order `-N - 2 σ` and
its chart quantization gains more than `2 s` orders. Hence for every `s ≥ 0`

`A^{-σ} = Op(ψ c) - S'`

with `Op(ψ c)` the chart quantization of the symbols `ψᵢ cᵢ` and `S' : L²(M, μ) → H^{2 s}(M)`
bounded (`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub`): modulo
operators gaining any prescribed number of orders, `A^{-σ}` is a classical pseudodifferential
operator of order `-2 σ` with principal symbol `q ^ (-σ)`.

## Main results

* `TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`: Seeley's
  resolvent parametrix on the Sobolev scale of a compact manifold.
* `TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`: the
  negative powers of the realization as Balakrishnan's integral of Seeley's parametrix, modulo an
  operator gaining `2 s < N` orders.
* `TauCeti.chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral_comp`: the chart
  quantization of Balakrishnan integrals of symbols is the Balakrishnan integral of the chart
  quantizations.
* `TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub`: the negative
  powers of the realization as chart quantizations of classical symbols of order `-2 σ` with
  principal symbol `q ^ (-σ)`, modulo an operator gaining `2 s` orders.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§9–11 (the resolvent parametrix and the complex powers).
* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by them*,
  Pacific J. Math. **10** (1960), 419–437.
-/

public section

noncomputable section

open Filter Finset Set TopologicalSpace OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Topology Distributions SchwartzMap NNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

/-! ### Seeley's resolvent parametrix on the Sobolev scale -/

section Parametrix

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- **From smooth functions to the Sobolev scale.** An identity `P ∘ G - z G = 1 + V` between
operators on smooth functions, with `G` and `V` chart quantizations of symbols `Qᵢ` of order `-2`
and `Tᵢ` of order `-N` and `P` the complexification of `D`, holds between their extensions to
`H^r(M)` for every real `r`. -/
private theorem chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {N : ℕ}
    {Q : ι → Symbol n ℂ ℂ (0 + -2)} (hQ : ∀ i, (Q i).HasCompactSpatialSupport)
    {T : ι → Symbol n ℂ ℂ (-N)} (hT : ∀ i, (T i).HasCompactSpatialSupport) {z : ℂ}
    (h : ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContMDiffMap.complexifyLinearMap D.val (∑ i, (e i).complexCutoffPullback (he i) (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (Q i).coefficient
          ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) -
        z • ∑ i, (e i).complexCutoffPullback (he i) (θ i)
          (ContMDiffMap.ofContDiff (quantizeSchwartzValue (Q i).coefficient
            ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
            (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      u + ∑ i, (e i).complexCutoffPullback (he i) (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i).coefficient
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) (r : ℝ) :
    chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val) (r - (0 + -2)) r ∘L
        chartSobolevQuantization he φ θ φ Q hQ r -
      z • (chartSobolevInclusion he φ (by norm_num) ∘L chartSobolevQuantization he φ θ φ Q hQ r) =
    1 + chartSobolevInclusion he φ (by simp) ∘L chartSobolevQuantization he φ θ ψ T hT r := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  have hP := complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self]
  rw [chartSobolevQuantization_toChartSobolevSpace he θ φ hφ,
    chartSobolevQuantization_toChartSobolevSpace he θ ψ hφ,
    chartSobolevExtension_toChartSobolevSpace_of_mem hP hφ (by norm_num)]
  simp only [LinearMap.rangeClosureMap_toRangeClosure]
  rw [← map_smul, ← map_sub, h u, map_add]

open ParameterSymbol in
/-- **Seeley's resolvent parametrix on the Sobolev scale.** Let `D` be a real differential operator
of order at most `2` on `M` whose geometric principal symbol is negative definite, `P` its
complexification, `φᵢ` cutoffs in charts `eᵢ` whose readings on `M` add up to `1`, `ψᵢ`, `θᵢ`
cutoffs as in `TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add`
and `N ≥ 1`, and read the Sobolev spaces `H^r(M)` through the `φᵢ`. On every open set `Λ` of
spectral parameters in a half plane `Re z ≤ r₀` as there, let `Qᵢ(z)` be the symbols `ψᵢ Bₙ,ᵢ(z)`
of the local Seeley parametrices and `G(z) : H^r(M) → H^{r + 2}(M)` their chart quantization
through the `φᵢ` and `θᵢ` (`TauCeti.chartSobolevQuantization`). Then there are symbols `Tᵢ(z)` of
order `-N` with compact spatial support such that, with `V(z) : H^r(M) → H^{r + N}(M)` their chart
quantization through the `ψᵢ` and `θᵢ`, for every real `r`:

* `(P - z) G(z) = 1 + V(z)` for `z ∈ Λ`, where `P : H^{r + 2}(M) → H^r(M)` is the extension of `P`;
* the operators `V(z)` are bounded uniformly in `z ∈ Λ`;
* `G(z)`, as an operator `H^r(M) → H^{r + 1}(M)`, depends continuously on `z ∈ Λ`. -/
theorem exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : ι → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : ι → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : ι → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ (he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic)
          (Q : ℂ → ι → Symbol n ℂ ℂ (0 + -2)) (hQ : ∀ z i, (Q z i).HasCompactSpatialSupport)
          (T : ℂ → ι → Symbol n ℂ ℂ (-N)) (hT : ∀ z i, (T z i).HasCompactSpatialSupport),
          (∀ z i, Q z i = ((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
            ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
              (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z) ∧
          (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ‖chartSobolevQuantization he φ θ ψ (T z) (hT z) r‖ ≤ C) ∧
          (∀ r : ℝ, ContinuousOn (fun z ↦ chartSobolevInclusion he φ (by norm_num) ∘L
            chartSobolevQuantization he φ θ φ (Q z) (hQ z) r :
              ℂ → chartSobolevSpace he φ r →L[ℂ] chartSobolevSpace he φ (r - -1)) Λ) ∧
          ∀ r : ℝ, ∀ z ∈ Λ,
            chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val)
                (r - (0 + -2)) r ∘L chartSobolevQuantization he φ θ φ (Q z) (hQ z) r -
              z • (chartSobolevInclusion he φ (by norm_num) ∘L
                chartSobolevQuantization he φ θ φ (Q z) (hQ z) r) =
            1 + chartSobolevInclusion he φ (by simp) ∘L
              chartSobolevQuantization he φ θ ψ (T z) (hT z) r := by
  obtain ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add hD he hφ hφψ hθψ hN
  refine ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ ↦ ?_⟩
  obtain ⟨he', T, hTψ, hTb, -, hT⟩ := hR h₁ h₂ Λ hΛ
  set B : ι → ParameterSymbol n Λ ℂ ℂ (0 + -2) := fun i ↦
    (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
      ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
        (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N) with hB
  -- The supports of the `ψᵢ` are compact, so symbols vanishing at the positions outside them have
  -- compact spatial support.
  set Kψ : ι → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hcs {k : ℝ} (i : ι) {a : Symbol n ℂ ℂ k}
      (ha : ∀ x ∉ tsupport (ψ i), ∀ ξ, a.coefficient (x, ξ) = 0) : a.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (Kψ i).isCompact, ha⟩
  -- The symbols of `Bᵢ` vanish at the positions outside the support of `ψᵢ`.
  have hBψ (i : ι) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : ((B i).toSymbol z).coefficient (x, ξ) = 0 := by
    by_cases hz : z ∈ Λ
    · simp [hB, hz, image_eq_zero_of_notMem_tsupport hx]
    · simp [(B i).toSymbol_of_notMem hz]
  have hQ (z : ℂ) (i : ι) : ((B i).toSymbol z).HasCompactSpatialSupport := hcs i (hBψ i z)
  -- Outside `Λ` the remainder symbols are replaced by `0`, so that they always have compact
  -- spatial support.
  classical
  set T' : ℂ → ι → Symbol n ℂ ℂ (-N) := fun z i ↦ if z ∈ Λ then T i z else 0 with hT'
  have hT'ψ (i : ι) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : (T' z i).coefficient (x, ξ) = 0 := by
    by_cases hz : z ∈ Λ
    · simp [hT', hz, hTψ i z hz x hx ξ]
    · simp [hT', hz]
  have hTc (z : ℂ) (i : ι) : (T' z i).HasCompactSpatialSupport := hcs i (hT'ψ i z)
  refine ⟨he', fun z i ↦ (B i).toSymbol z, hQ, T', hTc, fun z i ↦ rfl, fun r ↦ ?_, fun r ↦ ?_,
    fun r z hz ↦ ?_⟩
  · -- The operators `Op(Tᵢ(z))` are bounded uniformly in `z ∈ Λ`, by the seminorms of `Tᵢ(z)`.
    refine exists_forall_norm_chartSobolevQuantization_le he φ θ ψ hTc Kψ (fun z _ i ↦ hT'ψ i z)
      (fun i β ↦ ?_) r
    obtain ⟨M, hM⟩ := hTb i (Kψ i) β []
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [hT', ite_eq_left (show z ∈ Λ from hz)]
    exact hM ⟨⟨z, hz⟩, rfl⟩
  · exact continuousOn_chartSobolevInclusion_comp_chartSobolevQuantization_toSymbol he φ θ φ hφ B
      (by norm_num) hQ Kψ hBψ r
  · -- On smooth functions this is the parametrix identity on `M`.
    have hTz : T' z = fun i ↦ T i z := funext fun i ↦ by simp [hT', hz]
    simp only [hTz]
    exact chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add he hφ (hQ z)
      (fun i ↦ hcs i (hTψ i z hz)) (hT z hz) r

end Parametrix

/-! ### Negative powers -/

section NegativePower

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

open ParameterSymbol in
/-- **Negative powers from Seeley's resolvent parametrix.** Let `D`, `P`, the charts and the
cutoffs be as in
`TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`, let `μ` be a
finite measure on the compact manifold `M` with a smooth positive density, and suppose that the
realization `A` of `P` in `L²(M, μ)` with domain `H²(M)` is self-adjoint, strictly positive and has
compact resolvent. Let `0 < σ < 1` and `s ≥ 0` with `2 s < N`. Then on an open set `Λ` of spectral
parameters containing the closed negative real axis the local Seeley parametrices are defined, and
with `G(z) : H⁰(M) → H²(M)` the chart quantization of their symbols `Qᵢ(z)`, read in `L²(M, μ)`,
there is a bounded operator `S : L²(M, μ) → H^{2 s}(M)` with

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) G(-t) dt - S`. -/
theorem exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) (s : ℝ≥0) {N : ℕ} (hsN : (s : ℝ) * 2 < N) :
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : ι → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : ι → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : ι → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∃ (Λ : Opens ℂ) (_ : ∀ t : ℝ, 0 ≤ t → -(t : ℂ) ∈ Λ)
        (he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic)
        (Q : ℂ → ι → Symbol n ℂ ℂ (0 + -2)) (hQ : ∀ z i, (Q z i).HasCompactSpatialSupport),
        (∀ z i, Q z i = ((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
            (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z) ∧
        ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
          (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
              (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ =
            (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) •
              (chartSobolevToLp μ he φ hμ hφ (by norm_num) ∘L
                chartSobolevQuantization he φ θ φ (Q (-t)) (hQ (-t)) 0 ∘L
                  ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) -
              chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S := by
  have hN : N ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at hsN
    linarith [s.coe_nonneg]
  set P := ContMDiffMap.complexifyLinearMap D.val
  have hP : P ∈ classicalPseudodifferentialOperators 2 :=
    complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property
  have hPe : IsClassicalElliptic 2 P := by
    have h2 := fun x ↦
      (isClassicalEllipticAt_complexifyLinearMap_iff D.property x).2 fun ξ hξ ↦ (hD x ξ hξ).ne
    rw [Nat.cast_ofNat] at h2
    exact isClassicalElliptic_iff.2 h2
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add he hD hφ hφψ hθψ hN
  -- The half plane `Re z < r₀` contains the closed negative real axis.
  set r₀ : ℝ := min (1 / 8) (μ' / 4)
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  set Λ : Opens ℂ := ⟨{z | z.re < r₀}, isOpen_lt Complex.continuous_re continuous_const⟩
  have hΛ (t : ℝ) (ht : 0 ≤ t) : -(t : ℂ) ∈ Λ := by
    simp only [Λ, Opens.mem_mk, mem_ofPred_eq, Complex.neg_re, Complex.ofReal_re]
    linarith
  obtain ⟨he', Q, hQ, T, hT, hQdef, hTb, hcont, hid⟩ :=
    hR (r₀ := r₀) (by linarith [min_le_left (1 / 8 : ℝ) (μ' / 4)])
      (by linarith [min_le_right (1 / 8 : ℝ) (μ' / 4)]) Λ fun z hz ↦ hz.le
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ, he', Q, hQ, hQdef, ?_⟩
  obtain ⟨C, hC⟩ := hTb 0
  exact hPe.exists_negPow_eq_integral_sub_of_sub_smul_eq_add hA h hpos hP hker s hσ hσ1
    (by norm_num : (2 : ℝ) ≤ 0 - (0 + -2)) (by norm_num)
    (by norm_num : (0 - -1 : ℝ) ≤ 0 - (0 + -2)) (by norm_num) (by linarith)
    (fun t ht ↦ hΛ t ht.le) (G := fun z ↦ chartSobolevQuantization he φ θ φ (Q z) (hQ z) 0)
    (V := fun z ↦ chartSobolevQuantization he φ θ ψ (T z) (hT z) 0) (hid 0) hC (hcont 0)

end NegativePower

/-! ### Seeley's classical symbols of the negative powers -/

section ClassicalSymbol

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

include hφ in
/-- Raising the order of the symbols of a chart quantization does not change its image in `L²`. -/
private theorem chartSobolevToLp_comp_chartSobolevQuantization_inclusion {m m' : ℝ} (h : m ≤ m')
    (T : ι → Symbol n ℂ ℂ m) (hT : ∀ i, (T i).HasCompactSpatialSupport)
    (hT' : ∀ i, (Symbol.inclusion h (T i)).HasCompactSpatialSupport) {r : ℝ}
    (hr : 0 ≤ r - m') :
    chartSobolevToLp μ he φ hμ hφ hr ∘L
        chartSobolevQuantization he φ θ ψ (fun i ↦ Symbol.inclusion h (T i)) hT' r =
      chartSobolevToLp μ he φ hμ hφ (hr.trans (by linarith)) ∘L
        chartSobolevQuantization he φ θ ψ T hT r := by
  have hι : chartSobolevToLp μ he φ hμ hφ hr ∘L chartSobolevInclusion he φ (sub_le_sub_left h r) =
      chartSobolevToLp μ he φ hμ hφ (hr.trans (by linarith)) :=
    ContinuousLinearMap.ext fun x ↦
      chartSobolevToLp_chartSobolevInclusion he φ hμ hφ hr (sub_le_sub_left h r) x
  rw [← chartSobolevInclusion_comp_chartSobolevQuantization he θ ψ hφ h T hT hT' r,
    ← ContinuousLinearMap.comp_assoc, hι]

/-- The chart quantization followed by `H^{r - m}(M) ⊆ L²` is a sum over the charts of the operators
`Op(Tᵢ)` between fixed operators. -/
private theorem chartSobolevToLp_comp_chartSobolevQuantization_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {m : ℝ} (T : ι → Symbol n ℂ ℂ m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) {r : ℝ} (hr : 0 ≤ r - m)
    (E : X →L[ℂ] chartSobolevSpace he φ r) :
    chartSobolevToLp μ he φ hμ hφ hr ∘L chartSobolevQuantization he φ θ ψ T hT r ∘L E =
      ∑ i, (chartSobolevToLp μ he φ hμ hφ hr ∘L chartSobolevPullback he φ (he i) (θ i) (r - m)) ∘L
        (T i).quantizeSobolev (hT i) r ∘L (chartSobolevReading he φ (he i) (ψ i) r ∘L E) := by
  simp only [chartSobolevQuantization_def, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_assoc]

include hφ in
/-- **Balakrishnan's formula for chart quantizations, read in `L²`.** Let `bᵢ` be
parameter-dependent symbols of order `m` vanishing at the positions outside compact sets `Kᵢ`,
on a set of spectral parameters containing the closed negative real axis, and let `σ < 1` with
`m - 2 σ + 2 < 0`. Then, as operators `X → L²(M, μ)` for any `R : X → H^r(M)` with `r ≥ 0`, the
chart quantization of the Balakrishnan integrals `B_σ(bᵢ)` is the Balakrishnan integral of the
chart quantizations of the `bᵢ(-t)`:

`Op(B_σ(b)) R = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) Op(b(-t)) R dt`. -/
theorem chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ : Opens ℂ} {m σ : ℝ}
    (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : m - 2 * σ + 2 < 0)
    (b : ι → ParameterSymbol n Λ ℂ ℂ m) (K : ι → Compacts (CoordinateSpace n))
    (hb : ∀ i, ∀ x ∉ K i, ∀ ξ z, (b i).coefficient ((x, ξ), z) = 0) {r : ℝ} (hr : 0 ≤ r)
    (R : X →L[ℂ] chartSobolevSpace he φ r) :
    chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L chartSobolevQuantization he φ θ ψ
        (fun i ↦ (b i).balakrishnanIntegral hΛ hσ hm)
        (fun i ↦ (b i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact
          (hb i)) r ∘L R =
      (Real.sin (Real.pi * σ) / Real.pi) • ∫ t in Ioi (0 : ℝ), t ^ (-σ) •
        (chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L chartSobolevQuantization he φ θ ψ
          (fun i ↦ (b i).toSymbol (-(t : ℂ)))
          (fun i ↦ (b i).hasCompactSpatialSupport_toSymbol _ (K i).isCompact
            fun x hx ξ ↦ hb i x hx ξ _) r ∘L R) := by
  -- View all symbols as symbols of order `0`, and split the chart quantizations over the charts.
  rw [← ContinuousLinearMap.comp_assoc,
    ← chartSobolevToLp_comp_chartSobolevQuantization_inclusion hμ he hφ hm.le _ _
      (fun i ↦ (((b i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact
        (hb i)).inclusion hm.le)) (by linarith),
    ContinuousLinearMap.comp_assoc, chartSobolevToLp_comp_chartSobolevQuantization_comp,
    ParameterSymbol.sum_comp_quantizeSobolev_balakrishnanIntegral_comp hΛ hσ hm b hm le_rfl K hb]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← ContinuousLinearMap.comp_assoc,
    ← chartSobolevToLp_comp_chartSobolevQuantization_inclusion hμ he hφ (by linarith : m ≤ 0) _ _
      (fun i ↦ ((b i).hasCompactSpatialSupport_toSymbol _ (K i).isCompact
        fun x hx ξ ↦ hb i x hx ξ _).inclusion (by linarith)) (by linarith),
    ContinuousLinearMap.comp_assoc, chartSobolevToLp_comp_chartSobolevQuantization_comp]
  -- The two sides differ only in the proofs of the order inequalities.
  rfl

open ParameterSymbol in
/-- Multiplication by a smooth function `g` of the position, as a parameter-dependent symbol,
vanishes at the positions outside the support of `g`. -/
private theorem coefficient_ofSpatial_smul_eq_zero {Λ : Opens ℂ} {g : CoordinateSpace n → ℝ}
    (hg : ContDiff ℝ ∞ g) {x : CoordinateSpace n} (hx : x ∉ tsupport g) (ξ : CoordinateSpace n)
    (z : ℂ) : (ofSpatial (Λ := Λ) (fun x ↦ g x • ContinuousLinearMap.id ℂ ℂ)
      (hg.smul contDiff_const)).coefficient ((x, ξ), z) = 0 := by
  by_cases hz : z ∈ Λ
  · simp [hz, image_eq_zero_of_notMem_tsupport hx]
  · exact coefficient_of_notMem _ _ hz

open ParameterSymbol in
/-- Composed on the left with a fixed `Ψ`, an asymptotic sum `B` of the formal right inverse of an
expansion of order `2` differs from its truncation to the first `N` terms by a symbol of order
`-2 - N`, which vanishes wherever `Ψ` does. -/
private theorem exists_comp_eq_comp_expansionRightParametrix_add {Λ : Opens ℂ}
    {a : (j : ℕ) → ParameterSymbol n Λ ℂ ℂ (2 - j)} (ha : (a 0).IsElliptic)
    {B : ParameterSymbol n Λ ℂ ℂ (-2)}
    (hB : IsAsymptoticSum (m := fun j : ℕ ↦ -2 - j) (inclusion (by simp) B)
      (expansionRightInverseTerms a ha))
    (Ψ : ParameterSymbol n Λ ℂ ℂ 0) (N : ℕ) :
    ∃ d : ParameterSymbol n Λ ℂ ℂ (0 + (-2 - N)),
      Ψ.comp B = Ψ.comp (expansionRightParametrix a ha N) +
        inclusion (by linarith [N.cast_nonneg (α := ℝ)]) d ∧
      ∀ p, Ψ.coefficient p = 0 → d.coefficient p = 0 := by
  obtain ⟨r, hr⟩ := isAsymptoticSum_iff.1 hB N
  refine ⟨Ψ.comp r, coefficient_injective (funext fun p ↦ ?_), fun p hp ↦ by simp [hp]⟩
  have hp := congrFun hr p
  simp only [coefficient_inclusion, Pi.sub_apply, Finset.sum_apply] at hp
  simp [← hp, ContinuousLinearMap.comp_sub, Finset.sum_apply]

include hφ in
/-- If an operator `A` is Balakrishnan's integral of the chart quantizations of the symbols
`bᵢ(-t)`, up to a remainder `S` into `H^r(M)`, and the symbols `Tᵢ` are `B_σ(bᵢ) + B_σ(dᵢ)`, then
`A` is the chart quantization of the `Tᵢ` up to `S` and the chart quantization of the `B_σ(dᵢ)`,
which maps into `H^r(M)` as soon as `r` is at most the order gained by the `B_σ(dᵢ)`. -/
private theorem eq_chartSobolevQuantization_sub_of_eq_integral_sub {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Λ : Opens ℂ} {σ m m' k r : ℝ}
    (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) (hσ : σ < 1) (hm : m - 2 * σ + 2 < 0)
    (hm' : m' - 2 * σ + 2 < 0) (b : ι → ParameterSymbol n Λ ℂ ℂ m)
    (d : ι → ParameterSymbol n Λ ℂ ℂ m') (K : ι → Compacts (CoordinateSpace n))
    (hbK : ∀ i, ∀ x ∉ K i, ∀ ξ z, (b i).coefficient ((x, ξ), z) = 0)
    (hdK : ∀ i, ∀ x ∉ K i, ∀ ξ z, (d i).coefficient ((x, ξ), z) = 0)
    (T : ι → Symbol n ℂ ℂ k) (hT : ∀ i, (T i).HasCompactSpatialSupport) (hk : k ≤ 0)
    (hbk : m - 2 * σ + 2 ≤ k) (hdk : m' - 2 * σ + 2 ≤ k)
    (hsplit : ∀ i, T i = Symbol.inclusion hbk ((b i).balakrishnanIntegral hΛ hσ hm) +
      Symbol.inclusion hdk ((d i).balakrishnanIntegral hΛ hσ hm'))
    (hr : 0 ≤ r) (hrd : r ≤ 0 - (m' - 2 * σ + 2)) (E : X →L[ℂ] chartSobolevSpace he φ 0)
    {A : X →L[ℂ] Lp ℂ 2 μ} {S : X →L[ℂ] chartSobolevSpace he φ r}
    (hA : A = (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-σ) •
      (chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L chartSobolevQuantization he φ θ ψ
        (fun i ↦ (b i).toSymbol (-(t : ℂ))) (fun i ↦ (b i).hasCompactSpatialSupport_toSymbol _
          (K i).isCompact fun x hx ξ ↦ hbK i x hx ξ _) 0 ∘L E)) -
      chartSobolevToLp μ he φ hμ hφ hr ∘L S) :
    A = chartSobolevToLp μ he φ hμ hφ (by linarith) ∘L
        chartSobolevQuantization he φ θ ψ T hT 0 ∘L E -
      chartSobolevToLp μ he φ hμ hφ hr ∘L (chartSobolevInclusion he φ hrd ∘L
        chartSobolevQuantization he φ θ ψ (fun i ↦ (d i).balakrishnanIntegral hΛ hσ hm')
          (fun i ↦ (d i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm' (K i).isCompact
            (hdK i)) 0 ∘L E + S) := by
  have hbc (i : ι) := (b i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm
    (K i).isCompact (hbK i)
  have hdc (i : ι) := (d i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm'
    (K i).isCompact (hdK i)
  rw [hA, ← chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral_comp hμ he hφ hΛ
    hσ hm b K hbK le_rfl E]
  -- Split the `Tᵢ`, and view each part as a symbol of its own order.
  obtain rfl : T = fun i ↦ Symbol.inclusion hbk ((b i).balakrishnanIntegral hΛ hσ hm) +
      Symbol.inclusion hdk ((d i).balakrishnanIntegral hΛ hσ hm') := funext hsplit
  rw [chartSobolevQuantization_add he φ θ ψ _ _ (fun i ↦ (hbc i).inclusion _)
      (fun i ↦ (hdc i).inclusion _), ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  simp only [← ContinuousLinearMap.comp_assoc]
  rw [chartSobolevToLp_comp_chartSobolevQuantization_inclusion hμ he hφ _ _ hbc,
    chartSobolevToLp_comp_chartSobolevQuantization_inclusion hμ he hφ _ _ hdc]
  have hι : chartSobolevToLp μ he φ hμ hφ hr ∘L chartSobolevInclusion he φ hrd =
      chartSobolevToLp μ he φ hμ hφ (by linarith) :=
    ContinuousLinearMap.ext fun x ↦ chartSobolevToLp_chartSobolevInclusion he φ hμ hφ hr hrd x
  rw [← hι]
  simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add]
  abel

open ParameterSymbol in
/-- **The negative powers are chart quantizations of Seeley's classical symbols.** Let `D`, `P`,
the charts and the cutoffs, `μ` and the realization `A` of `P` in `L²(M, μ)` with domain `H²(M)` be
as in `TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`, with
`A` self-adjoint, strictly positive and with compact resolvent, and let `0 < σ < 1` and `s ≥ 0`.
In each chart `eᵢ`, `P` agrees near the support of `ψᵢ` with an operator `P'ᵢ` of Laplace type on
`ℝⁿ` whose principal symbol is `qᵢ(x, ξ) ≥ μ' ‖ξ‖²`. Then there are classical symbols `cᵢ` of order
`-2 σ` with principal symbol `qᵢ(x, ξ) ^ (-σ)` at the frequencies `‖ξ‖ > 2`, and a bounded operator
`S : L²(M, μ) → H^{2 s}(M)`, such that

`A^{-σ} = Op(ψ c) - S`,

where `Op(ψ c) : L²(M, μ) → H^{2 σ}(M) ⊆ L²(M, μ)` is the chart quantization through the `φᵢ` and
the `θᵢ` (`TauCeti.chartSobolevQuantization`) of the symbols `Tᵢ = ψᵢ cᵢ`. The `cᵢ` are the
Balakrishnan integrals of asymptotic sums of Seeley's resolvent symbols of the `P'ᵢ`; this data may
depend on `s`. -/
theorem exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub
    {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) (s : ℝ≥0) :
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : ι → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : ι → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : ι → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (_ : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (_ : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∃ (c : ι → ClassicalSymbol n ℂ ℂ (-2 - 2 * σ + 2))
        (T : ι → Symbol n ℂ ℂ (-2 - 2 * σ + 2)) (hT : ∀ i, (T i).HasCompactSpatialSupport),
        (∀ i x ξ, 2 < ‖ξ‖ → (c i).principal.coefficient (x, ξ) =
          (q i (x, ξ) ^ (-(σ : ℝ)) : ℝ) • ContinuousLinearMap.id ℂ ℂ) ∧
        (∀ i x ξ, (T i).coefficient (x, ξ) = ψ i x • (c i).toSymbol.coefficient (x, ξ)) ∧
        ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
          (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
              (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ =
            chartSobolevToLp μ he φ hμ hφ (by linarith [σ.coe_nonneg]) ∘L
                chartSobolevQuantization he φ θ φ T hT 0 ∘L
                  (chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm.toContinuousLinearMap -
              chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S := by
  obtain ⟨N, hsN⟩ : ∃ N : ℕ, (s : ℝ) * 2 < N := exists_nat_gt _
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ, he', Q, hQ, hQdef, S, hS⟩ :=
    exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub hμ he hφ hD
      hφψ hθψ hA h hpos hker hσ hσ1 s hsN
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, ?_⟩
  have hΛ' (t : ℝ) (ht : t ≤ 0) : (t : ℂ) ∈ Λ := by simpa using hΛ (-t) (by linarith)
  have hσ1' : (σ : ℝ) < 1 := hσ1
  have hm : (-2 : ℝ) - 2 * σ + 2 < 0 := by linarith [NNReal.coe_pos.2 hσ]
  have hm₀ : (0 + -2 : ℝ) - 2 * σ + 2 < 0 := by linarith
  choose B c hB hc hprin using fun i ↦ exists_classicalSymbol_balakrishnanIntegral_cutoffExpansion
    (s' i) (v' i) (b' i) (hb' i) (hk' i) hΛ' hσ1' hm (he' i)
    (fun x ξ hξ ↦ lt_of_lt_of_le (by positivity) (hq i x ξ)) (hpq i)
  set Ψ : ι → ParameterSymbol n Λ ℂ ℂ 0 := fun i ↦ ofSpatial
    (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ i).contDiff.smul contDiff_const) with hΨ
  choose d hd hd0 using fun i ↦
    exists_comp_eq_comp_expansionRightParametrix_add (he' i) (hB i) (Ψ i) N
  -- The symbols `Ψᵢ ∘ ·` vanish at the positions outside the support of `ψᵢ`.
  set K : ι → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hΨ0 (i : ι) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) (z : ℂ) :
      (Ψ i).coefficient ((x, ξ), z) = 0 := coefficient_ofSpatial_smul_eq_zero (ψ i).contDiff hx ξ z
  set b := fun i ↦ (Ψ i).comp (expansionRightParametrix
    (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N) with hbdef
  have hbK (i : ι) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) (z : ℂ) :
      (b i).coefficient ((x, ξ), z) = 0 := by simp [hbdef, hΨ0 i x hx ξ z]
  have hdK (i : ι) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) (z : ℂ) :
      (d i).coefficient ((x, ξ), z) = 0 := hd0 i _ (hΨ0 i x hx ξ z)
  have hmd : (0 + (-2 - N) : ℝ) - 2 * σ + 2 < 0 := by linarith [N.cast_nonneg (α := ℝ)]
  set T : ι → Symbol n ℂ ℂ (-2 - 2 * σ + 2) := fun i ↦ Symbol.inclusion (le_of_eq (by ring))
    (((Ψ i).comp (B i)).balakrishnanIntegral hΛ' hσ1' hm₀) with hTdef
  have hT (i : ι) : (T i).HasCompactSpatialSupport :=
    (((Ψ i).comp (B i)).hasCompactSpatialSupport_balakrishnanIntegral hΛ' hσ1' hm₀ (K i).isCompact
      fun x hx ξ z ↦ by simp [hΨ0 i x hx ξ z]).inclusion _
  -- `T` splits into the integral of the truncated parametrix and a symbol of order `-N - 2 σ`.
  have hsplit (i : ι) : T i = Symbol.inclusion (le_of_eq (by ring))
      ((b i).balakrishnanIntegral hΛ' hσ1' hm₀) +
        Symbol.inclusion (by linarith [N.cast_nonneg (α := ℝ)])
          ((d i).balakrishnanIntegral hΛ' hσ1' hmd) :=
    Symbol.ext (by simp [hTdef, hbdef, hd i])
  refine ⟨c, T, hT, hprin, fun i x ξ ↦ ?_, ?_⟩
  · rw [hc i, hTdef, Symbol.coefficient_inclusion, hΨ,
      coefficient_balakrishnanIntegral_ofSpatial_smul_comp hΛ' hσ1' hm (ψ i).contDiff]
  · -- The remainder `S` gains `2 s < N` orders, and so does the integral of the `dᵢ`.
    obtain rfl : Q = fun z i ↦ (b i).toSymbol z := funext fun z ↦ funext fun i ↦ hQdef z i
    exact ⟨_, eq_chartSobolevQuantization_sub_of_eq_integral_sub hμ he hφ hΛ' hσ1' hm₀ hmd b d K
      hbK hdK T hT (by linarith) _ _ hsplit (by positivity) (by linarith) _ hS⟩

end ClassicalSymbol

end TauCeti
