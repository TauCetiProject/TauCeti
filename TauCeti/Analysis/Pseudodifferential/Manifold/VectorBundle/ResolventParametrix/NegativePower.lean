/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.ApproximateResolvent
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification

/-!
# Negative powers from Seeley's resolvent parametrix on a vector bundle

Let `P : Γ(V) → Γ(V)` be a real differential operator of order at most `2` on the smooth sections
of a real vector bundle `V` over a compact manifold `M` modelled on `ℝⁿ`, whose geometric principal
symbol is a negative scalar at every nonzero covector, such as an operator of Laplace type
`1 + ∇*∇`. Let `g` be a smooth Riemannian metric on `V`, `μ` a finite measure on `M` with a smooth
positive density, and `A` the realization of the complexification `P_ℂ` in `L²(ℂ ⊗ V, μ)` for the
Hermitian metric of the complexification of `g`
(`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`), with domain
`H²(M; ℂ ⊗ V)`. This file describes the negative powers `A^{-σ}`, `0 < σ < 1`, of `A` when it is
self-adjoint, strictly positive and has compact resolvent, through Seeley's resolvent parametrix
`G(z)` of `P - z` on the Sobolev scale of `ℂ ⊗ V`, in the namespace `TauCeti`:
`exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`.
It is the bundle form of the description of the negative powers of a scalar operator of Laplace
type in `TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower`.

**Negative powers as Balakrishnan integrals.** For `s ≥ 0` and parametrices with `N > 2 s` terms,

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) G(-t) dt - S`

with `G(-t)` read in `L²(ℂ ⊗ V, μ)` and `S : L²(ℂ ⊗ V, μ) → H^{2 s}(M; ℂ ⊗ V)` bounded, in the
namespace `TauCeti`:
`exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub`.
This is Balakrishnan's formula for right parametrices on the Sobolev scale of a Hermitian bundle,
`TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`, applied to
Seeley's parametrix, whose remainders are bounded uniformly in `z` and which depends continuously
on `z`.

**Seeley's symbol of the negative powers.** Balakrishnan's integral passes through the chart
quantization between vector bundles: read from `L²(E, μ)` to `L²(F, μ)`, the chart quantization of
the Balakrishnan integrals `B_σ(Bᵢ)` of parameter-dependent symbols `Bᵢ`
(`TauCeti.ParameterSymbol.balakrishnanIntegral`) is the Balakrishnan integral of the chart
quantizations of the `Bᵢ(-t)`
(`TauCeti.sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_balakrishnanIntegral`,
for any Hermitian bundles `E` and `F`). Hence

`A^{-σ} = Op(B_σ(B)) - S`,

where the `B_σ(Bᵢ)` are the matrix symbols of order `-2 σ` that Seeley's construction assigns to
`A^{-σ}` in the charts, transported to the model fibre `F_ℂ` along the complexified basis
(`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`).

**The Hermitian structure.** The fibres `ℂ ⊗[ℝ] V x` carry the vector bundle structures of the
complexification, and the norm and Hermitian inner product of the complexified metric are data
depending on `g` (`Bundle.ContMDiffRiemannianMetric.complexificationNormedAddCommGroup`), not
instances. The statements about `L²(ℂ ⊗ V, μ)` install them, together with the real structures
that the `L²` theory reads off the complex ones by restricting scalars; these agree
definitionally with those of the complexification, whose real vector bundle structures they
reuse.

## Main results

All in the namespace `TauCeti`:

* `sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_balakrishnanIntegral`:
  the chart quantization between vector bundles of Balakrishnan integrals of symbols is the
  Balakrishnan integral of their chart quantizations, on `L²`.
* `exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub`:
  the negative powers of the realization of a complexified operator of Laplace type as
  Balakrishnan's integral of Seeley's parametrix, modulo an operator gaining `2 s < N` orders.
* `exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`:
  the negative powers as the chart quantization of Seeley's symbol, modulo an operator gaining
  `2 s < N` orders.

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

open Bundle Filter Finset Set TopologicalSpace OpenPartialHomeomorph MeasureTheory TauCeti
open scoped ContDiff Manifold Topology Distributions SchwartzMap TensorProduct NNReal

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)

namespace TauCeti

/-! ### Balakrishnan integrals of chart quantizations on `L²` -/

section Balakrishnan

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ ν ϖ γ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ϖ] [Fintype γ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (t : κ → Trivialization V (π V E))
  [∀ i, MemTrivializationAtlas (t i)] (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis ι ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ν → Trivialization W (π W F))
  [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis ϖ ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {c : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ ψ₀ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (s : γ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (s i)]
  (ρ₀ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (s i).baseSet)
  (s' : γ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (s' i)]
  (χ₀ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : ∀ i, tsupport (χ₀ i) ⊆ (s' i).baseSet)
  {Λ : Opens ℂ} {m σ : ℝ} (hΛ : ∀ τ : ℝ, τ ≤ 0 → (τ : ℂ) ∈ Λ) (hσ : σ < 1)
  (hm : m - 2 * σ + 2 < 0) (B : γ → ParameterSymbol n Λ V W m)
  (K : γ → Compacts (CoordinateSpace n))
  (hBK : ∀ i, ∀ x ∉ K i, ∀ ξ z, (B i).coefficient ((x, ξ), z) = 0)

include hψ hρψ hφ hχφ hσ hm hBK in
/-- **Balakrishnan's formula for chart quantizations between vector bundles on `L²`.** Let `Bᵢ`
be parameter-dependent symbols of order `m` with values in `V →L[ℂ] W`, on a set `Λ` of spectral
parameters containing the closed negative real axis, vanishing at the positions outside compact
sets `Kᵢ`, and let `σ < 1` with `m - 2 σ + 2 < 0`. Read from `L²(E, μ)` to `L²(F, μ)`, the chart
quantization of their Balakrishnan integrals `B_σ(Bᵢ)`
(`TauCeti.ParameterSymbol.balakrishnanIntegral`), symbols of order `m - 2 σ + 2`, is the
Balakrishnan integral of the chart quantizations `G(-t)` of the symbols `Bᵢ(-t)`:

`Op(B_σ(B)) = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) G(-t) dt`,

a Bochner integral of bounded operators `L²(E, μ) → L²(F, μ)`. This is the bundle form of
`TauCeti.chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral`, and the `L²` reading
of `TauCeti.comp_sectionChartSobolevQuantization_balakrishnanIntegral_comp`. -/
theorem sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_balakrishnanIntegral :
    sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
        (by linarith : (0 : ℝ) ≤ 0 - (m - 2 * σ + 2)) ∘L
        sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
          (fun i ↦ (B i).balakrishnanIntegral hΛ hσ hm)
          (fun i ↦ (B i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact
            (hBK i)) 0 ∘L
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm :
          LpSection ℂ V E 2 μ →L[ℂ] _) =
      (Real.sin (Real.pi * σ) / Real.pi) • ∫ τ in Ioi (0 : ℝ), τ ^ (-σ) •
        (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
            (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀
            hχ₀ (fun i ↦ (B i).toSymbol (-(τ : ℂ)))
            (fun i ↦ (B i).hasCompactSpatialSupport_toSymbol _ (K i).isCompact
              fun x hx ξ ↦ hBK i x hx ξ _) 0 ∘L
          ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm :
            LpSection ℂ V E 2 μ →L[ℂ] _)) := by
  -- Both sides are read at the common order `m' = (m - 2 σ + 2) / 2`, at which the formula
  -- between the Sobolev spaces holds.
  set m' := (m - 2 * σ + 2) / 2 with hm'def
  have hm' : m - 2 * σ + 2 < m' := by linarith
  have hm'0 : m' ≤ 0 := by linarith
  have hT {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
      sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ h₁ ∘L
          sectionChartSobolevInclusion he' φ t' χ hχ b' h =
        sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ (h₁.trans h) :=
    ContinuousLinearMap.ext fun x ↦
      sectionChartSobolevToLpSection_sectionChartSobolevInclusion he' φ t' χ hχ b' hμ hφ hχφ h₁ h x
  have hKt (τ : ℝ) (i : γ) := (B i).hasCompactSpatialSupport_toSymbol (-(τ : ℂ)) (K i).isCompact
    fun x hx ξ ↦ hBK i x hx ξ _
  have hKσ (i : γ) :=
    (B i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact (hBK i)
  have hL : sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
        (by linarith : (0 : ℝ) ≤ 0 - (m - 2 * σ + 2)) ∘L
        sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
          (fun i ↦ (B i).balakrishnanIntegral hΛ hσ hm) hKσ 0 =
      sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ (by linarith : (0 : ℝ) ≤ 0 - m')
        ∘L sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
          (fun i ↦ Symbol.inclusion hm'.le ((B i).balakrishnanIntegral hΛ hσ hm))
          (fun i ↦ (hKσ i).inclusion hm'.le) 0 := by
    rw [← sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t'
      χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ hm'.le _ hKσ (fun i ↦ (hKσ i).inclusion hm'.le) 0,
      ← ContinuousLinearMap.comp_assoc, hT]
  have hR (τ : ℝ) : sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
        (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
          (fun i ↦ (B i).toSymbol (-(τ : ℂ))) (hKt τ) 0 =
      sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ (by linarith : (0 : ℝ) ≤ 0 - m')
        ∘L sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
          (fun i ↦ Symbol.inclusion (m' := m') (by linarith) ((B i).toSymbol (-(τ : ℂ))))
          (fun i ↦ (hKt τ i).inclusion (by linarith)) 0 := by
    rw [← sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t'
      χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ (by linarith) _ (hKt τ)
      (fun i ↦ (hKt τ i).inclusion (by linarith)) 0, ← ContinuousLinearMap.comp_assoc, hT]
  -- Pass to the order `m'`, where this is
  -- `TauCeti.comp_sectionChartSobolevQuantization_balakrishnanIntegral_comp`.
  simp only [← ContinuousLinearMap.comp_assoc, hL, hR]
  simp only [ContinuousLinearMap.comp_assoc]
  exact comp_sectionChartSobolevQuantization_balakrishnanIntegral_comp he ψ t ρ hρ b he' φ t' χ hχ
    b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ hΛ hσ hm B hm' hm'0 K hBK 0 _ _

end Balakrishnan

/-! ### Negative powers of complexified operators of Laplace type -/

section Complexification

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
  (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2}

/-- The isomorphism `ℂ^ι ≃ F_ℂ` of the coordinates along the complexified basis `b`. -/
local notation "𝔟" => b.complexification.equivFunL.symm

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr 𝔟 𝔟 :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

/-- The realization in `L²(ℂ ⊗ V, μ)`, for the Hermitian metric of the complexification of `g`, of
the complexification of `P`, with domain `H²(M; ℂ ⊗ V)`. -/
local notation "𝒜" =>
  sectionChartSobolevRealization hμ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀ hρ₀φ₀ he₀ φ₀ t₀ ρ₀
    hρ₀ b.complexification hφ₀ hρ₀φ₀ (ContMDiffSection.complexifyLinearMap P.val)
    (zero_le_two : (0 : ℝ) ≤ 2)

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- A real differential operator of order at most `2` on `V` whose geometric principal symbol is a
negative scalar at every nonzero covector has an elliptic complexification of order `2`. -/
private theorem isSectionClassicalElliptic_complexifyLinearMap_of_sectionPrincipalSymbol_eq_smul
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id) :
    IsSectionClassicalElliptic 2 (ContMDiffSection.complexifyLinearMap P.val) := by
  refine (isSectionClassicalElliptic_complexifyLinearMap_iff P.property).2
    (isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_iff.2 fun _ ξ hξ ↦ ?_)
  obtain ⟨q, hq, hPq⟩ := hP x ξ hξ
  rw [hPq]
  exact ⟨smul_right_injective _ hq.ne, fun v ↦ ⟨q⁻¹ • v, by simp [smul_smul, hq.ne]⟩⟩

open ParameterSymbol in
/-- **Negative powers on a vector bundle from Seeley's resolvent parametrix.** Let `P` be a real
differential operator of order at most `2` on the smooth sections of `V` whose geometric principal
symbol is a negative scalar at every nonzero covector, let the charts, frames and cutoffs be as in
`TauCeti.exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`,
and let `g` be a smooth Riemannian metric on `V`. Give `ℂ ⊗ V` the Hermitian metric of the
complexification of `g`, and suppose that the realization `A` of `P_ℂ` in `L²(ℂ ⊗ V, μ)` with
domain `H²(M; ℂ ⊗ V)` is self-adjoint, strictly positive and has compact resolvent, and let
`0 < σ < 1`. Then on an open set `Λ` of spectral parameters containing the closed negative real
axis the local Seeley parametrices are defined, and for all `s ≥ 0` and `N > 2 s`, with
`G(z) : H⁰(M; ℂ ⊗ V) → H²(M; ℂ ⊗ V)` the chart quantization of the symbols `Qᵢ(z)` of their first
`N` terms, read in `L²(ℂ ⊗ V, μ)`, there is a bounded operator
`S : L²(ℂ ⊗ V, μ) → H^{2 s}(M; ℂ ⊗ V)` with

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) G(-t) dt - S`.

The local operators of Laplace type whose parametrices are used, and the set `Λ`, are the same for
all `s` and `N`. This is the bundle form of
`TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`. -/
theorem exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) :
    let _ := fun x ↦ g.complexificationNormedAddCommGroup x
    let _ := fun x ↦ g.complexificationInnerProductSpace x
    let _ : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    let _ : ∀ x, Module ℝ (ℂ ⊗[ℝ] V x) := fun x ↦
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    have : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    have : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x)
        𝓘(ℝ, CoordinateSpace n) :=
      instContMDiffVectorBundleComplexification
    have := g.continuousFiberNorm_complexification
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_hpos : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u)
        (u : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_hker : (𝒜).ker = ⊥) {σ : ℝ≥0}, 0 < σ → σ < 1 →
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : γ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∃ (Λ : Opens ℂ) (_ : ∀ τ : ℝ, 0 ≤ τ → -(τ : ℂ) ∈ Λ)
        (he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic),
        ∀ (s : ℝ≥0) {N : ℕ}, (s : ℝ) * 2 < N →
        ∃ (Q : ℂ → γ → Symbol n (ι → ℂ) (ι → ℂ) (0 + -2))
          (hQ : ∀ z i, (Q z i).HasCompactSpatialSupport),
        (∀ z i, Q z i = ((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
          ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
            (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z) ∧
        ∃ S : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ]
            sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (s * 2),
          (𝒜).negPow hA h σ =
            (Real.sin (Real.pi * σ) / Real.pi) • (∫ τ in Ioi (0 : ℝ), τ ^ (-(σ : ℝ)) •
              (sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
                  (by norm_num) ∘L
                sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                  hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ)
                  (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ)
                  (fun i ↦ (Q (-τ) i).map Φ) (fun i ↦ (hQ (-τ) i).map Φ) 0 ∘L
                ((sectionChartSobolevSpaceZeroEquivLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
                  hμ hφ₀ hρ₀φ₀).symm :
                  LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ] _))) -
              sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
                (by positivity) ∘L S := by
  have hPm : ContMDiffSection.complexifyLinearMap P.val ∈
      sectionClassicalPseudodifferentialOperators 2 := by
    exact_mod_cast complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  have hPe := isSectionClassicalElliptic_complexifyLinearMap_of_sectionPrincipalSymbol_eq_smul hP
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add b he₀
      hρ₀ he ht hρ hP hφ₀ hρ₀φ₀ hφ hφψ hθψ hρθ
  intro _ _ _ _ _ _ _ hA h hpos hker σ hσ hσ1
  -- The half plane `Re z < r₀` contains the closed negative real axis.
  set r₀ : ℝ := min (1 / 8) (μ' / 4)
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  set Λ : Opens ℂ := ⟨{z | z.re < r₀}, isOpen_lt Complex.continuous_re continuous_const⟩
  have hΛ (τ : ℝ) (hτ : 0 ≤ τ) : -(τ : ℂ) ∈ Λ := by
    simp only [Λ, Opens.mem_mk, mem_ofPred_eq, Complex.neg_re, Complex.ofReal_re]
    linarith
  obtain ⟨he', hR⟩ := hR (r₀ := r₀) (by linarith [min_le_left (1 / 8 : ℝ) (μ' / 4)])
    (by linarith [min_le_right (1 / 8 : ℝ) (μ' / 4)]) Λ fun z hz ↦ hz.le
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ, he', fun s N hsN ↦ ?_⟩
  obtain ⟨Q, hQ, T, hT, hQdef, hTb, hcont, hid⟩ :=
    hR (Nat.cast_ne_zero.1 ((mul_nonneg s.coe_nonneg zero_le_two).trans_lt hsN).ne')
  refine ⟨Q, hQ, hQdef, ?_⟩
  obtain ⟨C, hC⟩ := hTb 0
  refine hPe.exists_negPow_eq_integral_sub_of_sub_smul_eq_add hA h hpos hPm hker s hσ hσ1
    (by norm_num : (2 : ℝ) ≤ 0 - (0 + -2)) (by norm_num)
    (by norm_num : (0 - -1 : ℝ) ≤ 0 - (0 + -2)) (by norm_num) (by linarith)
    (fun τ hτ ↦ hΛ τ hτ.le)
    (G := fun z ↦ sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀
      ρ₀ hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
      (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
      (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q z i).map Φ)
      (fun i ↦ (hQ z i).map Φ) 0) (hid 0) hC (hcont 0)

open ParameterSymbol in
/-- **The negative powers on a vector bundle are chart quantizations of Seeley's symbol.** Let `P`,
`g`, the charts, frames and cutoffs and the realization `A` of `P_ℂ` in `L²(ℂ ⊗ V, μ)` be as in
the namespace `TauCeti`,
`exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub`,
so that `A` is self-adjoint, strictly positive and has compact resolvent, and let `0 < σ < 1`. On
an open set `Λ` of spectral parameters containing the closed negative real axis, chosen
independently of `s` and `N`, let `s ≥ 0` and `N > 2 s`, and let `Bᵢ` be the parameter-dependent
matrix symbols `ψᵢ Bₙ,ᵢ` of the first `N` terms of the local Seeley parametrices. Their
Balakrishnan integrals `B_σ(Bᵢ) = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) Bᵢ(-t) dt`
(`TauCeti.ParameterSymbol.balakrishnanIntegral`), transported to the model fibre `F_ℂ` along the
complexified basis, are symbols of order `-2 σ`, and there is a bounded operator
`S : L²(ℂ ⊗ V, μ) → H^{2 s}(M; ℂ ⊗ V)` with

`A^{-σ} = Op(B_σ(B)) - S`,

where `Op(B_σ(B)) : H⁰(M; ℂ ⊗ V) → H^{2 σ}(M; ℂ ⊗ V)` is the chart quantization of these symbols,
read in `L²(ℂ ⊗ V, μ)`. This is the bundle form of
`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub`. -/
theorem exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) :
    let _ := fun x ↦ g.complexificationNormedAddCommGroup x
    let _ := fun x ↦ g.complexificationInnerProductSpace x
    let _ : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    let _ : ∀ x, Module ℝ (ℂ ⊗[ℝ] V x) := fun x ↦
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    have : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    have : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x)
        𝓘(ℝ, CoordinateSpace n) :=
      instContMDiffVectorBundleComplexification
    have := g.continuousFiberNorm_complexification
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_hpos : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u)
        (u : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_hker : (𝒜).ker = ⊥) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1),
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : γ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∃ (Λ : Opens ℂ) (hΛ : ∀ τ : ℝ, τ ≤ 0 → (τ : ℂ) ∈ Λ)
        (he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic),
        ∀ (s : ℝ≥0) {N : ℕ}, (s : ℝ) * 2 < N →
        ∃ B : γ → ParameterSymbol n Λ (ι → ℂ) (ι → ℂ) (0 + -2),
        (∀ i, B i = (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
          ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
            (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)) ∧
        ∃ (hB : ∀ i, (((B i).balakrishnanIntegral (σ := σ) hΛ (by exact_mod_cast hσ1)
            (by linarith [NNReal.coe_pos.2 hσ])).map Φ).HasCompactSpatialSupport)
          (S : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ]
            sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (s * 2)),
          (𝒜).negPow hA h σ =
            sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
                (by linarith [NNReal.coe_nonneg σ]) ∘L
              sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ ((B i).balakrishnanIntegral (σ := σ) hΛ (by exact_mod_cast hσ1)
                  (by linarith [NNReal.coe_pos.2 hσ])).map Φ) hB 0 ∘L
              ((sectionChartSobolevSpaceZeroEquivLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
                hμ hφ₀ hρ₀φ₀).symm :
                LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ] _) -
            sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
              (by positivity) ∘L S := by
  have H :=
    exists_negPow_sectionChartSobolevRealization_eq_integral_sectionChartSobolevQuantization_sub
    hμ b g he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ hP hφ hφψ hθψ hρθ
  intro _ _ _ _ _ _ _ hA h hpos hker σ hσ hσ1
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ, he', hR⟩ :=
    H hA h hpos hker hσ hσ1
  have hΛ' (τ : ℝ) (hτ : τ ≤ 0) : (τ : ℂ) ∈ Λ := by
    simpa using hΛ (-τ) (neg_nonneg.2 hτ)
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ', he', fun s N hsN ↦ ?_⟩
  obtain ⟨Q, hQ, hQB, S, hS⟩ := hR s hsN
  set B : γ → ParameterSymbol n Λ (ι → ℂ) (ι → ℂ) (0 + -2) := fun i ↦
    (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
      ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
        (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N) with hBdef
  -- The symbols `Bᵢ` vanish at the positions outside the support of `ψᵢ`.
  set K : γ → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hBK (i : γ) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) (z : ℂ) :
      ((B i).map Φ).coefficient ((x, ξ), z) = 0 := by
    refine ParameterSymbol.coefficient_map_eq_zero_of_coefficient_eq_zero _ ?_
    by_cases hz : z ∈ Λ
    · simp [hBdef, hz, image_eq_zero_of_notMem_tsupport hx]
    · exact (B i).coefficient_of_notMem _ hz
  obtain rfl : Q = fun z i ↦ (B i).toSymbol z := funext₂ hQB
  refine ⟨B, fun i ↦ rfl, fun i ↦ ?_, S, ?_⟩
  · rw [← ParameterSymbol.balakrishnanIntegral_map]
    exact ((B i).map Φ).hasCompactSpatialSupport_balakrishnanIntegral hΛ' _ _ (K i).isCompact
      (hBK i)
  rw [hS]
  congr 1
  -- The Balakrishnan integral of the chart quantizations is the chart quantization of the
  -- Balakrishnan integrals, for the symbols `Bᵢ` transported to `F_ℂ`.
  have key :=
    sectionChartSobolevToLpSection_comp_sectionChartSobolevQuantization_balakrishnanIntegral hμ
    he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀ hρ₀φ₀ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀ hρ₀φ₀
    he θ φ (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ) hΛ'
    (σ := σ) (by exact_mod_cast hσ1) (by linarith [NNReal.coe_pos.2 hσ]) (fun i ↦ (B i).map Φ) K
    hBK
  simp only [ParameterSymbol.balakrishnanIntegral_map, ParameterSymbol.toSymbol_map] at key
  exact key.symm

end Complexification

end TauCeti
