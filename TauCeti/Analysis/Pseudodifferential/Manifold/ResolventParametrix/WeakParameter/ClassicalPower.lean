/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.NegativePower
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.NegativePower

/-!
# Balakrishnan integrals of chart quantizations of expansion parametrices are classical

Let `M` be a manifold modelled on `ℝⁿ`, read through finitely many charts `eᵢ` of its maximal
atlas with cutoffs `φᵢ`, and with Sobolev spaces `H^s(M)` (`TauCeti.chartSobolevSpace`). Seeley's
construction of the negative powers `A^{-σ}`, `0 < σ < 1`, of a strictly positive elliptic
operator `A` of order `d` on `M` integrates parametrices of the normalized resolvent
`(1 - r A)⁻¹`, `r = 1 / λ`, along the negative real axis by Balakrishnan's formula
`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) t (A + t)⁻¹ dt`. To invert `1 - r A` on the whole
axis, each chart symbol of `A` is expanded as `pᵢ + aᵢ₀ + aᵢ₁ + ⋯` around a leading part `pᵢ`
that is parameter-elliptic on a set `Rᵢ` of reciprocal parameters containing the open negative
real axis, with `pᵢ` homogeneous of degree `d` and `aᵢₗ` homogeneous of degree `d - (l + 1)` above
a radius `ρᵢ`. The parametrix is then the chart quantization
`G(r) = ∑ᵢ θᵢ Op(ψᵢ Bₙ,ᵢ(r)) φ'ᵢ` of the symbols `ψᵢ Bₙ,ᵢ(r)`, where `Bₙ,ᵢ` is the truncation
to `N` terms of the formal right parametrix of `1 - r (pᵢ + aᵢ₀ + aᵢ₁ + ⋯)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`) and `ψᵢ` a cutoff in
the chart.

This file shows that the Balakrishnan integral of these parametrices is, for every `N`, the chart
quantization of classical symbols of order `-d σ` that do not depend on `N`, up to the chart
quantization of symbols of order `-N - d σ`:

`(sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) P G(-t⁻¹) Q dt = P (∑ᵢ θᵢ Op(cᵢ) φ'ᵢ - ∑ᵢ θᵢ Op(gₙ,ᵢ) φ'ᵢ) Q`

as a Bochner integral of operators, for fixed bounded operators `P` and `Q` on both sides
(`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`).
The classical symbols `cᵢ` vanish at the positions outside the support of `ψᵢ` and, at nonzero
frequencies of norm at least `ρᵢ`, have principal symbol `ψᵢ(x)` times the Balakrishnan integral
of the normalized resolvent `(1 - r pᵢ)⁻¹`, which is `pᵢ(x, ξ) ^ (-σ)` where `pᵢ(x, ξ)` is
strictly positive
(`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`). Since the
`cᵢ` serve every `N`, the integral differs from one fixed classical operator of order `-d σ` by
operators gaining any prescribed number of orders, once `N` is large. Since the Balakrishnan
integral of the parametrices describes `A^{-σ}` up to remainders of the same kind, this is the
step that compares `A^{-σ}` with one fixed classical pseudodifferential operator of order `-d σ`.

In each chart this is the classicality of the Balakrishnan integrals of the truncated
parametrices cut off in the position
(`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight` in the
namespace `TauCeti.WeakParameterSymbol`), moved through the chart quantization by
`TauCeti.WeakParameterSymbol.comp_chartSobolevQuantization_balakrishnanIntegral_comp`, which lets
the parameter sets `Rᵢ` differ from chart to chart. It is the counterpart for the weakly
parametric calculus, suited to operators of any order `d`, of the description of the negative
powers of operators of Laplace type by the strongly parametric calculus
(`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`).

**The negative powers.** Let `P` be an elliptic classical pseudodifferential operator of order
`d ≥ 0` on a compact manifold whose realization `A` in `L²(M, μ)` is self-adjoint, strictly positive
and has compact resolvent, and suppose that the chart symbols of `P` expand to every order as
above. Then `A^{-σ}`, `0 < σ < 1`, is Balakrishnan's integral of the resolvent parametrices of
these expansions up to an operator gaining `s d` orders
(`TauCeti.exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub`), and those
parametrices are `t⁻¹` times the chart quantizations of the `ψ₁ᵢ Bₙ,ᵢ(-t⁻¹)`, for cutoffs `ψ₁ᵢ`
equal to `1` near the supports of the cutoffs `ψᵢ` on which the expansions hold
(`TauCeti.chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`). Comparing both
descriptions as operators `H⁰(M) → H^{-1}(M)`, where the integral may be moved through the
inclusion since its integrand is integrable
(`TauCeti.integrableOn_rpow_smul_chartSobolevExpansionResolventParametrix`), gives

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`

with classical symbols `cᵢ` of order `-d σ` as above, but cut off by `ψ₁ᵢ` in place of `ψᵢ`:
they vanish at the positions outside the support of `ψ₁ᵢ`, have principal symbol `ψ₁ᵢ(x)` times
the Balakrishnan integral of `(1 - r pᵢ)⁻¹`, and do not depend on `s`; and
`S : L²(M, μ) → H^{s d}(M)` for any prescribed `s ≥ 0`
(`TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`).

## Main results

* `TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`:
  the Balakrishnan integral of the chart quantizations of the truncated expansion parametrices
  is, for every `N`, the chart quantization of fixed classical symbols of order `-d σ` minus that
  of symbols of order `-N - d σ`.
* `TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`: the negative powers
  `A^{-σ}`, `0 < σ < 1`, of a positive elliptic operator whose chart symbols expand to every order
  are chart quantizations of classical symbols of order `-d σ`, modulo operators mapping
  `L²(M, μ)` into every `H^{s d}(M)`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §§10–11.
* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by
  them*, Pacific J. Math. 10 (1960), 419–437.
-/

public section

noncomputable section

open Set TopologicalSpace OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Topology NNReal Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

open WeakParameterSymbol

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

/-! ### Balakrishnan integrals of the truncated parametrices -/

section Integral

variable {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ θ φ' ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ} {d σ : ℝ}
  (hR : ∀ i, ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R i) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
  (a : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ)))

/-- **Balakrishnan integrals of chart quantizations of expansion parametrices are classical.**
Let `eᵢ` be finitely many charts with cutoffs `θᵢ`, `φ'ᵢ` and `ψᵢ`, and cutoffs `φᵢ` forming a
partition of unity on `M`. In each chart let `pᵢ` be a symbol of order `d`, parameter-elliptic on
a set `Rᵢ` of reciprocal parameters containing the open negative real axis and homogeneous of
degree `d` above a radius `ρᵢ`, and `aᵢₗ` symbols homogeneous of degree `d - (l + 1)` above `ρᵢ`.
Let `0 < σ < 1`, and let `Bₙ,ᵢ` be the truncation to `N` terms of the formal right parametrix of
`1 - r (pᵢ + aᵢ₀ + aᵢ₁ + ⋯)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`).

Then there are classical symbols `cᵢ` of order `-d σ`, vanishing at the positions outside the
support of `ψᵢ`, whose principal symbol at nonzero frequencies of norm at least `ρᵢ` is `ψᵢ(x)`
times the Balakrishnan integral of the normalized resolvent of `pᵢ`, such that for every `N`
there are symbols `gₙ,ᵢ` of order `-N - d σ`, vanishing at the positions outside the support of
`ψᵢ`, with the following property. For every `m' > 0` with `-d ≤ m'`, every Sobolev order `s`
and all bounded operators `P : H^{s - m'}(M) → G` and `Q : G' → H^s(M)`,

`(sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) P Op(ψ Bₙ(-t⁻¹)) Q dt = P (Op(c) - Op(gₙ)) Q`.

Here `Op` is the chart quantization through `θᵢ` and `φ'ᵢ` (`TauCeti.chartSobolevQuantization`):
`Op(ψ Bₙ(-t⁻¹)) : H^s(M) → H^{s - m'}(M)`, while `Op(c) : H^s(M) → H^{s + d σ}(M)` and
`Op(gₙ) : H^s(M) → H^{s + N + d σ}(M)` are followed by the inclusions into `H^{s - m'}(M)`. The
integral is a Bochner integral of operators `G' → G`. -/
theorem exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {ρ : ι → ℝ}
    (hpd : ∀ i, (p i).IsHomogeneousAbove d (ρ i))
    (had : ∀ i l, (a i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) (ρ i)) :
    ∃ (c : ι → ClassicalSymbol n ℂ ℂ (0 - d * σ))
      (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport),
      (∀ i x ξ, ρ i ≤ ‖ξ‖ → ξ ≠ 0 → (c i).principal.coefficient (x, ξ) = ψ i x •
        (balakrishnanIntegral (hR i) hσ0 hσ1
          (hasParameterDecay_normalizedResolvent (hp i))).coefficient (x, ξ)) ∧
      (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ (g : ι → Symbol n ℂ ℂ (-N - d * σ)) (hg : ∀ i, (g i).HasCompactSpatialSupport),
        (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (g i).coefficient (x, ξ) = 0) ∧
        ∀ {m' : ℝ} (hm' : 0 < m') (hmd : -d ≤ m') (s : ℝ)
          {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
          [NormedAddCommGroup G'] [NormedSpace ℂ G']
          (P : chartSobolevSpace he φ (s - m') →L[ℂ] G) (Q : G' →L[ℂ] chartSobolevSpace he φ s),
          (Real.sin (Real.pi * σ) / Real.pi) • ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) •
            (P ∘L chartSobolevQuantization he φ θ φ'
              (fun i ↦ Symbol.inclusion (by linarith : (0 + 0 : ℝ) ≤ m')
                (((ofSymbol (Symbol.ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
                  ((ψ i).contDiff.smul contDiff_const))).comp
                    (expansionRightNormalizedResolventParametrix (p i) (hp i) (a i) N)).eval
                      (-(t : ℂ)⁻¹)))
              (fun i ↦ (hasCompactSpatialSupport_eval_ofSymbol_ofSpatial_comp (ψ i).contDiff
                (ψ i).hasCompactSupport _ _).inclusion (by linarith)) s ∘L Q) =
          P ∘L (chartSobolevInclusion he φ (by nlinarith : s - m' ≤ s - (0 - d * σ)) ∘L
              chartSobolevQuantization he φ θ φ' (fun i ↦ (c i).toSymbol) hc s -
            chartSobolevInclusion he φ
                (by nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)] : s - m' ≤ s - (-N - d * σ)) ∘L
              chartSobolevQuantization he φ θ φ' g hg s) ∘L Q := by
  -- In each chart, the classical symbol `cᵢ` of the Balakrishnan integral, independent of `N`.
  choose c hprin hc0 hcg using fun i ↦
    exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight
      (hR i) hσ0 hσ1 (hp i) (a := a i) (hpd i) (had i) (ψ i).contDiff
  -- Symbols vanishing outside the support of `ψᵢ` have compact spatial support.
  have hK {k : ℝ} (i : ι) {b : Symbol n ℂ ℂ k}
      (hb : ∀ x ∉ tsupport (ψ i), ∀ ξ, b.coefficient (x, ξ) = 0) : b.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hb⟩
  have hc0' (i : ι) : ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0 :=
    fun x hx ξ ↦ hc0 i x (image_eq_zero_of_notMem_tsupport hx) ξ
  refine ⟨c, fun i ↦ hK i (hc0' i), hprin, hc0', fun N ↦ ?_⟩
  choose g hg0 hcoef using fun i ↦ hcg i N
  have hg0' (i : ι) : ∀ x ∉ tsupport (ψ i), ∀ ξ, (g i).coefficient (x, ξ) = 0 :=
    fun x hx ξ ↦ hg0 i x (image_eq_zero_of_notMem_tsupport hx) ξ
  refine ⟨g, fun i ↦ hK i (hg0' i), hg0', fun {m'} hm' hmd s G G' _ _ _ _ _ P Q ↦ ?_⟩
  have hcm : 0 - d * σ ≤ m' := by nlinarith
  have hgm : -N - d * σ ≤ m' := by nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  -- On the right, the quantizations of `cᵢ` and `gₙ,ᵢ` followed by the inclusions are those of
  -- the symbols viewed with order `m'`, and their difference is that of `cᵢ - gₙ,ᵢ`.
  have hcg' (i : ι) : (Symbol.inclusion hcm (c i).toSymbol -
      Symbol.inclusion hgm (g i)).HasCompactSpatialSupport :=
    ((hK i (hc0' i)).inclusion hcm).sub ((hK i (hg0' i)).inclusion hgm)
  rw [chartSobolevInclusion_comp_chartSobolevQuantization he θ φ' hφ hcm _ _
      fun i ↦ (hK i (hc0' i)).inclusion hcm,
    chartSobolevInclusion_comp_chartSobolevQuantization he θ φ' hφ hgm _ _
      fun i ↦ (hK i (hg0' i)).inclusion hgm,
    ← chartSobolevQuantization_sub he φ θ φ' _ _ _ _ hcg' s]
  -- The symbols `ψᵢ Bₙ,ᵢ` vanish outside the compact supports of the `ψᵢ`, and decay in the
  -- parameter.
  let K : ι → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hBK (i : ι) : ∀ x ∉ K i, ∀ ξ r, ((ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ i).contDiff.smul contDiff_const))).comp
        (expansionRightNormalizedResolventParametrix (p i) (hp i) (a i) N)).coefficient
          (x, ξ) r = 0 := fun x hx ξ r ↦
    coefficient_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport (ψ i).contDiff _ hx ξ r
  have hdecay (i : ι) := HasParameterDecay.comp_right (ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ i).contDiff.smul contDiff_const)))
    (hasParameterDecay_expansionRightNormalizedResolventParametrix (hp := hp i) (a := a i) N)
  have hm0 : (0 + 0 : ℝ) < m' := by linarith
  have hmd0 : (0 + 0 : ℝ) - d ≤ m' := by linarith
  -- Move the integral through the chart quantization.
  refine (comp_chartSobolevQuantization_balakrishnanIntegral_comp he φ θ φ' hR hσ0 hσ1 hdecay
    hm0 hmd0 K hBK s P Q).symm.trans ?_
  -- In each chart, the Balakrishnan integral of `ψᵢ Bₙ,ᵢ` is `cᵢ - gₙ,ᵢ`.
  congr 3
  exact funext fun i ↦ Symbol.ext (funext fun q ↦ by
    simp only [Symbol.coefficient_inclusion, Symbol.coefficient_sub, Pi.sub_apply, hcoef i])

end Integral

/-! ### The negative powers -/

section NegativePower

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {d : ℝ} (hd : 0 ≤ d)
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **Comparing two descriptions of an operator on `L²(M, μ)`.** Let `N` be Balakrishnan's
integral `(sin (π σ) / π) ∫₀^∞ t ^ (-σ) G t dt` of operators `G t : H⁰(M) → H^d(M)` read in
`L²(M, μ)`, with integrable integrand, minus an operator `S : L²(M, μ) → H^s(M)`. Suppose that in
`H^{-1}(M)` each `G t` is `t⁻¹ X t`, and that `(sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) X t dt = C - C'`
for operators `C : H⁰(M) → H^a(M)` and `C' : H⁰(M) → H^b(M)`, `0 ≤ a` and `s ≤ b`. Then `N` is
`C` read in `L²(M, μ)` minus an operator `L²(M, μ) → H^s(M)`. Both sides are compared as
operators `H⁰(M) → H^{-1}(M)`, through the injective map `X ↦ ι X E` with
`ι : L²(M, μ) ≃ H⁰(M) ⊆ H^{-1}(M)`, which may be moved through the integral. -/
private theorem eq_sub_of_eq_integral_sub {σ a b s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hsb : s ≤ b)
    {N : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {G : ℝ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ d}
    {X : ℝ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ (0 - 1)}
    {C : chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ a}
    {C' : chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ b}
    {S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ s}
    (hN : N = (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-σ) •
        (chartSobolevToLp μ he φ hμ hφ hd ∘L G t ∘L
          ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) -
      chartSobolevToLp μ he φ hμ hφ hs ∘L S)
    (hint : IntegrableOn (fun t : ℝ ↦ t ^ (-σ) • (chartSobolevToLp μ he φ hμ hφ hd ∘L G t ∘L
      ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) (Ioi 0))
    (hGX : ∀ t : ℝ, 0 < t →
      chartSobolevInclusion he φ (by linarith : (0 : ℝ) - 1 ≤ d) ∘L G t = (t : ℂ)⁻¹ • X t)
    (hX : (Real.sin (Real.pi * σ) / Real.pi) • ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • X t =
      chartSobolevInclusion he φ (by linarith : (0 : ℝ) - 1 ≤ a) ∘L C -
        chartSobolevInclusion he φ (by linarith : (0 : ℝ) - 1 ≤ b) ∘L C') :
    N = chartSobolevToLp μ he φ hμ hφ ha ∘L C ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
      chartSobolevToLp μ he φ hμ hφ hs ∘L (chartSobolevInclusion he φ hsb ∘L C' ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) + S) := by
  set E := chartSobolevSpaceZeroEquivLp μ he φ hμ hφ
  set ι₀ : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (0 - 1) :=
    chartSobolevInclusion he φ (by norm_num) ∘L (E.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0)
  set J : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →L[ℂ]
      (chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ (0 - 1)) :=
    ContinuousLinearMap.compL ℂ _ _ _ ι₀ ∘L
      (ContinuousLinearMap.compL ℂ _ _ _).flip (E : chartSobolevSpace he φ 0 →L[ℂ] Lp ℂ 2 μ)
  have hJ (Y : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
      J Y = ι₀ ∘L Y ∘L (E : chartSobolevSpace he φ 0 →L[ℂ] Lp ℂ 2 μ) := by
    simp only [J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
  have hJinj : Function.Injective J := fun Y Y' hYY' ↦ ContinuousLinearMap.ext fun f ↦ by
    have hf := DFunLike.congr_fun hYY' (E.symm f)
    simp only [hJ, ι₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hf
    exact E.symm.injective (chartSobolevInclusion_injective he φ _ hf)
  -- On `H^r(M) ⊆ L²(M, μ)`, `r ≥ 0`, the map `ι` is the inclusion `H^r(M) ⊆ H^{-1}(M)`.
  have hι {r : ℝ} (hr : 0 ≤ r) (x : chartSobolevSpace he φ r) :
      ι₀ (chartSobolevToLp μ he φ hμ hφ hr x) =
        chartSobolevInclusion he φ (by linarith : (0 : ℝ) - 1 ≤ r) x := by
    simp [ι₀, E, chartSobolevToLp_apply]
  -- Moved by `J`, the integrand `t ^ (-σ) G t` is `t ^ (-σ - 1) X t`.
  have hpt : ∀ t ∈ Ioi (0 : ℝ), J (t ^ (-σ) • (chartSobolevToLp μ he φ hμ hφ hd ∘L G t ∘L
      (E.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0))) = t ^ (-σ - 1) • X t := by
    intro t (ht : 0 < t)
    have hσ : t ^ (-σ - 1) * t = t ^ (-σ) := by
      rw [Real.rpow_sub_one ht.ne']
      field_simp
    rw [ContinuousLinearMap.map_smul_of_tower, ← hσ, mul_smul]
    -- It remains that `t` times `G t` read in `H^{-1}(M)` is `X t`, which is `hGX`.
    refine congrArg _ (ContinuousLinearMap.ext fun x ↦ ?_)
    have hx := DFunLike.congr_fun (hGX t ht) x
    simp only [ContinuousLinearMap.comp_apply] at hx
    simp [hJ, hι, hx, ← Complex.coe_smul, ht.ne']
  have hJI := (ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (E := Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (Fₗ := chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ (0 - 1)) J hint).symm.trans
    (setIntegral_congr_fun measurableSet_Ioi hpt :)
  apply hJinj
  rw [hN, map_sub, ContinuousLinearMap.map_smul_of_tower, hJI, hX]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [hJ, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub, map_add,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, hι,
    chartSobolevInclusion_chartSobolevInclusion_apply]
  abel

/-- **The negative powers of a positive elliptic operator are chart quantizations of classical
symbols.** Let `P` be an elliptic classical pseudodifferential operator of order `d ≥ 0` on a
compact manifold, `μ` a finite measure with a smooth positive density, and suppose that the
realization `A` of `P` in `L²(M, μ)` with domain `H^d(M)` is self-adjoint, strictly positive and
has compact resolvent. Let the charts `eᵢ` and cutoffs `φᵢ`, `ψᵢ`, `ψ₁ᵢ`, `θᵢ` be as in
`TauCeti.exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub`, `aᵢ` a symbol
whose quantization is the chart compression of `P` by `θᵢ`, and suppose that the `aᵢ` expand to
every order around leading parts `pᵢ`: for every `K ≥ 1`, over the support of `ψᵢ`,

`aᵢ = pᵢ + bᵢ₀ + ⋯ + bᵢ,K-2 + qᵢ`

with `qᵢ` of order `d - K`, where `pᵢ` is parameter-elliptic on a set `Rᵢ` of reciprocal
parameters containing the open negative real axis and homogeneous of degree `d` above a radius
`ρᵢ`, and `bᵢₗ` is homogeneous of degree `d - (l + 1)` above `ρᵢ`. Let `0 < σ < 1`.

Then there are classical symbols `cᵢ` of order `-d σ`, vanishing at the positions outside the
support of `ψ₁ᵢ`, whose principal symbol at nonzero frequencies of norm at least `ρᵢ` is `ψ₁ᵢ(x)`
times the Balakrishnan integral of the normalized resolvent `(1 - r pᵢ)⁻¹` (which is
`pᵢ(x, ξ) ^ (-σ)` where `pᵢ(x, ξ)` is strictly positive,
`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`), such that for
every `s ≥ 0` there is a bounded operator `S : L²(M, μ) → H^{s d}(M)` with

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`,

the chart quantization `H⁰(M) → H^{d σ}(M)` of the `cᵢ` read in `L²(M, μ)`. The symbols `cᵢ` do
not depend on `s`, so `A^{-σ} - ∑ᵢ θᵢ Op(cᵢ) φᵢ` maps `L²(M, μ)` into every `H^{s d}(M)`. This is
the counterpart for operators of any order of
`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`
for operators of Laplace type. -/
theorem exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub
    (hPe : IsClassicalElliptic d P)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n ℂ ℂ d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
        (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {R : ι → Opens ℂ} (hR : ∀ i, ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R i) {p : ι → Symbol n ℂ ℂ d}
    (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) {ρ : ι → ℝ}
    (hpd : ∀ i, (p i).IsHomogeneousAbove d (ρ i))
    (hbd : ∀ i l, (b i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) (ρ i))
    (hpa : ∀ K : ℕ, K ≠ 0 → ∃ q : ι → Symbol n ℂ ℂ (d - K), ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ,
      (p i).coefficient (y, ξ) + ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
        (q i).coefficient (y, ξ) = (a i).coefficient (y, ξ))
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hd))
    (h : (chartSobolevRealization hμ he φ hφ P hd).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hd).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hd u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hd).ker = ⊥)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ (c : ι → ClassicalSymbol n ℂ ℂ (0 - d * σ))
      (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport),
      (∀ i x ξ, ρ i ≤ ‖ξ‖ → ξ ≠ 0 → (c i).principal.coefficient (x, ξ) = ψ₁ i x •
        (balakrishnanIntegral (hR i) (NNReal.coe_pos.2 hσ) (NNReal.coe_lt_one.2 hσ1)
          (hasParameterDecay_normalizedResolvent (hp i))).coefficient (x, ξ)) ∧
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * d),
        (chartSobolevRealization hμ he φ hφ P hd).negPow hA h σ =
          chartSobolevToLp μ he φ hμ hφ (by nlinarith [σ.coe_nonneg] : (0 : ℝ) ≤ 0 - (0 - d * σ))
              ∘L chartSobolevQuantization he φ θ φ (fun i ↦ (c i).toSymbol) hc 0 ∘L
                ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
            chartSobolevToLp μ he φ hμ hφ (mul_nonneg s.coe_nonneg hd) ∘L S := by
  have hσ0 : (0 : ℝ) < σ := hσ
  have hσ1' : (σ : ℝ) < 1 := hσ1
  -- In each chart, the classical symbol `cᵢ` of the Balakrishnan integral, independent of the
  -- number of terms.
  obtain ⟨c, hc, hprin, hc0, hcg⟩ :=
    exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub he φ θ φ ψ₁
      hR hσ0 hσ1' hp b hφ hpd hbd
  refine ⟨c, hc, hprin, hc0, fun s ↦ ?_⟩
  -- Expansions and parametrices with `K > s d` terms.
  obtain ⟨K, hK⟩ := exists_nat_gt ((s : ℝ) * d)
  have hK0 : K ≠ 0 := by
    rintro rfl
    exact (mul_nonneg s.coe_nonneg hd).not_gt (by exact_mod_cast hK)
  obtain ⟨q, hq⟩ := hpa K hK0
  have hKK : d - (K : ℝ) ≤ d - ((min K K : ℕ) : ℝ) := by rw [min_self]
  have hpa' : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) +
        (Symbol.inclusion hKK (q i)).coefficient (y, ξ) = (a i).coefficient (y, ξ) :=
    fun i y hy ξ ↦ by rw [Symbol.coefficient_inclusion]; exact hq i y hy ξ
  -- `A^{-σ}` is the Balakrishnan integral of the parametrices `G_{-t}`, up to `S`.
  obtain ⟨S, hS⟩ := exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub he hμ
    hφ hd hPe hφψ hψψ₁ hψ₁θ ha hR hp b hK0 hK0 (q := fun i ↦ Symbol.inclusion hKK (q i)) hpa' hA h
    hpos hker s (by rwa [min_self]) hσ hσ1
  -- The Balakrishnan integral of the chart quantizations of the `ψ₁ᵢ Bₖ,ᵢ(-t⁻¹)`, read in
  -- `H^{-1}(M)`, is `Op(c) - Op(gₖ)`.
  obtain ⟨g, hg, -, hcg⟩ := hcg K
  have hcgK := hcg (m' := 1) one_pos (by linarith) 0
    (ContinuousLinearMap.id ℂ (chartSobolevSpace he φ (0 - 1)))
    (ContinuousLinearMap.id ℂ (chartSobolevSpace he φ 0))
  simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at hcgK
  -- The parametrix `G_{-t}` is `t⁻¹` times the chart quantization of the `ψ₁ᵢ Bₖ,ᵢ(-t⁻¹)`.
  refine ⟨_, eq_sub_of_eq_integral_sub hμ he hφ hd (by nlinarith [σ.coe_nonneg])
    (mul_nonneg s.coe_nonneg hd) (by nlinarith [σ.coe_nonneg] : (s : ℝ) * d ≤ 0 - (-K - d * σ))
    (G := fun t : ℝ ↦ chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b K (-t)) hS
    (integrableOn_rpow_smul_chartSobolevExpansionResolventParametrix he hμ hφ hd
      (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)) hφψ hψψ₁ hψ₁θ
      ha hR hp b hK0 hK0 (q := fun i ↦ Symbol.inclusion hKK (q i)) hpa' hA h hpos hker hσ0 hσ1')
    (fun t ht ↦ ?_) hcgK⟩
  have hG := chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b
    K hφ (neg_ofReal_ne_zero_and_forall_inv_mem hR ht).2 zero_le_one (by linarith)
  simp only [inv_neg, neg_neg] at hG
  exact hG

end NegativePower

end TauCeti
