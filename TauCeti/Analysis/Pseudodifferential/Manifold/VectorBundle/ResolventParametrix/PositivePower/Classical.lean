/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Inverse
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.PositivePower
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Remainder
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Section
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Green
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.PositivePower.PrincipalSymbol
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.PrincipalSymbol

/-!
# Positive powers of elliptic operators on bundles as classical pseudodifferential operators

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, `μ` a finite measure on `M`
with a smooth positive density, `E` a smooth complex vector bundle over `M` with
finite-dimensional model fibre whose fibres carry Hermitian inner products with continuous norms,
and `P : Γ(E) → Γ(E)` an elliptic classical pseudodifferential operator of order `m > 0`. Read the
Sobolev spaces `H^s(M; E)` through chart and frame data forming a partition, and suppose the
realization `A` of `P` in `L²(E, μ)` with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`) is self-adjoint, strictly positive and has compact
resolvent. Every smooth section lies in the domain of each positive power `A^σ`
(`LinearPMap.posPow`), and `A^σ` maps it to a smooth section
(`exists_toLp_eq_posPow_sectionChartSobolevRealization_toLp` in the namespace
`TauCeti.IsSectionClassicalElliptic`), so `A^σ` acts on smooth sections.

This file shows that `A^σ` is a classical pseudodifferential operator of order `m σ` on smooth
sections as soon as it agrees with one modulo remainders gaining every order from `L²`: if `Q` is
a classical pseudodifferential operator of order `m σ` and for every `s ≥ 0` there is a bounded
operator `S : L²(E, μ) → H^s(M; E)` with `A^σ u = Q u - S u` for every smooth section `u`, then
there is a classical pseudodifferential operator `T` of order `m σ` with `A^σ u = T u` for every
smooth section `u`, and `T - Q` has order `-∞`
(`exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_eq_sub` in the namespace
`TauCeti.IsSectionClassicalElliptic`).

**Operators of Laplace type.** Seeley's construction provides such a description for the
complexification of a real differential operator `P` of order at most `2` on a real vector bundle
`V` whose principal symbol is a negative scalar, such as `1 + ∇*∇`: for every `σ ≥ 0`,
`A^σ = Op_χ(d) - S` on `H^{2 σ}(M; ℂ ⊗ V)`, with `Op_χ(d)` the chart quantization of classical
symbols of order `2 σ` and `S` gaining every order from `L²`
(`TauCeti.exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`). On
smooth sections of `ℂ ⊗ V`, `Op_χ(d)` is a sum of chart quantizations, a classical
pseudodifferential operator. So for every real `σ ≥ 0` the power `A^σ` is a classical
pseudodifferential operator of order `2 σ` on the smooth sections of `ℂ ⊗ V`
(`exists_mem_sectionClassicalPseudodifferentialOperators_posPow_sectionChartSobolevRealization` in
the namespace `TauCeti`). For `P = 1 + ∇*∇` this makes `(1 + ∇*∇)^{1/2}`, the operator that
normalizes elliptic operators to order `1`, a classical pseudodifferential operator of order `1`.
This is the bundle form of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`.

**Principal symbols.** For such `P`, every operator `T` on smooth sections which is `A^σ` there has
principal symbol of order `2 σ` equal to `(-r) ^ σ • id` at every nonzero covector `ξ ∈ T*ₓM` at
which the geometric principal symbol of `P` is `r • id`
(`sectionClassicalPrincipalSymbol_eq_rpow_of_posPow_sectionChartSobolevRealization` in the
namespace `TauCeti`): Seeley's description provides a classical `Q` with this principal symbol
which is `A^σ` modulo remainders gaining every order from `L²`
(`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_rpow_and_posPow_eq_sub`), and by the first
result `T - Q` has order `-∞`. For an operator of Laplace type with constant `c` this is
`c ^ σ ‖ξ‖ ^ (2 σ) • id`
(`IsSectionLaplaceType.sectionClassicalPrincipalSymbol_eq_of_posPow_sectionChartSobolevRealization`
in the namespace `TauCeti`); for `L = 1 + ∇*∇` and `s ≥ 0`, `L^{s/2}` is a classical operator of
order `s` with principal symbol `‖ξ‖ ^ s • id`.

## The argument

The inverse `G` of `P` on smooth sections, which is `A^{-1}` there, is a left inverse of `P`, so
it is a classical pseudodifferential operator of order `-m`
(`mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id` in the namespace
`TauCeti.IsSectionClassicalElliptic`). The operator `T` on smooth sections given by `A^σ` commutes
with `A^{-1}`: since `A^{-σ}` inverts `A^σ` and commutes with `A^{-1}`, both `T (G u)` and
`A^{-1} (T u)` are sent by the injective `A^{-σ}` to `A^{-1} u`. Hence `T = P T G`. The remainder
`T - Q` maps `L²(E, μ) = H⁰(M; E)` into every `H^s(M; E)`, so it has order `-∞` by
`TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq`: conjugating by `P`
and `G` moves the source space of the remainder down by `m` orders at a time. This is the bundle
form of the argument of
`TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalOperator`.

## Main results

* `exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_eq_sub` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: a positive power that agrees with a classical operator of
  order `m σ` modulo remainders gaining every order from `L²` is classical of order `m σ` on
  smooth sections.
* `exists_mem_sectionClassicalPseudodifferentialOperators_posPow_sectionChartSobolevRealization` in
  the namespace `TauCeti`: the positive powers of an operator of Laplace type on a vector bundle
  are classical of order `2 σ` on smooth sections.
* `sectionClassicalPrincipalSymbol_eq_rpow_of_posPow_sectionChartSobolevRealization` in the
  namespace `TauCeti`: their principal symbol is `(-r) ^ σ • id`.
* `IsSectionLaplaceType.sectionClassicalPrincipalSymbol_eq_of_posPow_sectionChartSobolevRealization`
  in the namespace `TauCeti`: for an operator of Laplace type with constant `c`, it is
  `c ^ σ ‖ξ‖ ^ (2 σ) • id`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers of an elliptic operator are classical).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory OpenPartialHomeomorph Set
open scoped ContDiff Manifold NNReal Distributions InnerProductSpace TensorProduct Topology

namespace TauCeti

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}

variable (hm : 0 < m)
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm.le).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm.le).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm.le).ker = ⊥)
include hpos hker

namespace IsSectionClassicalElliptic

/-- `A^σ` acts on smooth sections: they lie in its domain, and there is an operator `T` on smooth
sections with `A^σ u = T u`. -/
private theorem exists_linearMap_posPow_eq_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (σ : ℝ≥0) :
    ∃ (hdom : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u ∈
        ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).posPow hA h σ).domain)
      (T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).posPow hA h σ ⟨_, hdom u⟩ = ContMDiffSection.toLp 2 μ (T u) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le
  have hdom (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ContMDiffSection.toLp 2 μ u ∈ (A.posPow hA h σ).domain :=
    hA.toLp_mem_domain_posPow_sectionChartSobolevRealization h hpos hP hker σ u
  let L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] LpSection ℂ V E 2 μ :=
    (A.posPow hA h σ).toFun ∘ₗ
      (ContMDiffSection.toLp 2 μ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] _).codRestrict _
        hdom
  have hL (u) : L u ∈ LinearMap.range
      (ContMDiffSection.toLp 2 μ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] _) :=
    let ⟨v, hv⟩ := exists_toLp_eq_posPow_sectionChartSobolevRealization_toLp hm hA h hpos hker hP
      hPe σ u
    ⟨v, hv⟩
  exact ⟨hdom, L.codLift _ (ContMDiffSection.toLp_injective 2 μ) hL,
    fun u ↦ (LinearMap.congr_fun (L.comp_codLift _ _ hL) u).symm⟩

/-- **The inverse of `P` on smooth sections.** There is a classical pseudodifferential operator
`G` of order `-m` which is `A^{-1}` on smooth sections. -/
private theorem exists_inverse [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ∃ G : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      G ∈ sectionClassicalPseudodifferentialOperators (-m) ∧
      ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h 1 (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (G u) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le
  -- `G` is the Green operator `A^{-1}` on smooth sections, which preserves smoothness.
  obtain ⟨G, hQ⟩ := exists_toLp_eq_greenOperator hA h hP hPe
  have hG (u) : A.negPow hA h 1 (ContMDiffSection.toLp 2 μ u) =
      ContMDiffSection.toLp 2 μ (G u) := by
    rw [LinearPMap.negPow_one hpos]
    exact (hQ u).symm
  -- `A^{-1} (P w) = w` on smooth sections.
  have hA1 (w) : A.negPow hA h 1 (ContMDiffSection.toLp 2 μ (P w)) =
      ContMDiffSection.toLp 2 μ w := by
    simpa only [pow_one, Nat.cast_one] using
      negPow_natCast_contMDiffSectionToLp_pow_apply hP hm.le hA h hpos hker 1 w
  have hGP : G ∘ₗ P = LinearMap.id :=
    LinearMap.ext fun w ↦ ContMDiffSection.toLp_injective 2 μ <| by
      rw [LinearMap.comp_apply, ← hG, hA1, LinearMap.id_apply]
  exact ⟨_, hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id hP hGP, hG⟩

/-- **`A^σ` commutes with the inverse of `P` on smooth sections.** If `G` is `A^{-1}` on smooth
sections, inverting `P` there, and `T` is `A^σ` on smooth sections, then `T = P T G`. -/
private theorem comp_comp_eq_of_posPow_eq_toLp {σ : ℝ≥0}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {G T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hG : ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm.le).negPow hA h 1 (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (G u))
    (hT : ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm.le).posPow hA h σ
          ⟨_, hA.toLp_mem_domain_posPow_sectionChartSobolevRealization h hpos hP hker σ u⟩ =
        ContMDiffSection.toLp 2 μ (T u)) :
    P ∘ₗ T ∘ₗ G = T := by
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le
  -- `A^{-σ}` inverts `A^σ`: `u = A^{-σ} (T u)`.
  have hσ (u) : ContMDiffSection.toLp 2 μ u = A.negPow hA h σ (ContMDiffSection.toLp 2 μ (T u)) :=
    (LinearPMap.posPow_apply_eq_iff hpos hker σ _ _).1 (hT u)
  -- `T (G u) = A^{-1} (T u)`: both are sent to `A^{-1} u` by the injective `A^{-σ}`.
  have hTG (u) : ContMDiffSection.toLp 2 μ (T (G u)) =
      A.negPow hA h 1 (ContMDiffSection.toLp 2 μ (T u)) :=
    LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker σ <| by
      rw [← hσ, ← hG, hσ u, (LinearPMap.commute_negPow_negPow hpos 1 σ).apply_apply]
  refine LinearMap.ext fun u ↦ ?_
  simpa only [LinearMap.comp_apply, pow_one] using
    pow_apply_eq_of_contMDiffSectionToLp_eq_negPow_natCast hP hm.le hA h hpos hker 1
      (w := T (G u)) (u := T u) (by simpa only [Nat.cast_one] using hTG u)

/-- **Positive powers agreeing with classical operators modulo smoothing remainders are
classical.** On a compact manifold of positive dimension, let `P : Γ(E) → Γ(E)` be an elliptic
classical pseudodifferential operator of order `m > 0` whose realization `A` in `L²(E, μ)` with
domain `H^m(M; E)` is self-adjoint, strictly positive and has compact resolvent. Let `σ ≥ 0` and
let `Q` be a classical pseudodifferential operator of order `m σ` such that for every `s ≥ 0`
there is a bounded operator `S : L²(E, μ) → H^s(M; E)` with `A^σ u = Q u - S u` for every smooth
section `u`. Then `A^σ` is a classical pseudodifferential operator of order `m σ` on smooth
sections: there is a classical `T` of order `m σ` such that every smooth section `u` lies in the
domain of `A^σ` with `A^σ u = T u`, and `T - Q` has order `-∞`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_eq_sub [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) {σ : ℝ≥0}
    {Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (m * σ))
    (hrem : ∀ s : ℝ≥0, ∃ S : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s,
      ∀ u (hu : ContMDiffSection.toLp 2 μ u ∈
        ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).posPow hA h σ).domain),
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
            hm.le).posPow hA h σ ⟨_, hu⟩ =
          ContMDiffSection.toLp 2 μ (Q u) - sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ
            hρψ s.coe_nonneg (S (ContMDiffSection.toLp 2 μ u))) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (m * σ) ∧
      T - Q ∈ sectionSmoothingPseudodifferentialOperators ∧
      ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈
          ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
            hm.le).posPow hA h σ).domain,
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
            hm.le).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u) := by
  obtain ⟨G, hGmem, hG⟩ := exists_inverse hm hA h hpos hker hP hPe
  obtain ⟨hdom, T, hT⟩ := exists_linearMap_posPow_eq_toLp hm hA h hpos hker hP hPe σ
  have hPTG := comp_comp_eq_of_posPow_eq_toLp hm hA h hpos hker hP hG hT
  -- The remainder `T - Q` maps `H⁰(M; E)` into every `H^s(M; E)`.
  obtain ⟨C₀, hC₀⟩ := exists_norm_toLp_le_norm_sectionChartReading_zero he ψ t ρ hρ b hμ hψ hρψ
  have hTQ := sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq (t := t)
    (hρ := hρ) (b := b) (t' := t) (hχ := hρ) (b' := b) hψ hρψ hψ hρψ hQ hP hGmem hm hPTG (s₀ := 0)
    fun s ↦ ?_
  · refine ⟨T, ?_, hTQ, fun u ↦ ⟨hdom u, hT u⟩⟩
    rw [← sub_add_cancel T Q]
    exact add_mem
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _
        hTQ) hQ
  obtain ⟨S, hS⟩ := hrem s.toNNReal
  refine ⟨‖S‖ * |C₀|, fun u ↦ ?_⟩
  -- The chart readings of order `max s 0` of `(T - Q) u` are `-S u`.
  have hs : (0 : ℝ) ≤ s.toNNReal := NNReal.coe_nonneg _
  have hTQu : toSectionChartSobolevSpace he ψ t ρ hρ b s.toNNReal ((T - Q) u) =
      -S (ContMDiffSection.toLp 2 μ u) :=
    sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ hs <| by
      rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace, map_neg, LinearMap.sub_apply,
        map_sub, ← hT, hS u (hdom u)]
      abel
  have hn : ‖sectionChartReading he ψ t ρ hρ b s.toNNReal ((T - Q) u)‖ =
      ‖S (ContMDiffSection.toLp 2 μ u)‖ := by
    rw [← norm_neg (S _), ← hTQu, toSectionChartSobolevSpace, LinearMap.norm_toRangeClosure]
  have hle : s ≤ (s.toNNReal : ℝ) := Real.le_coe_toNNReal s
  calc ‖sectionChartReading he ψ t ρ hρ b s ((T - Q) u)‖
      ≤ ‖sectionChartReading he ψ t ρ hρ b s.toNNReal ((T - Q) u)‖ :=
        norm_sectionChartReading_le_of_le he ψ t ρ hρ b hle ((T - Q) u)
    _ ≤ ‖S‖ * (|C₀| * ‖sectionChartReading he ψ t ρ hρ b 0 u‖) := by
        rw [hn]
        refine (S.le_opNorm _).trans ?_
        gcongr
        exact le_mul_of_le_mul_of_nonneg_right (hC₀ u) (le_abs_self C₀) (norm_nonneg _)
    _ = ‖S‖ * |C₀| * ‖sectionChartReading he ψ t ρ hρ b 0 u‖ := by ring

end IsSectionClassicalElliptic

end General

/-! ### Seeley's cutoffs -/

section Cutoffs

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {γ : Type*}
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}

/-- **Seeley's cutoffs.** If `ρᵢ = 1` near `eᵢ⁻¹(supp φᵢ)`, there are cutoffs `ψᵢ` equal to `1` near
the support of `φᵢ` and `θᵢ` equal to `1` on the support of `ψᵢ` with `ρᵢ = 1` on
`eᵢ⁻¹(supp θᵢ)`. -/
private theorem exists_cutoffs {ρ : γ → M → ℝ}
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hρφ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ρ i ((e i).symm y) = 1) :
    ∃ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ),
      (∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1) ∧ (∀ i, ∀ y ∈ tsupport (ψ i), θ i y = 1) ∧
      ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1 := by
  -- An open set `Wᵢ` of the chart target containing the support of `φᵢ`, over which `ρᵢ = 1`.
  have hW (i : γ) : ∃ W : Set (CoordinateSpace n), IsOpen W ∧ tsupport (φ i) ⊆ W ∧
      W ⊆ (e i).target ∧ ∀ y ∈ W, ρ i ((e i).symm y) = 1 := by
    obtain ⟨U, hU, hφU, hU1⟩ := eventually_nhdsSet_iff_exists.1 (hρφ i)
    exact ⟨U ∩ (e i).target, hU.inter (e i).open_target, subset_inter hφU (φ i).tsupport_subset,
      inter_subset_right, fun y hy ↦ hU1 y hy.1⟩
  choose W hW hφW hWt hW1 using hW
  -- `ψᵢ` and `θᵢ` are supported in `Wᵢ`.
  choose ψ hφψ hψW using fun i ↦ (TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (φ i).hasCompactSupport.isCompact
    ((hW i).mem_nhdsSet.2 (hφW i)) ((hφW i).trans (hWt i))).imp fun _ h ↦ h.2
  choose θ hψθ hθW using fun i ↦ (TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (ψ i).hasCompactSupport.isCompact
    ((hW i).mem_nhdsSet.2 (hψW i)) ((hψW i).trans (hWt i))).imp fun _ h ↦ h.2
  exact ⟨ψ, θ, hφψ, fun i y hy ↦ (hψθ i).self_of_nhdsSet y hy, fun i y hy ↦ hW1 i y (hθW i hy)⟩

end Cutoffs

/-! ### Operators of Laplace type on vector bundles -/

section LaplaceType

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr
    b.complexification.equivFunL.symm b.complexification.equivFunL.symm :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

variable {κ γ : Type*} [Fintype κ] [Fintype γ]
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
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)

-- The Hermitian metric of `ℂ ⊗ V` from `g`, the real structures `NormedSpace.complexToReal` on its
-- fibres and model fibre with the real and smooth vector bundle structures for them, and the
-- continuity of its fibre norm, installed in the statements and proofs below, as in
-- `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.PositivePower`.
local macro "withComplexifiedMetric " F:term:max V:term:max n:term:max g:term:max " in "
    t:term : term =>
  `(letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] $V x) := ($g).complexificationNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (ℂ ⊗[ℝ] $V x) := ($g).complexificationInnerProductSpace
    letI : ∀ x, Module ℝ (ℂ ⊗[ℝ] $V x) := fun _ ↦ NormedSpace.complexToReal.toModule
    letI : NormedSpace ℝ (Complexification $F) := NormedSpace.complexToReal
    letI : VectorBundle ℝ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) :=
      instVectorBundleRealComplexification $F $V
    letI : ContMDiffVectorBundle ∞ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x)
        𝓘(ℝ, CoordinateSpace $n) :=
      instContMDiffVectorBundleComplexification
    haveI := ($g).continuousFiberNorm_complexification
    $t)

/-- The realization of the complexification of `P` in `L²(ℂ ⊗ V, μ)`, with domain `H²(M; ℂ ⊗ V)`
read through the chart and frame data `e₀`, `φ₀`, `t₀`, `ρ₀` and the complexified basis `b_ℂ`. -/
local notation "𝒜" => sectionChartSobolevRealization hμ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀
  hρ₀φ₀ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀ hρ₀φ₀ (ContMDiffSection.complexifyLinearMap P.val)
  (zero_le_two : (0 : ℝ) ≤ 2)

/-- **Seeley's chart quantization on smooth sections.** Read in `L²(ℂ ⊗ V, μ)`, the chart
quantization `Op_χ(d) : H^k(M; ℂ ⊗ V) → H⁰(M; ℂ ⊗ V)` of classical matrix symbols `dᵢ` of order
`k`, applied to a smooth section `u`, is the class of the smooth section `∑ᵢ Op(dᵢ) u`, the sum of
the chart quantizations (`OpenPartialHomeomorph.sectionChartQuantization`) of the `dᵢ`. -/
private theorem sectionChartSobolevToLpSection_sectionChartSobolevQuantization_toLp
    {φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hθt : ∀ i, (e i).symm '' tsupport (θ i) ⊆ ((t i).complexification).baseSet)
    (hφt : ∀ i, (e i).symm '' tsupport (φ i) ⊆ ((t i).complexification).baseSet)
    (hρφ : ∀ i, ∀ y ∈ tsupport (φ i), ρ i ((e i).symm y) = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {k : ℝ}
    (d : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) k) :
    withComplexifiedMetric F V n g in
    ∀ (hd : ∀ i, ((d i).toSymbol.map Φ).HasCompactSpatialSupport)
      (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯),
    sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
        (sub_self k).ge
        (sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
          b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ)
          (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ)
          (fun i ↦ (d i).toSymbol.map Φ) hd k
          (toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification k u)) =
      ContMDiffSection.toLp 2 μ ((∑ i, (e i).sectionChartQuantization (he i)
        (t i).complexification (t i).complexification (θ i) (φ i) (hθt i) (hφt i)
        ((d i).map Φ)) u) := by
  intro hd u
  refine withComplexifiedMetric F V n g in ?_
  have key := sectionChartSobolevQuantization_toSectionChartSobolevSpace_toSymbol he₀ t₀ hρ₀
    b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    hφ₀ hρ₀φ₀ hθt hφt hρφ hρθ (fun i ↦ (d i).map Φ)
    (fun i ↦ by rw [ClassicalSymbol.toSymbol_map]; exact hd i) k u
  simp only [ClassicalSymbol.toSymbol_map] at key
  have key2 := congrArg (sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ
    hφ₀ hρ₀φ₀ (sub_self k).ge) key
  rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace] at key2
  rw [LinearMap.sum_apply]
  exact key2

open IsSectionClassicalElliptic in
include ht hρ in
/-- **The positive powers of an operator of Laplace type on a vector bundle are classical
pseudodifferential operators.** Let `V` be a real vector bundle over a compact manifold of positive
dimension modelled on `ℝⁿ`, with a smooth Riemannian metric `g`, and let `P : Γ(V) → Γ(V)` be a
real differential operator of order at most `2` whose geometric principal symbol is a negative
scalar at every nonzero covector, such as an operator of Laplace type `1 + ∇*∇`. Give the fibres of
`ℂ ⊗ V` the Hermitian metric of the complexification of `g`, let `μ` be a finite measure with a
smooth positive density, and suppose that the realization `A` of the complexification of `P` in
`L²(ℂ ⊗ V, μ)` with domain `H²(M; ℂ ⊗ V)` is self-adjoint, strictly positive and has compact
resolvent. Then for every real `σ ≥ 0` there is a classical pseudodifferential operator `T` of
order `2 σ` on the sections of `ℂ ⊗ V` which is `A^σ` on smooth sections: every smooth section `u`
lies in the domain of `A^σ`, and `A^σ u = T u`.

The charts `eᵢ`, trivializations `tᵢ` and cutoffs `φᵢ`, `ρᵢ` enter Seeley's description of the
powers (`TauCeti.exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`):
the `φᵢ` form a chart partition and `ρᵢ = 1` near `eᵢ⁻¹(supp φᵢ)`. The further cutoffs of that
description are built in the proof. This is the bundle form of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_posPow_sectionChartSobolevRealization
    [NeZero n]
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hρφ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ρ i ((e i).symm y) = 1) (σ : ℝ≥0) :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : LpSection ℂ (Complexification F)
        (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_ : (𝒜).ker = ⊥),
    ∃ T : Module.End ℂ
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (2 * σ) ∧
      ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜).posPow hA h σ).domain,
        (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u) := by
  intro hA h hpos hker
  classical
  refine withComplexifiedMetric F V n g in ?_
  have hP' : ContMDiffSection.complexifyLinearMap P.val ∈
      sectionClassicalPseudodifferentialOperators 2 := by
    simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  have hPe : IsSectionClassicalElliptic 2 (ContMDiffSection.complexifyLinearMap P.val) := by
    simpa using isSectionClassicalElliptic_complexifyLinearMap_of_sectionPrincipalSymbol_eq_smul_id
      P.property fun y ζ hζ ↦ (hP y ζ hζ).imp fun _ hq ↦ ⟨hq.1.ne, hq.2⟩
  -- Seeley's cutoffs: `ψᵢ = 1` near the support of `φᵢ` and `θᵢ = 1` on that of `ψᵢ`.
  obtain ⟨ψ, θ, hφψ, hθψ, hρθ⟩ := exists_cutoffs (ρ := fun i ↦ ρ i) hρφ
  -- Seeley's description `A^σ = Op_χ(d) - S` by classical symbols `dᵢ`.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, d, hd, -, -, hS⟩ :=
    exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub b he₀ hρ₀
      hφ₀ hρ₀φ₀ he ht hρ hμ g hP hφ hφψ hθψ hρθ σ hA h hpos hker
  -- The cutoffs `θᵢ` and `φᵢ` are supported in the chart targets, and `ρᵢ = 1` over them.
  have hθt := symm_image_tsupport_subset_baseSet_complexification ht θ
  have hφt := symm_image_tsupport_subset_baseSet_complexification ht φ
  have hφθ (i : γ) : ∀ y ∈ tsupport (φ i), θ i y = 1 := fun y hy ↦ hθψ i y
    (tsupport_subset_tsupport_of_forall_eq_one (hφψ i).self_of_nhdsSet hy)
  -- The chart quantization `∑ᵢ Op(dᵢ)` on smooth sections, of order `2 σ`.
  have hQ := sum_sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators b he g hθt
    hφt d
  refine (exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_eq_sub two_pos hA h hpos
    hker hP' hPe hQ fun s ↦ ?_).imp fun _ hT ↦ ⟨hT.1, hT.2.2⟩
  -- The remainder `S`, read in `H^s(M; ℂ ⊗ V)`, and Seeley's description at `u`.
  obtain ⟨S, hS⟩ := hS (s / 2)
  have hs : (s : ℝ) ≤ ((s / 2 : ℝ≥0) : ℝ) * 2 := by push_cast; linarith
  refine ⟨sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hs ∘L S, fun u hu ↦ ?_⟩
  obtain ⟨hx, hEq⟩ := hS (toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (2 * σ) u)
  -- Both sides read in `L²`: `u` and `S u` through `H^{2σ}` and `H^s ⊇ H^{(s/2) 2}`.
  have hxu := sectionChartSobolevToLpSection_toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀
    b.complexification hμ hφ₀ hρ₀φ₀ (by positivity : (0 : ℝ) ≤ 2 * σ) u
  have hval : (⟨_, hu⟩ : ((𝒜).posPow hA h σ).domain) = ⟨_, hx⟩ := Subtype.ext hxu.symm
  have hincl := sectionChartSobolevToLpSection_sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀
    b.complexification hμ hφ₀ hρ₀φ₀ s.coe_nonneg hs (S (ContMDiffSection.toLp 2 μ u))
  rw [hval, hEq, hxu, ContinuousLinearMap.comp_apply,
    sectionChartSobolevToLpSection_sectionChartSobolevQuantization_toLp hμ b he₀ hρ₀ hφ₀ hρ₀φ₀ he
      hρ g hθt hφt (fun i y hy ↦ hρθ i y (tsupport_subset_tsupport_of_forall_eq_one (hφθ i) hy))
      hρθ, hincl]

open IsSectionClassicalElliptic in
include ht hρ in
/-- **The principal symbol of the positive powers of an operator of Laplace type on a bundle.**
Let `P` be a real differential operator of order at most `2` on the sections of `V` whose geometric
principal symbol is a negative scalar at every nonzero covector, let the charts, frames and cutoffs
be as in the classicality of the powers (in the namespace `TauCeti`,
`exists_mem_sectionClassicalPseudodifferentialOperators_posPow_sectionChartSobolevRealization`), and
suppose that the realization `A` of the complexification of `P` in `L²(ℂ ⊗ V, μ)` with domain
`H²(M; ℂ ⊗ V)` is self-adjoint, strictly positive and has compact resolvent. Let `σ ≥ 0` and let
`T` be an operator on the smooth sections of `ℂ ⊗ V` which is `A^σ` there: every smooth section `u`
lies in the domain of `A^σ` and `A^σ u = T u`. Then at every nonzero covector `ξ ∈ T*ₓM` at which
the geometric principal symbol of `P` is `r • id`, the principal symbol of order `2 σ` of `T` is
`(-r) ^ σ • id`, the `σ`-th power of the principal symbol `-r • id` of the complexification of
`P`. This is the bundle form of
`TauCeti.classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization`. -/
theorem sectionClassicalPrincipalSymbol_eq_rpow_of_posPow_sectionChartSobolevRealization
    [NeZero n]
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hρφ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ρ i ((e i).symm y) = 1) {σ : ℝ≥0} :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : LpSection ℂ (Complexification F)
        (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_ : (𝒜).ker = ⊥)
      {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯},
      (∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜).posPow hA h σ).domain,
        (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u)) →
      ∀ (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}, ξ ≠ 0 → ∀ {r : ℝ},
        sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint P ξ =
          r • (LinearMap.id : V x →ₗ[ℝ] V x) →
        sectionClassicalPrincipalSymbol (2 * σ) T x ξ =
          (((-r) ^ (σ : ℝ) : ℝ) : ℂ) • (LinearMap.id : ℂ ⊗[ℝ] V x →ₗ[ℂ] ℂ ⊗[ℝ] V x) := by
  intro hA h hpos hker T hT x ξ hξ r hr
  refine withComplexifiedMetric F V n g in ?_
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hP' : ContMDiffSection.complexifyLinearMap P.val ∈
      sectionClassicalPseudodifferentialOperators 2 := by
    simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  have hPe : IsSectionClassicalElliptic 2 (ContMDiffSection.complexifyLinearMap P.val) := by
    simpa using isSectionClassicalElliptic_complexifyLinearMap_of_sectionPrincipalSymbol_eq_smul_id
      P.property fun y ζ hζ ↦ (hP y ζ hζ).imp fun _ hq ↦ ⟨hq.1.ne, hq.2⟩
  obtain ⟨ψ, θ, hφψ, hθψ, hρθ⟩ := exists_cutoffs (ρ := fun i ↦ ρ i) hρφ
  -- A classical `Q` of order `2 σ` with principal symbol `(-r) ^ σ • id`, which is `A^σ` modulo
  -- remainders gaining every order from `L²`.
  obtain ⟨Q, hQ, hQσ, hS⟩ := exists_sectionClassicalPrincipalSymbol_eq_rpow_and_posPow_eq_sub hμ b
    he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ g hP hφ hφψ hθψ hρθ σ hA h hpos hker
  -- Such a remainder has order `-∞`, and `T` is the classical operator it turns `Q` into.
  obtain ⟨T', -, hT'Q, hT'⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_eq_sub two_pos hA h hpos hker
      hP' hPe hQ hS
  obtain rfl : T = T' := LinearMap.ext fun u ↦ ContMDiffSection.toLp_injective 2 μ <| by
    obtain ⟨hu, hTu⟩ := hT u
    obtain ⟨hu', hT'u⟩ := hT' u
    rw [← hTu, ← hT'u]
  rw [← add_sub_cancel Q T, sectionClassicalPrincipalSymbol_add_of_mem_sub_one
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _
      hT'Q), hQσ x hξ hr]

namespace IsSectionLaplaceType

include ht hρ in
/-- **The principal symbol of the positive powers of an operator of Laplace type on a bundle**, in
terms of the metric. If `P` is of Laplace type with constant `c`, `σ(P)(ξ) = -c ‖ξ‖² • id`
(`TauCeti.IsSectionLaplaceType`), then an operator `T` on the smooth sections of `ℂ ⊗ V` which is
`A^σ` there has principal symbol `c ^ σ ‖ξ‖ ^ (2 σ) • id` of order `2 σ` at every nonzero covector
`ξ ∈ T*ₓM`. For instance, if `A` is the realization of `L = 1 + ∇*∇` for a metric connection, then
`L^{s/2}`, `s ≥ 0`, is classical of order `s` with principal symbol `‖ξ‖ ^ s • id`. -/
theorem sectionClassicalPrincipalSymbol_eq_of_posPow_sectionChartSobolevRealization
    [NeZero n] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] {c : ℝ}
    (hL : IsSectionLaplaceType P c) {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hρφ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ρ i ((e i).symm y) = 1) {σ : ℝ≥0} :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : LpSection ℂ (Complexification F)
        (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_ : (𝒜).ker = ⊥)
      {T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯},
      (∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜).posPow hA h σ).domain,
        (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (T u)) →
      ∀ (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}, ξ ≠ 0 →
        sectionClassicalPrincipalSymbol (2 * σ) T x ξ =
          ((c ^ (σ : ℝ) * ‖ξ‖ ^ (2 * (σ : ℝ)) : ℝ) : ℂ) •
            (LinearMap.id : ℂ ⊗[ℝ] V x →ₗ[ℂ] ℂ ⊗[ℝ] V x) := by
  intro hA h hpos hker T hT x ξ hξ
  refine withComplexifiedMetric F V n g in ?_
  rw [sectionClassicalPrincipalSymbol_eq_rpow_of_posPow_sectionChartSobolevRealization hμ b he₀ hρ₀
      hφ₀ hρ₀φ₀ he ht hρ g
      (fun _ _ ↦ hL.exists_neg_sectionPrincipalSymbol_eq_smul_id
        BoundarylessManifold.isInteriorPoint)
      hφ hρφ hA h hpos hker hT x hξ
      (hL.sectionPrincipalSymbol_eq BoundarylessManifold.isInteriorPoint ξ),
    neg_neg, Real.mul_rpow hL.pos.le (by positivity), ← Real.rpow_natCast_mul (norm_nonneg ξ),
    Nat.cast_ofNat]

end IsSectionLaplaceType

end LaplaceType

end TauCeti
