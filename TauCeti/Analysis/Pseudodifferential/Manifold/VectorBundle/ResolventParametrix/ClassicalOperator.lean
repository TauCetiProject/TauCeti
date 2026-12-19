/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Inverse
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.NegativePower
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Remainder
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Section
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.PositivePower.Classical

/-!
# Negative powers of elliptic operators on bundles as classical pseudodifferential operators

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, `μ` a finite measure on `M`
with a smooth positive density, `E` a smooth complex vector bundle over `M` with
finite-dimensional model fibre whose fibres carry Hermitian inner products with continuous norms,
and `P : Γ(E) → Γ(E)` an elliptic classical pseudodifferential operator of order `m > 0`. Read the
Sobolev spaces `H^s(M; E)` through chart and frame data forming a partition, and suppose the
realization `A` of `P` in `L²(E, μ)` with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`) is self-adjoint, strictly positive and has compact
resolvent. Its negative powers `A^{-σ}` (`LinearPMap.negPow`) map smooth sections to smooth
sections (`exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp` in the namespace
`TauCeti.IsSectionClassicalElliptic`), so they act on smooth sections.

This file shows that `A^{-σ}` is a classical pseudodifferential operator of order `-m σ` on smooth
sections as soon as it agrees with one modulo remainders gaining every order from `L²`: if `Q` is
a classical pseudodifferential operator of order `-m σ` and for every `s ≥ 0` there is a bounded
operator `S : L²(E, μ) → H^s(M; E)` with `A^{-σ} u = Q u - S u` for every smooth section `u`, then
there is a classical pseudodifferential operator `T` of order `-m σ` with `A^{-σ} u = T u` for
every smooth section `u`, and `T - Q` has order `-∞`
(`exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_sub` in the namespace
`TauCeti.IsSectionClassicalElliptic`). If this holds for every `0 < τ < 1`, then every negative
power `A^{-σ}`, `σ ≥ 0`, is classical of order `-m σ` on smooth sections
(`exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_forall_lt_one` in the same
namespace), since `A^{-σ} = A^{-k} A^{-τ}` with `k = ⌊σ⌋` and `τ = σ - k`.

**Chart quantizations.** Seeley's construction describes the powers as chart quantizations of
classical symbols: `A^{-σ} = Op_χ(a) - S` with `Op_χ(a)` the chart quantization on the Sobolev
scale (`TauCeti.sectionChartSobolevQuantization`) of classical symbols `aᵢ` of order `-m σ` and
`S` gaining every order from `L²`. On smooth sections `Op_χ(a)` is the sum of the chart
quantizations of the `aᵢ`, a classical pseudodifferential operator, so such a description makes
`A^{-σ}` classical of order `-m σ` on smooth sections
(`exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_quantization_sub`
in the namespace `TauCeti.IsSectionClassicalElliptic`).

**Operators of Laplace type.** Seeley's construction provides such descriptions for the
complexification of a real differential operator `P` of order at most `2` on a real vector bundle
`V` whose principal symbol is a negative scalar, such as `1 + ∇*∇`: for `0 < τ < 1`,
`A^{-τ} = Op_χ(c) - S` with `Op_χ(c)` the chart quantization of classical symbols of order `-2 τ`
and `S` gaining every order from `L²`
(`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`). On
smooth sections of `ℂ ⊗ V`, `Op_χ(c)` is a sum of chart quantizations, a classical
pseudodifferential operator. So for every real `σ ≥ 0` the power `A^{-σ}` is a classical
pseudodifferential operator of order `-2 σ` on the smooth sections of `ℂ ⊗ V`
(`exists_mem_sectionClassicalPseudodifferentialOperators_negPow_sectionChartSobolevRealization` in
the namespace `TauCeti`).
This is the bundle form of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`.

**Principal symbols.** For such `P`, every operator `T` on smooth sections which is `A^{-σ}` there
has principal symbol of order `-2 σ` equal to `(-r) ^ (-σ) • id` at every nonzero covector
`ξ ∈ T*ₓM` at which the geometric principal symbol of `P` is `r • id`
(`sectionClassicalPrincipalSymbol_eq_rpow_neg_of_negPow_sectionChartSobolevRealization` in the
namespace `TauCeti`). The operator `U` which is `A^σ` on smooth sections is a right inverse of `T`,
so `σ(T) ∘ σ(U) = id`, and `σ(U) = (-r) ^ σ • id`
(`TauCeti.sectionClassicalPrincipalSymbol_eq_rpow_of_posPow_sectionChartSobolevRealization`). For
an operator of Laplace type with constant `c` this is `c ^ (-σ) ‖ξ‖ ^ (-2 σ) • id`
(`IsSectionLaplaceType.sectionClassicalPrincipalSymbol_eq_of_negPow_sectionChartSobolevRealization`
in the namespace `TauCeti`); for `L = 1 + ∇*∇` and `s ≤ 0`, `L^{s/2}` is a classical operator of
order `s` with principal symbol `‖ξ‖ ^ s • id`.

## The argument

The inverse `G` of `P` on smooth sections, which is `A^{-1}` there, is a left inverse of `P`, so
it is a classical pseudodifferential operator of order `-m`
(`mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id` in the namespace
`TauCeti.IsSectionClassicalElliptic`).
The powers of `A` commute, so the operator `T` on smooth sections given by `A^{-σ}` satisfies
`T = P T G`. The remainder `T - Q` maps `L²(E, μ) = H⁰(M; E)` into every `H^s(M; E)`, so it has
order `-∞` by `TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq`:
conjugating by `P` and `G` moves the source space of the remainder down by `m` orders at a time.
This is the bundle form of the argument of
`TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalOperator`.

## Main results

* `exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_sub` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: a negative power that agrees with a classical operator
  of order `-m σ` modulo remainders gaining every order from `L²` is classical of order `-m σ` on
  smooth sections.
* `exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_forall_lt_one` in the same
  namespace: if the powers `A^{-τ}`, `0 < τ < 1`, are classical on smooth sections, so are all
  negative powers.
* `exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_quantization_sub`
  in the same namespace: a negative power that is a chart quantization of classical symbols of
  order `-m σ` modulo remainders gaining every order from `L²` is classical of order `-m σ` on
  smooth sections.
* `exists_mem_sectionClassicalPseudodifferentialOperators_negPow_sectionChartSobolevRealization` in
  the namespace `TauCeti`: the negative powers of an operator of Laplace type on a vector bundle
  are classical of order `-2 σ` on smooth sections.
* `sectionClassicalPrincipalSymbol_eq_rpow_neg_of_negPow_sectionChartSobolevRealization` in the
  namespace `TauCeti`: their principal symbol is `(-r) ^ (-σ) • id`.
* `IsSectionLaplaceType.sectionClassicalPrincipalSymbol_eq_of_negPow_sectionChartSobolevRealization`
  in the namespace `TauCeti`: for an operator of Laplace type with constant `c`, it is
  `c ^ (-σ) ‖ξ‖ ^ (-2 σ) • id`.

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

omit hpos hker in
/-- `A^{-σ}` acts on smooth sections: there is an operator `T` on smooth sections with
`A^{-σ} u = T u`. -/
private theorem exists_linearMap_negPow_eq_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (σ : ℝ≥0) :
    ∃ T : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le
  let L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] LpSection ℂ V E 2 μ :=
    (A.negPow hA h σ).toLinearMap ∘ₗ ContMDiffSection.toLp 2 μ
  have hL (u) : L u ∈ LinearMap.range
      (ContMDiffSection.toLp 2 μ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] _) :=
    let ⟨v, hv⟩ := exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h hP hPe σ u
    ⟨v, hv⟩
  exact ⟨L.codRestrictOfInjective _ (ContMDiffSection.toLp_injective 2 μ) hL,
    fun u ↦ (L.codRestrictOfInjective_comp_apply _ (ContMDiffSection.toLp_injective 2 μ) hL u).symm⟩

/-- **The inverse of `P` on smooth sections.** There is a classical pseudodifferential operator
`G` of order `-m` which is `A^{-1}` on smooth sections; and every smooth `w` is `A^{-1} (P w)`. -/
private theorem exists_inverse [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ∃ G : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      G ∈ sectionClassicalPseudodifferentialOperators (-m) ∧
      (∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h 1 (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (G u)) ∧
      ∀ w, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h 1 (ContMDiffSection.toLp 2 μ (P w)) =
        ContMDiffSection.toLp 2 μ w := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨G, hG⟩ := exists_linearMap_negPow_eq_toLp hm hA h hP hPe 1
  -- `A^{-1} (P w) = w` on smooth sections.
  have hA1 (w) : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).negPow hA h 1 (ContMDiffSection.toLp 2 μ (P w)) = ContMDiffSection.toLp 2 μ w := by
    simpa only [pow_one, Nat.cast_one] using
      negPow_natCast_contMDiffSectionToLp_pow_apply hP hm.le hA h hpos hker 1 w
  have hGP : G ∘ₗ P = LinearMap.id := LinearMap.ext fun w ↦
    ContMDiffSection.toLp_injective 2 μ <| by
      rw [LinearMap.comp_apply, ← hG, hA1, LinearMap.id_apply]
  exact ⟨G, hPe.mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id hP hGP, hG, hA1⟩

/-- **Negative powers agreeing with classical operators modulo smoothing remainders are
classical.** On a compact manifold of positive dimension, let `P : Γ(E) → Γ(E)` be an elliptic
classical pseudodifferential operator of order `m > 0` whose realization `A` in `L²(E, μ)` with
domain `H^m(M; E)` is self-adjoint, strictly positive and has compact resolvent. Let `σ ≥ 0` and
let `Q` be a classical pseudodifferential operator of order `-m σ` such that for every `s ≥ 0`
there is a bounded operator `S : L²(E, μ) → H^s(M; E)` with `A^{-σ} u = Q u - S u` for every
smooth section `u`. Then `A^{-σ}` is a classical pseudodifferential operator of order `-m σ` on
smooth sections: there is a classical `T` of order `-m σ` with `A^{-σ} u = T u` for every smooth
section `u`, and `T - Q` has order `-∞`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_sub [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) {σ : ℝ≥0}
    {Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-(m * σ)))
    (hrem : ∀ s : ℝ≥0, ∃ S : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s,
      ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (Q u) - sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          s.coe_nonneg (S (ContMDiffSection.toLp 2 μ u))) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * σ)) ∧
      T - Q ∈ sectionSmoothingPseudodifferentialOperators ∧
      ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffSection.toLp_injective (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E)
    2 μ
  obtain ⟨G, hGmem, hG, hA1⟩ := exists_inverse hm hA h hpos hker hP hPe
  obtain ⟨T, hT⟩ := exists_linearMap_negPow_eq_toLp hm hA h hP hPe σ
  -- `T = P T G`: both `T (G u)` and `P (T (G u))` have the image `A^{-1} (T u)` under `A^{-1}`.
  have hcomm (f) :=
    congrArg (· f) (LinearPMap.commute_negPow_negPow (hA := hA) (h := h) hpos 1 σ).eq
  simp only [mul_apply_eq_comp] at hcomm
  have hPTG : P ∘ₗ T ∘ₗ G = T := LinearMap.ext fun u ↦ hinj <|
    LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker 1 <| by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hA1, ← hT, ← hG, ← hcomm, hT]
  -- The remainder `T - Q` maps `H⁰(M; E)` into every `H^s(M; E)`.
  obtain ⟨C₀, hC₀⟩ := exists_norm_toLp_le_norm_sectionChartReading_zero he ψ t ρ hρ b hμ hψ hρψ
  have hTQ := sub_mem_sectionSmoothingPseudodifferentialOperators_of_comp_comp_eq (t := t)
    (hρ := hρ) (b := b) (t' := t) (hχ := hρ) (b' := b) hψ hρψ hψ hρψ hQ hP hGmem hm hPTG (s₀ := 0)
    fun s ↦ ?_
  · refine ⟨T, ?_, hTQ, hT⟩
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
        map_sub, ← hT, hS u]
      abel
  have hn : ‖sectionChartReading he ψ t ρ hρ b s.toNNReal ((T - Q) u)‖ =
      ‖S (ContMDiffSection.toLp 2 μ u)‖ := by
    rw [← norm_neg (S _), ← hTQu, LinearMap.norm_toRangeClosure]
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

/-- **The negative powers are classical once the fractional ones are.** On a compact manifold of
positive dimension, let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of
order `m > 0` whose realization `A` in `L²(E, μ)` with domain `H^m(M; E)` is self-adjoint, strictly
positive and has compact resolvent. If for every `0 < τ < 1` there is a classical
pseudodifferential operator of order `-m τ` which is `A^{-τ}` on smooth sections, then for every
real `σ ≥ 0` there is a classical pseudodifferential operator `T` of order `-m σ` with
`A^{-σ} u = T u` for every smooth section `u`. Indeed `A^{-σ} = G^k A^{-τ}` for `k = ⌊σ⌋` and
`τ = σ - k`, where `G` is the inverse of `P` on smooth sections, classical of order `-m`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_forall_lt_one [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (H : ∀ τ : ℝ≥0, 0 < τ → τ < 1 → ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * τ)) ∧
      ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h τ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u))
    (σ : ℝ≥0) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * σ)) ∧
      ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u) := by
  obtain ⟨G, hGmem, hG, -⟩ := exists_inverse hm hA h hpos hker hP hPe
  -- `A^{-k} = G^k` on smooth sections.
  have hGk (k : ℕ) (u) : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
      hρψ P hm.le).negPow hA h k (ContMDiffSection.toLp 2 μ u) =
      ContMDiffSection.toLp 2 μ ((G ^ k) u) := by
    induction k generalizing u with
    | zero => rw [Nat.cast_zero, LinearPMap.negPow_zero hpos, pow_zero, one_apply_eq_self,
        one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, ← ih, ← hG, Nat.cast_succ, LinearPMap.negPow_add hpos,
        mul_apply_eq_comp]
  have hGkmem (k : ℕ) : G ^ k ∈ sectionClassicalPseudodifferentialOperators (k * -m) :=
    pow_mem_sectionClassicalPseudodifferentialOperators hGmem k
  -- Write `σ = k + τ` with `k = ⌊σ⌋` and `0 ≤ τ < 1`.
  set k := ⌊σ⌋₊
  have hσk : σ = k + (σ - k) :=
    (add_tsub_cancel_of_le (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ σ))).symm
  rcases eq_zero_or_pos (σ - k) with hτ | hτ
  · refine ⟨G ^ k, ?_, fun u ↦ ?_⟩
    · convert hGkmem k using 2
      rw [hσk, hτ]
      push_cast
      ring
    · rw [← hGk, hσk, hτ, add_zero]
  · have hτ1 : σ - k < 1 :=
      (tsub_lt_iff_left (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ σ))).2 (Nat.lt_floor_add_one σ)
    obtain ⟨T, hT, hTu⟩ := H _ hτ hτ1
    refine ⟨(G ^ k) ∘ₗ T, ?_, fun u ↦ ?_⟩
    · convert comp_mem_sectionClassicalPseudodifferentialOperators (hGkmem k) hT using 2
      conv_lhs => rw [hσk]
      push_cast
      ring
    · rw [LinearMap.comp_apply, ← hGk, ← hTu, ← mul_apply_eq_comp, ← LinearPMap.negPow_add hpos,
        ← hσk]


/-- **Negative powers that are chart quantizations modulo remainders are classical.** On a compact
manifold of positive dimension, let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential
operator of order `m > 0` whose realization `A` in `L²(E, μ)` with domain `H^m(M; E)` is
self-adjoint, strictly positive and has compact resolvent. Let `σ ≥ 0`, and let `aᵢ` be classical
symbols of order `m' = -m σ` with compact spatial support, in finitely many charts `cᵢ` of the
maximal atlas, with cutoffs `θᵢ`, `ψ₀ᵢ`, trivializations `sᵢ`, `s'ᵢ` of `E` and cutoffs `ρ₀ᵢ`,
`χ₀ᵢ` as in `TauCeti.sectionChartSobolevQuantization_toSectionChartSobolevSpace_toSymbol`. Suppose
that for every `s ≥ 0` there is a bounded operator `S : L²(E, μ) → H^{s m}(M; E)` with

`A^{-σ} = Op_χ(a) - S`,

where `Op_χ(a) : H⁰(M; E) → H^{m σ}(M; E)` is the chart quantization of the `aᵢ` on the Sobolev
scale (`TauCeti.sectionChartSobolevQuantization`), read in `L²(E, μ)`. Then `A^{-σ}` is a classical
pseudodifferential operator of order `-m σ` on smooth sections: there is a classical `T` of order
`-m σ` with `A^{-σ} u = T u` for every smooth section `u`, and `T` differs from the sum of the
chart quantizations `∑ᵢ s'ᵢ⁻¹ ((θᵢ · Op(aᵢ) (ψ₀ᵢ · sᵢ(u ∘ cᵢ⁻¹))) ∘ cᵢ)` by an operator of order
`-∞`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_quantization_sub
    [NeZero n] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) {σ : ℝ≥0} {m' : ℝ} (hm' : m' = -(m * σ))
    {γ : Type*} [Fintype γ] {c : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ ψ₀ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    {s s' : γ → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (s i)]
    [∀ i, MemTrivializationAtlas (s' i)] {ρ₀ χ₀ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (s i).baseSet) (hχ₀ : ∀ i, tsupport (χ₀ i) ⊆ (s' i).baseSet)
    (hθ : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (s' i).baseSet)
    (hψ₀ : ∀ i, (c i).symm '' tsupport (ψ₀ i) ⊆ (s i).baseSet)
    (hρ₀ψ₀ : ∀ i, ∀ y ∈ tsupport (ψ₀ i), ρ₀ i ((c i).symm y) = 1)
    (hχ₀θ : ∀ i, ∀ y ∈ tsupport (θ i), χ₀ i ((c i).symm y) = 1)
    {a : γ → ClassicalSymbol n V V m'} (ha : ∀ i, (a i).toSymbol.HasCompactSpatialSupport)
    (H : ∀ r : ℝ≥0, ∃ S : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b (r * m),
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le).negPow
          hA h σ =
        sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (by rw [hm']; nlinarith [σ.coe_nonneg] : (0 : ℝ) ≤ 0 - m') ∘L
          sectionChartSobolevQuantization he ψ t ρ hρ b he ψ t ρ hρ b hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
            (fun i ↦ (a i).toSymbol) ha 0 ∘L
          ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm :
            LpSection ℂ V E 2 μ →L[ℂ] _) -
        sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (mul_nonneg r.coe_nonneg hm.le) ∘L S) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-(m * σ)) ∧
      T - ∑ i, (c i).sectionChartQuantization (hc i) (s i) (s' i) (θ i) (ψ₀ i) (hθ i) (hψ₀ i)
        (a i) ∈ sectionSmoothingPseudodifferentialOperators ∧
      ∀ u, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T u) := by
  subst hm'
  -- The sum `Q` of the chart quantizations of the `aᵢ` is classical of order `-m σ`.
  set Q := ∑ i, (c i).sectionChartQuantization (hc i) (s i) (s' i) (θ i) (ψ₀ i) (hθ i) (hψ₀ i)
    (a i) with hQdef
  have hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-(m * σ)) :=
    Submodule.sum_mem _ fun i _ ↦
      (c i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (hc i) (s i)
        (s' i) (θ i) (ψ₀ i) (hθ i) (hψ₀ i) (a i)
  -- The remainder `A^{-σ} - Q` gains every order from `L²(E, μ)`.
  refine exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_sub hm hA h hpos hker
    hP hPe hQ fun r ↦ ?_
  obtain ⟨S, hS⟩ := H (r / m.toNNReal)
  have hr : (r : ℝ) ≤ ((r / m.toNNReal : ℝ≥0) : ℝ) * m := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hm.le, div_mul_cancel₀ _ hm.ne']
  refine ⟨sectionChartSobolevInclusion he ψ t ρ hρ b hr ∘L S, fun u ↦ ?_⟩
  -- On smooth sections, the chart quantization on the Sobolev scale is `Q`.
  have hQu := sectionChartSobolevQuantization_toSectionChartSobolevSpace_toSymbol he t hρ b he ψ t ρ
    hρ b hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ hψ hρψ hθ hψ₀ hρ₀ψ₀ hχ₀θ a ha 0 u
  have hEq := congrArg (fun F : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ V E 2 μ ↦
    F (ContMDiffSection.toLp 2 μ u)) hS
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp] at hEq
  rw [hEq, hQu, sectionChartSobolevToLpSection_toSectionChartSobolevSpace,
    ContinuousLinearMap.comp_apply, sectionChartSobolevToLpSection_sectionChartSobolevInclusion,
    hQdef, LinearMap.sum_apply]

end IsSectionClassicalElliptic

end General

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
-- `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.NegativePower`.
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

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [Fintype γ] in
/-- **Seeley's auxiliary cutoffs.** If `ρᵢ ∘ eᵢ⁻¹ = 1` near the support of `φᵢ`, there are
cutoffs `ψᵢ = 1` near the support of `φᵢ` and `θᵢ = 1` on that of `ψᵢ` with `ρᵢ = 1` on
`eᵢ⁻¹(supp θᵢ)`: take both supported where `ρᵢ ∘ eᵢ⁻¹ = 1`. -/
private theorem exists_cutoffs {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hρφ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ρ i ((e i).symm y) = 1) :
    ∃ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ),
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1) ∧ (∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1) ∧
      ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1 := by
  -- The open part `Wᵢ` of the chart target where `ρᵢ ∘ eᵢ⁻¹ = 1`.
  have hW (i : γ) : IsOpen (interior {y | ρ i ((e i).symm y) = 1} ∩ (e i).target) :=
    isOpen_interior.inter (e i).open_target
  have hφW (i : γ) : tsupport (φ i) ⊆ interior {y | ρ i ((e i).symm y) = 1} ∩ (e i).target :=
    subset_inter (subset_interior_iff_mem_nhdsSet.2 (hρφ i)) (φ i).tsupport_subset
  choose ψ _ hψ hψW using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩)
    (φ i).hasCompactSupport.isCompact ((hW i).mem_nhdsSet.2 (hφW i)) (φ i).tsupport_subset
  choose θ _ hθ hθW using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩)
    (ψ i).hasCompactSupport.isCompact ((hW i).mem_nhdsSet.2 (hψW i)) (ψ i).tsupport_subset
  exact ⟨ψ, θ, hψ, fun i ↦ (hθ i).self_of_nhdsSet, fun i y hy ↦ interior_subset (hθW i hy).1⟩

open IsSectionClassicalElliptic in
include ht hρ in
/-- **The negative powers of an operator of Laplace type on a vector bundle are classical
pseudodifferential operators.** Let `V` be a real vector bundle over a compact manifold of positive
dimension modelled on `ℝⁿ`, with a smooth Riemannian metric `g`, and let `P : Γ(V) → Γ(V)` be a
real differential operator of order at most `2` whose geometric principal symbol is a negative
scalar at every nonzero covector, such as an operator of Laplace type `1 + ∇*∇`. Give the fibres of
`ℂ ⊗ V` the Hermitian metric of the complexification of `g`, let `μ` be a finite measure with a
smooth positive density, and suppose that the realization `A` of the complexification of `P` in
`L²(ℂ ⊗ V, μ)` with domain `H²(M; ℂ ⊗ V)` is self-adjoint, strictly positive and has compact
resolvent. Then for every real `σ ≥ 0` there is a classical pseudodifferential operator `T` of
order `-2 σ` on the sections of `ℂ ⊗ V` which is `A^{-σ}` on smooth sections:
`A^{-σ} u = T u` for every smooth section `u`.

The charts `eᵢ`, trivializations `tᵢ` and cutoffs `φᵢ`, `ρᵢ` are those of Seeley's description
of the powers
(`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`): the
`φᵢ` form a chart partition and `ρᵢ ∘ eᵢ⁻¹ = 1` near the support of `φᵢ`. This is the bundle form
of `TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow_sectionChartSobolevRealization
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
      T ∈ sectionClassicalPseudodifferentialOperators (-(2 * σ)) ∧
      ∀ u, (𝒜).negPow hA h σ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u) := by
  intro hA h hpos hker
  classical
  refine withComplexifiedMetric F V n g in ?_
  have hP' : ContMDiffSection.complexifyLinearMap P.val ∈
      sectionClassicalPseudodifferentialOperators 2 := by
    simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  have hPe : IsSectionClassicalElliptic 2 (ContMDiffSection.complexifyLinearMap P.val) := by
    simpa using isSectionClassicalElliptic_complexifyLinearMap_of_sectionPrincipalSymbol_eq_smul_id
      P.property fun y ζ hζ ↦ (hP y ζ hζ).imp fun _ hq ↦ ⟨hq.1.ne, hq.2⟩
  refine exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_forall_lt_one two_pos hA h
    hpos hker hP' hPe (fun τ hτ hτ1 ↦ ?_) σ
  obtain ⟨ψ, θ, hφψ, hθψ, hρθ⟩ := exists_cutoffs hρφ
  -- Seeley's description `A^{-τ} = Op_χ(c) - S` by classical symbols `cᵢ`.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c, hc, -, -, hS⟩ :=
    exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub hμ b he₀ hρ₀
      hφ₀ hρ₀φ₀ he ht hρ g hP hφ hφψ hθψ hρθ hτ hτ1 hA h hpos hker
  -- The cutoffs `θᵢ` and `φᵢ` are supported in the chart targets, where `ρᵢ = 1`.
  have hθt (i : γ) : (e i).symm '' tsupport (θ i) ⊆ ((t i).complexification).baseSet := by
    rw [Trivialization.baseSet_complexification]
    exact (image_mono (θ i).tsupport_subset).trans
      ((e i).symm_image_target_eq_source.subset.trans (ht i))
  have hφθ (i : γ) : ∀ y ∈ tsupport (φ i), θ i y = 1 := fun y hy ↦ hθψ i y
    (tsupport_subset_tsupport_of_forall_eq_one (hφψ i).self_of_nhdsSet hy)
  have hφt (i : γ) : (e i).symm '' tsupport (φ i) ⊆ ((t i).complexification).baseSet :=
    image_tsupport_subset_of_forall_eq_one (hφθ i) (hθt i)
  -- `A^{-τ}` is the chart quantization of the `cᵢ` modulo remainders gaining every order.
  obtain ⟨T, hT, -, hTu⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_eq_quantization_sub
      two_pos hA h hpos hker hP' hPe (by ring) he
      (Trivialization.subset_baseSet_complexification t hρ)
      (Trivialization.subset_baseSet_complexification t hρ) hθt hφt
      (fun i ↦ (hρφ i).self_of_nhdsSet) hρθ (a := fun i ↦ (c i).map Φ)
      (fun i ↦ by rw [ClassicalSymbol.toSymbol_map]; exact hc i) fun r ↦ by
        obtain ⟨S, hS⟩ := hS r
        -- Seeley's description quantizes the symbols `(cᵢ).toSymbol.map Φ`, which are
        -- `((cᵢ).map Φ).toSymbol` by `ClassicalSymbol.toSymbol_map`; the compact-support proofs
        -- depend on the symbols, so `convert` isolates the symbols before rewriting.
        exact ⟨S, by convert hS using 4; simp only [ClassicalSymbol.toSymbol_map]⟩
  exact ⟨T, hT, hTu⟩

/-! ### Principal symbols of the powers -/

include ht hρ in
/-- **The principal symbol of the negative powers of an operator of Laplace type on a bundle.**
Let `P` be a real differential operator of order at most `2` on the sections of `V` whose geometric
principal symbol is a negative scalar at every nonzero covector, let the charts, frames and cutoffs
be as in the classicality of the powers (in the namespace `TauCeti`,
`exists_mem_sectionClassicalPseudodifferentialOperators_negPow_sectionChartSobolevRealization`), and
suppose that the realization `A` of the complexification of `P` in `L²(ℂ ⊗ V, μ)` with domain
`H²(M; ℂ ⊗ V)` is self-adjoint, strictly positive and has compact resolvent. Let `σ ≥ 0` and let
`T` be an operator on the smooth sections of `ℂ ⊗ V` which is `A^{-σ}` there:
`A^{-σ} u = T u` for every smooth section `u`. Then at every nonzero covector `ξ ∈ T*ₓM` at which
the geometric principal symbol of `P` is `r • id`, the principal symbol of order `-2 σ` of `T` is
`(-r) ^ (-σ) • id`, the `(-σ)`-th power of the principal symbol `-r • id` of the complexification
of `P`. This is the bundle form of
`TauCeti.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_chartSobolevRealization`. -/
theorem sectionClassicalPrincipalSymbol_eq_rpow_neg_of_negPow_sectionChartSobolevRealization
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
      (∀ u, (𝒜).negPow hA h σ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) →
      ∀ (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}, ξ ≠ 0 → ∀ {r : ℝ},
        sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint P ξ =
          r • (LinearMap.id : V x →ₗ[ℝ] V x) →
        sectionClassicalPrincipalSymbol (-(2 * σ)) T x ξ =
          (((-r) ^ (-(σ : ℝ)) : ℝ) : ℂ) • (LinearMap.id : ℂ ⊗[ℝ] V x →ₗ[ℂ] ℂ ⊗[ℝ] V x) := by
  intro hA h hpos hker T hT x ξ hξ r hr
  refine withComplexifiedMetric F V n g in ?_
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- On a zero fibre both sides vanish; otherwise `r` is the negative scalar of `hP`.
  rcases subsingleton_or_nontrivial (V x) with hV | hV
  · exact LinearMap.ext fun v ↦ Subsingleton.elim _ _
  have hr0 : 0 < -r := by
    obtain ⟨q, hq, hPq⟩ := hP x ξ hξ
    obtain ⟨v, hv⟩ := exists_ne (0 : V x)
    have hrq : r • v = q • v := by
      simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
        LinearMap.congr_fun (hr.symm.trans hPq) v
    rw [smul_left_injective ℝ hv hrq]
    linarith
  -- `T` is classical of order `-2 σ`, being the operator describing `A^{-σ}` on smooth sections.
  obtain ⟨T', hT'mem, hT'⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_negPow_sectionChartSobolevRealization hμ
      b he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ g hP hφ hρφ σ hA h hpos hker
  obtain rfl : T = T' :=
    LinearMap.ext fun u ↦ ContMDiffSection.toLp_injective 2 μ (by rw [← hT, ← hT'])
  -- The operator `U` describing `A^σ` is a right inverse of `T`, so `σ(T) ∘ σ(U) = id`.
  obtain ⟨U, hUmem, hU⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_posPow_sectionChartSobolevRealization hμ
      b he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ g hP hφ hρφ σ hA h hpos hker
  have hcomp : T ∘ₗ U = LinearMap.id :=
    LinearMap.ext fun u ↦ ContMDiffSection.toLp_injective 2 μ <| by
      obtain ⟨hu, hUu⟩ := hU u
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← hT]
      exact ((LinearPMap.posPow_apply_eq_iff hpos hker σ _ _).1 hUu).symm
  have h1 := sectionClassicalPrincipalSymbol_comp_eq_id_of_comp_sub_id_mem hT'mem hUmem
    (neg_add_cancel _) (by rw [hcomp, sub_self]; exact zero_mem _) x hξ
  rw [sectionClassicalPrincipalSymbol_eq_rpow_of_posPow_sectionChartSobolevRealization hμ b he₀ hρ₀
    hφ₀ hρ₀φ₀ he ht hρ g hP hφ hρφ hA h hpos hker hU x hξ hr] at h1
  -- `σ(U) = (-r) ^ σ • id` is invertible, with inverse `(-r) ^ (-σ) • id`.
  have hc : (((-r) ^ (σ : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hr0 _).ne'
  refine LinearMap.ext fun v ↦ ?_
  have hv := LinearMap.congr_fun h1 ((((-r) ^ (σ : ℝ) : ℝ) : ℂ)⁻¹ • v)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
    mul_inv_cancel₀ hc, one_smul] at hv
  rw [hv, LinearMap.smul_apply, LinearMap.id_apply, Real.rpow_neg hr0.le, Complex.ofReal_inv]

namespace IsSectionLaplaceType

include ht hρ in
/-- **The principal symbol of the negative powers of an operator of Laplace type on a bundle**, in
terms of the metric. If `P` is of Laplace type with constant `c`, `σ(P)(ξ) = -c ‖ξ‖² • id`
(`TauCeti.IsSectionLaplaceType`), then an operator `T` on the smooth sections of `ℂ ⊗ V` which is
`A^{-σ}` there has principal symbol `c ^ (-σ) ‖ξ‖ ^ (-2 σ) • id` of order `-2 σ` at every nonzero
covector `ξ ∈ T*ₓM`. For instance, if `A` is the realization of `L = 1 + ∇*∇` for a metric
connection, then `L^{s/2}`, `s ≤ 0`, is classical of order `s` with principal symbol
`‖ξ‖ ^ s • id`. -/
theorem sectionClassicalPrincipalSymbol_eq_of_negPow_sectionChartSobolevRealization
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
      (∀ u, (𝒜).negPow hA h σ (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) →
      ∀ (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}, ξ ≠ 0 →
        sectionClassicalPrincipalSymbol (-(2 * σ)) T x ξ =
          ((c ^ (-(σ : ℝ)) * ‖ξ‖ ^ (-(2 * (σ : ℝ))) : ℝ) : ℂ) •
            (LinearMap.id : ℂ ⊗[ℝ] V x →ₗ[ℂ] ℂ ⊗[ℝ] V x) := by
  intro hA h hpos hker T hT x ξ hξ
  refine withComplexifiedMetric F V n g in ?_
  rw [sectionClassicalPrincipalSymbol_eq_rpow_neg_of_negPow_sectionChartSobolevRealization hμ b he₀
      hρ₀ hφ₀ hρ₀φ₀ he ht hρ g
      (fun _ _ ↦ hL.exists_neg_sectionPrincipalSymbol_eq_smul_id
        BoundarylessManifold.isInteriorPoint)
      hφ hρφ hA h hpos hker hT x hξ
      (hL.sectionPrincipalSymbol_eq BoundarylessManifold.isInteriorPoint ξ),
    neg_neg, Real.mul_rpow hL.pos.le (by positivity), ← Real.rpow_natCast_mul (norm_nonneg ξ),
    Nat.cast_ofNat, mul_neg]

end IsSectionLaplaceType

end LaplaceType

end TauCeti
