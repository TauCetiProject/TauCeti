/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Remainder
public import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.Pseudodifferential.Manifold.Inverse

/-!
# Powers agreeing with classical operators modulo remainders are classical

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, `μ` a finite measure on `M`
with a smooth positive density, and `P` an elliptic classical pseudodifferential operator of order
`m > 0` on the smooth functions on `M`, whose realization `A` in `L²(M, μ)` with domain `H^m(M)`
(`TauCeti.chartSobolevRealization`) is self-adjoint, strictly positive and has compact resolvent.
Its spectral powers map smooth functions to smooth functions
(`TauCeti.IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp`,
`TauCeti.IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp`), so they act on
smooth functions.

Seeley's construction describes a power of `A` as a classical pseudodifferential operator `Q`
modulo remainders that gain every Sobolev order from `L²(M, μ)`, but with no control of the
remainders on Sobolev spaces of negative order. This file shows that such a description already
makes the power classical:

* **Negative powers.** If `Q` is a classical pseudodifferential operator of order `-m σ` and for
  every `s ≥ 0` there is a bounded operator `S : L²(M, μ) → H^s(M)` with `A^{-σ} u = Q u - S u` for
  every smooth `u`, then there is a classical pseudodifferential operator `T` of order `-m σ` with
  `A^{-σ} u = T u` for every smooth `u`, and `T - Q` has order `-∞`
  (`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_sub`).
  In particular this applies when `A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S` on `L²(M, μ)` for classical symbols
  `cᵢ` of order `-m σ` in the charts, the chart quantization being read in `L²(M, μ)`
  (`exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_chartSobolevQuantization_sub` in
  the namespace `TauCeti.IsClassicalElliptic`).
* **Positive powers.** Likewise, if `A^σ u = Q u - S u` for every smooth `u` with `Q` classical of
  order `m σ`, then `A^σ` is a classical pseudodifferential operator `T` of order `m σ` on smooth
  functions, and `T - Q` has order `-∞`
  (`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_eq_sub`).

Only the ellipticity of `P` and `m > 0` are used, and nothing about how `Q` is constructed.
Together with `TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_of_forall_lt_one`
and its positive counterpart, the first item reduces the classicality of every real power of `A`
to a description of each fractional power `A^{-τ}`, `0 < τ < 1`, as a classical operator of order
`-m τ` modulo remainders gaining every order from `L²`. Seeley's construction gives such
descriptions, as chart quantizations of classical symbols, for operators of Laplace type
(`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`)
and for positive elliptic operators whose chart symbols have expansions around parameter-elliptic
leading parts (`TauCeti.exists_negPow_eq_chartSobolevQuantization_classicalSymbol_sub`).

## The argument

The inverse `G` of `P` on smooth functions, which is `A^{-1}` there, is a left inverse of `P`, so
it is a classical pseudodifferential operator of order `-m`
(`TauCeti.IsClassicalElliptic.mem_classicalPseudodifferentialOperators_of_comp_eq_id`). The powers
of `A` commute with `A^{-1}`, so the operator `T` on smooth functions given by a power satisfies
`T = P T G`. The remainder `T - Q` maps `L²(M, μ) = H⁰(M)` into every `H^s(M)`, so it has order
`-∞` by `TauCeti.sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq`: conjugating by `P`
and `G` moves the source space of the remainder down by `m` orders at a time.

This is the form for operators on functions of
`exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_eq_sub` in the namespace
`TauCeti.IsSectionClassicalElliptic`, for positive powers on vector bundles, and the
general-order form of the argument used for operators of Laplace type in
`TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalOperator`.

## Main results

* `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_sub`:
  a negative power agreeing with a classical operator of order `-m σ` modulo remainders gaining
  every order from `L²` is classical of order `-m σ` on smooth functions.
* `exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_chartSobolevQuantization_sub` in
  the namespace `TauCeti.IsClassicalElliptic`: the same when the classical operator is a chart
  quantization `∑ᵢ θᵢ Op(cᵢ) φᵢ` read in `L²(M, μ)`.
* `TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_posPow_of_eq_sub`:
  a positive power agreeing with a classical operator of order `m σ` modulo remainders gaining
  every order from `L²` is classical of order `m σ` on smooth functions.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers of an elliptic operator are classical).
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold NNReal Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ} {ι : Type*} [Fintype ι]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

/-! ### Remainders gaining every order from `L²` -/

/-- An operator `R` on smooth functions whose values, read in `L²(M, μ)`, are the images of bounded
operators `L²(M, μ) → H^s(M)` for every `s ≥ 0` gains every Sobolev order from `H⁰(M)`. -/
private theorem exists_norm_chartReading_le_of_toL2_eq
    {R : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hR : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ s, ∀ u,
      ContMDiffMap.toL2 μ (R u) =
        chartSobolevToLp μ he φ hμ hφ s.coe_nonneg (S (ContMDiffMap.toL2 μ u)))
    (s : ℝ) :
    ∃ C, ∀ u, ‖chartReading he φ s (R u)‖ ≤ C * ‖chartReading he φ 0 u‖ := by
  obtain ⟨S, hS⟩ := hR s.toNNReal
  obtain ⟨C₀, hC₀⟩ := exists_norm_toLp_le_norm_chartReading_zero he φ hμ hφ
  refine ⟨‖S‖ * |C₀|, fun u ↦ ?_⟩
  -- The chart readings of order `max s 0` of `R u` are `S u`.
  have hRu : toChartSobolevSpace he φ s.toNNReal (R u) = S (ContMDiffMap.toL2 μ u) :=
    chartSobolevToLp_injective he φ hμ hφ (NNReal.coe_nonneg _) <| by
      rw [chartSobolevToLp_toChartSobolevSpace, ← ContMDiffMap.toL2_apply, hS]
  have hn : ‖chartReading he φ s.toNNReal (R u)‖ = ‖S (ContMDiffMap.toL2 μ u)‖ := by
    rw [← hRu, toChartSobolevSpace, LinearMap.norm_toRangeClosure]
  calc ‖chartReading he φ s (R u)‖
      ≤ ‖chartReading he φ s.toNNReal (R u)‖ :=
        norm_chartReading_le_of_le he φ (Real.le_coe_toNNReal s) _
    _ ≤ ‖S‖ * (|C₀| * ‖chartReading he φ 0 u‖) := by
        rw [hn]
        refine (S.le_opNorm _).trans ?_
        gcongr
        rw [ContMDiffMap.toL2_apply]
        exact le_mul_of_le_mul_of_nonneg_right (hC₀ u) (le_abs_self C₀) (norm_nonneg _)
    _ = ‖S‖ * |C₀| * ‖chartReading he φ 0 u‖ := by ring

/-- An operator `T` on smooth functions with `T = P T G`, for `P` classical of order `m > 0` and `G`
classical of order `-m`, which agrees with a classical pseudodifferential operator `Q` modulo
remainders gaining every Sobolev order from `L²(M, μ)`, is classical, and `T - Q` has order
`-∞`. -/
private theorem mem_classicalPseudodifferentialOperators_and_sub_mem_of_comp_comp_eq {d : ℝ}
    {G Q T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hG : G ∈ classicalPseudodifferentialOperators (-m)) (hm : 0 < m) (hPTG : P ∘ₗ T ∘ₗ G = T)
    (hQ : Q ∈ classicalPseudodifferentialOperators d)
    (hrem : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ s, ∀ u,
      ContMDiffMap.toL2 μ (T u) =
        ContMDiffMap.toL2 μ (Q u) -
          chartSobolevToLp μ he φ hμ hφ s.coe_nonneg (S (ContMDiffMap.toL2 μ u))) :
    T ∈ classicalPseudodifferentialOperators d ∧ T - Q ∈ smoothingPseudodifferentialOperators := by
  -- The remainder `T - Q` maps `H⁰(M)` into every `H^s(M)`.
  have hTQ := sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq hφ hQ hP hG hm hPTG
    (s₀ := 0) (exists_norm_chartReading_le_of_toL2_eq (hμ := hμ) (hφ := hφ) fun s ↦ ?_)
  · exact ⟨mem_classicalPseudodifferentialOperators_of_sub_mem_smoothingPseudodifferentialOperators
      hQ hTQ, hTQ⟩
  obtain ⟨S, hS⟩ := hrem s
  refine ⟨-S, fun u ↦ ?_⟩
  rw [LinearMap.sub_apply, map_sub, hS, neg_apply, map_neg]
  abel

/-! ### Powers acting on smooth functions -/

section Powers

variable (hm : 0 < m) (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
  (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ he φ hφ P hm.le u, (u : Lp ℂ 2 μ)⟫_ℂ)
  (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥)

/-- The realization of `P` in `L²(M, μ)`, with domain `H^m(M)`. -/
local notation "𝒜" => chartSobolevRealization hμ he φ hφ P hm.le

namespace IsClassicalElliptic

/-- `A^{-σ}` acts on smooth functions: there is an operator `T` on smooth functions with
`A^{-σ} u = T u`. -/
private theorem exists_linearMap_negPow_eq_toL2 (hPe : IsClassicalElliptic m P) (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∀ u, (𝒜).negPow hA h σ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffMap.toL2_injective (I := 𝓘(ℝ, CoordinateSpace n)) μ
  let L : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Lp ℂ 2 μ :=
    ((𝒜).negPow hA h σ).toLinearMap ∘ₗ ContMDiffMap.toL2 μ
  have hL (u) : L u ∈ LinearMap.range (ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ) :=
    let ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp hm hA h σ u
    ⟨v, by simpa only [L, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContMDiffMap.toL2_apply] using hv⟩
  exact ⟨L.codLift _ hinj hL, fun u ↦ (LinearMap.congr_fun (L.comp_codLift _ hinj hL) u).symm⟩

include hpos hker

/-- `A^σ` acts on smooth functions: they lie in its domain, and there is an operator `T` on smooth
functions with `A^σ u = T u`. -/
private theorem exists_linearMap_posPow_eq_toL2 (hPe : IsClassicalElliptic m P) (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
          ((𝒜).posPow hA h σ).domain,
        (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffMap.toL2_injective (I := 𝓘(ℝ, CoordinateSpace n)) μ
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have hdom (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ContMDiffMap.toL2 μ u ∈ ((𝒜).posPow hA h σ).domain :=
    ContMDiffMap.toL2_apply μ u ▸
      toLp_mem_domain_posPow_chartSobolevRealization hA h hpos hP hker σ u
  let L : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Lp ℂ 2 μ :=
    ((𝒜).posPow hA h σ).toFun ∘ₗ (ContMDiffMap.toL2 μ).codRestrict _ hdom
  have hL (u) : L u ∈ LinearMap.range (ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ) := by
    obtain ⟨v, hv⟩ := hPe.exists_toLp_eq_posPow_chartSobolevRealization_toLp hm hA h hker hpos σ u
    refine ⟨v, ?_⟩
    rw [ContMDiffMap.toL2_apply, hv]
    exact congrArg ((𝒜).posPow hA h σ) (Subtype.ext (ContMDiffMap.toL2_apply μ u).symm)
  exact ⟨L.codLift _ hinj hL, fun u ↦
    ⟨hdom u, (LinearMap.congr_fun (L.comp_codLift _ hinj hL) u).symm⟩⟩

/-- **The inverse of `P` on smooth functions.** There is a classical pseudodifferential operator
`G` of order `-m` which is `A^{-1}` on smooth functions; and every smooth `w` is `A^{-1} (P w)`. -/
private theorem exists_inverse [NeZero n] (hPe : IsClassicalElliptic m P) :
    ∃ G : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      G ∈ classicalPseudodifferentialOperators (-m) ∧
      (∀ u, (𝒜).negPow hA h 1 (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (G u)) ∧
      ∀ w, (𝒜).negPow hA h 1 (ContMDiffMap.toL2 μ (P w)) = ContMDiffMap.toL2 μ w := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffMap.toL2_injective (I := 𝓘(ℝ, CoordinateSpace n)) μ
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  obtain ⟨G, hG⟩ := exists_linearMap_negPow_eq_toL2 hm hA h hPe 1
  -- `A^1 w = P w` on smooth functions, so `w = A^{-1} (P w)`.
  have hA1 (w) : (𝒜).negPow hA h 1 (ContMDiffMap.toL2 μ (P w)) = ContMDiffMap.toL2 μ w := by
    simpa only [Nat.cast_one, pow_one, ContMDiffMap.toL2_apply] using
      negPow_natCast_toLp_pow_apply hA h hpos hP hker 1 w
  have hGP : G ∘ₗ P = LinearMap.id :=
    LinearMap.ext fun w ↦ hinj <| by rw [LinearMap.comp_apply, ← hG, hA1, LinearMap.id_apply]
  exact ⟨G, hPe.mem_classicalPseudodifferentialOperators_of_comp_eq_id hGP, hG, hA1⟩

/-- If `G` inverts `P` under `A^{-1}` on smooth functions, then every operator `T` on smooth
functions with `T (G u) = A^{-1} (T u)` satisfies `T = P T G`. -/
private theorem comp_comp_eq_of_toL2_comp_eq
    {G T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA1 : ∀ w, (𝒜).negPow hA h 1 (ContMDiffMap.toL2 μ (P w)) = ContMDiffMap.toL2 μ w)
    (hTG : ∀ u, ContMDiffMap.toL2 μ (T (G u)) = (𝒜).negPow hA h 1 (ContMDiffMap.toL2 μ (T u))) :
    P ∘ₗ T ∘ₗ G = T := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Both `T (G u)` and `P (T (G u))` have the image `A^{-1} (T u)` under `A^{-1}`.
  exact LinearMap.ext fun u ↦ ContMDiffMap.toL2_injective μ <|
    LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker 1 <| by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hA1, hTG]

/-- **`A^{-σ}` commutes with the inverse of `P` on smooth functions.** If `G` is `A^{-1}` on
smooth functions, inverting `P` there, and `T` is `A^{-σ}` on smooth functions, then
`T = P T G`. -/
private theorem comp_comp_eq_of_negPow_eq_toL2 {σ : ℝ≥0}
    {G T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hG : ∀ u, (𝒜).negPow hA h 1 (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (G u))
    (hA1 : ∀ w, (𝒜).negPow hA h 1 (ContMDiffMap.toL2 μ (P w)) = ContMDiffMap.toL2 μ w)
    (hT : ∀ u, (𝒜).negPow hA h σ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u)) :
    P ∘ₗ T ∘ₗ G = T := by
  -- `T (G u) = A^{-σ} (A^{-1} u) = A^{-1} (A^{-σ} u) = A^{-1} (T u)`.
  refine comp_comp_eq_of_toL2_comp_eq hm hA h hpos hker hA1 fun u ↦ ?_
  rw [← hT (G u), ← hG u, ← hT u,
    (LinearPMap.commute_negPow_negPow (hA := hA) (h := h) hpos 1 σ).apply_apply]

/-- **`A^σ` commutes with the inverse of `P` on smooth functions.** If `G` is `A^{-1}` on smooth
functions, inverting `P` there, and `T` is `A^σ` on smooth functions, then `T = P T G`. -/
private theorem comp_comp_eq_of_posPow_eq_toL2 {σ : ℝ≥0}
    {G T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hG : ∀ u, (𝒜).negPow hA h 1 (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (G u))
    (hA1 : ∀ w, (𝒜).negPow hA h 1 (ContMDiffMap.toL2 μ (P w)) = ContMDiffMap.toL2 μ w)
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((𝒜).posPow hA h σ).domain,
      (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u)) :
    P ∘ₗ T ∘ₗ G = T := by
  -- `A^{-σ}` inverts `A^σ`: `u = A^{-σ} (T u)`.
  have hσ (u) : ContMDiffMap.toL2 μ u = (𝒜).negPow hA h σ (ContMDiffMap.toL2 μ (T u)) :=
    (LinearPMap.posPow_apply_eq_iff hpos hker σ _ _).1 (hT u).2
  -- `T (G u) = A^{-1} (T u)`: both are sent to `A^{-1} u` by the injective `A^{-σ}`.
  refine comp_comp_eq_of_toL2_comp_eq hm hA h hpos hker hA1 fun u ↦
    LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker σ ?_
  rw [← hσ, ← hG, hσ u,
    (LinearPMap.commute_negPow_negPow (hA := hA) (h := h) hpos 1 σ).apply_apply]

/-- **Negative powers agreeing with classical operators modulo remainders are classical.** On a
compact manifold of positive dimension, let `P` be an elliptic classical pseudodifferential
operator of order `m > 0` whose realization `A` in `L²(M, μ)` with domain `H^m(M)` is
self-adjoint, strictly positive and has compact resolvent. Let `σ ≥ 0` and let `Q` be a classical
pseudodifferential operator of order `-m σ` such that for every `s ≥ 0` there is a bounded operator
`S : L²(M, μ) → H^s(M)` with `A^{-σ} u = Q u - S u` for every smooth `u`. Then `A^{-σ}` is a
classical pseudodifferential operator of order `-m σ` on smooth functions: there is a classical
`T` of order `-m σ` with `A^{-σ} u = T u` for every smooth `u`, and `T - Q` has order `-∞`. -/
theorem exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_sub [NeZero n]
    (hPe : IsClassicalElliptic m P) {σ : ℝ≥0}
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : Q ∈ classicalPseudodifferentialOperators (-(m * σ)))
    (hrem : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ s, ∀ u,
      (𝒜).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (Q u) -
          chartSobolevToLp μ he φ hμ hφ s.coe_nonneg (S (ContMDiffMap.toL2 μ u))) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(m * σ)) ∧
      T - Q ∈ smoothingPseudodifferentialOperators ∧
      ∀ u, (𝒜).negPow hA h σ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u) := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  obtain ⟨G, hGmem, hG, hA1⟩ := exists_inverse hm hA h hpos hker hPe
  obtain ⟨T, hT⟩ := exists_linearMap_negPow_eq_toL2 hm hA h hPe σ
  -- `T = P T G`, and `T` agrees with `Q` modulo the remainders of `A^{-σ}`.
  have hTQ := mem_classicalPseudodifferentialOperators_and_sub_mem_of_comp_comp_eq (hμ := hμ)
    (hφ := hφ) hP hGmem hm (comp_comp_eq_of_negPow_eq_toL2 hm hA h hpos hker hG hA1 hT) hQ
    fun s ↦ ?_
  · exact ⟨T, hTQ.1, hTQ.2, hT⟩
  obtain ⟨S, hS⟩ := hrem s
  exact ⟨S, fun u ↦ by rw [← hT, hS]⟩

/-- **Negative powers agreeing with chart quantizations modulo remainders are classical.** In the
setting of
`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_sub`, let
`cᵢ` be classical symbols of order `k = -m σ` with compact spatial support and `θᵢ` cutoffs in the
charts, and suppose that for every `s ≥ 0` there is a bounded operator `S : L²(M, μ) → H^{s m}(M)`
with

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`

on `L²(M, μ)`, the first term being the chart quantization `H⁰(M) → H^{-k}(M)` of the `cᵢ` read in
`L²(M, μ)`. Then `A^{-σ}` is a classical pseudodifferential operator of order `-m σ` on smooth
functions: there is a classical `T` of order `-m σ` with `A^{-σ} u = T u` for every smooth `u`, and
`T - ∑ᵢ θᵢ Op(cᵢ) φᵢ` has order `-∞`. -/
theorem exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_chartSobolevQuantization_sub
    [NeZero n] (hPe : IsClassicalElliptic m P) {σ : ℝ≥0} {k : ℝ} (hk : k = -(m * σ))
    {θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {c : ι → ClassicalSymbol n ℂ ℂ k}
    (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport)
    (H : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * m),
      (𝒜).negPow hA h σ =
        chartSobolevToLp μ he φ hμ hφ
            (by rw [hk, zero_sub, neg_neg]; exact mul_nonneg hm.le σ.coe_nonneg) ∘L
          chartSobolevQuantization he φ θ φ (fun i ↦ (c i).toSymbol) hc 0 ∘L
            ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
        chartSobolevToLp μ he φ hμ hφ (mul_nonneg s.coe_nonneg hm.le) ∘L S) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(m * σ)) ∧
      T - ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i) ∈
        smoothingPseudodifferentialOperators ∧
      ∀ u, (𝒜).negPow hA h σ (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ (T u) := by
  set Q := ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i) with hQdef
  have hQ : Q ∈ classicalPseudodifferentialOperators (-(m * σ)) := hk ▸ Submodule.sum_mem _
    fun i _ ↦ (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _
  refine exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_sub hm hA h hpos hker hPe hQ
    fun s ↦ ?_
  -- Reindex the remainders: `S : L²(M, μ) → H^{(s / m) m}(M)` gains the order `s`.
  obtain ⟨S, hS⟩ := H (s / m.toNNReal)
  have hsm : (s : ℝ) ≤ ((s / m.toNNReal : ℝ≥0) : ℝ) * m := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hm.le, div_mul_cancel₀ _ hm.ne']
  refine ⟨chartSobolevInclusion he φ hsm ∘L S, fun u ↦ ?_⟩
  have hEq := congrArg (fun F : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ F (ContMDiffMap.toL2 μ u)) hS
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContMDiffMap.toL2_apply, chartSobolevSpaceZeroEquivLp_symm_toLp,
    chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization he _ _ hφ,
    chartSobolevToLp_toChartSobolevSpace, ← hQdef] at hEq
  rw [ContinuousLinearMap.comp_apply, chartSobolevToLp_chartSobolevInclusion,
    ContMDiffMap.toL2_apply, ContMDiffMap.toL2_apply, hEq]

/-- **Positive powers agreeing with classical operators modulo remainders are classical.** On a
compact manifold of positive dimension, let `P` be an elliptic classical pseudodifferential
operator of order `m > 0` whose realization `A` in `L²(M, μ)` with domain `H^m(M)` is
self-adjoint, strictly positive and has compact resolvent. Let `σ ≥ 0` and let `Q` be a classical
pseudodifferential operator of order `m σ` such that for every `s ≥ 0` there is a bounded operator
`S : L²(M, μ) → H^s(M)` with `A^σ u = Q u - S u` for every smooth `u`. Then `A^σ` is a classical
pseudodifferential operator of order `m σ` on smooth functions: there is a classical `T` of order
`m σ` such that every smooth `u` lies in the domain of `A^σ` with `A^σ u = T u`, and `T - Q` has
order `-∞`. -/
theorem exists_mem_classicalPseudodifferentialOperators_posPow_of_eq_sub [NeZero n]
    (hPe : IsClassicalElliptic m P) {σ : ℝ≥0}
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : Q ∈ classicalPseudodifferentialOperators (m * σ))
    (hrem : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ s,
      ∀ u (hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((𝒜).posPow hA h σ).domain),
        (𝒜).posPow hA h σ ⟨_, hu⟩ =
          ContMDiffMap.toL2 μ (Q u) -
            chartSobolevToLp μ he φ hμ hφ s.coe_nonneg (S (ContMDiffMap.toL2 μ u))) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (m * σ) ∧
      T - Q ∈ smoothingPseudodifferentialOperators ∧
      ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
          ((𝒜).posPow hA h σ).domain,
        (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u) := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  obtain ⟨G, hGmem, hG, hA1⟩ := exists_inverse hm hA h hpos hker hPe
  obtain ⟨T, hT⟩ := exists_linearMap_posPow_eq_toL2 hm hA h hpos hker hPe σ
  -- `T = P T G`, and `T` agrees with `Q` modulo the remainders of `A^σ`.
  have hTQ := mem_classicalPseudodifferentialOperators_and_sub_mem_of_comp_comp_eq (hμ := hμ)
    (hφ := hφ) hP hGmem hm (comp_comp_eq_of_posPow_eq_toL2 hm hA h hpos hker hG hA1 hT) hQ
    fun s ↦ ?_
  · exact ⟨T, hTQ.1, hTQ.2, hT⟩
  obtain ⟨S, hS⟩ := hrem s
  exact ⟨S, fun u ↦ by obtain ⟨hu, hTu⟩ := hT u; rw [← hTu, hS u hu]⟩

end IsClassicalElliptic

end Powers

end TauCeti
