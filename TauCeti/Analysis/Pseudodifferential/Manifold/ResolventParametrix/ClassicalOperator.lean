/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.PositivePower
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Remainder
public import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.Inverse
import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
import TauCeti.Analysis.Pseudodifferential.Symbol.ChartCompression
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The powers of an operator of Laplace type are classical pseudodifferential operators

Let `D` be a real differential operator of order at most `2` on a compact manifold `M` of positive
dimension modelled on `ℝⁿ`, whose geometric principal symbol is negative definite (an operator of
Laplace type such as `1 - Δ`), `P` its complexification, and `A` the realization of `P` in
`L²(M, μ)` with domain `H²(M)`, assumed self-adjoint, strictly positive and with compact resolvent.
Its spectral powers map smooth functions to smooth functions
(`TauCeti.IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp`,
`TauCeti.IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp`). This file shows
that on smooth functions they are classical pseudodifferential operators of the expected orders:

* for every real `σ ≥ 0`, `A^σ` is a classical pseudodifferential operator of order `2 σ`
  (`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`);
* for every real `σ ≥ 0`, `A^{-σ}` is a classical pseudodifferential operator of order `-2 σ`
  (`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`).

So every real power `A^z` is classical of order `2 z` on smooth functions. Its principal symbol is
the `z`-th power of that of `P`: at a nonzero covector `ξ ∈ T*ₓM` it is `(-σ(D)(ξ)) ^ z`, where
`σ(D)` is the geometric principal symbol of `D`
(`TauCeti.classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization`,
`TauCeti.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_chartSobolevRealization`). For instance,
for the operator `1 - Δ` of a Riemannian metric, if its realization in `L²(M, μ)` is self-adjoint,
strictly positive and has compact resolvent, then `(1 - Δ)^{1/2}` is a classical
pseudodifferential operator of order `1` with principal symbol `‖ξ‖`
(`TauCeti.IsLaplaceType.classicalPrincipalSymbol_eq_of_posPow_chartSobolevRealization`).

## The argument

Seeley's construction describes these powers as chart quantizations `Q = ∑ᵢ θᵢ Op(cᵢ) φᵢ` of
classical symbols `cᵢ`, modulo remainders that map one fixed Sobolev space, `H^{2 σ}(M)` for `A^σ`
and `L²(M, μ)` for `A^{-σ}`, into every `H^s(M)`
(`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`).
On smooth functions `Q` is a classical pseudodifferential operator, a sum of chart quantizations
(`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`).

The inverse `G` of `P` on smooth functions, which is `A^{-1}` there, is a classical
pseudodifferential operator of order `-2`
(`TauCeti.IsClassicalElliptic.mem_classicalPseudodifferentialOperators_of_comp_eq_id`), and the
powers of `A` commute with `A^{-1}`. So the operator `T` on smooth functions given by a power
satisfies `T = P T G`, and the remainder `T - Q` has order `-∞` by
`TauCeti.sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq`: conjugating by `P` and `G`
moves the fixed source space of the remainder down by two orders at a time. This gives `A^σ` for
every `σ ≥ 0` and `A^{-σ}` for `0 < σ < 1`; a general negative power is `A^{-σ} = G^k A^{-τ}` with
`k = ⌊σ⌋` and `0 ≤ τ < 1`, a composition of classical operators.

**Principal symbols.** The principal symbol of `A^σ` is that of Seeley's chart quantization `Q`,
since `A^σ - Q` has order `-∞`. In the chart `eᵢ`, Seeley's symbol of `A^σ` has principal symbol
`ψᵢ qᵢ ^ σ`, where `qᵢ` is the principal symbol of `-D` read in the chart, so `qᵢ(eᵢ x, ηᵢ) =
-σ(D)(ξ)` at the frequency `ηᵢ` dual to `ξ ∘ (deᵢ)⁻¹`. The partition `∑ᵢ φᵢ = 1` then gives
`σ(Q)(x, ξ) = (-σ(D)(ξ)) ^ σ`. The operator describing `A^{-σ}` is a left inverse of the one
describing `A^σ`, so their principal symbols are inverse.

## Main results

* `TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`: the
  positive powers `A^σ` are classical of order `2 σ`.
* `TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`: the
  negative powers `A^{-σ}` are classical of order `-2 σ`.
* `TauCeti.classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization`,
  `TauCeti.classicalPrincipalSymbol_eq_rpow_neg_of_negPow_chartSobolevRealization`: their principal
  symbols are `(-σ(D)(ξ)) ^ σ` and `(-σ(D)(ξ)) ^ (-σ)`.
* `TauCeti.IsLaplaceType.classicalPrincipalSymbol_eq_of_posPow_chartSobolevRealization`,
  `TauCeti.IsLaplaceType.classicalPrincipalSymbol_eq_of_negPow_chartSobolevRealization`: for
  `σ(D)(ξ) = -c ‖ξ‖²`, these are `c ^ σ ‖ξ‖ ^ (2 σ)` and `c ^ (-σ) ‖ξ‖ ^ (-2 σ)`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers of an elliptic operator are classical).
-/

public section

noncomputable section

open Filter Finset Set OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Topology NNReal Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

/-! ### Operators on smooth functions from operators on `L²` -/

section Lift

include hμ

/-- A linear map into `L²(M, μ)` whose values are classes of smooth functions, read as an operator
on smooth functions. -/
private def smoothLift
    (L : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Lp ℂ 2 μ)
    (hL : ∀ u, L u ∈ LinearMap.range (ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ)) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (LinearEquiv.ofInjective _ (haveI := hμ.isPositiveDensityMeasure.isOpenPosMeasure
    ContMDiffMap.toL2_injective μ)).symm.toLinearMap ∘ₗ
    L.codRestrict _ hL

private theorem toL2_smoothLift
    (L : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Lp ℂ 2 μ)
    (hL : ∀ u, L u ∈ LinearMap.range (ContMDiffMap.toL2 μ))
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffMap.toL2 μ (smoothLift hμ L hL u) = L u :=
  by rw [smoothLift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofInjective_symm_apply, LinearMap.codRestrict_apply]

end Lift

/-! ### Chart quantizations on smooth functions -/

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsFiniteMeasure μ] in
include hφ in
/-- The chart quantization `∑ᵢ θᵢ Op(cᵢ) φᵢ` on the Sobolev scale is, on smooth functions, the sum
of the chart quantizations of the `cᵢ`. -/
private theorem chartSobolevQuantization_toChartSobolevSpace_eq {m : ℝ}
    {θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} (c : ι → ClassicalSymbol n ℂ ℂ m)
    (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport) (r : ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevQuantization he φ θ φ (fun i ↦ (c i).toSymbol) hc r (toChartSobolevSpace he φ r u) =
      toChartSobolevSpace he φ (r - m)
        ((∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i)) u) := by
  rw [chartSobolevQuantization_toChartSobolevSpace he θ φ hφ]
  simp only [patchedSymbolQuantization_apply, LinearMap.sum_apply,
    chartQuantization_eq_complexCutoffPullback]

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- Cutoffs `ψᵢ` equal to `1` near the support of `φᵢ`, and `θᵢ` equal to `1` on the support of
`ψᵢ`, as in Seeley's chart quantizations of the powers. -/
private theorem exists_cutoffs :
    ∃ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ),
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1) ∧ ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1 := by
  choose ψ hψ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (φ i).hasCompactSupport.isCompact (φ i).tsupport_subset
  obtain ⟨θ, hθ⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ
  exact ⟨ψ, θ, fun i ↦ (hψ i).1, hθ⟩

/-! ### Seeley's chart symbols and the principal symbol of `D` -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- **The scalar principal symbol in a chart.** Let `q` be the scalar symbol of the summands of
order `2` of a differential symbol that agrees, near the support of `ψ`, with the classical symbol
of the chart compression of `D` by a cutoff `θ` equal to `1` on the support of `ψ`, as in Seeley's
construction. At a point `e x` of the support of `ψ`, `q` is the principal symbol of `-D`: for a
nonzero covector `ξ ∈ T*ₓM`, `q (e x, η) = -σ(D)(ξ)` at the frequency `η` dual to `ξ ∘ (de_x)⁻¹`. -/
private theorem apply_eq_neg_smoothPrincipalSymbol {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ y ∈ tsupport ψ, θ y = 1) {κ : Type*}
    {k : κ → ℕ} {s : Finset κ} {v : ∀ α, Fin (k α) → CoordinateSpace n}
    {b : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ α ∈ s, ContDiff ℝ ∞ (b α))
    (hk : ∀ α ∈ s, k α ≤ 2) {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ y η, differentialSymbol {α ∈ s | k α = 2} v b (y, η) =
      (q (y, η) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (heq : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ η, differentialSymbol s v b (y, η) =
      (ClassicalSymbol.ofDifferentialOperator ℂ
        (e.chartCompressionDifferentialOperators he θ θ 2 D)).toSymbol.coefficient (y, η))
    {x : M} (hx : x ∈ e.source) (hψx : e x ∈ tsupport ψ)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    q (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)) =
      -smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ := by
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)
  have hη : η ≠ 0 := toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx hξ
  have hηξ := innerSL_toDual_symm_comp_inverse_mvfderiv
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx ξ
  -- The summands of order `2` of the two differential symbols agree at `e x`, and those of the
  -- chart compression give its principal symbol.
  have h := differentialSymbol_filter_eq_of_forall_eq hb hk
    (fun α _ ↦ ClassicalSymbol.contDiff_coordinateCoeffMap ℂ _ α)
    (fun α hα ↦ (ClassicalSymbol.mem_coordinateIndices (α := α)).1 hα) (x := e x)
    (fun η' ↦ by rw [heq.self_of_nhdsSet _ hψx η',
      ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol]) hη
  rw [hq, ← ClassicalSymbol.coefficient_principal_ofDifferentialOperator_eq_differentialSymbol _ hη,
    ClassicalSymbol.coefficient_principal_ofDifferentialOperator_chartCompression he θ θ _
      (e.map_source hx) hη] at h
  -- `mvfderiv` is `mfderiv` followed by the identification of the tangent spaces of `ℝⁿ` with
  -- `ℝⁿ`, which is the identity.
  have hmv : (innerSL ℝ η).comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) e x) =
      (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x) := by
    ext v
    exact congrArg (innerSL ℝ η) (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ x v).symm
  rw [e.left_inv hx, hmv, hηξ, hθψ _ hψx] at h
  have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) h
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    one_mul, Complex.I_sq] at h1
  exact_mod_cast h1.trans (neg_one_mul _)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
include hφ in
/-- At a covector whose frequencies in all charts at `x` exceed `2`, the principal symbol of
Seeley's chart quantization `∑ᵢ θᵢ Op(dᵢ) φᵢ` of a power `A^σ`, whose symbols `dᵢ` have principal
symbol `ψᵢ qᵢ ^ σ` at large frequencies, is `(-σ(D)(ξ)) ^ σ`. -/
private theorem classicalPrincipalSymbol_sum_chartQuantization_of_two_lt
    {ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hθψ : ∀ i, ∀ y ∈ tsupport (ψ i), θ i y = 1) {κ : Type*} {k : ι → κ → ℕ}
    {s : ι → Finset κ} {v : ∀ i α, Fin (k i α) → CoordinateSpace n}
    {b : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ i, ∀ α ∈ s i, ContDiff ℝ ∞ (b i α))
    (hk : ∀ i, ∀ α ∈ s i, k i α ≤ 2) {q : ι → CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ i y η, differentialSymbol {α ∈ s i | k i α = 2} (v i) (b i) (y, η) =
      (q i (y, η) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (heq : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ η, differentialSymbol (s i) (v i) (b i) (y, η) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (y, η))
    {σ : ℝ≥0} {d : ι → ClassicalSymbol n ℂ ℂ (2 * σ)}
    (hd : ∀ i y η, 2 < ‖η‖ → (d i).principal.coefficient (y, η) =
      (ψ i y * q i (y, η) ^ (σ : ℝ)) • ContinuousLinearMap.id ℂ ℂ)
    {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hξ2 : ∀ i, x ∈ (e i).source → 2 < ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
      (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)‖) :
    classicalPrincipalSymbol (2 * σ) (∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i)) x ξ =
      ((-smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ) ^
        (σ : ℝ) : ℝ) := by
  -- The `i`-th chart contributes `φᵢ(eᵢ x) (-σ(D)(ξ)) ^ σ`, and the `φᵢ` add up to `1`.
  have hterm (i : ι) : classicalPrincipalSymbol (2 * σ)
      ((e i).chartQuantization (he i) (θ i) (φ i) (d i)) x ξ =
      ((e i).cutoffPullback (he i) (φ i) 1 x : ℂ) *
        ((-smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D
          ξ) ^ (σ : ℝ) : ℝ) := by
    by_cases hx : x ∈ (e i).source
    · rw [(e i).classicalPrincipalSymbol_chartQuantization (he i) _ _ _ hx,
        (e i).cutoffPullback_one_apply_of_mem (he i) _ hx]
      by_cases hφx : φ i (e i x) = 0
      · simp [hφx]
      have hψ1 : ψ i (e i x) = 1 := (hφψ i).self_of_nhdsSet _ (subset_tsupport _ hφx)
      have hψx : e i x ∈ tsupport (ψ i) := subset_tsupport _ <| by
        rw [Function.mem_support, hψ1]
        exact one_ne_zero
      rw [hd i _ _ (hξ2 i hx), hθψ i _ hψx, hψ1,
        apply_eq_neg_smoothPrincipalSymbol (he i) (hθψ i) (hb i) (hk i) (hq i) (heq i) hx hψx hξ]
      simp
    · rw [(e i).classicalPrincipalSymbol_chartQuantization_of_notMem (he i) _ _ _ hx,
        (e i).cutoffPullback_apply_of_notMem (he i) _ _ hx]
      simp
  rw [classicalPrincipalSymbol_sum _ (fun i _ ↦
      (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _) x ξ,
    Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, ← Complex.ofReal_sum, hφ x,
    Complex.ofReal_one, one_mul]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
include hφ in
/-- **The principal symbol of Seeley's chart quantization of a power.** If `D` has negative
definite principal symbol and the symbols `dᵢ` of order `2 σ` have principal symbol `ψᵢ qᵢ ^ σ`
at large frequencies, where `qᵢ` is the scalar symbol of the summands of order `2` of Seeley's
chart symbol of `D`, then the chart quantization `∑ᵢ θᵢ Op(dᵢ) φᵢ` has principal symbol
`(-σ(D)(ξ)) ^ σ` at every nonzero covector `ξ ∈ T*ₓM`. -/
private theorem classicalPrincipalSymbol_sum_chartQuantization
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hθψ : ∀ i, ∀ y ∈ tsupport (ψ i), θ i y = 1) {κ : Type*} {k : ι → κ → ℕ}
    {s : ι → Finset κ} {v : ∀ i α, Fin (k i α) → CoordinateSpace n}
    {b : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb : ∀ i, ∀ α ∈ s i, ContDiff ℝ ∞ (b i α))
    (hk : ∀ i, ∀ α ∈ s i, k i α ≤ 2) {q : ι → CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ i y η, differentialSymbol {α ∈ s i | k i α = 2} (v i) (b i) (y, η) =
      (q i (y, η) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (heq : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ η, differentialSymbol (s i) (v i) (b i) (y, η) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (y, η))
    {σ : ℝ≥0} {d : ι → ClassicalSymbol n ℂ ℂ (2 * σ)}
    (hd : ∀ i y η, 2 < ‖η‖ → (d i).principal.coefficient (y, η) =
      (ψ i y * q i (y, η) ^ (σ : ℝ)) • ContinuousLinearMap.id ℂ ℂ)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (2 * σ) (∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i)) x ξ =
      ((-smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ) ^
        (σ : ℝ) : ℝ) := by
  -- Scale `ξ` by `t > 0` so that its frequencies in all charts at `x` exceed `2`; both sides are
  -- homogeneous of degree `2 σ` in `ξ`.
  set η : ι → CoordinateSpace n := fun i ↦ (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)
  set t : ℝ := 1 + ∑ i, 3 / ‖η i‖
  have ht : 0 < t := by positivity
  have h := classicalPrincipalSymbol_sum_chartQuantization_of_two_lt he hφ hφψ hθψ hb hk hq heq hd
    (smul_ne_zero ht.ne' hξ) fun i hx ↦ by
      have hηi : 0 < ‖η i‖ := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero
        (IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hx hξ)
      have h3 : 3 / ‖η i‖ ≤ t := by
        have := Finset.single_le_sum (f := fun j ↦ 3 / ‖η j‖) (fun j _ ↦ by positivity)
          (Finset.mem_univ i)
        linarith
      rw [ContinuousLinearMap.smul_comp, LinearIsometryEquiv.map_smul, norm_smul,
        Real.norm_of_nonneg ht.le]
      calc (2 : ℝ) < 3 / ‖η i‖ * ‖η i‖ := by rw [div_mul_cancel₀ _ hηi.ne']; norm_num
        _ ≤ t * ‖η i‖ := by gcongr
  have ha : 0 ≤ -smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
      BoundarylessManifold.isInteriorPoint D ξ := (neg_pos.2 (hD x ξ hξ)).le
  rw [classicalPrincipalSymbol_smul_covector x ξ ht, smoothPrincipalSymbol_smul_covector,
    show -(t ^ 2 * smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint D ξ) = t ^ 2 * -smoothPrincipalSymbol
          𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ by ring,
    Real.mul_rpow (by positivity) ha, ← Real.rpow_natCast, ← Real.rpow_mul ht.le] at h
  have ht' : ((t ^ ((2 * σ : ℝ≥0) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos ht _).ne'
  refine mul_left_cancel₀ ht' (h.trans ?_)
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Nat.cast_ofNat, Complex.ofReal_mul]

/-! ### The core argument -/

section Core

variable {hμ he hφ}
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

include hpos hker in
/-- **The inverse of `P` on smooth functions.** There is a classical pseudodifferential operator
`G` of order `-2` inverting `P` on the left, which is `A^{-1}` on smooth functions; and every
smooth `w` is `A^{-1} (P w)`. -/
private theorem exists_inverse [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0) :
    ∃ G : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, G ∈ classicalPseudodifferentialOperators (-2) ∧
      (∀ u, ContMDiffMap.toL2 μ (G u) = (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h 1
          (ContMDiffMap.toL2 μ u)) ∧
      ∀ w, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h 1
          (ContMDiffMap.toL2 μ (ContMDiffMap.complexifyLinearMap D.val w)) =
        ContMDiffMap.toL2 μ w := by
  set P := ContMDiffMap.complexifyLinearMap D.val
  set A := chartSobolevRealization hμ he φ hφ P (zero_le_two : (0 : ℝ) ≤ 2)
  have hPe : IsClassicalElliptic 2 P :=
    (isClassicalElliptic_complexifyLinearMap_iff D.property).2 fun x ξ hξ ↦ (hD x ξ hξ).ne
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffMap.toL2_injective (I := 𝓘(ℝ, CoordinateSpace n)) μ
  -- `G` is `A^{-1}` on smooth functions, which preserves smoothness.
  let L : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Lp ℂ 2 μ :=
    (A.negPow hA h 1).toLinearMap ∘ₗ ContMDiffMap.toL2 μ
  have hL (u) : L u ∈ LinearMap.range (ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ) :=
    let ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp two_pos hA h hker hpos 1 u
    ⟨v, by simpa only [L, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContMDiffMap.toL2_apply] using hv⟩
  have hG (u) : ContMDiffMap.toL2 μ (smoothLift hμ L hL u) =
      A.negPow hA h 1 (ContMDiffMap.toL2 μ u) := toL2_smoothLift hμ L hL u
  -- `A^1 w = P w` on smooth functions, so `w = A^{-1} (P w)`.
  have hA1 (w) : A.negPow hA h 1 (ContMDiffMap.toL2 μ (P w)) = ContMDiffMap.toL2 μ w := by
    have h1 := hPe.posPow_natCast_chartSobolevRealization_toLp hA h hpos hker 1 w
    rw [LinearPMap.posPow_apply_eq_iff hpos hker, pow_one] at h1
    simpa only [Nat.cast_one, ContMDiffMap.toL2_apply] using h1.symm
  have hGP : smoothLift hμ L hL ∘ₗ P = LinearMap.id :=
    LinearMap.ext fun u ↦ hinj <| by rw [LinearMap.comp_apply, hG, hA1, LinearMap.id_apply]
  exact ⟨_, hPe.mem_classicalPseudodifferentialOperators_of_comp_eq_id hGP, hG, hA1⟩

include hpos hker in
/-- `A^σ` acts on smooth functions: they lie in its domain, and there is an operator `T` on smooth
functions with `A^σ u = T u`. -/
private theorem exists_linearMap_posPow_eq_toL2
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (σ : ℝ≥0) :
    ∃ (hdom : ∀ u, ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain)
      (T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hdom u⟩ = ContMDiffMap.toL2 μ (T u) := by
  set A := chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
    (zero_le_two : (0 : ℝ) ≤ 2)
  have hPe : IsClassicalElliptic 2 (ContMDiffMap.complexifyLinearMap D.val) :=
    (isClassicalElliptic_complexifyLinearMap_iff D.property).2 fun x ξ hξ ↦ (hD x ξ hξ).ne
  have hdom (u) : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
      (A.posPow hA h σ).domain := by
    rw [ContMDiffMap.toL2_apply]
    exact hPe.toLp_mem_domain_posPow_chartSobolevRealization hA h hpos hker σ u
  let L : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Lp ℂ 2 μ :=
    (A.posPow hA h σ).toFun ∘ₗ (ContMDiffMap.toL2 μ).codRestrict _ hdom
  have hL (u) : L u ∈ LinearMap.range (ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ) := by
    obtain ⟨v, hv⟩ :=
      hPe.exists_toLp_eq_posPow_chartSobolevRealization_toLp two_pos hA h hker hpos σ u
    refine ⟨v, ?_⟩
    rw [ContMDiffMap.toL2_apply, hv, LinearMap.comp_apply, LinearPMap.toFun_eq_coe]
    congr 1
    ext
    rw [LinearMap.codRestrict_apply, ContMDiffMap.toL2_apply]
  exact ⟨hdom, smoothLift hμ L hL, fun u ↦ (toL2_smoothLift hμ L hL u).symm⟩

include hpos hker in
/-- `A^{-σ}` acts on smooth functions: there is an operator `T` on smooth functions with
`A^{-σ} u = T u`. -/
private theorem exists_linearMap_negPow_eq_toL2
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u) := by
  set A := chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
    (zero_le_two : (0 : ℝ) ≤ 2)
  have hPe : IsClassicalElliptic 2 (ContMDiffMap.complexifyLinearMap D.val) :=
    (isClassicalElliptic_complexifyLinearMap_iff D.property).2 fun x ξ hξ ↦ (hD x ξ hξ).ne
  let L : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Lp ℂ 2 μ :=
    (A.negPow hA h σ).toLinearMap ∘ₗ ContMDiffMap.toL2 μ
  have hL (u) : L u ∈ LinearMap.range (ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ) :=
    let ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp two_pos hA h hker hpos σ u
    ⟨v, by simpa only [L, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContMDiffMap.toL2_apply] using hv⟩
  exact ⟨smoothLift hμ L hL, fun u ↦ (toL2_smoothLift hμ L hL u).symm⟩

include hpos hker in
/-- **The core argument.** Let `T` be an operator on smooth functions commuting with `A^{-1}`, and
`Q` a classical pseudodifferential operator of order `m` such that `T - Q` maps `L²(M, μ)` into
every `H^{2 s}(M)` through bounded operators `S`. Then for every `s₀ ≥ 0`, so in particular for
the source order `s₀` of the remainder, `T - Q` has order `-∞`. -/
private theorem sub_mem_smoothingPseudodifferentialOperators_of_toL2
    {T Q G : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hGmem : G ∈ classicalPseudodifferentialOperators (-2))
    (hA1 : ∀ w, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h 1
          (ContMDiffMap.toL2 μ (ContMDiffMap.complexifyLinearMap D.val w)) =
        ContMDiffMap.toL2 μ w)
    (hTG : ∀ u, ContMDiffMap.toL2 μ (T (G u)) = (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h 1
        (ContMDiffMap.toL2 μ (T u)))
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hrem : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2), ∀ u,
      ContMDiffMap.toL2 μ ((T - Q) u) =
        chartSobolevToLp μ he φ hμ hφ (by positivity) (S (ContMDiffMap.toL2 μ u))) :
    T - Q ∈ smoothingPseudodifferentialOperators := by
  set P := ContMDiffMap.complexifyLinearMap D.val
  set A := chartSobolevRealization hμ he φ hφ P (zero_le_two : (0 : ℝ) ≤ 2)
  have hP : P ∈ classicalPseudodifferentialOperators 2 := by
    have := complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property
    rwa [Nat.cast_ofNat] at this
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffMap.toL2_injective (I := 𝓘(ℝ, CoordinateSpace n)) μ
  -- `T = P T G`: both `w = T (G u)` and `P w` have the same image `A^{-1} (T u)` under `A^{-1}`.
  have hPTG : P ∘ₗ T ∘ₗ G = T := LinearMap.ext fun u ↦ hinj <|
    LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker 1 <| by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hA1, hTG]
  -- The remainder gains every order from `H^{s₀}(M)`.
  refine sub_mem_smoothingPseudodifferentialOperators_of_comp_comp_eq hφ hQ hP hGmem two_pos hPTG
    (s₀ := s₀) fun s ↦ ?_
  obtain ⟨S, hS⟩ := hrem (s / 2).toNNReal
  have hs : s ≤ ((s / 2).toNNReal : ℝ) * 2 := by
    rw [Real.coe_toNNReal']
    linarith [le_max_left (s / 2) 0]
  obtain ⟨C, hC⟩ := exists_norm_toLp_le_norm_chartReading_zero he φ hμ hφ
  refine ⟨‖S‖ * |C|, fun u ↦ ?_⟩
  -- The chart readings of `(T - Q) u` of order `2 s'` are `S u`.
  have hTQ : toChartSobolevSpace he φ _ ((T - Q) u) = S (ContMDiffMap.toL2 μ u) :=
    chartSobolevToLp_injective he φ hμ hφ (by positivity) <| by
      rw [chartSobolevToLp_toChartSobolevSpace, ← ContMDiffMap.toL2_apply, hS]
  have hn : ‖chartReading he φ (((s / 2).toNNReal : ℝ) * 2) ((T - Q) u)‖ =
      ‖S (ContMDiffMap.toL2 μ u)‖ := by
    rw [← hTQ, toChartSobolevSpace, LinearMap.norm_toRangeClosure]
  calc ‖chartReading he φ s ((T - Q) u)‖
      ≤ ‖chartReading he φ (((s / 2).toNNReal : ℝ) * 2) ((T - Q) u)‖ :=
        norm_chartReading_le_of_le he φ hs _
    _ ≤ ‖S‖ * (|C| * ‖chartReading he φ s₀ u‖) := by
        rw [hn]
        refine (S.le_opNorm _).trans ?_
        gcongr
        rw [ContMDiffMap.toL2_apply]
        refine (le_mul_of_le_mul_of_nonneg_right (hC u) (le_abs_self C) (norm_nonneg _)).trans ?_
        gcongr
        exact norm_chartReading_le_of_le he φ hs₀ u
    _ = ‖S‖ * |C| * ‖chartReading he φ s₀ u‖ := by ring

include hpos hker in
/-- Seeley's chart quantization `Q = ∑ᵢ θᵢ Op(dᵢ) φᵢ` of `A^σ`, whose remainder `A^σ - Q` maps
`H^{2 σ}(M)` into every `H^{2 s}(M)`, differs from every operator `T` that is `A^σ` on smooth
functions by an operator of order `-∞`. -/
private theorem sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators_of_posPow
    [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {σ : ℝ≥0} {θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {d : ι → ClassicalSymbol n ℂ ℂ (2 * σ)} (hd : ∀ i, (d i).toSymbol.HasCompactSpatialSupport)
    (H : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
      ∀ x : chartSobolevSpace he φ (2 * σ),
        ∃ hx : chartSobolevToLp μ he φ hμ hφ (by positivity) x ∈
          ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
            (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
          (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
              (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hx⟩ =
            chartSobolevToLp μ he φ hμ hφ (sub_self _).ge (chartSobolevQuantization he φ θ φ
              (fun i ↦ (d i).toSymbol) hd (2 * σ) x) -
            chartSobolevToLp μ he φ hμ hφ (by positivity)
              (S (chartSobolevToLp μ he φ hμ hφ (by positivity) x)))
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u)) :
    T - ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i) ∈
      smoothingPseudodifferentialOperators := by
  set A := chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
    (zero_le_two : (0 : ℝ) ≤ 2)
  obtain ⟨G, hGmem, hG, hA1⟩ := exists_inverse hA h hpos hker hD
  have hQ : ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i) ∈
      classicalPseudodifferentialOperators (2 * σ) := Submodule.sum_mem _ fun i _ ↦
    (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _
  have hσ (u) : ContMDiffMap.toL2 μ u = A.negPow hA h σ (ContMDiffMap.toL2 μ (T u)) :=
    (LinearPMap.posPow_apply_eq_iff hpos hker σ _ _).1 (hT u).2
  have hcomm (f) : A.negPow hA h 1 (A.negPow hA h σ f) = A.negPow hA h σ (A.negPow hA h 1 f) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (LinearPMap.commute_negPow_negPow hpos 1 σ).eq]
  refine sub_mem_smoothingPseudodifferentialOperators_of_toL2 hA h hpos hker hQ hGmem hA1
    (fun u ↦ LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker σ ?_)
    (by positivity : (0 : ℝ) ≤ 2 * σ) fun s ↦ ?_
  · -- `A^{-σ}` sends `T (G u)` to `G u = A^{-1} u = A^{-1} A^{-σ} (T u)`.
    rw [← hσ, hG, hσ u, hcomm]
  · -- The remainder of Seeley's description.
    obtain ⟨S, hS⟩ := H s
    refine ⟨-S, fun u ↦ ?_⟩
    obtain ⟨hx, hEq⟩ := hS (toChartSobolevSpace he φ (2 * σ) u)
    obtain ⟨hu, hTu⟩ := hT u
    have e1 : A.posPow hA h σ ⟨_, hx⟩ = ContMDiffMap.toL2 μ (T u) := by
      rw [← hTu]
      congr 2
      rw [chartSobolevToLp_toChartSobolevSpace, ContMDiffMap.toL2_apply]
    rw [e1, chartSobolevQuantization_toChartSobolevSpace_eq he hφ,
      chartSobolevToLp_toChartSobolevSpace, chartSobolevToLp_toChartSobolevSpace] at hEq
    rw [LinearMap.sub_apply, map_sub, hEq, neg_apply, map_neg,
      ContMDiffMap.toL2_apply, ContMDiffMap.toL2_apply]
    abel

include hpos hker in
/-- **The positive powers of an operator of Laplace type are classical pseudodifferential
operators.** Let `D` be a real differential operator of order at most `2` on a compact manifold of
positive dimension whose geometric principal symbol is negative definite, and suppose that the
realization `A` of its complexification `P` in `L²(M, μ)` with domain `H²(M)` is self-adjoint,
strictly positive and has compact resolvent. For every real `σ ≥ 0` there is a classical
pseudodifferential operator `T` of order `2 σ` which is `A^σ` on smooth functions: every smooth
`u` lies in the domain of `A^σ`, and `A^σ u = T u`. -/
theorem exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (2 * σ) ∧
      ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
          ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
            (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
        (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u) := by
  obtain ⟨ψ, θ, hψ, hθ⟩ := exists_cutoffs (φ := φ)
  -- Seeley's chart quantization `Q = ∑ᵢ θᵢ Op(dᵢ) φᵢ` of `A^σ`.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, d, hd, -, -, H⟩ :=
    exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hψ hθ hA h hpos hker σ
  have hQ : ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i) ∈
      classicalPseudodifferentialOperators (2 * σ) := Submodule.sum_mem _ fun i _ ↦
    (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _
  -- `T` is `A^σ` on smooth functions, and `T - Q` has order `-∞`.
  obtain ⟨hdom, T, hT⟩ := exists_linearMap_posPow_eq_toL2 hA h hpos hker hD σ
  have hTQ := sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators_of_posPow hA h
    hpos hker hD hd H fun u ↦ ⟨hdom u, hT u⟩
  exact ⟨T, mem_classicalPseudodifferentialOperators_of_sub_mem_smoothingPseudodifferentialOperators
    hQ hTQ, fun u ↦ ⟨hdom u, hT u⟩⟩

include hpos hker in
/-- The negative powers `A^{-σ}`, `0 < σ < 1`, of an operator of Laplace type are classical
pseudodifferential operators of order `-2 σ` on smooth functions. -/
private theorem exists_mem_classicalPseudodifferentialOperators_negPow_of_lt_one [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(2 * σ)) ∧
      ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u) := by
  set P := ContMDiffMap.complexifyLinearMap D.val
  set A := chartSobolevRealization hμ he φ hφ P (zero_le_two : (0 : ℝ) ≤ 2)
  obtain ⟨G, hGmem, hG, hA1⟩ := exists_inverse hA h hpos hker hD
  obtain ⟨ψ, θ, hψ, hθ⟩ := exists_cutoffs (φ := φ)
  -- Seeley's chart quantization `Q = ∑ᵢ θᵢ Op(cᵢ) φᵢ` of `A^{-σ}`.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c, hc, -, -, H⟩ :=
    exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hψ hθ hA h hpos hker hσ hσ1
  set Q := ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i) with hQdef
  have hQ : Q ∈ classicalPseudodifferentialOperators (-2 - 2 * σ + 2) := Submodule.sum_mem _
    fun i _ ↦ (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _
  -- `T` is `A^{-σ}` on smooth functions.
  obtain ⟨T, hT⟩ := exists_linearMap_negPow_eq_toL2 hA h hpos hker hD σ
  have hcomm (f) : A.negPow hA h 1 (A.negPow hA h σ f) = A.negPow hA h σ (A.negPow hA h 1 f) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (LinearPMap.commute_negPow_negPow hpos 1 σ).eq]
  have hTQ := sub_mem_smoothingPseudodifferentialOperators_of_toL2 hA h hpos hker hQ hGmem hA1
    (T := T) (fun u ↦ by rw [← hT (G u), hG, ← hT u, hcomm]) le_rfl fun s ↦ ?_
  · have hmem :=
      mem_classicalPseudodifferentialOperators_of_sub_mem_smoothingPseudodifferentialOperators
        hQ hTQ
    refine ⟨T, ?_, hT⟩
    convert hmem using 2
    ring
  -- The remainder of Seeley's description.
  obtain ⟨S, hS⟩ := H s
  refine ⟨-S, fun u ↦ ?_⟩
  have hEq := congrArg (fun F : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ F (ContMDiffMap.toL2 μ u)) hS
  have hTu := hT u
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContMDiffMap.toL2_apply, chartSobolevSpaceZeroEquivLp_symm_toLp,
    chartSobolevQuantization_toChartSobolevSpace_eq he hφ,
    chartSobolevToLp_toChartSobolevSpace, ← hQdef] at hEq hTu
  rw [hTu] at hEq
  rw [LinearMap.sub_apply, map_sub, ContMDiffMap.toL2_apply, ContMDiffMap.toL2_apply,
    ContMDiffMap.toL2_apply, hEq, neg_apply, map_neg]
  abel

include hpos hker in
/-- **The negative powers of an operator of Laplace type are classical pseudodifferential
operators.** Let `D` be a real differential operator of order at most `2` on a compact manifold of
positive dimension whose geometric principal symbol is negative definite, and suppose that the
realization `A` of its complexification in `L²(M, μ)` with domain `H²(M)` is self-adjoint,
strictly positive and has compact resolvent. For every real `σ ≥ 0` there is a classical
pseudodifferential operator `T` of order `-2 σ` which is `A^{-σ}` on smooth functions:
`A^{-σ} u = T u` for every smooth `u`. -/
theorem exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (σ : ℝ≥0) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(2 * σ)) ∧
      ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u) := by
  set A := chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
    (zero_le_two : (0 : ℝ) ≤ 2)
  obtain ⟨G, hGmem, hG, -⟩ := exists_inverse hA h hpos hker hD
  -- `A^{-k} = G^k` on smooth functions.
  have hGk (k : ℕ) (u) :
      A.negPow hA h k (ContMDiffMap.toL2 μ u) = ContMDiffMap.toL2 μ ((G ^ k) u) := by
    induction k generalizing u with
    | zero => rw [Nat.cast_zero, LinearPMap.negPow_zero hpos, pow_zero,
        one_apply_eq_self, one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, ← ih, hG, Nat.cast_succ, LinearPMap.negPow_add hpos,
        mul_apply_eq_comp]
  have hGkmem (k : ℕ) : G ^ k ∈ classicalPseudodifferentialOperators (k * -2) :=
    pow_mem_classicalPseudodifferentialOperators hGmem k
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
    obtain ⟨T, hT, hTu⟩ :=
      exists_mem_classicalPseudodifferentialOperators_negPow_of_lt_one hA h hpos hker hD hτ hτ1
    refine ⟨(G ^ k) ∘ₗ T, ?_, fun u ↦ ?_⟩
    · convert comp_mem_classicalPseudodifferentialOperators (hGkmem k) hT using 2
      conv_lhs => rw [hσk]
      push_cast
      ring
    · rw [LinearMap.comp_apply, ← hGk, ← hTu, ← mul_apply_eq_comp, ← LinearPMap.negPow_add hpos,
        ← hσk]

/-! ### Principal symbols of the powers -/

include hpos hker in
/-- **The principal symbol of the positive powers of an operator of Laplace type.** Let `D` be a
real differential operator of order at most `2` on a compact manifold of positive dimension whose
geometric principal symbol is negative definite, and suppose that the realization `A` of its
complexification `P` in `L²(M, μ)` with domain `H²(M)` is self-adjoint, strictly positive and has
compact resolvent. Let `σ ≥ 0` and `T` an operator on smooth functions which is `A^σ` there, as in
`TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`. Then at
every nonzero covector `ξ ∈ T*ₓM` the principal symbol of order `2 σ` of `T` is
`(-σ(D)(ξ)) ^ σ`, the `σ`-th power of the principal symbol `σ_2(P)(x, ξ) = -σ(D)(ξ) > 0` of `P`. -/
theorem classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {σ : ℝ≥0} {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u))
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (2 * σ) T x ξ =
      ((-smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ) ^
        (σ : ℝ) : ℝ) := by
  obtain ⟨ψ, θ, hψ, hθ⟩ := exists_cutoffs (φ := φ)
  -- Seeley's chart quantization `Q = ∑ᵢ θᵢ Op(dᵢ) φᵢ` of `A^σ`, which differs from `T` by an
  -- operator of order `-∞`.
  obtain ⟨_, _, _, _, _, _, hb, hk, _, _, hq, heq, d, hd, -, hdp, H⟩ :=
    exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hψ hθ hA h hpos hker σ
  have hTQ := sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators_of_posPow hA h
    hpos hker hD hd H hT
  rw [← add_sub_cancel (∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i)) T,
    classicalPrincipalSymbol_add_of_mem_sub_one
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _ hTQ)]
  exact classicalPrincipalSymbol_sum_chartQuantization he hφ hD hψ hθ hb hk hq heq hdp x hξ

include hpos hker in
/-- **The principal symbol of the negative powers of an operator of Laplace type.** Let `D`, `P`
and `A` be as in
`TauCeti.classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization`, `σ ≥ 0`, and `T` an
operator on smooth functions which is `A^{-σ}` there, as in
`TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`. Then at
every nonzero covector `ξ ∈ T*ₓM` the principal symbol of order `-2 σ` of `T` is
`(-σ(D)(ξ)) ^ (-σ)`. -/
theorem classicalPrincipalSymbol_eq_rpow_neg_of_negPow_chartSobolevRealization [NeZero n]
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    {σ : ℝ≥0} {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ (ContMDiffMap.toL2 μ u) =
      ContMDiffMap.toL2 μ (T u))
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (-(2 * σ)) T x ξ =
      ((-smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ) ^
        (-(σ : ℝ)) : ℝ) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj := ContMDiffMap.toL2_injective (I := 𝓘(ℝ, CoordinateSpace n)) μ
  -- `T` is classical of order `-2 σ`, being the operator describing `A^{-σ}` on smooth functions.
  obtain ⟨T', hT'mem, hT'⟩ :=
    exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization hA h hpos hker
      hD σ
  obtain rfl : T = T' := LinearMap.ext fun u ↦ hinj (by rw [← hT, ← hT'])
  -- The operator `U` describing `A^σ` is a right inverse of `T`, so the principal symbols of `T`
  -- and `U` are inverse.
  obtain ⟨U, hUmem, hU⟩ :=
    exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization hA h hpos hker
      hD σ
  have hcomp : T ∘ₗ U = LinearMap.id := LinearMap.ext fun u ↦ hinj <| by
    obtain ⟨hu, hUu⟩ := hU u
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← hT]
    exact ((LinearPMap.posPow_apply_eq_iff hpos hker σ _ _).1 hUu).symm
  have h1 := classicalPrincipalSymbol_mul_classicalPrincipalSymbol_of_comp_sub_id_mem hT'mem
    (by rwa [neg_neg]) (by rw [hcomp, sub_self]; exact zero_mem _) hξ
  rw [neg_neg, classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization hA h hpos hker
    hD hU x hξ] at h1
  rw [eq_inv_of_mul_eq_one_left h1, Real.rpow_neg (neg_pos.2 (hD x ξ hξ)).le, Complex.ofReal_inv]

section LaplaceType

open Bundle

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] {c : ℝ}

include hpos hker in
/-- **The principal symbol of the positive powers of an operator of Laplace type**, in terms of
the metric. If `σ(D)(ξ) = -c ‖ξ‖²` (`TauCeti.IsLaplaceType`), then an operator `T` on smooth
functions which is `A^σ` there has principal symbol `c ^ σ ‖ξ‖ ^ (2 σ)` of order `2 σ` at every
nonzero covector `ξ ∈ T*ₓM`. For instance, if `A` is the realization of `1 - Δ` for a Riemannian
metric, then `A^σ` has principal symbol `‖ξ‖ ^ (2 σ)`. -/
theorem IsLaplaceType.classicalPrincipalSymbol_eq_of_posPow_chartSobolevRealization [NeZero n]
    (hL : IsLaplaceType D c) {σ : ℝ≥0}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, ∃ hu : ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ u ∈
        ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hu⟩ = ContMDiffMap.toL2 μ (T u))
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (2 * σ) T x ξ = (c ^ (σ : ℝ) * ‖ξ‖ ^ (2 * (σ : ℝ)) : ℝ) := by
  rw [classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization hA h hpos hker
      (fun _ _ hξ ↦ hL.smoothPrincipalSymbol_lt_zero _ hξ) hT x hξ, hL.smoothPrincipalSymbol_eq,
    neg_neg, Real.mul_rpow hL.pos.le (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (x := ‖ξ‖) (by positivity), Nat.cast_ofNat]

include hpos hker in
/-- **The principal symbol of the negative powers of an operator of Laplace type**, in terms of
the metric. If `σ(D)(ξ) = -c ‖ξ‖²` (`TauCeti.IsLaplaceType`), then an operator `T` on smooth
functions which is `A^{-σ}` there has principal symbol `c ^ (-σ) ‖ξ‖ ^ (-2 σ)` of order `-2 σ`
at every nonzero covector `ξ ∈ T*ₓM`. -/
theorem IsLaplaceType.classicalPrincipalSymbol_eq_of_negPow_chartSobolevRealization [NeZero n]
    (hL : IsLaplaceType D c) {σ : ℝ≥0}
    {T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ u, (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ (ContMDiffMap.toL2 μ u) =
      ContMDiffMap.toL2 μ (T u))
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol (-(2 * σ)) T x ξ =
      (c ^ (-(σ : ℝ)) * ‖ξ‖ ^ (-(2 * (σ : ℝ))) : ℝ) := by
  rw [classicalPrincipalSymbol_eq_rpow_neg_of_negPow_chartSobolevRealization hA h hpos hker
      (fun _ _ hξ ↦ hL.smoothPrincipalSymbol_lt_zero _ hξ) hT x hξ, hL.smoothPrincipalSymbol_eq,
    neg_neg, Real.mul_rpow hL.pos.le (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (x := ‖ξ‖) (by positivity), Nat.cast_ofNat, mul_neg]

end LaplaceType

end Core

end TauCeti
