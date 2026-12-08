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

So every real power `A^z` is classical of order `2 z` on smooth functions. For instance, for the
positive operator `1 - Δ` of a Riemannian metric, `(1 - Δ)^{1/2}` is a classical
pseudodifferential operator of order `1`.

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

## Main results

* `TauCeti.exists_mem_classicalPseudodifferentialOperators_posPow_chartSobolevRealization`: the
  positive powers `A^σ` are classical of order `2 σ`.
* `TauCeti.exists_mem_classicalPseudodifferentialOperators_negPow_chartSobolevRealization`: the
  negative powers `A^{-σ}` are classical of order `-2 σ`.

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
  simp only [LinearMap.sum_apply, chartQuantization_eq_complexCutoffPullback]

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

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The complexification of an operator of Laplace type is elliptic of order `2`. -/
private theorem isClassicalElliptic_of_smoothPrincipalSymbol_neg
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0) :
    IsClassicalElliptic 2 (ContMDiffMap.complexifyLinearMap D.val) := by
  have h2 := fun x ↦
    (isClassicalEllipticAt_complexifyLinearMap_iff D.property x).2 fun ξ hξ ↦ (hD x ξ hξ).ne
  rw [Nat.cast_ofNat] at h2
  exact isClassicalElliptic_iff.2 h2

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
  have hPe : IsClassicalElliptic 2 P := isClassicalElliptic_of_smoothPrincipalSymbol_neg hD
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
  have hPe := isClassicalElliptic_of_smoothPrincipalSymbol_neg hD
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
    rw [ContMDiffMap.toL2_apply, hv]
    change _ = A.posPow hA h σ ⟨ContMDiffMap.toL2 μ u, hdom u⟩
    congr 2
    exact (ContMDiffMap.toL2_apply μ u).symm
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
  have hPe := isClassicalElliptic_of_smoothPrincipalSymbol_neg hD
  let L : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Lp ℂ 2 μ :=
    (A.negPow hA h σ).toLinearMap ∘ₗ ContMDiffMap.toL2 μ
  have hL (u) : L u ∈ LinearMap.range (ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ) :=
    let ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp two_pos hA h hker hpos σ u
    ⟨v, by simpa only [L, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContMDiffMap.toL2_apply] using hv⟩
  exact ⟨smoothLift hμ L hL, fun u ↦ (toL2_smoothLift hμ L hL u).symm⟩

include hpos hker in
/-- **The core argument.** Let `T` be an operator on smooth functions commuting with `A^{-1}`, and
`Q` a classical pseudodifferential operator of order `m` such that `T - Q` maps `H^{s₀}(M)` into
every `H^{2 s}(M)`, read in `L²(M, μ)` through bounded operators `S`. Then `T` is a classical
pseudodifferential operator of order `m`. -/
private theorem mem_classicalPseudodifferentialOperators_of_toL2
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
    T ∈ classicalPseudodifferentialOperators m := by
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
  refine mem_classicalPseudodifferentialOperators_of_comp_comp_eq hφ hQ hP hGmem two_pos hPTG
    (s₀ := s₀) fun s ↦ ?_
  obtain ⟨S, hS⟩ := hrem (s / 2).toNNReal
  have hs : s ≤ ((s / 2).toNNReal : ℝ) * 2 := by
    rw [Real.coe_toNNReal']
    linarith [le_max_left (s / 2) 0]
  obtain ⟨C₁, hC₁⟩ := exists_norm_chartReading_le_of_le hφ hs
  obtain ⟨C₂, hC₂⟩ := exists_norm_toLp_le_norm_chartReading_zero he φ hμ hφ
  obtain ⟨C₃, hC₃⟩ := exists_norm_chartReading_le_of_le hφ hs₀
  refine ⟨|C₁| * (‖S‖ * (|C₂| * |C₃|)), fun u ↦ ?_⟩
  -- The chart readings of `(T - Q) u` of order `2 s'` are `S u`.
  have hTQ : toChartSobolevSpace he φ _ ((T - Q) u) = S (ContMDiffMap.toL2 μ u) :=
    chartSobolevToLp_injective he φ hμ hφ (by positivity) <| by
      rw [chartSobolevToLp_toChartSobolevSpace, ← ContMDiffMap.toL2_apply, hS]
  have hn : ‖chartReading he φ (((s / 2).toNNReal : ℝ) * 2) ((T - Q) u)‖ =
      ‖S (ContMDiffMap.toL2 μ u)‖ := by
    rw [← hTQ, toChartSobolevSpace, LinearMap.norm_toRangeClosure]
  calc ‖chartReading he φ s ((T - Q) u)‖
      ≤ |C₁| * ‖chartReading he φ (((s / 2).toNNReal : ℝ) * 2) ((T - Q) u)‖ :=
        (hC₁ _).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (norm_nonneg _))
    _ ≤ |C₁| * (‖S‖ * (|C₂| * (|C₃| * ‖chartReading he φ s₀ u‖))) := by
        rw [hn]
        gcongr
        refine (S.le_opNorm _).trans ?_
        gcongr
        rw [ContMDiffMap.toL2_apply]
        refine (hC₂ u).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self C₂) (norm_nonneg _)).trans ?_)
        gcongr
        exact (hC₃ u).trans (mul_le_mul_of_nonneg_right (le_abs_self C₃) (norm_nonneg _))
    _ = |C₁| * (‖S‖ * (|C₂| * |C₃|)) * ‖chartReading he φ s₀ u‖ := by ring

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
  set P := ContMDiffMap.complexifyLinearMap D.val
  set A := chartSobolevRealization hμ he φ hφ P (zero_le_two : (0 : ℝ) ≤ 2)
  obtain ⟨G, hGmem, hG, hA1⟩ := exists_inverse hA h hpos hker hD
  -- Cutoffs `ψᵢ = 1` near the support of `φᵢ`, and `θᵢ = 1` on the support of `ψᵢ`.
  choose ψ hψ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (φ i).hasCompactSupport.isCompact (φ i).tsupport_subset
  obtain ⟨θ, hθ⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ
  -- Seeley's chart quantization `Q = ∑ᵢ θᵢ Op(dᵢ) φᵢ` of `A^σ`.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, d, hd, -, -, H⟩ :=
    exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD (fun i ↦ (hψ i).1) hθ hA h hpos hker σ
  set Q := ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (d i)
  have hQ : Q ∈ classicalPseudodifferentialOperators (2 * σ) := Submodule.sum_mem _ fun i _ ↦
    (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _
  -- `T` is `A^σ` on smooth functions.
  obtain ⟨hdom, T, hT⟩ := exists_linearMap_posPow_eq_toL2 hA h hpos hker hD σ
  have hσ (u) : ContMDiffMap.toL2 μ u = A.negPow hA h σ (ContMDiffMap.toL2 μ (T u)) :=
    (LinearPMap.posPow_apply_eq_iff hpos hker σ _ _).1 (hT u)
  have hcomm (f) : A.negPow hA h 1 (A.negPow hA h σ f) = A.negPow hA h σ (A.negPow hA h 1 f) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← LinearPMap.negPow_add hpos, ← LinearPMap.negPow_add hpos, add_comm]
  refine ⟨T, mem_classicalPseudodifferentialOperators_of_toL2 hA h hpos hker hQ hGmem hA1
    (fun u ↦ LinearPMap.negPow_injective (hA := hA) (h := h) hpos hker σ ?_)
    (by positivity : (0 : ℝ) ≤ 2 * σ) fun s ↦ ?_, fun u ↦ ⟨hdom u, hT u⟩⟩
  · -- `A^{-σ}` sends `T (G u)` to `G u = A^{-1} u = A^{-1} A^{-σ} (T u)`.
    rw [← hσ, hG, hσ u, hcomm]
  · -- The remainder of Seeley's description.
    obtain ⟨S, hS⟩ := H s
    refine ⟨-S, fun u ↦ ?_⟩
    obtain ⟨hx, hEq⟩ := hS (toChartSobolevSpace he φ (2 * σ) u)
    have e1 : A.posPow hA h σ ⟨_, hx⟩ = ContMDiffMap.toL2 μ (T u) := by
      rw [← hT u]
      congr 2
      rw [chartSobolevToLp_toChartSobolevSpace, ContMDiffMap.toL2_apply]
    rw [e1, chartSobolevQuantization_toChartSobolevSpace_eq he hφ,
      chartSobolevToLp_toChartSobolevSpace, chartSobolevToLp_toChartSobolevSpace] at hEq
    rw [LinearMap.sub_apply, map_sub, hEq, neg_apply, map_neg,
      ContMDiffMap.toL2_apply, ContMDiffMap.toL2_apply]
    abel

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
  -- Cutoffs `ψᵢ = 1` near the support of `φᵢ`, and `θᵢ = 1` on the support of `ψᵢ`.
  choose ψ hψ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (φ i).hasCompactSupport.isCompact (φ i).tsupport_subset
  obtain ⟨θ, hθ⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ
  -- Seeley's chart quantization `Q = ∑ᵢ θᵢ Op(cᵢ) φᵢ` of `A^{-σ}`.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c, hc, -, -, H⟩ :=
    exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD (fun i ↦ (hψ i).1) hθ hA h hpos hker hσ hσ1
  set Q := ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i) with hQdef
  have hQ : Q ∈ classicalPseudodifferentialOperators (-2 - 2 * σ + 2) := Submodule.sum_mem _
    fun i _ ↦ (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _
  -- `T` is `A^{-σ}` on smooth functions.
  obtain ⟨T, hT⟩ := exists_linearMap_negPow_eq_toL2 hA h hpos hker hD σ
  have hcomm (f) : A.negPow hA h 1 (A.negPow hA h σ f) = A.negPow hA h σ (A.negPow hA h 1 f) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← LinearPMap.negPow_add hpos, ← LinearPMap.negPow_add hpos, add_comm]
  have hmem := mem_classicalPseudodifferentialOperators_of_toL2 hA h hpos hker hQ hGmem hA1
    (T := T) (fun u ↦ by rw [← hT (G u), hG, ← hT u, hcomm]) le_rfl fun s ↦ ?_
  · refine ⟨T, ?_, hT⟩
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
    | zero => rw [Nat.cast_zero, LinearPMap.negPow_zero hpos, pow_zero]; rfl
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

end Core

end TauCeti
