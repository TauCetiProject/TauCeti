/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CriticalEmbedding.Infinity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich

/-!
# Compactness of the critical Sobolev embedding into finite exponents

Let `M` be a compact smooth manifold without boundary, given by a finite bundle atlas `A` of a
Hausdorff manifold modelled on a real inner product space `E` of finite dimension `n`, and let
`V → M` be a smooth real vector bundle with finite-dimensional model fibre `F`. At the critical
order the embedding `W^{n+l,1}(V) → W^{l,∞}(V)` is bounded
(`TauCeti.SobolevSection.exists_continuousLinearMap_top_of_finrank_le`), but for a nonempty base
of positive dimension and a nonzero fibre it is not compact
(`TauCeti.SobolevSection.not_isCompactOperator_top`). This file proves that it becomes compact as
soon as the target exponent is finite: for `k ≥ n`, `k ≥ 1`, `1 ≤ p ≤ ∞` and `1 ≤ q < ∞` there is
a compact operator `W^{k+l,p}(V) → W^{l,q}(V)` keeping the chart data
(`TauCeti.SobolevSection.exists_isCompactOperator_of_finrank_le_of_ne_top`; Adams–Fournier,
Theorem 6.3, Part I, the case `mp = n`).

The proof lowers `p` to `1` and interpolates. The Rellich inclusion
`W^{k+l,1}(V) → W^{l,1}(V)` is compact (`TauCeti.SobolevSection.isCompactOperator_lowerOrdersL`),
and the critical embedding `W^{k+l,1}(V) → W^{l,∞}(V)` is bounded. Writing
`1/q = (1 - θ)/1 + θ/∞` with `0 ≤ θ < 1`, the `W^{l,q}` norm of a section of `W^{l,∞}(V)` is at
most its `W^{l,1}` norm to the power `1 - θ` times its `W^{l,∞}` norm to the power `θ`
(`TauCeti.SectionChartData.norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow`), so compactness
passes from `W^{l,1}(V)` to `W^{l,q}(V)` (`IsCompactOperator.of_norm_le_mul_rpow_mul_rpow`).

In dimension `n ≥ 2` this is a case of the Rellich–Kondrachov theorem
`TauCeti.SobolevSection.exists_isCompactOperator_of_inv_lt_inv_add`. In dimension one it is new:
there every loss `k ≥ 1` of derivatives is critical or supercritical, so the theorem here gives
compactness of `W^{l+k,p}(V) → W^{l,q}(V)` for every `p` and every finite `q`.

## Main results

* `TauCeti.SobolevSection.exists_isCompactOperator_of_finrank_le_of_ne_top`: for `n ≤ k`,
  `k ≠ 0` and `q < ∞`, the embedding `W^{k+l,p}(V) → W^{l,q}(V)` is compact.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.12, Part I, Case A (the critical embedding `W^{m,1} → C_B` for `m = n`), and
  Theorem 6.3, Part I (compactness into `L^q` for every finite `q` when `mp = n`).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {k : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

namespace SobolevSection

/-- **Compactness of the critical Sobolev embedding into finite exponents.** On a compact manifold
without boundary of dimension `n`, given by a finite bundle atlas of a Hausdorff manifold, let
`k ≥ 1` with `n ≤ k`, `1 ≤ p ≤ ∞` and `1 ≤ q < ∞`. Then for every order `l` there is a compact
operator `W^{k+l,p}(V) → W^{l,q}(V)` keeping the chart data.

For a nonempty base of positive dimension `n = k` and a nonzero fibre, no operator into
`W^{l,∞}(V)` keeping the chart data is compact (`TauCeti.SobolevSection.not_isCompactOperator_top`):
the finite target exponent is needed. -/
theorem exists_isCompactOperator_of_finrank_le_of_ne_top (hk : finrank ℝ E ≤ k) (hk₀ : k ≠ 0)
    (hq : q ≠ ⊤) (l : ℕ) :
    ∃ T : SobolevSection A volume p (k + l) →L[ℝ] SobolevSection A volume q l,
      IsCompactOperator T ∧
      ∀ w i, A.sectionChartData.chartValueL volume q l i (T w) =ᵐ[volume.restrict (A.image i)]
        A.sectionChartData.chartValueL volume p (k + l) i w := by
  refine exists_isCompactOperator_of_ofExponentLE A volume l (Fact.out : (1 : ℝ≥0∞) ≤ p) ?_
  -- The bounded critical embedding into `W^{l,∞}(V)`.
  obtain ⟨S, hS⟩ := exists_continuousLinearMap_top_of_finrank_le (A := A) hk l
  -- Write the source order as `l + (d + 1)`, the order of the compact Rellich inclusion.
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk₀
  generalize hm : d + 1 + l = m at S hS ⊢
  obtain rfl : m = l + (d + 1) := by omega
  -- Lowering the exponent of the critical embedding to `1` gives the Rellich inclusion.
  have hlow : (A.sectionChartData.ofExponentLEL volume l le_top).comp S =
      A.sectionChartData.lowerOrdersL volume 1 l (d + 1) :=
    ContinuousLinearMap.ext fun w ↦ SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ by
      rw [ContinuousLinearMap.comp_apply, SectionChartData.chartValueL_ofExponentLEL,
        SectionChartData.chartValueL_lowerOrdersL, Lp.coeFn_ofExponentLEL]
      exact hS w i
  refine ⟨(A.sectionChartData.ofExponentLEL volume l le_top).comp S,
    isCompactOperator_ofExponentLEL_comp_of_lt A volume l S Fact.out hq.lt_top
      (by rw [hlow]; exact isCompactOperator_lowerOrdersL A volume 1 l d), fun w i ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, SectionChartData.chartValueL_ofExponentLEL,
    Lp.coeFn_ofExponentLEL]
  exact hS w i

end SobolevSection

end TauCeti
