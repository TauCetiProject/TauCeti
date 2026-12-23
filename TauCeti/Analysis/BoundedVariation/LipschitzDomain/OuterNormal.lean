/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.SphereChart
import TauCeti.Analysis.Sobolev.LipschitzDomain.EssentialBoundary
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Covering.EssentialBoundary.LevelSet
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import TauCeti.Topology.Frontier

/-!
# The outer normal of a Lipschitz domain

Let `Ω` be a Lipschitz domain in a finite-dimensional real inner product space `F` of dimension
`n`. In a boundary chart, given by an affine isometry `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` and a
Lipschitz function `γ : E → ℝ`, the domain is the region `t > γ y` above the graph. This file
identifies the measure-theoretic outer normal `ν_Ω` (`TauCeti.outerNormal`) with the classical
normal of the graph: for almost every tangential parameter `y`, the boundary point
`x = e⁻¹ (γ y, y)` lies in the reduced boundary of `Ω` and

`ν_Ω(x) = e⁻¹ ((-1, ∇γ(y)) / √(1 + ‖∇γ(y)‖²))`

(`Set.IsLipschitzChart.ae_mem_reducedBoundary_and_outerNormal_eq`), the unit vector pointing out
of the epigraph. With `Hⁿ⁻¹`-almost every frontier point in the reduced boundary
(`Set.IsLipschitzDomain.frontier_inter_ae_eq_reducedBoundary`), De Giorgi's Gauss–Green formula
becomes the divergence theorem of a Lipschitz domain,

`∫_Ω div φ = ∫_{∂Ω ∩ U} ⟪φ, ν_Ω⟫ dHⁿ⁻¹`

for `C¹` fields `φ` with compact support in an open set `U`
(`Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`). On a
bounded Lipschitz domain the same formula, with `U` the whole space, holds for every field that is
`C¹` near the closure of `Ω`, since such a field agrees near `closure Ω` with a compactly supported
`C¹` field
(`Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded`).

The identification is pointwise. At a point `x` where a set `s` agrees near `x` with the strict
epigraph of a function `γ` differentiable at the base point, the blow-ups `(s - x) / r` converge
locally in measure, as `r → 0⁺`, to the half-space above the tangent hyperplane
(`TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_fst_inter`): near `x` the set is
the superlevel set of the height above the graph, so this is the blow-up of a superlevel set at a
regular point (`HasFDerivAt.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter`). If `x` is
also in the reduced boundary of `s`, the blow-up theorem gives the limit `{z | ⟪z, ν_s(x)⟫ < 0}`;
a half-space through the origin determines its unit normal, so `ν_s(x)` is the classical normal
(`TauCeti.outerNormal_eq_of_hasGradientAt`). In dimension one, where the blow-up theorem is not
available, the set is near `x` a half-line, hence an open ball with `x` on its sphere, and there the
outer normal depends only on the set near `x`: test the Gauss–Green formula with a bump at `x` times
a fixed vector `v`; for a bump supported in a small ball around `x` the boundary term is a multiple
of `⟪v, ν_s(x)⟫`, and the volume term only sees `s` in that ball. Rademacher's theorem and the
comparison of tangential Lebesgue measure with surface measure in a chart then give the
almost-everywhere statement.
At a point near which `s` is an open half-space `{z | ⟪z - x, ν⟫ < 0}`, as on a facet of a convex
polytope, the outer normal is `ν` (`TauCeti.outerNormal_eq_of_eventually_mem_iff_inner_sub_lt`).

## Main results

* `TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_fst_inter`: blow-ups of an epigraph
  at a point of differentiability converge to the tangent half-space.
* `TauCeti.outerNormal_eq_of_hasGradientAt`: at a reduced-boundary point where the set is locally
  the epigraph of a function with gradient `g`, the outer normal is
  `e⁻¹ ((-1, g) / √(1 + ‖g‖²))`.
* `TauCeti.outerNormal_eq_of_eventually_mem_iff_inner_sub_lt`: at a reduced-boundary point where
  the set is locally the open half-space `{z | ⟪z - x, ν⟫ < 0}`, the outer normal is `ν`.
* `Set.IsLipschitzChart.ae_mem_reducedBoundary_and_outerNormal_eq`: the outer normal of a
  Lipschitz domain in a boundary chart, for almost every tangential parameter.
* `Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`:
  the divergence theorem on a Lipschitz domain.
* `Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded`:
  the divergence theorem on a bounded Lipschitz domain, for fields that are `C¹` near its closure.

## References

* G. Anzellotti, M. Giaquinta, *BV functions and traces*, Rend. Sem. Mat. Univ. Padova **60**
  (1978), Proposition 3.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §5.7 (blow-ups at points of the reduced boundary) and §5.8.
-/

public section

open MeasureTheory Metric Module Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace Gradient symmDiff

namespace TauCeti

section Epigraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]

/-- **Blow-ups of an epigraph at a point of differentiability.** Let `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)`
be an affine isometry and let `x` be a point with `e x = (γ y, y)`, near which a set `s` is the
strict epigraph `{z | γ (e z).snd < (e z).fst}`. If `γ` has derivative `D` at `y`, then as
`r → 0⁺` the blow-ups `(fun z => x + r • z) ⁻¹' s` converge locally in measure to the half-space
above the tangent hyperplane, `{z | D (A z).snd < (A z).fst}` with `A` the linear part of `e`:
for every compact set `K`,

`μ((s_{x,r} ∆ {z | D (A z).snd < (A z).fst}) ∩ K) → 0`.

No measurability of `s` or of `γ` is needed. -/
theorem tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_fst_inter {s : Set F}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {D : E →L[ℝ] ℝ} {x : F}
    (hγ : HasFDerivAt γ D (e x).snd) (hx : (e x).fst = γ (e x).snd)
    (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ γ (e z).snd < (e z).fst) {K : Set F} (hK : IsCompact K) :
    Tendsto (fun r : ℝ => μ ((((fun z => x + r • z) ⁻¹' s) ∆
        {z | D (e.linearIsometryEquiv z).snd < (e.linearIsometryEquiv z).fst}) ∩ K))
      (𝓝[>] 0) (𝓝 0) := by
  -- `u z = (e z).fst - γ (e z).snd` is the height of `e z` above the graph; its derivative at `x`
  -- is the height `ℓ` above the tangent hyperplane.
  obtain ⟨ℓ, hℓ0, hℓ, hu⟩ := exists_hasFDerivAt_fst_sub_comp_snd hγ
  set A := e.linearIsometryEquiv
  have hH : {z | 0 < ℓ z} = {z | D (A z).snd < (A z).fst} := by
    ext z
    simp [hℓ]
  rw [← hH]
  -- Near `x`, the set `s` is the superlevel set `{z | u x < u z}`, so on `K` the blow-ups agree
  -- for small `r`.
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1 hs
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  refine (hu.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_inter (μ := μ) hℓ0 hK).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hρ hR)] with r ⟨hr0, hrR⟩
  refine congrArg μ (preimage_add_smul_symmDiff_inter_eq hr0 ?_ hKR)
  ext z
  refine and_congr_left fun hz => ?_
  have hzρ : z ∈ ball x ρ := ball_subset_ball ((lt_div_iff₀ hR).1 hrR).le hz
  simp only [mem_ofPred_eq, hx, sub_self, sub_pos, hρs z hzρ]

end Epigraph

section DimensionOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E} {x : E}

/-- In dimension one, let `x` be a point of the reduced boundary of `s` in `U` and let the field `φ`
vanish at every other point of the reduced boundary. Then the boundary term of the Gauss–Green
formula for `φ` is `c ⟪φ x, ν_s x⟫`, where `μ = c • volume`. -/
private theorem integral_inner_outerNormal_of_finrank_eq_one (hn : finrank ℝ E = 1)
    {U : Opens E} (hx : x ∈ reducedBoundary μ U s) {φ : E → E}
    (hφ : ∀ y ∈ reducedBoundary μ U s, y ≠ x → φ y = 0) :
    ∫ y : U, ⟪φ y, outerNormal μ U s y⟫ ∂variationMeasure μ U (s.indicator 1) =
      (μ.addHaarScalarFactor volume : ℝ) * ⟪φ x, outerNormal μ U s x⟫ := by
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  simp only [← perimeter_def] at hfin
  have hs := nullMeasurableSet_restrict_of_mem_reducedBoundary hx
  have hxU := reducedBoundary_subset hx
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := {⟨x, hxU⟩}), integral_singleton,
    measureReal_def, variationMeasure_singleton_of_finrank_eq_one hn hs hfin
      (reducedBoundary_subset_essentialBoundary_of_finrank_le_one hn.le hx) hxU,
    ENNReal.coe_toReal, smul_eq_mul]
  filter_upwards [ae_mem_reducedBoundary] with y hy hyx
  rw [hφ y hy fun h ↦ hyx (Subtype.ext h), inner_zero_left]

/-- In dimension one the points of the reduced boundary are isolated from each other. -/
private theorem eventually_eq_of_mem_reducedBoundary_of_finrank_eq_one (hn : finrank ℝ E = 1)
    {U : Opens E} (hx : x ∈ reducedBoundary μ U s) :
    ∀ᶠ y in 𝓝 x, y ∈ U ∧ (y ∈ reducedBoundary μ U s → y = x) := by
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  simp only [← perimeter_def] at hfin
  obtain ⟨ρ, hρ, hball, hF⟩ := exists_ball_essentialBoundary_inter_subset_of_finrank_eq_one hn
    (nullMeasurableSet_restrict_of_mem_reducedBoundary hx) hfin (reducedBoundary_subset hx)
  filter_upwards [ball_mem_nhds x hρ] with y hy
  exact ⟨hball hy, fun h ↦ hF
    ⟨reducedBoundary_subset_essentialBoundary_of_finrank_le_one hn.le h, hy⟩⟩

/-- **The outer normal is local in dimension one.** Let `E` have dimension one. If `x` lies in the
reduced boundary of `s` in `U` and in that of `t` in `V`, and `s` and `t` agree near `x`, then they
have the same outer normal at `x`. -/
private theorem outerNormal_eq_of_eventually_mem_iff_of_finrank_eq_one (hn : finrank ℝ E = 1)
    {U V : Opens E} {t : Set E} (hs : x ∈ reducedBoundary μ U s)
    (ht : x ∈ reducedBoundary μ V t) (h : ∀ᶠ z in 𝓝 x, z ∈ s ↔ z ∈ t) :
    outerNormal μ U s x = outerNormal μ V t x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and
    ((eventually_eq_of_mem_reducedBoundary_of_finrank_eq_one hn hs).and
      (eventually_eq_of_mem_reducedBoundary_of_finrank_eq_one hn ht)))
  -- Test the Gauss–Green formulas of `s` and `t` with a bump at `x` times a vector `v`.
  refine ext_inner_left ℝ fun v ↦ ?_
  let b : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set φ : E → E := fun y ↦ b y • v
  have hφ : ContDiff ℝ 1 φ := b.contDiff.smul contDiff_const
  have hφc : HasCompactSupport φ := b.hasCompactSupport.smul_right
  have hφs : tsupport φ ⊆ ball x δ :=
    (tsupport_smul_subset_left _ _).trans
      (b.tsupport_eq.trans_subset (closedBall_subset_ball (half_lt_self hδ)))
  have hφ0 {y : E} (hy : y ∉ ball x δ) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hφs y) hy)
  have hφx : φ x = v := by
    simp only [φ, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), one_smul]
  have hGs := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hs
  have hGt := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary ht
  have h1 := integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hGs.1 hGs.2 hφ hφc
    (hφs.trans fun z hz ↦ (hball z hz).2.1.1)
  have h2 := integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hGt.1 hGt.2 hφ hφc
    (hφs.trans fun z hz ↦ (hball z hz).2.2.1)
  rw [integral_inner_outerNormal_of_finrank_eq_one hn hs fun y hy hyx ↦
    hφ0 fun hyb ↦ hyx ((hball y hyb).2.1.2 hy), hφx] at h1
  rw [integral_inner_outerNormal_of_finrank_eq_one hn ht fun y hy hyx ↦
    hφ0 fun hyb ↦ hyx ((hball y hyb).2.2.2 hy), hφx] at h2
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne')
    (h1.symm.trans (Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_)) h2))
  by_cases hy : y ∈ ball x δ
  · by_cases hyt : y ∈ t <;> simp [(hball y hy).1, hyt]
  · simp [fderiv_of_notMem_tsupport ℝ (mt (@hφs y) hy)]

end DimensionOne

section OuterNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]

omit [CompleteSpace E] in
/-- **The outer normal of a differentiable graph, in dimension one.** The tangent space `E` is
trivial, so near a reduced-boundary point `x` the set `s` is the half-line `(e x).fst < (e z).fst`,
and it agrees there with the ball of radius one centred at `x - ν`, where `ν = e⁻¹ (-1, 0)`. -/
private theorem outerNormal_eq_of_finrank_eq_one (hn : finrank ℝ F = 1) {U : Opens F}
    {s : Set F} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {x : F}
    (hxs : x ∈ reducedBoundary μ U s) (hγ : ContinuousAt γ (e x).snd)
    (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ γ (e z).snd < (e z).fst) :
    outerNormal μ U s x = e.linearIsometryEquiv.symm (WithLp.toLp 2 ((-1 : ℝ), (0 : E))) := by
  set A := e.linearIsometryEquiv
  set n := A.symm (WithLp.toLp 2 ((-1 : ℝ), (0 : E)))
  have hn1 : ‖n‖ = 1 := by simp [n]
  have : FiniteDimensional ℝ E := A.finiteDimensional_snd
  have : Subsingleton E := finrank_zero_iff.1 (by rw [A.finrank_snd, hn])
  have hx0 := fst_eq_of_mem_frontier_of_eventually_mem_iff hγ hs
    (reducedBoundary_subset_frontier hxs)
  have hball (z : F) : z ∈ ball (x - n) 1 ↔ |(e z).fst - (e x).fst - 1| < 1 := by
    have h : e z - e (x - n) = WithLp.toLp 2 ((e z).fst - (e x).fst - 1, (0 : E)) := by
      have hz : e (x - n) = e x - A n := by
        simpa [sub_eq_add_neg, add_comm] using e.map_vadd x (-n)
      rw [hz]
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ (Subsingleton.elim _ _))
      simp [n]
      ring
    rw [mem_ball, ← e.dist_map, dist_eq_norm, h, WithLp.norm_toLp_fst, Real.norm_eq_abs]
  -- Near `x`, the set `s` is the ball of radius one centred at `x - n`.
  rw [outerNormal_eq_of_eventually_mem_iff_of_finrank_eq_one hn hxs
    (mem_reducedBoundary_ball (c := x - n) one_pos (by simp [hn1])),
    outerNormal_ball one_pos (by simp [hn1]), inv_one, one_smul, sub_sub_cancel]
  have hfst : Continuous fun z ↦ (e z).fst := (WithLp.continuous_fst _ _ _).comp e.continuous
  filter_upwards [hs, hfst.continuousAt.eventually_lt_const
    (show (e x).fst < (e x).fst + 2 by linarith)] with z hz hz2
  rw [hz, hball, Subsingleton.elim (e z).snd (e x).snd, ← hx0, abs_lt]
  constructor
  · intro h
    constructor <;> linarith
  · intro h
    linarith [h.1]

/-- **The outer normal at a point of a differentiable graph.** Let
`e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` be an affine isometry and let `x` be a point of the reduced boundary
of `s` in `U`, near which `s` is the strict epigraph `{z | γ (e z).snd < (e z).fst}`; then `x` lies
on the graph, `e x = (γ y, y)`. If `γ` has gradient `g` at `y`, the outer normal of `s` at `x` is
the unit normal of the graph pointing out of the epigraph,

`ν_s(x) = e⁻¹ ((-1, g) / √(1 + ‖g‖²))`,

where `e⁻¹` acts through the linear part of `e`. -/
theorem outerNormal_eq_of_hasGradientAt {U : Opens F} {s : Set F}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {g : E} {x : F}
    (hxs : x ∈ reducedBoundary μ U s) (hγ : HasGradientAt γ g (e x).snd)
    (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ γ (e z).snd < (e z).fst) :
    outerNormal μ U s x =
      e.linearIsometryEquiv.symm ((√(1 + ‖g‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), g)) := by
  -- `x` lies in the frontier of `s`, so on the graph.
  have hx : (e x).fst = γ (e x).snd := fst_eq_of_mem_frontier_of_eventually_mem_iff
    hγ.differentiableAt.continuousAt hs (reducedBoundary_subset_frontier hxs)
  set A := e.linearIsometryEquiv
  rcases Nat.lt_or_ge 1 (finrank ℝ F) with hn | hn
  swap
  · -- In dimension zero the reduced boundary is empty, and in dimension one `g = 0`.
    have hn1 : finrank ℝ F = 1 := (Nat.le_one_iff_eq_zero_or_eq_one.1 hn).resolve_left fun h0 ↦ by
      simp [reducedBoundary_eq_empty_of_finrank_eq_zero h0] at hxs
    have : FiniteDimensional ℝ E := A.finiteDimensional_snd
    have : Subsingleton E := finrank_zero_iff.1 (by rw [A.finrank_snd, hn1])
    rw [outerNormal_eq_of_finrank_eq_one hn1 hxs hγ.differentiableAt.continuousAt hs,
      Subsingleton.elim g 0]
    simp [A]
  set c := (√(1 + ‖g‖ ^ 2))⁻¹
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  set n := A.symm (c • WithLp.toLp 2 ((-1 : ℝ), g))
  -- The half-space above the tangent hyperplane is the half-space of the classical normal `n`.
  have hH : {z | InnerProductSpace.toDual ℝ E g (A z).snd < (A z).fst} = {z | ⟪z, n⟫ < 0} := by
    ext z
    have hinner : ⟪z, n⟫ = c * (⟪g, (A z).snd⟫ - (A z).fst) := by
      simp [n, ← A.inner_map_eq_flip, real_inner_smul_right, WithLp.prod_inner_apply,
        real_inner_comm g, neg_add_eq_sub]
    simp [hinner, mul_neg_iff, hc, hc.not_gt]
  have hnorm : ‖n‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hc.le,
      WithLp.prod_norm_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, norm_one, one_pow, c]
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'
  -- The blow-ups converge both to the tangent half-space and to the half-space of `ν_s x`.
  have hae : {z | InnerProductSpace.toDual ℝ E g (A z).snd < (A z).fst} =ᵐ[μ]
      {z | ⟪z, outerNormal μ U s x⟫ < 0} :=
    ae_eq_setOf_inner_lt_of_tendsto_measure_symmDiff_inter hn hxs
    (l := 𝓝[>] (0 : ℝ)) (r := id) tendsto_id
    (isOpen_lt ((InnerProductSpace.toDual ℝ E g).continuous.comp
      ((WithLp.continuous_snd _ _ _).comp A.continuous))
      ((WithLp.continuous_fst _ _ _).comp A.continuous)).measurableSet.nullMeasurableSet
    fun K hK => tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_fst_inter hγ.hasFDerivAt hx
      hs hK
  rw [hH] at hae
  exact ((setOf_inner_lt_zero_ae_eq_iff hnorm (norm_outerNormal hxs)).1 hae).symm

/-- **The outer normal at a flat boundary point.** Let `x` be a point of the
reduced boundary of `s` in `U` near which `s` is the open half-space
`{z | ⟪z - x, ν⟫ < 0}` for a unit vector `ν`. Then the outer normal of `s` at `x` is `ν`. -/
theorem outerNormal_eq_of_eventually_mem_iff_inner_sub_lt {U : Opens F}
    {s : Set F} {x ν : F} (hν : ‖ν‖ = 1) (hxs : x ∈ reducedBoundary μ U s)
    (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ ⟪z - x, ν⟫ < 0) : outerNormal μ U s x = ν := by
  -- In the rigid coordinates at `ν`, `s` is near `x` the region above a constant graph.
  rw [outerNormal_eq_of_hasGradientAt (μ := μ) (e := unitSphereChart ν hν)
    (γ := fun _ => 1 - ⟪x, ν⟫) (g := 0) hxs (hasGradientAt_const _ _) ?_]
  · -- The linear part of the chart maps `ν` to `(-1, 0)`.
    rw [norm_zero, LinearIsometryEquiv.symm_apply_eq,
      unitSphereChart_linearIsometryEquiv_apply_self]
    simp
  · filter_upwards [hs] with z hz
    rw [hz, unitSphereChart_apply_fst, inner_sub_left]
    constructor <;> intro h <;> linarith

end OuterNormal

end TauCeti

namespace Set

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Set F}

/-- **The outer normal of a Lipschitz domain in a boundary chart.** Let `Ω` be a Lipschitz domain
in a space `F` of dimension `n`, and let `e`, `γ` be a boundary chart of `Ω`, in which `Ω` is
the region above the graph of the Lipschitz function `γ` inside the cylinder
`normalCylinder a b`. For almost every tangential parameter `y` whose graph point
`x = e⁻¹ (γ y, y)` lies in the cylinder and in the open set `U`, the point `x` lies in the reduced
boundary of `Ω` in `U` and the outer normal there is

`ν_Ω(x) = e⁻¹ ((-1, ∇γ(y)) / √(1 + ‖∇γ(y)‖²))`. -/
theorem IsLipschitzChart.ae_mem_reducedBoundary_and_outerNormal_eq {μ : Measure F}
    [μ.IsAddHaarMeasure] {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {K : ℝ≥0} {a b : ℝ}
    (hΩ : Ω.IsLipschitzDomain E) (hc : Ω.IsLipschitzChart e γ K a b)
    (U : Opens F) :
    ∀ᵐ y ∂volume.restrict (normalGraphEmbedding γ ⁻¹' normalCylinder a b),
      e.symm (normalGraphEmbedding γ y) ∈ U →
        e.symm (normalGraphEmbedding γ y) ∈ reducedBoundary μ U Ω ∧
          outerNormal μ U Ω (e.symm (normalGraphEmbedding γ y)) =
            e.linearIsometryEquiv.symm
              ((√(1 + ‖∇ γ y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), ∇ γ y)) := by
  set G := normalGraphEmbedding γ
  set S := G ⁻¹' normalCylinder a b
  have hS : MeasurableSet S := ((isOpen_normalCylinder a b).preimage
    hc.lipschitzWith.normalGraphEmbedding.continuous).measurableSet
  -- The graph points over a null set of parameters form an `Hⁿ⁻¹`-null set, so almost every
  -- parameter gives a point of the reduced boundary.
  have hred : ∀ᵐ y ∂volume.restrict S,
      e.symm (G y) ∈ U → e.symm (G y) ∈ reducedBoundary μ U Ω := by
    rw [ae_restrict_iff' hS, ae_iff]
    have hnull := (ae_eq_set.1 (hΩ.frontier_inter_ae_eq_reducedBoundary (μ := μ) U)).1
    rw [← e.linearIsometryEquiv.finrank_snd] at hnull
    refine nonpos_iff_eq_zero.1 ?_
    refine (volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image γ _).trans ?_
    rw [← e.symm.isometry.euclideanHausdorffMeasure_image, image_image, ← hnull]
    refine measure_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [mem_ofPred_eq, not_imp] at hy
    obtain ⟨hyS, hyU, hyred⟩ := hy
    have hfr : G y ∈ e '' frontier Ω ∩ normalCylinder a b := by
      rw [hc.image_frontier_inter_normalCylinder]
      exact ⟨by simp [G], hyS⟩
    obtain ⟨w, hw, hwe⟩ := hfr.1
    have hw' : e.symm (G y) = w := by rw [← hwe, e.symm_apply_apply]
    exact ⟨⟨by beta_reduce; rw [hw']; exact hw, hyU⟩, hyred⟩
  filter_upwards [ae_restrict_mem hS, hred,
    ae_restrict_of_ae (hc.lipschitzWith.ae_differentiableAt (μ := volume))]
    with y hyS hyred hyd hyU
  have hxC : e.symm (G y) ∈ e ⁻¹' normalCylinder a b :=
    mem_preimage.2 (by rw [e.apply_symm_apply]; exact hyS)
  refine ⟨hyred hyU, outerNormal_eq_of_hasGradientAt (γ := γ) (hyred hyU) ?_ ?_⟩
  · simpa [G] using hyd.hasGradientAt
  · filter_upwards [((isOpen_normalCylinder a b).preimage e.continuous).mem_nhds hxC] with z hz
    exact hc.mem_iff hz

/-- **The divergence theorem on a Lipschitz domain.** Let `Ω` be a Lipschitz domain in a space `F`
of dimension `n`. For every `C¹` vector field `φ` with compact support in an open set `U`,

`∫_Ω div φ = ∫_{∂Ω ∩ U} ⟪φ, ν_Ω⟫ dHⁿ⁻¹`,

where `div φ = tr (Dφ)` and `ν_Ω` is the outer normal of `Ω` in `U`, given in a boundary chart by
`Set.IsLipschitzChart.ae_mem_reducedBoundary_and_outerNormal_eq`. No boundedness of `Ω` is
needed. -/
theorem IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal
    (hΩ : Ω.IsLipschitzDomain E) (U : Opens F) {φ : F → F}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) =
      ∫ x in frontier Ω ∩ U, ⟪φ x, outerNormal volume U Ω x⟫ ∂μHE[finrank ℝ F - 1] := by
  rw [setIntegral_congr_set (hΩ.frontier_inter_ae_eq_reducedBoundary (μ := volume) U),
    ← integral_trace_fderiv_mul_indicator_eq_setIntegral_inner_outerNormal
      (locallyIntegrableOn_indicator_const hΩ.isOpen.measurableSet.nullMeasurableSet 1)
      (fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK) hφ hφc hφU,
    ← integral_indicator (μ := volume) hΩ.isOpen.measurableSet]
  congr 1 with x
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- **The divergence theorem on a bounded Lipschitz domain.** Let `Ω` be a bounded Lipschitz domain
in a space `F` of dimension `n`. For every vector field `φ` that is `C¹` at each point of
`closure Ω`,

`∫_Ω div φ = ∫_{∂Ω} ⟪φ, ν_Ω⟫ dHⁿ⁻¹`,

where `div φ = tr (Dφ)` and `ν_Ω` is the outer normal of `Ω`. The field need not be defined or
regular away from a neighbourhood of `closure Ω`. -/
theorem IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded
    (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded Ω) {φ : F → F}
    (hφ : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 φ x) :
    ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) =
      ∫ x in frontier Ω, ⟪φ x, outerNormal volume ⊤ Ω x⟫ ∂μHE[finrank ℝ F - 1] := by
  -- Replace `φ` by a compactly supported `C¹` field `g` agreeing with it near `closure Ω`.
  obtain ⟨g, hg, hgc, hgφ⟩ := hb.isCompact_closure.exists_contDiff_eventuallyEq 1 hφ
  have h := hΩ.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal ⊤ hg hgc
    (subset_univ _)
  rw [TopologicalSpace.Opens.coe_top, inter_univ] at h
  calc ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F)
      = ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ g x : F →ₗ[ℝ] F) :=
        setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
          rw [(hgφ x (subset_closure hx)).fderiv_eq]
    _ = ∫ x in frontier Ω, ⟪g x, outerNormal volume ⊤ Ω x⟫ ∂μHE[finrank ℝ F - 1] := h
    _ = ∫ x in frontier Ω, ⟪φ x, outerNormal volume ⊤ Ω x⟫ ∂μHE[finrank ℝ F - 1] :=
        setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
          rw [(hgφ x (frontier_subset_closure hx)).eq_of_nhds]

end Set
