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
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.SphereChart
import TauCeti.MeasureTheory.Function.AreaFormula.Graph.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Frontier

/-!
# The outer normal of a Lipschitz domain

Let `Ω` be a Lipschitz domain in a finite-dimensional real inner product space `F` of dimension
`n ≥ 2`. In a boundary chart, given by an affine isometry `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` and a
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
(`TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_fst_inter`). If `x` is also in the
reduced boundary of `s`, the blow-up theorem gives the limit `{z | ⟪z, ν_s(x)⟫ < 0}`; a half-space
through the origin determines its unit normal, so `ν_s(x)` is the classical normal
(`TauCeti.outerNormal_eq_of_hasGradientAt`). Rademacher's theorem and the comparison of tangential
Lebesgue measure with surface measure in a chart then give the almost-everywhere statement.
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

/-- If `d` is within `r m` of `r b` and exactly one of `d < r a` and `b < a` holds, then `a` is
within `m` of `b`. This compares an epigraph with its tangent half-space at the scale `r`. -/
private lemma abs_sub_le_of_lt_xor_lt {a b d r m : ℝ} (hr : 0 < r) (hd : |d - r * b| ≤ r * m)
    (h : d < r * a ∧ ¬b < a ∨ b < a ∧ ¬d < r * a) : |a - b| ≤ m := by
  rw [abs_le] at hd
  refine le_of_mul_le_mul_left ?_ hr
  rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, abs_le]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mul_le_mul_of_nonneg_left (not_lt.1 h2) hr.le
    constructor <;> nlinarith [hd.1, hd.2]
  · have := mul_lt_mul_of_pos_left h1 hr
    constructor <;> nlinarith [hd.1, hd.2, not_lt.1 h2]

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
  set A := e.linearIsometryEquiv
  set y := (e x).snd
  -- `ℓ z` is the height of `A z` above the tangent hyperplane `t = D v`.
  set ℓ : F →L[ℝ] ℝ := (WithLp.fstL 2 ℝ ℝ E - D.comp (WithLp.sndL 2 ℝ ℝ E)).comp
    (A.toContinuousLinearEquiv : F →L[ℝ] WithLp 2 (ℝ × E))
  have hℓ (z : F) : ℓ z = (A z).fst - D (A z).snd := by simp [ℓ]
  have hℓ0 : ℓ ≠ 0 := fun h => by
    simpa [hℓ] using congrArg (fun f : F →L[ℝ] ℝ => f (A.symm (WithLp.toLp 2 (1, 0)))) h
  -- Inside `closedBall 0 R ⊇ K`, the thin cones `{z | |ℓ z| ≤ t ‖z‖}` have measure tending to `0`.
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  have hcone : Tendsto (fun t : ℝ => μ (closedBall (0 : F) R ∩ {z | |ℓ z| ≤ t * ‖z‖}))
      (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Measure.addHaar_closedBall_inter_setOf_abs_le_mul_norm μ ℓ _ hR]
    simpa using ENNReal.Tendsto.const_mul
      (Measure.tendsto_addHaar_closedBall_inter_setOf_abs_le_mul_norm μ hℓ0)
      (Or.inr ENNReal.ofReal_ne_top)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨t, htε, ht⟩ := ((ENNReal.tendsto_nhds_zero.1 hcone ε hε).and self_mem_nhdsWithin).exists
  -- Near `x` the set `s` is the epigraph, and near `y` the graph is `t`-close to its tangent.
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1 hs
  obtain ⟨δ, hδ, hδγ⟩ := Metric.eventually_nhds_iff_ball.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hγ).def (mem_Ioi.1 ht))
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min ρ δ / R) :=
    Ioo_mem_nhdsGT (div_pos (lt_min hρ hδ) hR)
  filter_upwards [hr] with r ⟨hr0, hrR⟩
  refine (measure_mono ?_).trans htε
  rintro z ⟨hzs, hzK⟩
  have hz : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hKR hzK)
  refine ⟨hKR hzK, ?_⟩
  have hrz : r * ‖z‖ < min ρ δ :=
    (mul_le_mul_of_nonneg_left hz hr0.le).trans_lt ((lt_div_iff₀ hR).1 hrR)
  -- In chart coordinates `e (x + r • z) = e x + r • A z`, so membership of `x + r • z` in `s`
  -- compares the increment of `γ` with `r * (A z).fst`.
  have he : e (x + r • z) = e x + r • A z := by
    simpa [add_comm, A] using e.map_vadd x (r • z)
  have hmem : x + r • z ∈ s ↔ γ (y + r • (A z).snd) - γ y < r * (A z).fst := by
    rw [hρs _ (by simpa [norm_smul, abs_of_pos hr0] using hrz.trans_le (min_le_left _ _)), he]
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul, hx]
    constructor <;> intro h <;> linarith
  -- The tangent approximation at the scale `‖r • (A z).snd‖ ≤ r ‖z‖ < δ`.
  have hsnd : ‖r • (A z).snd‖ ≤ r * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le, ← A.norm_map]
    exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (x := A z)) hr0.le
  have hD : |γ (y + r • (A z).snd) - γ y - r * D (A z).snd| ≤ r * (t * ‖z‖) := by
    have h := hδγ _ (mem_ball_zero_iff.2 (hsnd.trans_lt (hrz.trans_le (min_le_right _ _))))
    rw [Real.norm_eq_abs, map_smul, smul_eq_mul] at h
    calc _ ≤ t * ‖r • (A z).snd‖ := h
      _ ≤ t * (r * ‖z‖) := by gcongr
      _ = r * (t * ‖z‖) := by ring
  rw [mem_ofPred_eq, hℓ]
  exact abs_sub_le_of_lt_xor_lt hr0 hD (by simpa only [mem_symmDiff, mem_preimage, hmem,
    mem_ofPred_eq] using hzs)

end Epigraph

section OuterNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]

/-- **The outer normal at a point of a differentiable graph.** Let `F` have dimension `n ≥ 2`, let
`e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` be an affine isometry and let `x` be a point of the reduced boundary
of `s` in `U`, near which `s` is the strict epigraph `{z | γ (e z).snd < (e z).fst}`; then `x` lies
on the graph, `e x = (γ y, y)`. If `γ` has gradient `g` at `y`, the outer normal of `s` at `x` is
the unit normal of the graph pointing out of the epigraph,

`ν_s(x) = e⁻¹ ((-1, g) / √(1 + ‖g‖²))`,

where `e⁻¹` acts through the linear part of `e`. -/
theorem outerNormal_eq_of_hasGradientAt (hn : 2 ≤ finrank ℝ F) {U : Opens F} {s : Set F}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {g : E} {x : F}
    (hxs : x ∈ reducedBoundary μ U s) (hγ : HasGradientAt γ g (e x).snd)
    (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ γ (e z).snd < (e z).fst) :
    outerNormal μ U s x =
      e.linearIsometryEquiv.symm ((√(1 + ‖g‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), g)) := by
  -- `x` lies in the frontier of `s`, so on the graph: near `x`, the complement of `s` is the
  -- superlevel set `{0 ≤ γ (e z).snd - (e z).fst}` of a function continuous at `x`.
  have hx : (e x).fst = γ (e x).snd := by
    obtain ⟨V, hVs, hV, hxV⟩ := _root_.mem_nhds_iff.1 hs
    have hcont : ContinuousAt (fun z => γ (e z).snd - (e z).fst) x :=
      (hγ.differentiableAt.continuousAt.comp (WithLp.continuous_snd _ _ _).continuousAt
        |>.comp e.continuous.continuousAt).sub
        ((WithLp.continuous_fst _ _ _).comp e.continuous).continuousAt
    have h := eq_of_mem_frontier_of_mem_iff_le (D := sᶜ) (a := 0) hV
      (fun z hz => by
        rw [mem_compl_iff, show z ∈ s ↔ _ from hVs hz, sub_nonneg, not_lt]) hxV hcont
      (frontier_compl s ▸ reducedBoundary_subset_frontier hxs)
    linarith
  set A := e.linearIsometryEquiv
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

/-- **The outer normal at a flat boundary point.** Let `F` have dimension `n ≥ 2` and let `x` be a
point of the reduced boundary of `s` in `U` near which `s` is the open half-space
`{z | ⟪z - x, ν⟫ < 0}` for a unit vector `ν`. Then the outer normal of `s` at `x` is `ν`. -/
theorem outerNormal_eq_of_eventually_mem_iff_inner_sub_lt (hn : 2 ≤ finrank ℝ F) {U : Opens F}
    {s : Set F} {x ν : F} (hν : ‖ν‖ = 1) (hxs : x ∈ reducedBoundary μ U s)
    (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ ⟪z - x, ν⟫ < 0) : outerNormal μ U s x = ν := by
  -- In the rigid coordinates at `ν`, `s` is near `x` the region above a constant graph.
  rw [outerNormal_eq_of_hasGradientAt (μ := μ) (e := unitSphereChart ν hν)
    (γ := fun _ => 1 - ⟪x, ν⟫) (g := 0) hn hxs (hasGradientAt_const _ _) ?_]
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
in a space `F` of dimension `n ≥ 2`, and let `e`, `γ` be a boundary chart of `Ω`, in which `Ω` is
the region above the graph of the Lipschitz function `γ` inside the cylinder
`normalCylinder a b`. For almost every tangential parameter `y` whose graph point
`x = e⁻¹ (γ y, y)` lies in the cylinder and in the open set `U`, the point `x` lies in the reduced
boundary of `Ω` in `U` and the outer normal there is

`ν_Ω(x) = e⁻¹ ((-1, ∇γ(y)) / √(1 + ‖∇γ(y)‖²))`. -/
theorem IsLipschitzChart.ae_mem_reducedBoundary_and_outerNormal_eq {μ : Measure F}
    [μ.IsAddHaarMeasure] {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {K : ℝ≥0} {a b : ℝ}
    (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E) (hc : Ω.IsLipschitzChart e γ K a b)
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
    have hnull := (ae_eq_set.1 (hΩ.frontier_inter_ae_eq_reducedBoundary (μ := μ) hn U)).1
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
  refine ⟨hyred hyU, outerNormal_eq_of_hasGradientAt (γ := γ) hn (hyred hyU) ?_ ?_⟩
  · simpa [G] using hyd.hasGradientAt
  · filter_upwards [((isOpen_normalCylinder a b).preimage e.continuous).mem_nhds hxC] with z hz
    exact hc.mem_iff hz

/-- **The divergence theorem on a Lipschitz domain.** Let `Ω` be a Lipschitz domain in a space `F`
of dimension `n ≥ 2`. For every `C¹` vector field `φ` with compact support in an open set `U`,

`∫_Ω div φ = ∫_{∂Ω ∩ U} ⟪φ, ν_Ω⟫ dHⁿ⁻¹`,

where `div φ = tr (Dφ)` and `ν_Ω` is the outer normal of `Ω` in `U`, given in a boundary chart by
`Set.IsLipschitzChart.ae_mem_reducedBoundary_and_outerNormal_eq`. No boundedness of `Ω` is
needed. -/
theorem IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal
    (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E) (U : Opens F) {φ : F → F}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) =
      ∫ x in frontier Ω ∩ U, ⟪φ x, outerNormal volume U Ω x⟫ ∂μHE[finrank ℝ F - 1] := by
  rw [setIntegral_congr_set (hΩ.frontier_inter_ae_eq_reducedBoundary (μ := volume) hn U),
    ← integral_trace_fderiv_mul_indicator_eq_setIntegral_inner_outerNormal hn
      (locallyIntegrableOn_indicator_const hΩ.isOpen.measurableSet.nullMeasurableSet 1)
      (fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK) hφ hφc hφU,
    ← integral_indicator (μ := volume) hΩ.isOpen.measurableSet]
  congr 1 with x
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- **The divergence theorem on a bounded Lipschitz domain.** Let `Ω` be a bounded Lipschitz domain
in a space `F` of dimension `n ≥ 2`. For every vector field `φ` that is `C¹` at each point of
`closure Ω`,

`∫_Ω div φ = ∫_{∂Ω} ⟪φ, ν_Ω⟫ dHⁿ⁻¹`,

where `div φ = tr (Dφ)` and `ν_Ω` is the outer normal of `Ω`. The field need not be defined or
regular away from a neighbourhood of `closure Ω`. -/
theorem IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded
    (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded Ω) {φ : F → F}
    (hφ : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 φ x) :
    ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ φ x : F →ₗ[ℝ] F) =
      ∫ x in frontier Ω, ⟪φ x, outerNormal volume ⊤ Ω x⟫ ∂μHE[finrank ℝ F - 1] := by
  -- Replace `φ` by a compactly supported `C¹` field `g` agreeing with it near `closure Ω`.
  obtain ⟨g, hg, hgc, hgφ⟩ := hb.isCompact_closure.exists_contDiff_eventuallyEq 1 hφ
  have h := hΩ.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal hn ⊤ hg hgc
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
