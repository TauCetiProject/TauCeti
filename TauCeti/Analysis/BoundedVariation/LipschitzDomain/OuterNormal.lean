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
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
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
(`Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`).

The identification is pointwise. At a point `x` where a set `s` agrees near `x` with the
superlevel set `{z | 0 < w z}` of a function `w` vanishing at `x` with nonzero derivative `D`
there, the blow-ups `(s - x) / r` converge locally in measure, as `r → 0⁺`, to the half-space
`{z | 0 < D z}` (`TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_pos_inter`). If `x` is
also in the reduced boundary of `s`, the blow-up theorem gives the limit `{z | ⟪z, ν_s(x)⟫ < 0}`; a
half-space through the origin determines its unit normal, so `ν_s(x) = -∇w(x) / ‖∇w(x)‖`
(`TauCeti.outerNormal_eq_neg_smul_of_hasGradientAt`). A strict epigraph
`{z | γ (e z).snd < (e z).fst}` is the superlevel set of the height `(e z).fst - γ (e z).snd`, which
gives the tangent half-space of a graph
(`TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_fst_inter`) and its classical normal
(`TauCeti.outerNormal_eq_of_hasGradientAt`). Rademacher's theorem and the comparison of tangential
Lebesgue measure with surface measure in a chart then give the almost-everywhere statement.

## Main results

* `TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_pos_inter`: blow-ups of a superlevel
  set at a point of nonzero derivative converge to the tangent half-space.
* `TauCeti.outerNormal_eq_neg_smul_of_hasGradientAt`: at a reduced-boundary point where the set is
  locally the superlevel set `{0 < w}` of a function with gradient `g ≠ 0`, the outer normal is
  `-g / ‖g‖`.
* `TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_lt_fst_inter`: blow-ups of an epigraph
  at a point of differentiability converge to the tangent half-space.
* `TauCeti.outerNormal_eq_of_hasGradientAt`: at a reduced-boundary point where the set is locally
  the epigraph of a function with gradient `g`, the outer normal is
  `e⁻¹ ((-1, g) / √(1 + ‖g‖²))`.
* `Set.IsLipschitzChart.ae_mem_reducedBoundary_and_outerNormal_eq`: the outer normal of a
  Lipschitz domain in a boundary chart, for almost every tangential parameter.
* `Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`:
  the divergence theorem on a Lipschitz domain.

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

/-- If `w` is within `r m` of `r d` and exactly one of `0 < w` and `0 < d` holds, then `|d| ≤ m`.
This compares a superlevel set with its tangent half-space at the scale `r`. -/
private lemma abs_le_of_pos_xor_pos {w d r m : ℝ} (hr : 0 < r) (hw : |w - r * d| ≤ r * m)
    (h : 0 < w ∧ ¬0 < d ∨ 0 < d ∧ ¬0 < w) : |d| ≤ m := by
  rw [abs_le] at hw
  refine le_of_mul_le_mul_left ?_ hr
  rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, abs_le]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mul_le_mul_of_nonneg_left (not_lt.1 h2) hr.le
    constructor <;> nlinarith [hw.1, hw.2]
  · have := mul_lt_mul_of_pos_left h1 hr
    constructor <;> nlinarith [hw.1, hw.2, not_lt.1 h2]

/-- **Blow-ups of a superlevel set at a regular point.** Let `x` be a point near which a set `s`
is the superlevel set `{z | 0 < w z}` of a function `w` vanishing at `x` with derivative `D ≠ 0`
there. Then, as `r → 0⁺`, the blow-ups `(fun z => x + r • z) ⁻¹' s` converge locally in measure to
the half-space `{z | 0 < D z}`: for every compact set `K`,

`μ((s_{x,r} ∆ {z | 0 < D z}) ∩ K) → 0`.

No measurability of `s` or of `w` is needed. -/
theorem tendsto_measure_preimage_add_smul_symmDiff_setOf_pos_inter {s : Set F} {w : F → ℝ}
    {D : F →L[ℝ] ℝ} {x : F} (hw : HasFDerivAt w D x) (hx : w x = 0) (hD : D ≠ 0)
    (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ 0 < w z) {K : Set F} (hK : IsCompact K) :
    Tendsto (fun r : ℝ => μ ((((fun z => x + r • z) ⁻¹' s) ∆ {z | 0 < D z}) ∩ K))
      (𝓝[>] 0) (𝓝 0) := by
  -- Inside `closedBall 0 R ⊇ K`, the thin cones `{z | |D z| ≤ t ‖z‖}` have measure tending to `0`.
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  have hcone : Tendsto (fun t : ℝ => μ (closedBall (0 : F) R ∩ {z | |D z| ≤ t * ‖z‖}))
      (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Measure.addHaar_closedBall_inter_setOf_abs_le_mul_norm μ D _ hR]
    simpa using ENNReal.Tendsto.const_mul
      (Measure.tendsto_addHaar_closedBall_inter_setOf_abs_le_mul_norm μ hD)
      (Or.inr ENNReal.ofReal_ne_top)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨t, htε, ht⟩ := ((ENNReal.tendsto_nhds_zero.1 hcone ε hε).and self_mem_nhdsWithin).exists
  -- Near `x` the set `s` is the superlevel set, and `w` is `t`-close to its tangent map `D`.
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1 hs
  obtain ⟨δ, hδ, hδw⟩ := Metric.eventually_nhds_iff_ball.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hw).def (mem_Ioi.1 ht))
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min ρ δ / R) :=
    Ioo_mem_nhdsGT (div_pos (lt_min hρ hδ) hR)
  filter_upwards [hr] with r ⟨hr0, hrR⟩
  refine (measure_mono ?_).trans htε
  rintro z ⟨hzs, hzK⟩
  have hz : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hKR hzK)
  refine ⟨hKR hzK, ?_⟩
  have hrz : ‖r • z‖ < min ρ δ := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    exact (mul_le_mul_of_nonneg_left hz hr0.le).trans_lt ((lt_div_iff₀ hR).1 hrR)
  have hmem : x + r • z ∈ s ↔ 0 < w (x + r • z) :=
    hρs _ (by simpa [dist_eq_norm] using hrz.trans_le (min_le_left _ _))
  -- The tangent approximation at the scale `‖r • z‖ = r ‖z‖ < δ`.
  have hDz : |w (x + r • z) - r * D z| ≤ r * (t * ‖z‖) := by
    have h := hδw _ (mem_ball_zero_iff.2 (hrz.trans_le (min_le_right _ _)))
    rw [Real.norm_eq_abs, hx, sub_zero, map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg hr0.le] at h
    exact h.trans_eq (by ring)
  exact abs_le_of_pos_xor_pos hr0 hDz (by simpa only [mem_symmDiff, mem_preimage, hmem,
    mem_ofPred_eq] using hzs)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The height `(e z).fst - γ (e z).snd` of a point above the graph of `γ`, in the chart `e`, has
derivative `v ↦ (A v).fst - D (A v).snd` at `x`, where `A` is the linear part of `e` and `D` the
derivative of `γ` at `(e x).snd`. -/
private theorem hasFDerivAt_fst_sub_comp_snd {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ}
    {D : E →L[ℝ] ℝ} {x : F} (hγ : HasFDerivAt γ D (e x).snd) :
    HasFDerivAt (fun z => (e z).fst - γ (e z).snd)
      ((WithLp.fstL 2 ℝ ℝ E - D.comp (WithLp.sndL 2 ℝ ℝ E)).comp
        (e.linearIsometryEquiv.toContinuousLinearEquiv : F →L[ℝ] WithLp 2 (ℝ × E))) x := by
  have he : HasFDerivAt e
      (e.linearIsometryEquiv.toContinuousLinearEquiv : F →L[ℝ] WithLp 2 (ℝ × E)) x :=
    e.toContinuousAffineEquiv.toContinuousAffineMap.hasFDerivAt
  refine (((WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp x he).sub
    (hγ.comp x ((WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.comp x he))).congr_fderiv ?_
  ext v
  simp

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
  -- The blow-up limit `{0 < ℓ}` of the superlevel set of the height above the graph.
  set ℓ : F →L[ℝ] ℝ := (WithLp.fstL 2 ℝ ℝ E - D.comp (WithLp.sndL 2 ℝ ℝ E)).comp
    (A.toContinuousLinearEquiv : F →L[ℝ] WithLp 2 (ℝ × E))
  have hℓ (z : F) : ℓ z = (A z).fst - D (A z).snd := by simp [ℓ]
  have hℓ0 : ℓ ≠ 0 := fun h => by
    simpa [hℓ] using congrArg (fun f : F →L[ℝ] ℝ => f (A.symm (WithLp.toLp 2 (1, 0)))) h
  have hH : {z | D (A z).snd < (A z).fst} = {z | 0 < ℓ z} := by
    ext z
    simp [hℓ]
  rw [hH]
  exact tendsto_measure_preimage_add_smul_symmDiff_setOf_pos_inter
    (hasFDerivAt_fst_sub_comp_snd hγ) (sub_eq_zero.2 hx) hℓ0
    (hs.mono fun z hz => by rw [hz, sub_pos]) hK

end Epigraph

section OuterNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]

/-- **The outer normal at a regular point of a superlevel set.** Let `F` have dimension `n ≥ 2`
and let `x` be a point of the reduced boundary of `s` in `U`, near which `s` is the superlevel set
`{z | 0 < w z}` of a function `w` with gradient `g ≠ 0` at `x`. Then the outer normal of `s` at `x`
is the unit vector `-g / ‖g‖`, pointing out of the superlevel set. -/
theorem outerNormal_eq_neg_smul_of_hasGradientAt (hn : 2 ≤ finrank ℝ F) {U : Opens F}
    {s : Set F} {w : F → ℝ} {g x : F} (hxs : x ∈ reducedBoundary μ U s)
    (hw : HasGradientAt w g x) (hg : g ≠ 0) (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ 0 < w z) :
    outerNormal μ U s x = -‖g‖⁻¹ • g := by
  -- `x` lies in the frontier of `s`, so on the level set: near `x`, the complement of `s` is the
  -- superlevel set `{0 ≤ -w}` of a function continuous at `x`.
  have hx : w x = 0 := by
    obtain ⟨V, hVs, hV, hxV⟩ := _root_.mem_nhds_iff.1 hs
    have h := eq_of_mem_frontier_of_mem_iff_le (D := sᶜ) (a := 0) (f := fun z => -w z) hV
      (fun z hz => by rw [mem_compl_iff, show z ∈ s ↔ _ from hVs hz, neg_nonneg, not_lt]) hxV
      hw.differentiableAt.continuousAt.neg
      (frontier_compl s ▸ reducedBoundary_subset_frontier hxs)
    simpa using h
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 hg
  set D := InnerProductSpace.toDual ℝ F g
  -- The tangent half-space `{0 < D}` is the half-space of the unit normal `-g / ‖g‖`.
  have hH : {z | 0 < D z} = {z | ⟪z, -‖g‖⁻¹ • g⟫ < 0} := by
    ext z
    simp [D, real_inner_smul_right, real_inner_comm g, hg0]
  have hnorm : ‖-‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hg0.ne']
  have hD : D ≠ 0 := by simpa [D] using hg
  -- The blow-ups converge both to the tangent half-space and to the half-space of `ν_s x`.
  have hae : {z | 0 < D z} =ᵐ[μ] {z | ⟪z, outerNormal μ U s x⟫ < 0} :=
    ae_eq_setOf_inner_lt_of_tendsto_measure_symmDiff_inter hn hxs
    (l := 𝓝[>] (0 : ℝ)) (r := id) tendsto_id
    (measurableSet_lt measurable_const D.continuous.measurable).nullMeasurableSet
    fun K hK => tendsto_measure_preimage_add_smul_symmDiff_setOf_pos_inter hw.hasFDerivAt hx hD
      hs hK
  rw [hH] at hae
  exact ((setOf_inner_lt_zero_ae_eq_iff hnorm (norm_outerNormal hxs)).1 hae).symm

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
  set A := e.linearIsometryEquiv
  -- The height above the graph has gradient `A⁻¹ (1, -g)`, of norm `√(1 + ‖g‖²)`.
  set G : F := A.symm (WithLp.toLp 2 (1, -g))
  have hG : HasGradientAt (fun z => (e z).fst - γ (e z).snd) G x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_fst_sub_comp_snd hγ.hasFDerivAt).congr_fderiv ?_
    ext v
    have h := A.symm.inner_map_eq_flip (WithLp.toLp 2 (1, -g)) v
    rw [LinearIsometryEquiv.symm_symm, WithLp.prod_inner_apply] at h
    simp [G, A, h, sub_eq_add_neg]
  have hGn : ‖G‖ = √(1 + ‖g‖ ^ 2) := by
    simp [G, WithLp.prod_norm_eq_of_L2]
  have hG0 : G ≠ 0 := norm_ne_zero_iff.1 (by rw [hGn]; positivity)
  rw [outerNormal_eq_neg_smul_of_hasGradientAt hn hxs hG hG0
    (hs.mono fun z hz => by rw [hz, sub_pos]), hGn]
  simp [G, ← map_smul, ← smul_neg, ← WithLp.toLp_neg]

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

end Set
