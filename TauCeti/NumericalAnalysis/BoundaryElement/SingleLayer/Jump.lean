/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.Integrable
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.Jump
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The jump relation of the normal derivative of the single-layer potential

Let `Ω ⊆ ℝ × E` be a bounded `C²` domain in the plane or in space (`dim E = 1` or `2`), with
boundary `Γ`, surface measure `σ` and outer unit normal `ν`, and let
`S φ z = ∫ Φ(z - y) φ y dσ(y)` be the single-layer potential (`TauCeti.singleLayerPotential`) of
a bounded measurable density `φ`, `Φ = TauCeti.laplaceFundamentalSolution` the fundamental
solution. At a boundary point `x` at which `φ` is continuous along `Γ`, the normal derivative of
`S φ` has limits along the normal from both sides,

`⟪ν x, ∇ S φ (x - h ν x)⟫ → K' φ x + φ x / 2` and `⟪ν x, ∇ S φ (x + h ν x)⟫ → K' φ x - φ x / 2`

as `h → 0⁺`, where `K' φ x = ∫ ∂Φ(x - y)/∂ν(x) φ y dσ(y)` is the adjoint double-layer operator
(`TauCeti.adjointDoubleLayer`); the points `x - h ν x` lie in `Ω` and the points `x + h ν x` outside
its closure (Kress, Theorem 6.19, for `φ` continuous on `Γ`). This is the jump relation that turns
the Neumann problem for the Laplace equation into an integral equation of the second kind on `Γ`.

The proof follows Kress. Off the boundary `∇ S φ z = -∫ G(z - y) φ y dσ(y)`, where
`G = TauCeti.divergenceKernel volume = -∇Φ` (`TauCeti.hasGradientAt_singleLayerPotential`), while
the double-layer potential is `D φ z = ∫ ⟪ν y, G(z - y)⟫ φ y dσ(y)`. Hence, with `n = ν x`,

`⟪n, ∇ S φ z⟫ + D φ z = ∫ ⟪ν y - n, G(z - y)⟫ φ y dσ(y)`.

The kernel on the right is weakly singular uniformly for `z = x + t n` near `x`: Kress's normal
estimates give `‖ν y - n‖ ≤ L |x - y|` and `|⟪n, x - y⟫| ≤ L |x - y|²`, and the latter gives
`|x - y| ≤ 2 |x + t n - y|` for small `|t|`, so the integrand is at most a constant times
`|x - y|^(1 - d) |φ y|`, `d = dim E`, which is integrable over `Γ`. By dominated convergence the
right side is continuous in `t` at `0`, where it equals `D φ x + K' φ x`. The jump relation of the
double-layer potential (`Set.IsC2Domain.tendsto_doubleLayerPotential_of_memLp_top`) then gives the
limits of the normal derivative.

## Main results

* `Set.IsC2Domain.inner_gradient_singleLayerPotential_eq`: off the boundary,
  `⟪n, ∇ S φ z⟫ = ∫ ⟪ν y - n, G(z - y)⟫ φ y dσ(y) - D φ z` for every vector `n`.
* `Set.IsC2Domain.tendsto_normalDerivative_singleLayerPotential_of_memLp_top`: the jump relation at
  a boundary point at which an essentially bounded density is continuous along the boundary.
* `Set.IsC2Domain.tendsto_normalDerivative_singleLayerPotential`: the jump relation, for a density
  on the ambient space that is continuous on the boundary, such as a continuous function on the
  boundary extended by zero (`ContinuousMap.extendZero`).

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 6.19.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

namespace Set.IsC2Domain

variable {φ : WithLp 2 (ℝ × E) → ℝ} {x : WithLp 2 (ℝ × E)}

/-- **The domination of Kress's kernel along the normal.** On a `C²` domain with compact frontier,
for a boundary point `x` and a density `φ` essentially bounded on the boundary, the functions
`y ↦ ⟪ν y - ν x, G(x + t ν x - y)⟫ φ y`, `G = TauCeti.divergenceKernel volume`, are dominated by
one integrable function for all small `|t|`. -/
private theorem exists_integrable_inner_sub_outerUnitNormal_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) (hE : 1 ≤ finrank ℝ E) (hφ : MemLp φ ∞ (boundaryMeasure Ω))
    (hx : x ∈ frontier Ω) :
    ∃ t₀ > 0, ∃ g : WithLp 2 (ℝ × E) → ℝ, Integrable g (boundaryMeasure Ω) ∧
      ∀ t : ℝ, |t| ≤ t₀ → ∀ᵐ y ∂boundaryMeasure Ω,
        ‖⟪Ω.outerUnitNormal y - Ω.outerUnitNormal x,
          divergenceKernel volume (x + t • Ω.outerUnitNormal x - y)⟫ * φ y‖ ≤ g y := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier hc
  obtain ⟨t₀, ht₀, hnorm⟩ := hΩ.exists_norm_sub_le_two_mul_norm_add_smul_sub hc
  obtain ⟨C₂, hC₂⟩ := (hΩ.isLipschitzDomainWith one_pos).exists_forall_lintegral_rpow_sub_le hc
    one_pos (Nat.one_le_cast.2 hE)
  have hae : ∀ᵐ y ∂boundaryMeasure Ω, y ∈ frontier Ω := by
    simpa using measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)
  set d : ℝ := (finrank ℝ E : ℝ)
  set c : ℝ := ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) *
    volume.real (ball (0 : WithLp 2 (ℝ × E)) 1))⁻¹
  have hfin : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) = d + 1 := by
    simp [d, Nat.add_comm]
  -- The weakly singular kernel `|x - y|^(1 - d)` is integrable over the boundary.
  have hk : Integrable (fun y ↦ ‖x - y‖ ^ (1 - d)) (boundaryMeasure Ω) :=
    ⟨(continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).2
        ((hC₂ x).trans_lt ENNReal.coe_lt_top)⟩
  refine ⟨t₀, ht₀, fun y ↦ c * |L| * 2 ^ d * ‖x - y‖ ^ (1 - d) * ‖φ y‖,
    (hk.const_mul (c * |L| * 2 ^ d)).mul_of_top_left hφ.norm, fun t ht ↦ ?_⟩
  refine hae.mono fun y hy ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, inner_zero_left, zero_mul, norm_zero]
    positivity
  set w := x + t • Ω.outerUnitNormal x - y
  have ha : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hwa : ‖x - y‖ / 2 ≤ ‖w‖ := by linarith [hnorm x hx y hy t ht]
  have hν : ‖Ω.outerUnitNormal y - Ω.outerUnitNormal x‖ ≤ |L| * ‖x - y‖ := by
    rw [norm_sub_rev]
    exact (hL x hx y hy).2.trans (by gcongr; exact le_abs_self L)
  have hG : ‖divergenceKernel volume w‖ ≤ c * (‖x - y‖ / 2) ^ (-d) := by
    refine (norm_divergenceKernel_le volume w).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rw [hfin, show 1 - (d + 1) = -d by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hwa (by simp [d])
    · positivity
  -- `|x - y| (|x - y| / 2)^(-d) = 2^d |x - y|^(1 - d)`.
  have hpow : ‖x - y‖ * (‖x - y‖ / 2) ^ (-d) = 2 ^ d * ‖x - y‖ ^ (1 - d) := by
    rw [Real.div_rpow ha.le zero_le_two, Real.rpow_neg ha.le, Real.rpow_neg zero_le_two,
      Real.rpow_sub ha, Real.rpow_one]
    field_simp
  rw [norm_mul, Real.norm_eq_abs]
  calc |⟪Ω.outerUnitNormal y - Ω.outerUnitNormal x, divergenceKernel volume w⟫| * ‖φ y‖
      ≤ (|L| * ‖x - y‖) * (c * (‖x - y‖ / 2) ^ (-d)) * ‖φ y‖ := by
        gcongr
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hν hG (norm_nonneg _)
          (by positivity))
    _ = c * |L| * (‖x - y‖ * (‖x - y‖ / 2) ^ (-d)) * ‖φ y‖ := by ring
    _ = c * |L| * 2 ^ d * ‖x - y‖ ^ (1 - d) * ‖φ y‖ := by rw [hpow]; ring

/-- **Kress's kernel is continuous along the normal.** On a `C²` domain with compact frontier, for
a boundary point `x` and a density `φ` essentially bounded on the boundary, the integral
`∫ ⟪ν y - ν x, G(x + t ν x - y)⟫ φ y dσ(y)` is continuous in `t` at `0`, and its integrand is
integrable for all small `|t|`. -/
private theorem tendsto_integral_inner_sub_outerUnitNormal (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) (hE : 1 ≤ finrank ℝ E) (hφ : MemLp φ ∞ (boundaryMeasure Ω))
    (hx : x ∈ frontier Ω) :
    (∀ᶠ t in 𝓝 (0 : ℝ), Integrable (fun y ↦ ⟪Ω.outerUnitNormal y - Ω.outerUnitNormal x,
      divergenceKernel volume (x + t • Ω.outerUnitNormal x - y)⟫ * φ y) (boundaryMeasure Ω)) ∧
      Tendsto (fun t : ℝ ↦ ∫ y, ⟪Ω.outerUnitNormal y - Ω.outerUnitNormal x,
          divergenceKernel volume (x + t • Ω.outerUnitNormal x - y)⟫ * φ y ∂boundaryMeasure Ω)
        (𝓝 0) (𝓝 (∫ y, ⟪Ω.outerUnitNormal y - Ω.outerUnitNormal x,
          divergenceKernel volume (x - y)⟫ * φ y ∂boundaryMeasure Ω)) := by
  obtain ⟨t₀, ht₀, g, hg, hbound⟩ := hΩ.exists_integrable_inner_sub_outerUnitNormal_le hc hE hφ hx
  have hν : AEStronglyMeasurable Ω.outerUnitNormal (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    exact hΩ.continuousOn_outerUnitNormal.aestronglyMeasurable isClosed_frontier.measurableSet
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun y ↦ ⟪Ω.outerUnitNormal y - Ω.outerUnitNormal x,
      divergenceKernel volume (x + t • Ω.outerUnitNormal x - y)⟫ * φ y) (boundaryMeasure Ω) :=
    ((hν.sub aestronglyMeasurable_const).inner ((measurable_divergenceKernel volume).comp
      (continuous_sub_left _).measurable).aestronglyMeasurable).mul hφ.aestronglyMeasurable
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ t₀ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) ht₀] with t ht
    simpa using ht
  refine ⟨hsmall.mono fun t ht ↦ Integrable.mono' hg (hmeas t) (hbound t ht), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence g (.of_forall hmeas)
    (hsmall.mono hbound) hg (.of_forall fun y ↦ ?_)
  -- Pointwise convergence: at `y = x` the integrand vanishes, elsewhere `G` is continuous.
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hG : ContinuousAt (fun t : ℝ ↦ divergenceKernel volume (x + t • Ω.outerUnitNormal x - y))
      0 :=
    ContinuousAt.comp_of_eq ((volume.contDiffAt_divergenceKernel (n := 0)
      (sub_ne_zero.2 hxy)).continuousAt) (by fun_prop) (by simp)
  rw [show x - y = x + (0 : ℝ) • Ω.outerUnitNormal x - y by simp]
  exact ((continuousAt_const.inner hG).mul continuousAt_const).tendsto

/-- **The normal derivative of the single-layer potential off the boundary**, written with the
double-layer potential. On a `C²` domain with compact frontier in the plane or in space, for a
density `φ` essentially bounded on the boundary, a point `z` off the boundary and any vector `n`,
`⟪n, ∇ S φ z⟫ = ∫ ⟪ν y - n, G(z - y)⟫ φ y dσ(y) - D φ z`, where
`G = TauCeti.divergenceKernel volume`. -/
theorem inner_gradient_singleLayerPotential_eq (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    (hφ : MemLp φ ∞ (boundaryMeasure Ω)) {z : WithLp 2 (ℝ × E)} (hz : z ∉ frontier Ω)
    (n : WithLp 2 (ℝ × E)) :
    ⟪n, gradient (singleLayerPotential (boundaryMeasure Ω) φ) z⟫ =
      (∫ y, ⟪Ω.outerUnitNormal y - n, divergenceKernel volume (z - y)⟫ * φ y
        ∂boundaryMeasure Ω) -
        doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ z := by
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hc
  have hF : finrank ℝ (WithLp 2 (ℝ × E)) = 2 ∨ finrank ℝ (WithLp 2 (ℝ × E)) = 3 := by
    have : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by simp [Nat.add_comm]
    omega
  have hvec := integrable_smul_divergenceKernel_sub isClosed_frontier
    (boundaryMeasure_compl_frontier Ω) (hφ.integrable le_top) hz
  have hsplit : ∀ y, ⟪Ω.outerUnitNormal y - n, divergenceKernel volume (z - y)⟫ * φ y =
      doubleLayerKernel Ω.outerUnitNormal z y * φ y -
        ⟪n, φ y • divergenceKernel volume (z - y)⟫ := fun y ↦ by
    rw [doubleLayerKernel_def, inner_sub_left, real_inner_smul_right]
    ring
  rw [(hasGradientAt_singleLayerPotential hF hc (boundaryMeasure_compl_frontier Ω)
      (hφ.integrable le_top) hz).gradient, inner_neg_right, ← integral_inner hvec n,
    funext hsplit, integral_sub (hΩ.integrable_doubleLayerKernel_mul hc hφ z)
      (hvec.const_inner n), doubleLayerPotential_def]
  ring

/-- **The adjoint double-layer operator through Kress's kernel.** On a `C²` domain with compact
frontier, for a density `φ` essentially bounded on the boundary and a point `x` at which the
integrand below is integrable,
`K' φ x = ∫ ⟪ν y - ν x, G(x - y)⟫ φ y dσ(y) - D φ x`, where `G = TauCeti.divergenceKernel volume`.
This is the boundary counterpart of `inner_gradient_singleLayerPotential_eq` for `n = ν x`. -/
private theorem adjointDoubleLayer_eq_integral_inner_sub_sub_doubleLayerPotential
    (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) (hφ : MemLp φ ∞ (boundaryMeasure Ω))
    (hint : Integrable (fun y ↦ ⟪Ω.outerUnitNormal y - Ω.outerUnitNormal x,
      divergenceKernel volume (x - y)⟫ * φ y) (boundaryMeasure Ω)) :
    adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x =
      (∫ y, ⟪Ω.outerUnitNormal y - Ω.outerUnitNormal x, divergenceKernel volume (x - y)⟫ * φ y
        ∂boundaryMeasure Ω) - doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x := by
  rw [doubleLayerPotential_def, ← integral_sub hint (hΩ.integrable_doubleLayerKernel_mul hc hφ x),
    adjointDoubleLayer_def]
  congr 1
  ext y
  rw [doubleLayerKernel_def, doubleLayerKernel_def, ← neg_sub x y, divergenceKernel_neg,
    inner_sub_left, inner_neg_right]
  ring

/-- **The jump relation of the normal derivative of the single-layer potential of a bounded
density.** Let `Ω` be a bounded `C²` domain in the plane or in space and let `φ` be essentially
bounded on its boundary. At a boundary point `x` at which `φ` is continuous along the boundary, the
normal derivative `⟪ν x, ∇ S φ⟫` of the single-layer potential has the limit `K' φ x + φ x / 2`
along the inner normal and `K' φ x - φ x / 2` along the outer normal, where `K'` is the adjoint
double-layer operator. -/
theorem tendsto_normalDerivative_singleLayerPotential_of_memLp_top (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    (hφ : MemLp φ ∞ (boundaryMeasure Ω)) (hx : x ∈ frontier Ω)
    (hφx : ContinuousWithinAt φ (frontier Ω) x) :
    Tendsto (fun h : ℝ ↦ ⟪Ω.outerUnitNormal x, gradient
          (singleLayerPotential (boundaryMeasure Ω) φ) (x - h • Ω.outerUnitNormal x)⟫) (𝓝[>] 0)
        (𝓝 (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x + φ x / 2)) ∧
      Tendsto (fun h : ℝ ↦ ⟪Ω.outerUnitNormal x, gradient
          (singleLayerPotential (boundaryMeasure Ω) φ) (x + h • Ω.outerUnitNormal x)⟫) (𝓝[>] 0)
        (𝓝 (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x - φ x / 2)) := by
  have hc : IsCompact (frontier Ω) := hb.isCompact_frontier
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hc
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨hWint, hW⟩ := hΩ.tendsto_integral_inner_sub_outerUnitNormal hc (by omega) hφ hx
  have hWint0 := hWint.self_of_nhds
  simp only [zero_smul, add_zero] at hWint0
  set n := Ω.outerUnitNormal x
  set W : ℝ → ℝ := fun t ↦ ∫ y, ⟪Ω.outerUnitNormal y - n,
    divergenceKernel volume (x + t • n - y)⟫ * φ y ∂boundaryMeasure Ω
  -- At the boundary point, `W 0 = D φ x + K' φ x`.
  have hK' := hΩ.adjointDoubleLayer_eq_integral_inner_sub_sub_doubleLayerPotential hc hφ hWint0
  -- Off the boundary, on the normal, the normal derivative is `W t - D φ (x + t n)`.
  have hgrad (t : ℝ) (ht : x + t • n ∉ frontier Ω) :
      ⟪n, gradient (singleLayerPotential (boundaryMeasure Ω) φ) (x + t • n)⟫ =
        W t - doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ (x + t • n) :=
    hΩ.inner_gradient_singleLayerPotential_eq hc hdim hφ ht n
  have hn := hΩ.isOuterUnitNormalAt_outerUnitNormal hx
  obtain ⟨hDin, hDout⟩ := hΩ.tendsto_doubleLayerPotential_of_memLp_top hb hφ hx hφx
  constructor
  · -- From inside, along `x - h n = x + (-h) n ∈ Ω`.
    have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝 0) :=
      (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
    have hpath : Tendsto (fun h : ℝ ↦ x - h • n) (𝓝[>] 0) (𝓝[Ω] x) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun h : ℝ ↦ x - h • n).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds, hn.eventually_sub_smul_mem⟩
    refine ((hW.comp hneg).sub (hDin.comp hpath)).congr' ?_
      |>.trans_eq (by rw [hK']; congr 1; ring)
    filter_upwards [hn.eventually_sub_smul_mem] with h hΩh
    have hfr : x + (-h) • n ∉ frontier Ω := by
      rw [neg_smul, ← sub_eq_add_neg]
      exact fun hf ↦ (hΩ.isOpen.frontier_eq ▸ hf).2 hΩh
    have h' := hgrad _ hfr
    rw [neg_smul, ← sub_eq_add_neg] at h'
    exact h'.symm
  · -- From outside, along `x + h n ∉ closure Ω`.
    have hpath : Tendsto (fun h : ℝ ↦ x + h • n) (𝓝[>] 0) (𝓝[(closure Ω)ᶜ] x) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun h : ℝ ↦ x + h • n).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds, hn.eventually_add_smul_notMem_closure⟩
    refine ((hW.mono_left nhdsWithin_le_nhds).sub (hDout.comp hpath)).congr' ?_
      |>.trans_eq (by rw [hK']; congr 1; ring)
    filter_upwards [hn.eventually_add_smul_notMem_closure] with h hΩh
    rw [Function.comp_apply, hgrad h fun hf ↦ hΩh (frontier_subset_closure hf)]

/-- **The jump relation of the normal derivative of the single-layer potential** (Kress,
Theorem 6.19). Let `Ω` be a bounded `C²` domain in the plane or in space and let `φ` be continuous
on its boundary. At a boundary point `x`, the normal derivative `⟪ν x, ∇ S φ⟫` of the single-layer
potential has the limit `K' φ x + φ x / 2` along the inner normal and `K' φ x - φ x / 2` along the
outer normal, where `K'` is the adjoint double-layer operator. -/
theorem tendsto_normalDerivative_singleLayerPotential (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    (hφ : ContinuousOn φ (frontier Ω)) (hx : x ∈ frontier Ω) :
    Tendsto (fun h : ℝ ↦ ⟪Ω.outerUnitNormal x, gradient
          (singleLayerPotential (boundaryMeasure Ω) φ) (x - h • Ω.outerUnitNormal x)⟫) (𝓝[>] 0)
        (𝓝 (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x + φ x / 2)) ∧
      Tendsto (fun h : ℝ ↦ ⟪Ω.outerUnitNormal x, gradient
          (singleLayerPotential (boundaryMeasure Ω) φ) (x + h • Ω.outerUnitNormal x)⟫) (𝓝[>] 0)
        (𝓝 (adjointDoubleLayer (boundaryMeasure Ω) Ω.outerUnitNormal φ x - φ x / 2)) := by
  refine hΩ.tendsto_normalDerivative_singleLayerPotential_of_memLp_top hb hdim ?_ hx (hφ x hx)
  rw [boundaryMeasure_def]
  exact hφ.memLp_top_restrict_of_subset_isCompact hb.isCompact_frontier
    isClosed_frontier.measurableSet subset_rfl

end Set.IsC2Domain
