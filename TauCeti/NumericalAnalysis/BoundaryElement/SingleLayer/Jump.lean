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
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.Integrable
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.Jump
import TauCeti.NumericalAnalysis.BoundaryElement.NormalDerivative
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

The proof follows Kress. The sum of the normal derivative and of the double-layer potential `D φ`
has no jump (`Set.IsC2Domain.tendsto_inner_gradient_singleLayerPotential_iff`), because its kernel
`⟪ν y - ν x, G(z - y)⟫`, `G = TauCeti.divergenceKernel volume = -∇Φ`, is weakly singular uniformly
for `z` on the normal through `x`. The jump relation of the double-layer potential
(`Set.IsC2Domain.tendsto_doubleLayerPotential_of_memLp_top`) then gives the limits of the normal
derivative.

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

open Filter MeasureTheory Module Set TauCeti
open scoped ENNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

namespace Set.IsC2Domain

variable {φ : WithLp 2 (ℝ × E) → ℝ} {x : WithLp 2 (ℝ × E)}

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
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn := hΩ.isOuterUnitNormalAt_outerUnitNormal hx
  obtain ⟨hDin, hDout⟩ := hΩ.tendsto_doubleLayerPotential_of_memLp_top hb hφ hx hφx
  constructor
  · -- From inside, along `x - h ν x = x + (-h) ν x ∈ Ω`.
    have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝[≠] 0) :=
      (neg_zero (G := ℝ) ▸ tendsto_neg_nhdsGT).mono_right (nhdsLT_le_nhdsNE 0)
    have hpath : Tendsto (fun h : ℝ ↦ x - h • Ω.outerUnitNormal x) (𝓝[>] 0) (𝓝[Ω] x) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left
        nhdsWithin_le_nhds, hn.eventually_sub_smul_mem⟩
    have h := (hΩ.tendsto_inner_gradient_singleLayerPotential_iff hc hdim hφ hneg
      (c := φ x / 2) (x := x)).2 (tendsto_map'_iff.2 (by
        simpa only [Function.comp_def, neg_smul, ← sub_eq_add_neg] using hDin.comp hpath))
    simpa only [Function.comp_def, neg_smul, ← sub_eq_add_neg] using tendsto_map'_iff.1 h
  · -- From outside, along `x + h ν x ∉ closure Ω`.
    have hpath : Tendsto (fun h : ℝ ↦ x + h • Ω.outerUnitNormal x) (𝓝[>] 0) (𝓝[(closure Ω)ᶜ] x) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left
        nhdsWithin_le_nhds, hn.eventually_add_smul_notMem_closure⟩
    rw [sub_eq_add_neg]
    refine (hΩ.tendsto_inner_gradient_singleLayerPotential_iff hc hdim hφ (nhdsGT_le_nhdsNE 0)).2 ?_
    rw [sub_neg_eq_add]
    exact hDout.comp hpath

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
