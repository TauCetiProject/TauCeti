/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
public import TauCeti.Analysis.InnerProductSpace.OuterUnitNormal
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.MeasureTheory.Measure.LocallyNull
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic

/-!
# The outer unit normal of a Lipschitz domain almost everywhere

Let `Ω` be a Lipschitz domain in a finite-dimensional real inner product space `F` of dimension
`n`. Its pointwise outer unit normal `Set.outerUnitNormal Ω` is characterized at each boundary
point by its length, its direction and its orthogonality to the frontier
(`Set.IsOuterUnitNormalAt`). It need not exist everywhere: at a corner of a polygon no unit vector
is orthogonal to the frontier. This file shows that it exists, and is the only outer unit normal,
at `Hⁿ⁻¹`-almost every frontier point (`Set.IsLipschitzDomain.ae_isOuterUnitNormalAt_iff`), and
that there it agrees with the measure-theoretic outer normal `TauCeti.outerNormal` defined through
the perimeter measure (`Set.IsLipschitzDomain.ae_outerUnitNormal_eq_outerNormal`). Surface
integrals against the measure-theoretic normal, such as the boundary term of the divergence
theorem of a Lipschitz domain
(`Set.IsLipschitzDomain.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`), may therefore
be written with the pointwise normal.

In a boundary chart `e`, in which `Ω` is the region above the graph of a Lipschitz function `φ`,
the outer unit normal at the graph point `e⁻¹ (φ y, y)` is
`e⁻¹ ((-1, ∇φ(y)) / √(1 + ‖∇φ(y)‖²))` whenever `φ` is differentiable at `y`
(`TauCeti.isOuterUnitNormalAt_iff_of_symm_mem_iff`). By Rademacher's theorem this is almost every
tangential parameter, and the graph parametrization carries Lebesgue-null sets of parameters to
`Hⁿ⁻¹`-null sets of boundary points
(`Set.IsLipschitzChartWith.ae_restrict_frontier_inter_iff_boundaryParametrization`). The
measure-theoretic normal has the same chart formula at almost every parameter
(`Set.IsLipschitzChart.ae_mem_reducedBoundary_and_outerNormal_eq`). Countably many chart
cylinders cover the frontier, which gives the global statements.

## Main results

* `Set.IsLipschitzDomain.ae_isOuterUnitNormalAt_iff`: at almost every frontier point the outer
  unit normal exists and is unique.
* `Set.IsLipschitzDomain.ae_isOuterUnitNormalAt`: at almost every frontier point
  `Set.outerUnitNormal Ω` is an outer unit normal.
* `Set.IsLipschitzDomain.ae_outerUnitNormal_eq_outerNormal`: the pointwise and the
  measure-theoretic outer normals agree almost everywhere on the frontier.

## References

* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, Theorem 2.7.1, p. 67.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  §3.1 (Rademacher's theorem) and §5.8.
-/

public section

open MeasureTheory Module Set TauCeti TopologicalSpace
open scoped Gradient NNReal Topology

namespace Set.IsLipschitzDomain

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Ω : Set F}

/-- At the graph point `e⁻¹ (φ y, y)` of a boundary chart over a tangential parameter `y` at which
`φ` is differentiable, the outer unit normals of `Ω` are exactly
`e⁻¹ ((-1, ∇φ(y)) / √(1 + ‖∇φ(y)‖²))`. -/
private theorem isOuterUnitNormalAt_boundaryParametrization_iff {L : ℝ≥0}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ} (hc : Ω.IsLipschitzChartWith L e φ a b)
    {y : E} (hy : normalGraphEmbedding φ y ∈ normalCylinder a b) (hφy : DifferentiableAt ℝ φ y)
    (n : F) :
    Ω.IsOuterUnitNormalAt (e.symm (normalGraphEmbedding φ y)) n ↔
      n = e.linearIsometryEquiv.symm
        ((√(1 + ‖∇ φ y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), ∇ φ y)) := by
  obtain ⟨-, -, -, hφ, hgraph⟩ := (Ω.isLipschitzChartWith_iff L e φ a b).1 hc
  have hxF : e.symm (normalGraphEmbedding φ y) ∈ frontier Ω :=
    (hc.toIsLipschitzChart.image_boundaryParametrization.subset
      (mem_image_of_mem (fun y ↦ e.symm (normalGraphEmbedding φ y)) hy)).1
  have hsnd : (e (e.symm (normalGraphEmbedding φ y))).snd = y := by
    simp [normalGraphEmbedding_apply]
  have h := isOuterUnitNormalAt_iff_of_symm_mem_iff (n := n) hφ.continuous hgraph
    (by rwa [e.apply_symm_apply]) hxF (by rwa [hsnd])
  rwa [hsnd] at h

end Chart

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Set F}

/-- A property holds at `Hⁿ⁻¹`-almost every frontier point of a Lipschitz domain `Ω` once, in
every boundary chart over a finite-dimensional inner product space `E'`, it holds at the graph
point `e⁻¹ (φ y, y)` of almost every tangential parameter `y` at which `φ` is differentiable and
whose graph point lies in the chart cylinder. The charts of `Ω` are of this kind for the inner
product, finite dimension and Borel structure that a chart induces on `E`. -/
private theorem ae_restrict_frontier_of_forall_isLipschitzChartWith (hΩ : Ω.IsLipschitzDomain E)
    {P : F → Prop}
    (h : ∀ (E' : Type u) [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
      [MeasurableSpace E'] [BorelSpace E'] {L : ℝ≥0} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E')}
      {φ : E' → ℝ} {a b : ℝ}, Ω.IsLipschitzDomain E' → Ω.IsLipschitzChartWith L e φ a b →
        ∀ᵐ y ∂volume.restrict (normalGraphEmbedding φ ⁻¹' normalCylinder a b),
          DifferentiableAt ℝ φ y → P (e.symm (normalGraphEmbedding φ y))) :
    ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω), P x := by
  refine ae_restrict_of_forall_exists_mem_nhdsWithin fun x hx ↦ ?_
  obtain ⟨L, hL⟩ := isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.1 hΩ x hx
  obtain ⟨e, φ, a, b, hex, hc⟩ := (Ω.isLipschitzDomainAtWith_iff L x).1 hL
  obtain ⟨ha, hb, -, hφ, -⟩ := (Ω.isLipschitzChartWith_iff L e φ a b).1 hc
  -- The chart embeds `E` isometrically in `F`, which gives it an inner product, finite dimension
  -- `n - 1` and a Borel structure, so Rademacher's theorem applies to `φ`.
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry e.linearIsometryEquiv.symmInr
  have _ : FiniteDimensional ℝ E := e.linearIsometryEquiv.finiteDimensional_snd
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hP : ∀ᵐ y ∂volume.restrict (normalGraphEmbedding φ ⁻¹' normalCylinder a b),
      DifferentiableAt ℝ φ y → P (e.symm (normalGraphEmbedding φ y)) := h E hΩ hc
  have hxC : e ⁻¹' normalCylinder a b ∈ 𝓝 x := ((isOpen_normalCylinder a b).preimage
    e.continuous).mem_nhds (by rw [mem_preimage, hex]; exact zero_mem_normalCylinder ha hb)
  refine ⟨_, inter_mem_nhdsWithin _ hxC, ?_⟩
  rw [← e.linearIsometryEquiv.finrank_snd,
    hc.ae_restrict_frontier_inter_iff_boundaryParametrization]
  filter_upwards [hP, ae_restrict_of_ae (hφ.ae_differentiableAt (μ := volume))]
    with y hy hyd using hy hyd

/-- **The outer unit normal of a Lipschitz domain exists and is unique almost everywhere.** For a
Lipschitz domain `Ω` in a finite-dimensional real inner product space of dimension `n`, at
`Hⁿ⁻¹`-almost every frontier point `x` the outer unit normals of `Ω` at `x` are exactly
`Set.outerUnitNormal Ω x`. No boundedness of `Ω` is needed. -/
theorem ae_isOuterUnitNormalAt_iff (hΩ : Ω.IsLipschitzDomain E) :
    ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω),
      ∀ n, Ω.IsOuterUnitNormalAt x n ↔ n = Ω.outerUnitNormal x := by
  refine hΩ.ae_restrict_frontier_of_forall_isLipschitzChartWith fun E' _ _ _ _ _ L e φ a b _ hc ↦ ?_
  filter_upwards [ae_restrict_mem
    hc.toIsLipschitzChart.measurableSet_normalGraphEmbedding_preimage_normalCylinder]
    with y hy hφy n
  rw [isOuterUnitNormalAt_boundaryParametrization_iff hc hy hφy,
    outerUnitNormal_eq_of_iff (isOuterUnitNormalAt_boundaryParametrization_iff hc hy hφy)]

/-- **The outer unit normal of a Lipschitz domain exists almost everywhere** (Sauter–Schwab,
Theorem 2.7.1). For a Lipschitz domain `Ω` in a finite-dimensional real inner product space of
dimension `n`, `Set.outerUnitNormal Ω x` is an outer unit normal of `Ω` at `Hⁿ⁻¹`-almost every
frontier point `x`. -/
theorem ae_isOuterUnitNormalAt (hΩ : Ω.IsLipschitzDomain E) :
    ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω),
      Ω.IsOuterUnitNormalAt x (Ω.outerUnitNormal x) := by
  filter_upwards [hΩ.ae_isOuterUnitNormalAt_iff] with x hx
  exact (hx _).2 rfl

/-- **The pointwise and the measure-theoretic outer normals of a Lipschitz domain agree almost
everywhere.** For a Lipschitz domain `Ω` in a finite-dimensional real inner product space of
dimension `n`, an additive Haar measure `μ` and an open set `U`, the outer unit normal
`Set.outerUnitNormal Ω` equals the outer normal `TauCeti.outerNormal μ U Ω` of `Ω` in `U` at
`Hⁿ⁻¹`-almost every point of `frontier Ω ∩ U`: both are the classical normal of the graph of a
boundary chart. No boundedness of `Ω` is needed. -/
theorem ae_outerUnitNormal_eq_outerNormal (hΩ : Ω.IsLipschitzDomain E) {μ : Measure F}
    [μ.IsAddHaarMeasure] (U : Opens F) :
    ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω ∩ U),
      Ω.outerUnitNormal x = outerNormal μ U Ω x := by
  have h : ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω),
      x ∈ U → Ω.outerUnitNormal x = outerNormal μ U Ω x := by
    refine hΩ.ae_restrict_frontier_of_forall_isLipschitzChartWith
      fun E' _ _ _ _ _ L e φ a b hΩ' hc ↦ ?_
    filter_upwards [ae_restrict_mem
      hc.toIsLipschitzChart.measurableSet_normalGraphEmbedding_preimage_normalCylinder,
      hc.toIsLipschitzChart.ae_mem_reducedBoundary_and_outerNormal_eq (μ := μ) hΩ' U]
      with y hy hν hφy hyU
    rw [(hν hyU).2,
      outerUnitNormal_eq_of_iff (isOuterUnitNormalAt_boundaryParametrization_iff hc hy hφy)]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left h,
    ae_restrict_mem (isClosed_frontier.measurableSet.inter U.isOpen.measurableSet)]
    with x hx hxU using hx hxU.2

end Set.IsLipschitzDomain
