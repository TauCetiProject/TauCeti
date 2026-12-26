/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.ContinuousNormal
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.EssentialBoundary
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The reduced boundary and outer normal of a domain with `C¹` boundary

Let `F` be a finite-dimensional real inner product space of dimension `n ≥ 2`. A set `s` is near a
point `x` of its frontier the region above a `C¹` graph when, for an affine isometry
`e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` and a function `γ : E → ℝ` of class `C¹` near `(e x).snd`,

`z ∈ s ↔ γ (e z).snd < (e z).fst` for every `z` near `x`.

If `s` has locally finite perimeter in an open set `U ∋ x`, then `x` lies in the reduced boundary
of `s` in `U`, and the outer normal there is the classical unit normal of the graph pointing out of
`s`,

`ν_s(x) = e⁻¹ ((-1, ∇γ(y)) / √(1 + ‖∇γ(y)‖²))`, where `y = (e x).snd`,

with `e⁻¹` acting through the linear part of `e`
(`TauCeti.mem_reducedBoundary_and_outerNormal_eq_of_contDiffAt`). So for a set with `C¹`
boundary the reduced boundary is not merely of full `Hⁿ⁻¹`-measure in the frontier, as for
Lipschitz domains (`Set.IsLipschitzDomain.frontier_inter_ae_eq_reducedBoundary`), but is the whole
frontier.

Consequently, for an open set `Ω` described at every frontier point by a `C¹` graph in rigid
coordinates, in the form used by `TauCeti.isLipschitzDomain_of_contDiffAt`, the reduced boundary
of `Ω` in every open set `U` is `frontier Ω ∩ U`
(`TauCeti.reducedBoundary_eq_frontier_inter_of_contDiffAt`), and the outer normal is continuous on
`frontier Ω ∩ U` (`TauCeti.continuousOn_outerNormal_of_contDiffAt`). Such a set is a Lipschitz
domain, so it has locally finite perimeter.

The classical normal is a field continuous at `x`, by continuity of the gradient of `γ`. At every
reduced-boundary point near `x` it is the outer normal, since the blow-ups of `s` there converge to
the half-space above the tangent hyperplane (`TauCeti.outerNormal_eq_of_hasGradientAt`). The graph
point `x` is an essential boundary point of `s`
(`TauCeti.mem_essentialBoundary_of_eventually_mem_iff`), so the criterion
`TauCeti.mem_reducedBoundary_and_outerNormal_eq_of_continuousAt` applies.

## Main results

* `TauCeti.mem_reducedBoundary_and_outerNormal_eq_of_contDiffAt`: a frontier point near which a
  set of locally finite perimeter is the region above a `C¹` graph is in the reduced boundary,
  with the classical outer normal.
* `TauCeti.eventually_mem_reducedBoundary_and_outerNormal_eq`: the same for all frontier points of
  a Lipschitz domain near a given point of a `C¹` boundary chart.
* `TauCeti.reducedBoundary_eq_frontier_inter_of_contDiffAt`: the reduced boundary of a domain
  with `C¹` boundary is its frontier.
* `TauCeti.continuousOn_outerNormal_of_contDiffAt`: the outer normal of a domain with `C¹`
  boundary is continuous on its frontier.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proc. Centre Math. Anal. 3, 1983, §14 (sets
  whose boundary is a `C¹` hypersurface, with the inner normal).
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Chapter 15.
* G. Anzellotti, M. Giaquinta, *BV functions and traces*, Rend. Sem. Mat. Univ. Padova **60**
  (1978), Proposition 3.
-/

public section

open MeasureTheory Metric Module Set Filter TopologicalSpace
open scoped ENNReal Topology Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {x : F}

/-- The classical unit normal of the graph of `γ`, read at the graph point over `(e z).snd`, is
continuous at `x` when `γ` is `C¹` near `(e x).snd`. -/
private theorem continuousAt_graphNormal (hγ : ContDiffAt ℝ 1 γ (e x).snd) :
    ContinuousAt (fun z => e.linearIsometryEquiv.symm
      ((√(1 + ‖∇ γ (e z).snd‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), ∇ γ (e z).snd))) x := by
  have hsnd : Continuous fun z => (e z).snd := (WithLp.continuous_snd _ _ _).comp e.continuous
  have hg0 : ContinuousAt (∇ γ) (e x).snd := (hγ.gradient_right (m := 0) (by simp)).continuousAt
  have hg : ContinuousAt (fun z => ∇ γ (e z).snd) x := hg0.comp_of_eq hsnd.continuousAt rfl
  have hc : ContinuousAt (fun z => (√(1 + ‖∇ γ (e z).snd‖ ^ 2))⁻¹) x :=
    (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (hg.norm.pow 2))).inv₀
      (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + ‖∇ γ (e x).snd‖ ^ 2)).ne'
  exact e.linearIsometryEquiv.symm.continuous.continuousAt.comp
    (hc.smul ((WithLp.prod_continuous_toLp 2 ℝ E).continuousAt.comp (continuousAt_const.prodMk hg)))

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
  [μ.IsAddHaarMeasure]

/-- **A `C¹` boundary point is a reduced-boundary point with the classical normal.** Let `F` have
dimension `n ≥ 2`, let `μ` be an additive Haar measure, and let `s` have locally finite perimeter
in an open set `U`. Let `x ∈ U` be a frontier point of `s` near which `s` is the strict epigraph
`{z | γ (e z).snd < (e z).fst}`, for an affine isometry `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` and a
function `γ` of class `C¹` near `y = (e x).snd`. Then `x` lies in the reduced boundary of `s` in
`U`, and the outer normal there is the unit normal of the graph pointing out of `s`,

`ν_s(x) = e⁻¹ ((-1, ∇γ(y)) / √(1 + ‖∇γ(y)‖²))`,

where `e⁻¹` acts through the linear part of `e`. -/
theorem mem_reducedBoundary_and_outerNormal_eq_of_contDiffAt (hn : 2 ≤ finrank ℝ F)
    {U : Opens F} {s : Set F} (hsU : LocallyIntegrableOn (s.indicator (1 : F → ℝ)) U μ)
    (hfin : ∀ K, IsCompact K → K ⊆ U →
      ∃ V : Opens F, K ⊆ (V : Set F) ∧ totalVariationOn μ V (s.indicator 1) ≠ ∞)
    (hxU : x ∈ U) (hx : x ∈ frontier s) (hγ : ContDiffAt ℝ 1 γ (e x).snd)
    (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ γ (e z).snd < (e z).fst) :
    x ∈ reducedBoundary μ U s ∧ outerNormal μ U s x =
      e.linearIsometryEquiv.symm
        ((√(1 + ‖∇ γ (e x).snd‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), ∇ γ (e x).snd)) := by
  -- `γ` is differentiable at the base point of every point near `x`.
  have hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ γ (e z).snd :=
    ((WithLp.continuous_snd _ _ _).comp e.continuous).continuousAt.tendsto.eventually
      ((hγ.eventually (by simp)).mono fun _ hy => hy.differentiableAt one_ne_zero)
  -- At reduced-boundary points near `x`, the outer normal is the classical normal.
  obtain ⟨W, hW, hWN⟩ := (hs.eventually_nhds.and hd).exists_mem
  exact mem_reducedBoundary_and_outerNormal_eq_of_continuousAt hsU hfin hxU
    (mem_essentialBoundary_of_eventually_mem_iff (hγ.differentiableAt one_ne_zero).hasFDerivAt
      (fst_eq_of_mem_frontier_of_eventually_mem_iff hγ.continuousAt hs hx) hs)
    (continuousAt_graphNormal hγ) ⟨W, hW, ae_mem_reducedBoundary.mono fun y hyR hyW =>
      outerNormal_eq_of_hasGradientAt hn hyR (hWN y hyW).2.hasGradientAt (hWN y hyW).1⟩

section Domain

variable {Ω : Set F}

/-- **The outer normal in a `C¹` boundary chart.** Let `Ω` be a Lipschitz domain which, inside a
cylinder `normalCylinder a b` in the rigid coordinates `e`, is the region above the graph of `φ`.
Near a point `x` of the chart such that `φ` is `C¹` near `(e x).snd`, every frontier point `y ∈ U`
is in the reduced boundary of `Ω` in `U`, with the classical normal of the graph over `(e y).snd`
as outer normal. -/
theorem eventually_mem_reducedBoundary_and_outerNormal_eq (hn : 2 ≤ finrank ℝ F)
    (hΩ : Ω.IsLipschitzDomain E) (U : Opens F) {φ : E → ℝ} {a b : ℝ}
    (hxC : e x ∈ normalCylinder a b) (hφ : ContDiffAt ℝ 1 φ (e x).snd)
    (hgraph : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst)) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → y ∈ U → y ∈ reducedBoundary μ U Ω ∧
      outerNormal μ U Ω y = e.linearIsometryEquiv.symm
        ((√(1 + ‖∇ φ (e y).snd‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), ∇ φ (e y).snd)) := by
  have hs := eventually_mem_iff_lt_fst_of_symm_mem_iff hgraph hxC
  have hφ' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 φ (e y).snd :=
    ((WithLp.continuous_snd _ _ _).comp e.continuous).continuousAt.tendsto.eventually
      (hφ.eventually (by simp))
  -- The perimeter lemmas for Lipschitz domains are stated for a finite-dimensional tangent space
  -- with its Borel structure; `E` embeds in `F`, and the perimeter does not depend on that choice.
  have := e.linearIsometryEquiv.finiteDimensional_snd
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  filter_upwards [hs.eventually_nhds, hφ'] with y hy hyφ hyΩ hyU
  exact mem_reducedBoundary_and_outerNormal_eq_of_contDiffAt hn
    (locallyIntegrableOn_indicator_const hΩ.isOpen.measurableSet.nullMeasurableSet 1)
    (fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK) hyU hyΩ hyφ hy

omit [CompleteSpace E] in
/-- **The reduced boundary of a domain with `C¹` boundary is its frontier.** Let `F` have
dimension `n ≥ 2`, let `μ` be an additive Haar measure, and let `Ω` be described near every
frontier point `x` by a `C¹` graph in rigid coordinates: an affine isometry `e` with `e x = 0` and
a function `φ` with `φ 0 = 0`, `C¹` near `0`, such that `Ω` is the region above the graph of `φ` in
a cylinder `normalCylinder a b`. Then the reduced boundary of `Ω` in every open set `U` is
`frontier Ω ∩ U`. -/
theorem reducedBoundary_eq_frontier_inter_of_contDiffAt (hn : 2 ≤ finrank ℝ F)
    (h : ∀ x ∈ frontier Ω,
      ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ 1 φ 0 ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst))
    (U : Opens F) :
    reducedBoundary μ U Ω = frontier Ω ∩ U := by
  refine subset_antisymm (fun x hx => ⟨reducedBoundary_subset_frontier hx,
    reducedBoundary_subset hx⟩) fun x ⟨hxf, hxU⟩ => ?_
  obtain ⟨e, φ, a, b, hex, ha, hb, -, hφ, hgraph⟩ := h x hxf
  -- The tangent space `E` embeds in `F`, so it is finite-dimensional, hence complete.
  have := e.linearIsometryEquiv.finiteDimensional_snd
  exact ((eventually_mem_reducedBoundary_and_outerNormal_eq (μ := μ) hn
    (isLipschitzDomain_of_contDiffAt h) U (hex ▸ zero_mem_normalCylinder ha hb)
    (by simpa [hex] using hφ) hgraph).self_of_nhds hxf hxU).1

omit [CompleteSpace E] in
/-- **The outer normal of a domain with `C¹` boundary is continuous.** Let `F` have dimension
`n ≥ 2`, let `μ` be an additive Haar measure, and let `Ω` be described near every frontier point
by a `C¹` graph in rigid coordinates, as in
`TauCeti.reducedBoundary_eq_frontier_inter_of_contDiffAt`. Then the outer normal of `Ω` in an
open set `U` is continuous on `frontier Ω ∩ U`; near each frontier point it is the classical
normal of the graph (`TauCeti.mem_reducedBoundary_and_outerNormal_eq_of_contDiffAt`). -/
theorem continuousOn_outerNormal_of_contDiffAt (hn : 2 ≤ finrank ℝ F)
    (h : ∀ x ∈ frontier Ω,
      ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ 1 φ 0 ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst))
    (U : Opens F) :
    ContinuousOn (outerNormal μ U Ω) (frontier Ω ∩ U) := by
  rintro x ⟨hxf, hxU⟩
  obtain ⟨e, φ, a, b, hex, ha, hb, -, hφ, hgraph⟩ := h x hxf
  have := e.linearIsometryEquiv.finiteDimensional_snd
  have hφx : ContDiffAt ℝ 1 φ (e x).snd := by simpa [hex] using hφ
  have hev := eventually_mem_reducedBoundary_and_outerNormal_eq (μ := μ) hn
    (isLipschitzDomain_of_contDiffAt h) U (hex ▸ zero_mem_normalCylinder ha hb) hφx hgraph
  -- Near `x`, on the frontier, the outer normal is the classical normal, continuous at `x`.
  refine ((continuousAt_graphNormal hφx).continuousWithinAt).congr_of_eventuallyEq ?_
    (hev.self_of_nhds hxf hxU).2
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with y ⟨hyf, hyU⟩ hy
  exact (hy hyf hyU).2

end Domain

end TauCeti
