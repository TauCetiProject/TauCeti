/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.PDE.C2Domain.GreenIdentity
import TauCeti.Analysis.PDE.FundamentalSolution.InnerProductSpace.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Green's representation of a harmonic function by layer potentials

Let `Ω ⊆ ℝ × E` be a bounded `C²` domain in the plane or in space (`dim E = 1` or `2`), with surface
measure `σ` and outer unit normal `ν`. Let `u` be harmonic in `Ω` and continuous on its closure,
and suppose that its normal derivative exists on the boundary as a uniform limit along the normals:
`⟪ν y, ∇u(y - h ν y)⟫ → g y` as `h → 0⁺`, uniformly for `y ∈ ∂Ω`. Then `u` is the difference of the
single-layer potential of its normal derivative and the double-layer potential of its boundary
values,

`u x = ∫ Φ(x - y) g y dσ(y) - ∫ ∂Φ(x - y)/∂ν(y) u y dσ(y)` for `x ∈ Ω`,

and this difference vanishes for `x ∉ closure Ω`. Here `Φ` is the fundamental solution
`TauCeti.laplaceFundamentalSolution`. So the values and the normal derivative on the boundary
determine a harmonic function. The normal derivative is only assumed to exist as a uniform limit, so
that the representation applies to single-layer potentials of continuous densities: these have
normal derivatives in this sense, although their gradients need not extend continuously to the
boundary.

The proof applies Green's second identity up to the boundary
(`Set.IsC2Domain.integral_mul_sub_mul_inner_gradient`) to `u` and a function `ψ` that agrees with
`Φ(· - x)` near the boundary: the boundary integral is then the difference of the two potentials.

* For `x ∉ closure Ω`, `ψ = Φ(· - x)` is harmonic near the closure of `Ω`, so the volume integral
  `-∫_Ω u Δψ` vanishes.
* For `x ∈ Ω`, let `ψ = (1 - η) Φ(· - x)` with a cut-off function `η` equal to `1` near `x`, and let
  `χ` be a cut-off function with support in `Ω` and equal to `1` near the support of `η`. Since `Δψ`
  vanishes off the support of `η`, `∫_Ω u Δψ = ∫_Ω χ u Δψ = ∫_Ω ψ Δ(χ u)`. As `Δ(χ u)` vanishes on
  the support of `η`, this is `∫ Φ(y - x) Δ(χ u)(y) dy = -u x`, by `-ΔΦ = δ`.

The cut-off functions replace the usual removal of a small ball about `x`.

## Main results

* `Set.IsC2Domain.eq_singleLayerPotential_sub_doubleLayerPotential`: **Green's representation** in
  the domain.
* `Set.IsC2Domain.singleLayerPotential_sub_doubleLayerPotential_eq_zero`: the same combination of
  layer potentials vanishes outside the closure of the domain.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Chapter 6 (for functions that are
  continuously differentiable up to the boundary).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology TauCeti
open scoped Gradient Laplacian RealInnerProductSpace

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))} {g u : WithLp 2 (ℝ × E) → ℝ}
  {x : WithLp 2 (ℝ × E)}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The ambient space of a boundary of dimension one or two is the plane or space. -/
private theorem finrank_ambient (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2) :
    finrank ℝ (WithLp 2 (ℝ × E)) = 2 ∨ finrank ℝ (WithLp 2 (ℝ × E)) = 3 := by
  rw [WithLp.finrank_prod, finrank_self]
  omega

/-- The boundary integral of Green's second identity for a function `ψ` that agrees with the
fundamental solution with pole `x ∉ ∂Ω` near the boundary is the difference of the layer
potentials. -/
private theorem singleLayerPotential_sub_doubleLayerPotential_eq_integral (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    (hu : HarmonicOnNhd u Ω) (huc : ContinuousOn u (closure Ω))
    (hg : TendstoUniformlyOn (fun (h : ℝ) y ↦ ⟪Ω.outerUnitNormal y,
      ∇ u (y - h • Ω.outerUnitNormal y)⟫) g (𝓝[>] 0) (frontier Ω)) (hx : x ∉ frontier Ω)
    {ψ : WithLp 2 (ℝ × E) → ℝ}
    (hψ : ∀ y ∈ frontier Ω, ψ =ᶠ[𝓝 y] fun y ↦ laplaceFundamentalSolution _ (y - x)) :
    singleLayerPotential (boundaryMeasure Ω) g x -
        doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal u x =
      ∫ y, (g y * ψ y - u y * ⟪Ω.outerUnitNormal y, ∇ ψ y⟫) ∂boundaryMeasure Ω := by
  have hgc := hΩ.continuousOn_of_tendstoUniformlyOn_inner_gradient
    (fun x hx ↦ ((hu x hx).1.gradient_right (m := 1) le_rfl).continuousAt.continuousWithinAt) hg
  have hF := finrank_ambient hdim
  have hcf : IsCompact (frontier Ω) := hb.isCompact_frontier
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hcf
  have hσ := boundaryMeasure_compl_frontier Ω
  have hne (y) (hy : y ∈ frontier Ω) : y ≠ x := fun h ↦ hx (h ▸ hy)
  have hΦ : ContinuousOn (fun y ↦ laplaceFundamentalSolution _ (x - y)) (frontier Ω) :=
    fun y hy ↦ by
      simp only [laplaceFundamentalSolution_sub_comm x]
      exact (harmonicOnNhd_laplaceFundamentalSolution_sub hF x y (hne y hy)).1.continuousAt
        |>.continuousWithinAt
  have hk : ContinuousOn (doubleLayerKernel Ω.outerUnitNormal x) (frontier Ω) :=
    hΩ.continuousOn_outerUnitNormal.uncurry_doubleLayerKernel.comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨(hne y hy).symm, hy⟩
  have hS : Integrable (fun y ↦ laplaceFundamentalSolution _ (x - y) * g y) (boundaryMeasure Ω) :=
    integrable_of_continuousOn_of_measure_compl_eq_zero hcf hσ (hΦ.mul hgc)
  have hD : Integrable (fun y ↦ doubleLayerKernel Ω.outerUnitNormal x y * u y)
      (boundaryMeasure Ω) :=
    integrable_of_continuousOn_of_measure_compl_eq_zero hcf hσ
      (hk.mul (huc.mono frontier_subset_closure))
  rw [singleLayerPotential_def, doubleLayerPotential_def, ← integral_sub hS hD]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hσ] with y hy
  replace hy := not_not.1 hy
  simp only [inner_gradient_right, conj_trivial]
  rw [doubleLayerKernel_eq_fderiv hF _ (hne y hy).symm, (hψ y hy).fderiv_eq,
    (hψ y hy).eq_of_nhds]
  simp only [laplaceFundamentalSolution_sub_comm x]
  ring

/-- **Green's representation outside the domain.** Let `u` be harmonic in the bounded `C²` domain
`Ω`, in the plane or in space, and continuous on its closure, with normal derivatives
`⟪ν y, ∇u(y - h ν y)⟫` that converge, as `h → 0⁺`, to `g y` uniformly for `y ∈ ∂Ω`. Then the
single-layer potential of `g` and the double-layer potential of `u` agree off the closure of `Ω`. -/
theorem singleLayerPotential_sub_doubleLayerPotential_eq_zero (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    (hu : HarmonicOnNhd u Ω) (huc : ContinuousOn u (closure Ω))
    (hg : TendstoUniformlyOn (fun (h : ℝ) y ↦ ⟪Ω.outerUnitNormal y,
      ∇ u (y - h • Ω.outerUnitNormal y)⟫) g (𝓝[>] 0) (frontier Ω)) (hx : x ∉ closure Ω) :
    singleLayerPotential (boundaryMeasure Ω) g x -
      doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal u x = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΦ (y) (hy : y ∈ closure Ω) :=
    harmonicOnNhd_laplaceFundamentalSolution_sub (finrank_ambient hdim) x y fun h ↦ hx (h ▸ hy)
  rw [hΩ.singleLayerPotential_sub_doubleLayerPotential_eq_integral hb hdim hu huc hg
      (fun h ↦ hx (frontier_subset_closure h)) fun _ _ ↦ .rfl,
    hΩ.integral_mul_sub_mul_inner_gradient hb hu huc hg fun y hy ↦ (hΦ y hy).1, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  rw [(hΦ y (subset_closure hy)).2.eq_of_nhds, Pi.zero_apply, mul_zero]

/-- **The Laplacian is symmetric** on a `C²` function `f` with compact support in `Ω` and a `C²`
function `ψ`: Green's second identity has no boundary terms. -/
private theorem setIntegral_mul_laplacian_comm [Nontrivial E] (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) {f ψ : WithLp 2 (ℝ × E) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ω) (hψ : ContDiff ℝ 2 ψ) :
    ∫ y in Ω, f y * Δ ψ y = ∫ y in Ω, ψ y * Δ f y := by
  have hgreen := hΩ.setIntegral_mul_laplacian_sub_mul_laplacian hb (f := f) (g := ψ)
    (fun y _ ↦ hf.contDiffAt) fun y _ ↦ hψ.contDiffAt
  have hbdry : ∫ y, (f y * ⟪Ω.outerUnitNormal y, ∇ ψ y⟫ - ψ y * ⟪Ω.outerUnitNormal y, ∇ f y⟫)
      ∂boundaryMeasure Ω = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)] with y hy
    have hyf : y ∉ tsupport f := fun h ↦ (hΩ.isOpen.frontier_eq ▸ not_not.1 hy).2 (hfs h)
    simp [image_eq_zero_of_notMem_tsupport hyf, gradient_of_notMem_tsupport hyf]
  have hi₁ : Integrable fun y ↦ f y * Δ ψ y :=
    (hf.continuous.mul hψ.continuous_laplacian).integrable_of_hasCompactSupport hfc.mul_right
  have hi₂ : Integrable fun y ↦ ψ y * Δ f y :=
    (hψ.continuous.mul hf.continuous_laplacian).integrable_of_hasCompactSupport
      hfc.laplacian.mul_left
  rwa [integral_sub hi₁.integrableOn hi₂.integrableOn, hbdry, sub_eq_zero] at hgreen

/-- Let `χ` be a cut-off function with support in `Ω`, equal to `1` near `x`, and let `ψ` be a `C²`
function such that near every point `χ = 1` or `ψ` is the fundamental solution with pole `x`. Then
`∫_Ω u Δψ = -u x` for `u` harmonic in `Ω`. -/
private theorem setIntegral_mul_laplacian_eq_neg [Nontrivial E] (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    (hu : HarmonicOnNhd u Ω) {χ ψ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ω) (hψ : ContDiff ℝ 2 ψ)
    (hχx : χ =ᶠ[𝓝 x] 1)
    (h : ∀ y, χ =ᶠ[𝓝 y] 1 ∨ (y ≠ x ∧ ψ =ᶠ[𝓝 y] fun y ↦ laplaceFundamentalSolution _ (y - x))) :
    ∫ y in Ω, u y * Δ ψ y = -u x := by
  have hF := finrank_ambient hdim
  -- The cut-off function `f = χ u` is `C²` on the whole space.
  set f : WithLp 2 (ℝ × E) → ℝ := fun y ↦ χ y * u y
  have hfs : tsupport f ⊆ tsupport χ := tsupport_mul_subset_left
  have hf : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hu y (hχs hy)).1
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      simp [f, image_eq_zero_of_notMem_tsupport hz]
  have hfc : HasCompactSupport f := hχc.mul_right
  have hf1 {y} (hy : χ =ᶠ[𝓝 y] 1) : f =ᶠ[𝓝 y] u := hy.mono fun z hz ↦ by simp [f, hz]
  -- Where `χ = 1`, the function `f = u` is harmonic; elsewhere `ψ` is the fundamental solution.
  have hint : ∫ y in Ω, ψ y * Δ f y = -u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [laplacian_of_notMem_tsupport fun h ↦ hy (hχs (hfs h)), mul_zero],
      ← (hf1 hχx).eq_of_nhds,
      ← integral_laplacian_mul_laplaceFundamentalSolution_sub hF hf hfc x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rcases h y with hy | ⟨-, hy⟩
    · by_cases hyΩ : y ∈ Ω
      · simp [(laplacian_congr_nhds (hf1 hy)).eq_of_nhds, (hu y hyΩ).2.eq_of_nhds]
      · simp [laplacian_of_notMem_tsupport fun h ↦ hyΩ (hχs (hfs h))]
    · rw [hy.eq_of_nhds, mul_comm]
  rw [← hint, ← hΩ.setIntegral_mul_laplacian_comm hb hf hfc (hfs.trans hχs) hψ]
  refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun y _ ↦ ?_
  rcases h y with hy | ⟨hyx, hy⟩
  · simp [(hf1 hy).eq_of_nhds]
  · have h0 : Δ ψ y = 0 := by
      rw [(laplacian_congr_nhds hy).eq_of_nhds]
      exact (harmonicOnNhd_laplaceFundamentalSolution_sub hF x y hyx).2.eq_of_nhds
    simp [h0]

/-- **Green's representation** (Kress, Chapter 6). Let `u` be harmonic in the bounded `C²` domain
`Ω`, in the plane or in space, and continuous on its closure, with normal derivatives
`⟪ν y, ∇u(y - h ν y)⟫` that converge, as `h → 0⁺`, to `g y` uniformly for `y ∈ ∂Ω`. Then in `Ω` the
function `u` is the single-layer potential of `g` minus the double-layer potential of `u`. -/
theorem eq_singleLayerPotential_sub_doubleLayerPotential (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2)
    (hu : HarmonicOnNhd u Ω) (huc : ContinuousOn u (closure Ω))
    (hg : TendstoUniformlyOn (fun (h : ℝ) y ↦ ⟪Ω.outerUnitNormal y,
      ∇ u (y - h • Ω.outerUnitNormal y)⟫) g (𝓝[>] 0) (frontier Ω)) (hx : x ∈ Ω) :
    u x = singleLayerPotential (boundaryMeasure Ω) g x -
      doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal u x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hF := finrank_ambient hdim
  -- `χ = 1` near the support of `η`, and `η = 1` near `x`.
  obtain ⟨χ, hχ, -, hχ1, hχc, hχs⟩ :=
    isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one hΩ.isOpen
      (singleton_subset_iff.2 hx)
  obtain ⟨V, hVχ, hV, hxV⟩ := _root_.mem_nhds_iff.1 (hχ1 x rfl)
  obtain ⟨η, hη, -, hη1, -, hηs⟩ :=
    isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one hV (singleton_subset_iff.2 hxV)
  set ψ : WithLp 2 (ℝ × E) → ℝ := fun y ↦ (1 - η y) * laplaceFundamentalSolution _ (y - x)
  have hΦ (y) (hy : y ≠ x) := (harmonicOnNhd_laplaceFundamentalSolution_sub hF x y hy).1
  have hψ : ContDiff ℝ 2 ψ := contDiff_iff_contDiffAt.2 fun y ↦ by
    rcases eq_or_ne y x with rfl | hy
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hη1 y rfl] with z hz
      simp [ψ, hz]
    · exact ((contDiff_const.sub hη).contDiffAt.of_le (by simp)).mul (hΦ y hy)
  have hoff (y) (hy : y ∉ tsupport η) : ψ =ᶠ[𝓝 y] fun y ↦ laplaceFundamentalSolution _ (y - x) := by
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy] with z hz
    simp [ψ, image_eq_zero_of_notMem_tsupport hz]
  have hxη : x ∈ tsupport η := subset_tsupport η (by simp [(hη1 x rfl).self_of_nhds])
  have hVΩ : V ⊆ Ω := fun y hy ↦ hχs (subset_tsupport χ (ne_of_eq_of_ne (hVχ hy) one_ne_zero))
  rw [hΩ.singleLayerPotential_sub_doubleLayerPotential_eq_integral hb hdim hu huc hg
      (fun h ↦ (hΩ.isOpen.frontier_eq ▸ h).2 hx)
      fun y hy ↦ hoff y fun h ↦ (hΩ.isOpen.frontier_eq ▸ hy).2 (hVΩ (hηs h)),
    hΩ.integral_mul_sub_mul_inner_gradient hb hu huc hg fun y _ ↦ hψ.contDiffAt,
    hΩ.setIntegral_mul_laplacian_eq_neg hb hdim hu (hχ.of_le (by simp)) hχc hχs hψ (hχ1 x rfl)
      fun y ↦ ?_, neg_neg]
  by_cases hy : y ∈ tsupport η
  · exact .inl (Filter.mem_of_superset (hV.mem_nhds (hηs hy)) hVχ)
  · exact .inr ⟨fun h ↦ hy (h ▸ hxη), hoff y hy⟩

end Set.IsC2Domain
