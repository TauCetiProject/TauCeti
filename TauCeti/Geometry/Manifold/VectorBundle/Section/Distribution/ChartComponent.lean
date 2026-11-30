/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.CoordChange
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Change of chart for the components of distributional sections

Let `W → M` be a smooth vector bundle with finite-dimensional model fibre `G`, and `T` a
distributional section of `W` (`TauCeti.BundleDistribution`), a functional on the tests of the
dual-density bundle `W* ⊗ |Λ|`. In a restriction `c` of the preferred chart at `α` and the
preferred frame of the dual-density bundle at `α`, `T` has components `S_v`
(`Bundle.Trivialization.chartComponent`), distributions on the chart target indexed by the
covectors `v : G →L[ℝ] ℝ`.

For a general bundle of tests the components change under a change of chart `κ = c ∘ c'⁻¹` with
the Jacobian `|det Dκ|` (`Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`): a test function
read in `c'` is pushed forward along `κ` as a density. For the dual-density bundle the change of
preferred frame is itself the density transition, which multiplies by the inverse Jacobian
(`TauCeti.coordChangeL_trivializationAt_dualDensity`, from
`TauCeti.DensityBundle.coordChangeL_trivializationAt`):

`G'(x) v = |det D(κ⁻¹)(κ y)| · v ∘ G_W(x)` at `x = c'⁻¹ y`,

where `G_W` is the change of the preferred frames of `W`. The two factors cancel
(`TauCeti.abs_det_fderiv_mul_abs_det_tangentCoordChange`), so the components
of a distributional section transform like functions, with no Jacobian
(`TauCeti.BundleDistribution.restrictCLM_chartComponent_eq_sum`):

`S'_v = ∑ⱼ gⱼ κ^* S_{bⱼ}`, with `gⱼ = bⱼ*(v ∘ G_W(c'⁻¹ ·))`

over the basis `(bⱼ) = Module.finBasis ℝ (G →L[ℝ] ℝ)`. When the frames of `W` at `α` and `α'`
agree over the overlap, for instance for the trivial line bundle, whose distributional sections
are the scalar distributions on `M`, this is `S'_v = κ^* S_v`
(`TauCeti.BundleDistribution.restrictCLM_chartComponent_eq_of_coordChangeL_eq_id`,
`TauCeti.BundleDistribution.restrictCLM_chartComponent_trivial`). This is the transformation law
in Hörmander's description of distributions on a manifold as families of distributions on the
chart images related by pullback along the chart transitions. It is the comparison of chart
readings needed to show that operations on distributions defined chart by chart, such as the
pullback along a smooth map, do not depend on the charts.

## Main results

* `TauCeti.coordChangeL_trivializationAt_dualDensity`: the change of preferred frame of the
  dual-density bundle.
* `TauCeti.BundleDistribution.restrictCLM_chartComponent_eq_sum`: the change of chart for the
  components of a distributional section.
* `TauCeti.BundleDistribution.restrictCLM_chartComponent_eq_of_coordChangeL_eq_id`,
  `TauCeti.BundleDistribution.restrictCLM_chartComponent_trivial`: the components pull back along
  the chart transition when the frames of `W` agree, in particular for scalar distributions.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on a manifold, Definition 6.3.3).
* J. J. Duistermaat, J. A. C. Kolk, *Distributions: Theory and Applications*, Birkhäuser, 2010,
  §§16, 19 (densities and distributional sections).
-/

public section

noncomputable section

open Bundle Set Distribution TopologicalSpace
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti

/-! ### The change of preferred frame of the dual-density bundle -/

section CoordChange

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]

/-- **Change of preferred frame of the dual-density bundle.** Between the preferred frames at `α'`
and at `α` of the dual-density bundle `W →L |Λ|`, a covector `v` of the model fibre changes into
`|det G_T| • (v ∘ G_W)`, where `G_W` is the change of preferred frame of `W` from `α` to `α'`, and
`G_T = tangentCoordChange I α α' x` the tangent coordinate change from the chart at `α` to the
chart at `α'`, whose determinant is the change of preferred frame of the density line. -/
theorem coordChangeL_trivializationAt_dualDensity {α α' x : M}
    (hx : x ∈ (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α').baseSet ∩
      (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet)
    (v : G →L[ℝ] ℝ) :
    (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α').coordChangeL ℝ
        (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α) x v =
      |(tangentCoordChange I α α' x).det| •
        v.comp ((trivializationAt G W α).coordChangeL ℝ (trivializationAt G W α') x :
          G →L[ℝ] G) := by
  rw [hom_trivializationAt_baseSet, hom_trivializationAt_baseSet] at hx
  -- The model covector `v` is read in the frame at `α'` from the map `L`.
  set L : W x →L[ℝ] DensityBundle I M x :=
    ((trivializationAt ℝ (DensityBundle I M) α').symmL ℝ x).comp
      (v.comp ((trivializationAt G W α').continuousLinearMapAt ℝ x))
  have hL : (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α'
      ⟨x, L⟩).2 = v := by
    rw [hom_trivializationAt, Trivialization.continuousLinearMap_apply]
    ext g
    simp [L, Trivialization.continuousLinearMapAt_symmL _ hx.1.2,
      ← Trivialization.coe_continuousLinearEquivAt_eq _ hx.1.1,
      ← Trivialization.symm_continuousLinearEquivAt_eq _ hx.1.1,
      Trivialization.apply_mk_symm _ hx.1.1]
  conv_lhs => rw [← hL]
  rw [Trivialization.coordChangeL_apply _ _ ⟨hx.1, hx.2⟩,
    Trivialization.symm_apply_apply_mk _ (by rw [hom_trivializationAt_baseSet]; exact hx.1),
    hom_trivializationAt, Trivialization.continuousLinearMap_apply]
  ext w
  simp only [L, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearEquiv.coe_coe]
  rw [Trivialization.coordChangeL_apply _ _ ⟨hx.2.1, hx.1.1⟩,
    Trivialization.symmL_apply _ hx.2.1, Trivialization.symmL_apply _ hx.1.2,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx.1.1,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx.2.2]
  -- The density frames change by the absolute determinant of the tangent transition.
  have hden (r : ℝ) : ((trivializationAt ℝ (DensityBundle I M) α)
      ⟨x, (trivializationAt ℝ (DensityBundle I M) α').symm x r⟩).2 =
        |(tangentCoordChange I α α' x).det| * r := by
    rw [← Trivialization.coordChangeL_apply (R := ℝ) _ _ ⟨hx.1.2, hx.2.2⟩]
    have hxc := hx
    simp only [DensityBundle.baseSet_trivializationAt] at hxc
    exact congrArg (· r) (DensityBundle.coordChangeL_trivializationAt (I := I) ⟨hxc.1.2, hxc.2.2⟩)
  rw [hden, smul_eq_mul]

end CoordChange

/-! ### The change of chart for the components of a distributional section -/

namespace BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {α α' : M} {c c' : OpenPartialHomeomorph M E}
  {hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source}
  {hct : c.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet}
  {hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c' c'.source}
  {hct' : c'.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle I M x) α').baseSet}

/-- **Change of chart for the components of a distributional section.** Let `c` and `c'` be
restrictions of the preferred charts at `α` and at `α'`, read with the preferred frames of the
dual-density bundle, and `κ = c ∘ c'⁻¹` the change of charts. Let `B` be an open set in the source
of `κ`, and `gⱼ` smooth functions equal on `B` to `bⱼ*(v ∘ G_W(c'⁻¹ ·))`, where `G_W` is the change
of preferred frame of `W` from `α` to `α'` and `(bⱼ)` the basis `Module.finBasis ℝ (G →L[ℝ] ℝ)`.
Then on `B` the component of `T` along `v` in `c'` is `∑ⱼ gⱼ κ^* S_{bⱼ}`, where `S_{bⱼ}` are the
components of `T` in `c`. Unlike for general bundle tests
(`Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`), no Jacobian of `κ` appears: it is
absorbed by the density factor of the tests. -/
theorem restrictCLM_chartComponent_eq_sum (T : BundleDistribution I M G W) (v : G →L[ℝ] ℝ)
    (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hcα' : ∀ x ∈ c'.source, c' x = extChartAt I α' x)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
    {g : Fin (Module.finrank ℝ (G →L[ℝ] ℝ)) → E → ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hgB : ∀ j, ∀ y ∈ B, g j y = (Module.finBasis ℝ (G →L[ℝ] ℝ)).coord j
      (v.comp ((trivializationAt G W α).coordChangeL ℝ (trivializationAt G W α') (c'.symm y) :
        G →L[ℝ] G))) :
    (restrictCLM ((trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x)
        α').chartComponent c' hc' hct' T v) : 𝓓'(B, ℂ)) =
      ∑ j, smulLeftCLM (hg j) (compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
        ((trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).chartComponent
          c hc hct T (Module.finBasis ℝ (G →L[ℝ] ℝ) j))) := by
  refine Bundle.Trivialization.restrictCLM_chartComponent_eq_sum T v he he' hB hBc hg
    fun j y hy ↦ ?_
  have hy' := hB hy
  have hx' : c'.symm y ∈ c'.source := c'.map_target hy'.1
  have hsub : ∀ {β : M} {d : OpenPartialHomeomorph M E}, d.source ⊆
      (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) β).baseSet →
      d.source ⊆ (extChartAt I β).source := fun hd x hx ↦ by
    rw [extChartAt_source]
    exact (source_subset_of_subset_baseSet _ hd hx).1
  rw [hgB j y hy, coordChangeL_trivializationAt_dualDensity ⟨hct' hx', hct hy'.2⟩, map_smul,
    smul_eq_mul, ← mul_assoc, abs_det_fderiv_mul_abs_det_tangentCoordChange (hsub hct)
      (hsub hct') hcα hcα' hy', one_mul]

/-- **Change of chart when the frames agree.** If the preferred frames of `W` at `α` and at `α'`
agree over `c'⁻¹ B`, then on `B` the component of a distributional section `T` along `v` in `c'` is
the pullback `κ^* S_v` of its component along `v` in `c`, along the change of charts
`κ = c ∘ c'⁻¹`. -/
theorem restrictCLM_chartComponent_eq_of_coordChangeL_eq_id (T : BundleDistribution I M G W)
    (v : G →L[ℝ] ℝ) (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hcα' : ∀ x ∈ c'.source, c' x = extChartAt I α' x)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
    (hW : ∀ y ∈ B, ((trivializationAt G W α).coordChangeL ℝ (trivializationAt G W α') (c'.symm y) :
      G →L[ℝ] G) = ContinuousLinearMap.id ℝ G) :
    (restrictCLM ((trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x)
        α').chartComponent c' hc' hct' T v) : 𝓓'(B, ℂ)) =
      compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
        ((trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).chartComponent
          c hc hct T v) := by
  set b := Module.finBasis ℝ (G →L[ℝ] ℝ)
  rw [restrictCLM_chartComponent_eq_sum (hc := hc) (hct := hct) T v hcα hcα' he he' hB hBc
      (g := fun j _ ↦ b.coord j v)
      (fun _ ↦ contDiff_const) fun j y hy ↦ by rw [hW y hy, ContinuousLinearMap.comp_id],
    Bundle.Trivialization.chartComponent_eq_sum _ c hc hct b T v, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smulLeftCLM_const, Module.Basis.coord_apply, ← map_smul]
  ext φ
  simp [b]

end BundleDistribution

/-! ### Scalar distributions -/

namespace BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {α α' : M} {c c' : OpenPartialHomeomorph M E}
  {hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source}
  {hct : c.source ⊆ (trivializationAt (ℝ →L[ℝ] ℝ)
    (fun x ↦ Bundle.Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).baseSet}
  {hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c' c'.source}
  {hct' : c'.source ⊆ (trivializationAt (ℝ →L[ℝ] ℝ)
    (fun x ↦ Bundle.Trivial M ℝ x →L[ℝ] DensityBundle I M x) α').baseSet}

/-- **Scalar distributions transform like functions.** The distributional sections of the trivial
line bundle are the scalar distributions on `M`, paired with densities. Read in restrictions `c`
and `c'` of the preferred charts at `α` and at `α'`, their components are related on every open
set `B` of the source of the change of charts `κ = c ∘ c'⁻¹` by the pullback along `κ`, with no
Jacobian factor: `S'_v = κ^* S_v`. -/
theorem restrictCLM_chartComponent_trivial (T : BundleDistribution I M ℝ (Bundle.Trivial M ℝ))
    (v : ℝ →L[ℝ] ℝ) (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hcα' : ∀ x ∈ c'.source, c' x = extChartAt I α' x)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E)) :
    (restrictCLM ((trivializationAt (ℝ →L[ℝ] ℝ)
        (fun x ↦ Bundle.Trivial M ℝ x →L[ℝ] DensityBundle I M x) α').chartComponent
          c' hc' hct' T v) : 𝓓'(B, ℂ)) =
      compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
        ((trivializationAt (ℝ →L[ℝ] ℝ)
          (fun x ↦ Bundle.Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).chartComponent
            c hc hct T v) :=
  restrictCLM_chartComponent_eq_of_coordChangeL_eq_id T v hcα hcα' he he' hB hBc fun y _ ↦ by
    -- The preferred trivializations of the trivial bundle are all its global trivialization.
    exact congrArg (fun e : ℝ ≃L[ℝ] ℝ ↦ (e : ℝ →L[ℝ] ℝ))
      (Bundle.Trivial.trivialization.coordChangeL (𝕜 := ℝ) M ℝ (c'.symm y))

end BundleDistribution

end TauCeti
