/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.GenusOne
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Primitive
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.RealForm
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.DeRham.Developing
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Topology.Covering.LocalSection

/-!
# The period lattice of a nowhere vanishing holomorphic `1`-form

Let `ω` be a holomorphic `1`-form on a Riemann surface `X`. Its real form
`TauCeti.RiemannSurface.OneForm.toRoughForm ω` is a closed smooth complex-valued `1`-form, so it
has periods `TauCeti.periodHom ω.toRoughForm x` along the loops at each point `x`, and a covering
space `TauCeti.PrimitiveSpace ω.toRoughForm` of local primitives. The value on that space is the
developing map of `ω`: on the graph of a holomorphic primitive `f` of `ω` it is `f` of the point
(`TauCeti.RiemannSurface.OneForm.isPrimitiveOn_toRoughForm` identifies holomorphic primitives
with primitives of the real form).

If `ω` vanishes nowhere, its primitives are local coordinates, the flat charts of `ω`. On a compact
surface these charts have a uniform size: there is `r > 0` such that every point lies in a flat
chart whose image contains the disc of radius `r` about the image of the point
(`TauCeti.RiemannSurface.OneForm.exists_pos_forall_exists_mem_maximalAtlas_ball_subset_target`).
Inverting these charts gives sections of the developing map over all discs of radius `r`, so the
developing map is a covering map of `ℂ`
(`TauCeti.RiemannSurface.OneForm.isCoveringMap_value_toRoughForm`). By the theory of developing
maps (`TauCeti.Geometry.Manifold.DeRham.Developing`), the periods of `ω` then form a discrete
subgroup of `ℂ`, and on a compact connected surface a lattice
(`TauCeti.RiemannSurface.OneForm.discreteTopology_range_periodHom_toRoughForm`,
`TauCeti.RiemannSurface.OneForm.isZLattice_range_periodHom_toRoughForm`).

On a compact connected surface of genus one, a nonzero holomorphic `1`-form vanishes nowhere, so
its periods form a lattice `Λ`
(`TauCeti.RiemannSurface.isZLattice_range_periodHom_of_genus_eq_one`). This is the lattice of the
complex torus `ℂ ⧸ Λ` to which integration of `ω` maps the surface.

## Main results

* `TauCeti.RiemannSurface.OneForm.isPrimitiveOn_toRoughForm`: a holomorphic function with
  differential `ω` on an open set is a primitive of the real form of `ω` there.
* `TauCeti.RiemannSurface.OneForm.exists_pos_forall_exists_mem_maximalAtlas_ball_subset_target`:
  flat charts of uniform size on a compact surface.
* `TauCeti.RiemannSurface.OneForm.isCoveringMap_value_toRoughForm`: the developing map of a
  nowhere vanishing holomorphic `1`-form on a compact surface is a covering map.
* `TauCeti.RiemannSurface.OneForm.discreteTopology_range_periodHom_toRoughForm` and
  `TauCeti.RiemannSurface.OneForm.isZLattice_range_periodHom_toRoughForm`: its periods form a
  lattice.
* `TauCeti.RiemannSurface.discreteTopology_range_periodHom_of_genus_eq_one` and
  `TauCeti.RiemannSurface.isZLattice_range_periodHom_of_genus_eq_one`: in genus one, the periods
  of a nonzero holomorphic `1`-form form a lattice.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §21 (the periods of a holomorphic `1`-form on a surface of genus one form a lattice).
* W. P. Thurston, *Three-Dimensional Geometry and Topology*, Vol. 1, Princeton University Press,
  1997, §3.4–§3.5 (developing maps and completeness of geometric structures).
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface.OneForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ω : OneForm X}

/-- **Holomorphic primitives are primitives of the real form.** A function holomorphic on an open
set `U` whose differential is `ω` there is a primitive of the real form of `ω` on `U`. -/
theorem isPrimitiveOn_toRoughForm {f : X → ℂ} {U : Set X} (hU : IsOpen U)
    (hf : ∀ y ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hdf : ∀ y ∈ U, mvfderiv 𝓘(ℂ) f y = ω y) : IsPrimitiveOn ω.toRoughForm f U := by
  refine ⟨hU, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · simpa using ((hf y hy).restrictScalars ℝ).mdifferentiableWithinAt
  · ext v
    rw [mextDeriv_ofFunction, toRoughForm_apply, ← hdf y hy]
    -- the real differential of a holomorphic function is its complex differential
    exact (hf y hy).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (v 0)

variable [IsManifold 𝓘(ℂ) 1 X]

/-- **Flat charts of uniform size.** On a compact Riemann surface, a nowhere vanishing holomorphic
`1`-form `ω` has flat charts of a uniform size: there is `r > 0` such that every point `x` lies in
the domain of a chart `e` of the maximal atlas with `de = ω` on its domain, whose image contains
the disc of radius `r` about `e x`. -/
theorem exists_pos_forall_exists_mem_maximalAtlas_ball_subset_target [CompactSpace X]
    (hω : ∀ x, ω.HolomorphicAt x) (hω₀ : ∀ x, ω x ≠ 0) :
    ∃ r > 0, ∀ x, ∃ e : OpenPartialHomeomorph X ℂ, e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ x ∈ e.source ∧
      ball (e x) r ⊆ e.target ∧ ∀ y ∈ e.source, mvfderiv 𝓘(ℂ) e y = ω y := by
  -- a flat chart centred at each point, whose image contains a disc of radius `2 δ`
  have h (x : X) : ∃ e : OpenPartialHomeomorph X ℂ, ∃ δ > 0, e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧
      x ∈ e.source ∧ e x = 0 ∧ ball 0 (2 * δ) ⊆ e.target ∧
      ∀ y ∈ e.source, mvfderiv 𝓘(ℂ) e y = ω y := by
    obtain ⟨e, he, hxe, he0, -, hde⟩ :=
      (hω x).exists_mem_maximalAtlas_mvfderiv_eq (hω₀ x) univ_mem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 (he0 ▸ e.map_source hxe)
    exact ⟨e, ε / 2, half_pos hε, he, hxe, he0, by rwa [mul_div_cancel₀ _ two_ne_zero], hde⟩
  choose e δ hδ he hxe he0 hball hde using h
  -- finitely many of the sets where the centred chart is within `δ` of `0` cover `X`
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (e x).source ∩ e x ⁻¹' ball 0 (δ x)) (fun x ↦ (e x).isOpen_inter_preimage isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, hxe x, by simp [he0 x, hδ x]⟩)
  obtain ⟨r, hrt, hr⟩ := ((t.eventually_all.2 fun i _ ↦ eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (hδ i))).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  refine ⟨r, hr, fun x ↦ ?_⟩
  obtain ⟨i, hit, hxi, hxδ⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  refine ⟨e i, he i, hxi, fun z hz ↦ hball i ?_, hde i⟩
  -- `‖z‖ ≤ dist z (e i x) + ‖e i x‖ < r + δ ≤ 2 δ`
  rw [mem_preimage, mem_ball_zero_iff] at hxδ
  rw [mem_ball_zero_iff]
  rw [mem_ball, dist_eq_norm] at hz
  linarith [norm_le_norm_sub_add z (e i x), hrt i hit]

variable [T2Space X]

/-- A complex curve is a smooth real surface (`IsManifold.restrictScalars_of_ne_zero`). -/
local instance : IsManifold 𝓘(ℝ, ℂ) (⊤ : ℕ∞) X :=
  IsManifold.restrictScalars_of_ne_zero _ one_ne_zero ‹_›

/-- **The developing map is a covering map.** On a compact Riemann surface, the developing map of
a nowhere vanishing holomorphic `1`-form, the value on the covering space of local primitives of
its real form, is a covering map of `ℂ`. -/
theorem isCoveringMap_value_toRoughForm [CompactSpace X] (hω : ∀ x, ω.HolomorphicAt x)
    (hω₀ : ∀ x, ω x ≠ 0) : IsCoveringMap (PrimitiveSpace.value ω.toRoughForm) := by
  have hφ : IsSmoothForm 𝓘(ℝ, ℂ) (1 : ℕ∞) ω.toRoughForm := isSmoothForm_toRoughForm hω
  have hclosed := mextDeriv_toRoughForm hω
  have := PrimitiveSpace.t2Space le_rfl hφ hclosed
  -- Over the disc of radius `r` about the value `w` of a point over `x`, the inverse of a flat
  -- chart `e` at `x` of uniform size `r` gives the section `z ↦ e⁻¹ (z - w + e x)`, along the
  -- primitive `e + w - e x`.
  obtain ⟨r, hr, hflat⟩ := exists_pos_forall_exists_mem_maximalAtlas_ball_subset_target hω hω₀
  refine IsCoveringMap.of_forall_exists_section (PrimitiveSpace.continuous_value le_rfl hφ hclosed)
    (T2Space.isSeparatedMap _) (Metric.dist_mem_uniformity hr) fun q ↦ ?_
  simp only [Metric.ball_eq_ball']
  set x := PrimitiveSpace.proj ω.toRoughForm q
  set w := PrimitiveSpace.value ω.toRoughForm q
  obtain ⟨e, he, hxe, hball, hde⟩ := hflat x
  -- the translate of the flat chart taking the value `w` at `x` is a primitive of the real form
  have hg : IsPrimitiveOn ω.toRoughForm (fun y ↦ e y + (w - e x)) e.source :=
    (isPrimitiveOn_toRoughForm e.open_source
      (fun _ hy ↦ mdifferentiableAt_of_mem_maximalAtlas he hy) hde).add_const _
  have hmem (z : ℂ) (hz : z ∈ ball w r) : z - w + e x ∈ e.target :=
    hball (by rw [mem_ball, dist_eq_norm, add_sub_cancel_right, ← dist_eq_norm]; exact hz)
  refine ⟨fun z ↦ PrimitiveSpace.graph _ (fun y ↦ e y + (w - e x)) (e.symm (z - w + e x)), ?_, ?_,
    fun z hz ↦ ?_⟩
  · exact (PrimitiveSpace.continuousOn_graph hg).comp
      (e.continuousOn_symm.comp (by fun_prop) hmem) fun z hz ↦ e.map_target (hmem z hz)
  · -- the image contains the graph over the part of the domain of `e` mapped near `e x`
    have hV : IsOpen (e.source ∩ e ⁻¹' ball (e x) r) := e.isOpen_inter_preimage isOpen_ball
    have hq : PrimitiveSpace.graph _ (fun y ↦ e y + (w - e x)) x = q :=
      PrimitiveSpace.ext (PrimitiveSpace.proj_graph x) (by simp [w])
    refine mem_of_superset
      ((PrimitiveSpace.isOpen_image_graph (hg.mono hV inter_subset_left)).mem_nhds
        ⟨x, ⟨hxe, mem_ball_self hr⟩, hq⟩) ?_
    rintro _ ⟨y, ⟨hy, hyb⟩, rfl⟩
    refine ⟨e y - e x + w, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right, ← dist_eq_norm]
      exact hyb
    · simp only [sub_add_cancel, add_sub_cancel_right, e.left_inv hy]
  · simp [e.right_inv (hmem z hz)]

/-- **The periods are discrete.** The periods of a nowhere vanishing holomorphic `1`-form on a
compact Riemann surface form a discrete subgroup of `ℂ`. -/
theorem discreteTopology_range_periodHom_toRoughForm [CompactSpace X]
    (hω : ∀ x, ω.HolomorphicAt x) (hω₀ : ∀ x, ω x ≠ 0) (x : X) :
    DiscreteTopology (periodHom ω.toRoughForm x).range :=
  discreteTopology_range_periodHom (isSmoothForm_toRoughForm hω) (mextDeriv_toRoughForm hω)
    (isCoveringMap_value_toRoughForm hω hω₀) x

/-- **The periods form a lattice.** The periods of a nowhere vanishing holomorphic `1`-form on a
compact connected Riemann surface form a lattice in `ℂ`. Their discreteness is
`TauCeti.RiemannSurface.OneForm.discreteTopology_range_periodHom_toRoughForm`. -/
theorem isZLattice_range_periodHom_toRoughForm [CompactSpace X] [ConnectedSpace X]
    (hω : ∀ x, ω.HolomorphicAt x) (hω₀ : ∀ x, ω x ≠ 0) (x : X)
    [DiscreteTopology (periodHom ω.toRoughForm x).range.toIntSubmodule] :
    IsZLattice ℝ (periodHom ω.toRoughForm x).range.toIntSubmodule :=
  isZLattice_range_periodHom (isSmoothForm_toRoughForm hω) (mextDeriv_toRoughForm hω)
    (isCoveringMap_value_toRoughForm hω hω₀) x

end TauCeti.RiemannSurface.OneForm

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X]

/-- A complex curve is a smooth real surface (`IsManifold.restrictScalars_of_ne_zero`). -/
local instance : IsManifold 𝓘(ℝ, ℂ) (⊤ : ℕ∞) X :=
  IsManifold.restrictScalars_of_ne_zero _ one_ne_zero ‹_›

/-- **In genus one the periods are discrete.** On a compact connected Riemann surface of genus one,
the periods of a nonzero holomorphic `1`-form form a discrete subgroup of `ℂ`. -/
theorem discreteTopology_range_periodHom_of_genus_eq_one (hg : genus X = 1) {ω : OneForm X}
    (hω : ω ∈ holomorphicOneForms X) (hω₀ : ω ≠ 0) (x : X) :
    DiscreteTopology (periodHom ω.toRoughForm x).range :=
  OneForm.discreteTopology_range_periodHom_toRoughForm (mem_holomorphicOneForms.1 hω)
    (OneForm.apply_ne_zero_of_genus_eq_one hg hω hω₀) x

/-- **In genus one the periods form a lattice.** On a compact connected Riemann surface of genus
one, the periods of a nonzero holomorphic `1`-form form a lattice in `ℂ`. -/
theorem isZLattice_range_periodHom_of_genus_eq_one (hg : genus X = 1) {ω : OneForm X}
    (hω : ω ∈ holomorphicOneForms X) (hω₀ : ω ≠ 0) (x : X)
    [DiscreteTopology (periodHom ω.toRoughForm x).range.toIntSubmodule] :
    IsZLattice ℝ (periodHom ω.toRoughForm x).range.toIntSubmodule :=
  OneForm.isZLattice_range_periodHom_toRoughForm (mem_holomorphicOneForms.1 hω)
    (OneForm.apply_ne_zero_of_genus_eq_one hg hω hω₀) x

end TauCeti.RiemannSurface
