/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PrimitiveSpace
public import Mathlib.Algebra.Module.ZLattice.Basic
import TauCeti.Topology.Homotopy.Covering
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Developing maps of closed `1`-forms and their period lattices

Let `φ` be a closed `C¹` `1`-form on a manifold `M` with values in a real normed space `F`. The
value map `TauCeti.PrimitiveSpace.value φ` of the covering space of local primitives is the
*developing map* of `φ`: on the graph of a local primitive `g` it is `g` of the point.

This file treats the case where the developing map is a covering map of `F`, as it is for a
nowhere vanishing holomorphic `1`-form on a compact Riemann surface
(`TauCeti.RiemannSurface.OneForm.isCoveringMap_value_toRoughForm`). Since `F` is simply
connected, the developing map is then a homeomorphism from each connected component of
`PrimitiveSpace φ` onto `F`
(`TauCeti.PrimitiveSpace.isHomeomorph_domRestrict_value_connectedComponent`). The fibres of a
component over the points of `M` are discrete and their values are the translates of the periods,
so the periods form a discrete subgroup of `F` (`TauCeti.discreteTopology_range_periodHom`). On a
compact connected manifold finitely many translates of a bounded set cover `M`, so every vector of
`F` lies within a bounded distance of a period
(`TauCeti.exists_forall_exists_mem_range_periodHom_norm_sub_le`); for finite-dimensional `F` the
periods then span `F`, and form a lattice (`TauCeti.isZLattice_range_periodHom`).

## Main results

* `TauCeti.PrimitiveSpace.injOn_value_connectedComponent`: a developing map which is a covering
  map is injective on every connected component.
* `TauCeti.PrimitiveSpace.isHomeomorph_domRestrict_value_connectedComponent`: it is a homeomorphism
  from every connected component onto `F`.
* `TauCeti.discreteTopology_range_periodHom`: the periods form a discrete subgroup.
* `TauCeti.exists_forall_exists_mem_range_periodHom_norm_sub_le`: on a compact connected manifold,
  every vector is within a bounded distance of a period.
* `TauCeti.span_range_periodHom_eq_top` and `TauCeti.isZLattice_range_periodHom`: for
  finite-dimensional `F`, the periods span `F` and form a lattice.

## References

* W. P. Thurston, *Three-Dimensional Geometry and Topology*, Vol. 1, Princeton University Press,
  1997, §3.4 (developing maps of `(G, X)`-structures) and §3.5 (completeness).
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §21 (the periods of a holomorphic `1`-form in genus one form a lattice).
-/

public section

noncomputable section

open Function Metric Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  {φ : RoughForm I M F 1}

namespace PrimitiveSpace

/-- **A developing map which is a covering map is injective on components.** If the developing
map of a closed `C¹` `1`-form is a covering map, two points of one connected component of
`PrimitiveSpace φ` with the same value are equal. -/
theorem injOn_value_connectedComponent (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (hv : IsCoveringMap (value φ)) (e : PrimitiveSpace φ) :
    InjOn (value φ) (connectedComponent e) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have : LocallyPathConnectedSpace (PrimitiveSpace φ) :=
    (isCoveringMap_proj le_rfl hφ hclosed).isLocalHomeomorph.locallyPathConnectedSpace
  -- a path joining the two points develops to a loop in the simply connected space `F`
  intro a ha b hb hab
  rw [← pathComponent_eq_connectedComponent, mem_pathComponent_iff] at ha hb
  exact hv.eq_of_joined (ha.symm.trans hb) hab

/-- **The developing map is a homeomorphism on components.** If the developing map of a closed
`C¹` `1`-form is a covering map, it maps every connected component of `PrimitiveSpace φ`
homeomorphically onto `F`. -/
theorem isHomeomorph_domRestrict_value_connectedComponent (hφ : IsSmoothForm I 1 φ)
    (hclosed : mextDeriv φ = 0) (hv : IsCoveringMap (value φ)) (e : PrimitiveSpace φ) :
    IsHomeomorph ((connectedComponent e).domRestrict (value φ)) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have : LocallyPathConnectedSpace (PrimitiveSpace φ) :=
    (isCoveringMap_proj le_rfl hφ hclosed).isLocalHomeomorph.locallyPathConnectedSpace
  have : Nonempty (connectedComponent e) := ⟨⟨e, mem_connectedComponent⟩⟩
  have hres := hv.domRestrict_of_isClopen_of_locallyConnectedSpace
    (isClopen_connectedComponent (x := e))
  exact ⟨hres.continuous, hres.isOpenMap,
    (injOn_value_connectedComponent hφ hclosed hv e).injective, hres.surjective⟩

end PrimitiveSpace

open PrimitiveSpace

/-- **The periods are discrete.** If the developing map of a closed `C¹` `1`-form is a covering
map, its periods form a discrete subgroup of `F`. -/
theorem discreteTopology_range_periodHom (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0)
    (hv : IsCoveringMap (value φ)) (x : M) : DiscreteTopology (periodHom φ x).range := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have hp := isCoveringMap_proj le_rfl hφ hclosed
  have : LocallyPathConnectedSpace (PrimitiveSpace φ) :=
    hp.isLocalHomeomorph.locallyPathConnectedSpace
  -- A period near `0` is the value of a point near the base point `e₀` over `x` with value `0`, in
  -- the component of `e₀`. That point is the translate of `e₀` by the period, so it lies over `x`;
  -- as the projection is injective near `e₀`, it is `e₀`, and the period is `0`.
  set e₀ := graph φ 0 x
  -- a neighbourhood of `e₀` in its component on which the projection is injective
  obtain ⟨N, hN, hNinj⟩ := isLocallyInjective_iff_nhds.1 hp.isLocalHomeomorph.isLocallyInjective e₀
  obtain ⟨W, hWN, hWo, he₀W⟩ := mem_nhds_iff.1 hN
  set W' := W ∩ connectedComponent e₀
  have hW' : IsOpen (value φ '' W') :=
    hv.isOpenMap _ (hWo.inter isOpen_connectedComponent)
  rw [discreteTopology_iff_isOpen_singleton_zero]
  convert hW'.preimage continuous_subtypeVal using 1
  ext ⟨c, hc⟩
  simp only [mem_singleton_iff, mem_preimage, AddSubgroup.mk_eq_zero]
  constructor
  · rintro rfl
    exact ⟨e₀, ⟨he₀W, mem_connectedComponent⟩, value_graph x⟩
  · rintro ⟨a, ⟨haW, haC⟩, rfl⟩
    -- the translate of `e₀` by the period `value φ a` lies in the component and has value
    -- `value φ a`, so it is `a`
    have hc' : value φ a ∈ (periodHom φ (proj φ e₀)).range := by rwa [proj_graph]
    have hta : translate φ (value φ a) e₀ = a :=
      injOn_value_connectedComponent hφ hclosed hv e₀
        (translate_mem_connectedComponent hφ hclosed e₀ hc' mem_connectedComponent) haC
        (by simp [e₀])
    -- both `a` and `e₀` lie in `N` over `x`
    have hae : a = e₀ := hNinj (hWN haW) (hWN he₀W) (by rw [← hta, proj_translate])
    rw [hae, value_graph, Pi.zero_apply]

/-- **The periods are relatively dense.** If the developing map of a closed `C¹` `1`-form on a
compact connected manifold is a covering map, every vector of `F` lies within a bounded distance
of a period. -/
theorem exists_forall_exists_mem_range_periodHom_norm_sub_le [CompactSpace M] [ConnectedSpace M]
    (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0) (hv : IsCoveringMap (value φ))
    (x : M) : ∃ R, ∀ v : F, ∃ c ∈ (periodHom φ x).range, ‖v - c‖ ≤ R := by
  -- A vector is the value of a point `a` of the component `C` of a point over `x`. The point of
  -- `M` under `a` lies under one of finitely many bounded pieces of `C`, and the value of `a`
  -- differs from that of the point of the piece over it by a period.
  set C := connectedComponent (graph φ 0 x)
  have hC : (graph φ 0 x) ∈ C := mem_connectedComponent
  have : Nonempty C := ⟨⟨_, hC⟩⟩
  set h :=
    (isHomeomorph_domRestrict_value_connectedComponent hφ hclosed hv (graph φ 0 x)).homeomorph
  have hh (a : C) : h a = value φ a := (rfl)
  have hpC := isCoveringMap_proj_connectedComponent hφ hclosed (graph φ 0 x)
  -- over each point `y`, a point of `C` and the piece of `C` of values within `1` of its value
  choose b hb using hpC.surjective
  let piece (y : M) : Set C := h.symm '' ball (value φ (b y)) 1
  have hpiece (y : M) : IsOpen (piece y) := h.symm.isOpenMap _ isOpen_ball
  have hmem (y : M) : y ∈ (fun a : C ↦ proj φ a) '' piece y :=
    ⟨b y, ⟨h (b y), by simp [hh], h.symm_apply_apply _⟩, hb y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y ↦ (fun a : C ↦ proj φ a) '' piece y) (fun y ↦ hpC.isOpenMap _ (hpiece y))
    (fun y _ ↦ mem_iUnion.2 ⟨y, hmem y⟩)
  obtain ⟨R, hR⟩ := (t.finite_toSet.image fun y ↦ ‖value φ (b y)‖ + 1).bddAbove
  refine ⟨R, fun v ↦ ?_⟩
  -- `v` is the value of `a ∈ C`, lying over the image of a piece
  set a := h.symm v
  obtain ⟨y, hyt, k, hk, hka⟩ := mem_iUnion₂.1 (ht (mem_univ (proj φ (a : PrimitiveSpace φ))))
  obtain ⟨z, hz, rfl⟩ := hk
  have hkC : (h.symm z : PrimitiveSpace φ) ∈ connectedComponent (a : PrimitiveSpace φ) := by
    rw [← connectedComponent_eq a.property]
    exact (h.symm z).property
  refine ⟨v - z, ?_, ?_⟩
  · -- the difference of the values of two points of `C` over one point is a period there
    have hper := (mem_connectedComponent_iff_sub_mem_range_periodHom hφ hclosed
      (⟨a, rfl⟩ : proj φ ⁻¹' {proj φ (a : PrimitiveSpace φ)}) ⟨h.symm z, hka⟩).1 hkC
    rw [range_periodHom_eq_of_mem_connectedComponent hφ hclosed a.property, proj_graph] at hper
    have hva : value φ (a : PrimitiveSpace φ) = v := by rw [← hh, h.apply_symm_apply]
    have hvz : value φ (h.symm z : PrimitiveSpace φ) = z := by rw [← hh, h.apply_symm_apply]
    rw [hva, hvz] at hper
    simpa using neg_mem hper
  · calc ‖v - (v - z)‖ = ‖z‖ := by rw [sub_sub_cancel]
      _ ≤ ‖value φ (b y)‖ + 1 := by
        have := mem_ball_iff_norm.1 hz
        linarith [norm_le_norm_add_norm_sub' z (value φ (b y))]
      _ ≤ R := hR ⟨y, hyt, rfl⟩

/-- **The periods span.** If the developing map of a closed `C¹` `1`-form with values in a
finite-dimensional space `F` is a covering map, and the manifold is compact and connected, the
periods span `F` over `ℝ`. -/
theorem span_range_periodHom_eq_top [FiniteDimensional ℝ F] [CompactSpace M] [ConnectedSpace M]
    (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0) (hv : IsCoveringMap (value φ))
    (x : M) : Submodule.span ℝ ((periodHom φ x).range : Set F) = ⊤ := by
  -- a linear functional vanishing on the periods is bounded, hence zero
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨R, hR⟩ := exists_forall_exists_mem_range_periodHom_norm_sub_le hφ hclosed hv x
  -- `f` is bounded by `‖f‖ R`, since it vanishes on the periods
  set f' := LinearMap.toContinuousLinearMap f
  have hbound (v : F) : |f v| ≤ ‖f'‖ * R := by
    obtain ⟨c, hc, hvc⟩ := hR v
    have hfc : f c = 0 := hle (Submodule.subset_span hc)
    calc |f v| = ‖f' (v - c)‖ := by simp [f', hfc, Real.norm_eq_abs]
      _ ≤ ‖f'‖ * ‖v - c‖ := f'.le_opNorm _
      _ ≤ ‖f'‖ * R := by gcongr
  -- but a nonzero functional is unbounded
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf0 (LinearMap.ext h)
  have := hbound (((‖f'‖ * R + 1) / f v) • v)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv] at this
  linarith [le_abs_self (‖f'‖ * R + 1)]

/-- **The periods form a lattice.** If the developing map of a closed `C¹` `1`-form with values in
a finite-dimensional space `F` is a covering map, and the manifold is compact and connected, its
periods form a lattice in `F`. Their discreteness is
`TauCeti.discreteTopology_range_periodHom`. -/
theorem isZLattice_range_periodHom [FiniteDimensional ℝ F] [CompactSpace M] [ConnectedSpace M]
    (hφ : IsSmoothForm I 1 φ) (hclosed : mextDeriv φ = 0) (hv : IsCoveringMap (value φ)) (x : M)
    [DiscreteTopology (periodHom φ x).range.toIntSubmodule] :
    IsZLattice ℝ (periodHom φ x).range.toIntSubmodule :=
  ⟨by simpa using span_range_periodHom_eq_top hφ hclosed hv x⟩

end TauCeti
