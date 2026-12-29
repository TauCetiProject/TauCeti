/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
public import TauCeti.Topology.OpenPartialHomeomorph.Ball
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.Convex.Parallel
import TauCeti.Topology.Homotopy.Path

/-!
# Local coefficient systems are constant on chart balls

Let `L` be a local coefficient system on a space `M` modelled on a real normed space `E`. Over
the part of a chart lying over a set star-convex about the image of `x`, straight lines to `x`
identify `L` with the constant system at its fibre over `x`
(`TauCeti.LocalCoefficientSystem.nonempty_iso_constant_of_starConvex`). Hence `L` is identified
with a constant system on an open neighbourhood of the closure of the preimage of a compact
star-convex subset of the target of a chart
(`TauCeti.LocalCoefficientSystem.exists_iso_constant_of_isCompact`), and every neighbourhood of a
point `x` contains an open neighbourhood of `x`, in which every point is joined to `x`, on which
`L` is identified with a constant system
(`TauCeti.LocalCoefficientSystem.exists_iso_constant_of_mem`). An identification of `L` on a set
`U` with a constant system is invariant under transport along paths in `U`
(`TauCeti.LocalCoefficientSystem.map_comp_iso_hom_app`).

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Set

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {M : Type v} [TopologicalSpace M]
  (L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)) {E : Type v} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

variable {L} in
/-- An identification of `L` on `U` with a constant system is invariant under transport along
paths in `U`. -/
lemma map_comp_iso_hom_app {U : Set M} {N : ModuleCat.{w} R}
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N))
    {x y : U} (γ : Path x.val y.val) (hγ : ∀ t, γ t ∈ U) :
    L.map (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk (X := TopCat.of M) x.val ⟶
        FundamentalGroupoid.mk y.val) ≫ e.hom.app (FundamentalGroupoid.mk y) =
      e.hom.app (FundamentalGroupoid.mk x) := by
  have hγ' : (FundamentalGroupoid.map (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of U, TopCat.of M))).map
        (Path.Homotopic.Quotient.mk (γ.codRestrict hγ) :
          FundamentalGroupoid.mk (X := TopCat.of U) x ⟶ FundamentalGroupoid.mk y) =
      (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk (X := TopCat.of M) x.val ⟶
        FundamentalGroupoid.mk y.val) :=
    congrArg Path.Homotopic.Quotient.mk (Path.map_codRestrict γ hγ)
  have h := e.hom.naturality (Path.Homotopic.Quotient.mk (γ.codRestrict hγ) :
    FundamentalGroupoid.mk (X := TopCat.of U) x ⟶ FundamentalGroupoid.mk y)
  rw [← hγ']
  exact h.trans (Category.comp_id _)

/-- Over the part of a chart lying over a set star-convex about `φ x`, straight lines to `x`
identify `L` with the constant system at its fibre over `x`. -/
lemma nonempty_iso_constant_of_starConvex (φ : OpenPartialHomeomorph M E) {V : Set E} {x : M}
    (hx : x ∈ φ.source) (hV : StarConvex ℝ (φ x) V) (hVφ : V ⊆ φ.target) :
    Nonempty ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of ↥(φ.source ∩ φ ⁻¹' V), TopCat.of M))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(TopCat.of ↥(φ.source ∩ φ ⁻¹' V), TopCat.of M))).obj
          ((constantFunctor (TopCat.of M)).obj (L.obj (FundamentalGroupoid.mk x)))) :=
  ⟨pullbackIsoConstantOfHomotopy (φ.starConvexHomotopy hx hV hVφ
      (g := ⟨Subtype.val, continuous_subtypeVal⟩) fun z ↦ z.property) L ≪≫
    (pullbackConstantIso _ _).symm⟩

/-- Near a compact subset `K` of the target of a chart that is star-convex about one of its points,
`L` is identified with a constant system: on an open set containing the closure of the preimage of
`K`. -/
lemma exists_iso_constant_of_isCompact [T2Space M] (φ : OpenPartialHomeomorph M E) {K : Set E}
    {z : E} (hK : StarConvex ℝ z K) (hKc : IsCompact K) (hKφ : K ⊆ φ.target) (hz : z ∈ K) :
    ∃ U : Set M, IsOpen U ∧ closure (φ.symm '' K) ⊆ U ∧ ∃ N : ModuleCat.{w} R,
      Nonempty ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(TopCat.of U, TopCat.of M))).obj L ≅
        (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(TopCat.of U, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N)) := by
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_cthickening_subset_open φ.open_target hKφ
  have hVt : Metric.thickening δ K ⊆ φ.target :=
    (Metric.thickening_subset_cthickening δ K).trans hδK
  have hx : φ.symm z ∈ φ.source := φ.map_target (hKφ hz)
  have hxz : φ (φ.symm z) = z := φ.right_inv (hKφ hz)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.thickening δ K, φ.isOpen_inter_preimage Metric.isOpen_thickening,
    ?_, _, nonempty_iso_constant_of_starConvex L φ hx (hxz.symm ▸ hK.thickening δ) hVt⟩
  rw [(hKc.image_of_continuousOn (φ.continuousOn_symm.mono hKφ)).isClosed.closure_eq]
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨φ.map_target (hKφ hw), ?_⟩
  rw [Set.mem_preimage, φ.right_inv (hKφ hw)]
  exact Metric.self_subset_thickening hδ K hw

variable (E) [ChartedSpace E M]

include E in
/-- Every open neighbourhood `V` of `x` contains an open neighbourhood `W` of `x`, in which every
point is joined to `x` by a path in `W`, on which `L` is identified with a constant system. -/
lemma exists_iso_constant_of_mem {V : Set M} (hV : IsOpen V) {x : M} (hx : x ∈ V) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ (∀ y ∈ W, JoinedIn W x y) ∧
      ∃ N : ModuleCat.{w} R,
        Nonempty ((pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
            C(TopCat.of W, TopCat.of M))).obj L ≅
          (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ :
            C(TopCat.of W, TopCat.of M))).obj ((constantFunctor (TopCat.of M)).obj N)) := by
  let φ := chartAt E x
  have hxφ : x ∈ φ.source := mem_chart_source E x
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm hV) (φ x)
    ⟨φ.map_source hxφ, by rwa [Set.mem_preimage, φ.left_inv hxφ]⟩
  have hBt : Metric.ball (φ x) ε ⊆ φ.target := hεV.trans inter_subset_left
  have hBW : φ.symm '' Metric.ball (φ x) ε ⊆ φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨φ.map_target (hBt hb), by rwa [Set.mem_preimage, φ.right_inv (hBt hb)]⟩
  have hpc : IsPathConnected (φ.symm '' Metric.ball (φ x) ε) :=
    ((convex_ball _ _).isPathConnected ⟨φ x, Metric.mem_ball_self hε⟩).image'
      (φ.continuousOn_symm.mono hBt)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε, φ.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hxφ, Metric.mem_ball_self hε⟩, fun z hz ↦ ?_, fun y hy ↦ ?_, _,
    nonempty_iso_constant_of_starConvex L φ hxφ
      ((convex_ball _ _).starConvex (Metric.mem_ball_self hε)) hBt⟩
  · have := (hεV hz.2).2
    rwa [Set.mem_preimage, φ.left_inv hz.1] at this
  · exact (hpc.joinedIn x ⟨φ x, Metric.mem_ball_self hε, φ.left_inv hxφ⟩ y
      ⟨φ y, hy.2, φ.left_inv hy.1⟩).mono hBW

end TauCeti.LocalCoefficientSystem
