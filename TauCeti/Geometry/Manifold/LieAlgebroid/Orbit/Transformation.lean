/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Basic
public import TauCeti.Geometry.Manifold.GroupAction.HomogeneousOrbit
public import TauCeti.Geometry.Manifold.LieAlgebroid.Orbit
public import TauCeti.Geometry.Manifold.LieAlgebroid.Transformation
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.FundamentalVectorField.IntegralCurve
import TauCeti.Geometry.Lie.FundamentalVectorField.Linearization
import TauCeti.Geometry.Lie.Interior
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# Orbits of the transformation Lie algebroid of a Lie group action

Let a finite-dimensional real Lie group `G` act smoothly on a manifold `M`. The orbits of the
transformation Lie algebroid `M ⋉ Lie(G)` (`TauCeti.LieAlgebroid.ofMulAction`) are the orbits of
the identity component `G⁰` of `G`.

The identity component cannot be replaced by `G`: if `G` is totally disconnected, for instance
`ℤ/2` acting on `ℝ` by `x ↦ -x`, the orbits of the algebroid are points, whereas the orbit of `x`
under `ℤ/2` is `{x, -x}`.

## Main results

* `TauCeti.LieAlgebroid.orbitRel_ofMulAction`: the orbit relation of the transformation algebroid
  is the orbit relation of the action of `G⁰`.
* `TauCeti.LieAlgebroid.orbit_ofMulAction`: the orbit of `x` is `G⁰ • x`.
* `TauCeti.LieAlgebroid.orbit_ofMulAction_of_preconnectedSpace`: if `G` is connected, it is the
  orbit `G • x`.
* `TauCeti.LieAlgebroid.orbit_ofMulAction_of_totallyDisconnectedSpace`: if `G` is totally
  disconnected, it is `{x}`.
* `TauCeti.LieAlgebroid.isImmersion_ofQuotientStabilizer_ofMulAction`: the map `[g] ↦ g • x` is an
  injective immersion of `G⁰ ⧸ G⁰_x` onto the orbit of `x`.

## References

* K. C. H. Mackenzie, *General theory of Lie groupoids and Lie algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), §3.3.
* M. Crainic and R. L. Fernandes, *Lectures on integrability of Lie brackets*, Geom. Topol.
  Monogr. 17 (2011), 1–107, Example 1.6.
-/

public section

open Bundle Function Manifold Set
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.LieAlgebroid

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {J : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup J ∞ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MulAction G M]
  [ContMDiffSMul J I ∞ G M]

/-- The group element `exp ξ` moves every point within its orbit under the transformation
algebroid. -/
private theorem mulInvariantExp_smul_mem_orbit_ofMulAction [T2Space G]
    [BoundarylessManifold J G] (ξ : GroupLieAlgebra J G) (x : M) :
    mulInvariantExp ξ • x ∈ (ofMulAction J G I M).orbit x := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : ContMDiffSMul J I 2 G M := .of_le (M := M) (m := ∞) (by simp)
  -- The anchor of the constant section `-ξ` is `ξ_M`, whose time-one flow is the action of `exp ξ`.
  have hfield : ⇑((ofMulAction J G I M).anchorField (ContMDiffSection.modelConst I M ∞ (-ξ))) =
      fundamentalVectorField I ξ := by
    ext y
    simp [anchorField_apply]
  have h := (ofMulAction J G I M).flowOf_mem_orbit (ContMDiffSection.modelConst I M ∞ (-ξ)) 1 x
  rwa [hfield, flowOf_fundamentalVectorField, one_smul] at h

variable [IsTopologicalGroup G]

variable (J G I M) in
/-- **The orbit relation of a transformation Lie algebroid.** Two points lie in the same orbit of
the transformation algebroid of a smooth action of `G` on `M` exactly when they lie in the same
orbit of the identity component of `G`. -/
theorem orbitRel_ofMulAction : (ofMulAction J G I M).orbitRel =
    MulAction.orbitRel (Subgroup.connectedComponentOfOne G) M := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : ContMDiffMul J 2 G := .of_le (n := ∞) (by simp)
  have : ContMDiffMul J 1 G := .of_le (n := ∞) (by simp)
  have : ContMDiffSMul J I 2 G M := .of_le (M := M) (m := ∞) (by simp)
  have : T2Space G := J.t2Space_of_lieGroup ∞
  have : BoundarylessManifold J G := ContMDiffMul.boundarylessManifold
  refine le_antisymm ((ofMulAction J G I M).orbitRel_le_iff.2 fun a t x ht ↦ ?_) ?_
  · -- The anchor of `a` at `y` is the fundamental field of `-a y`, and `a` is smooth as a map into
    -- the Lie algebra.
    let ξ : M → GroupLieAlgebra J G := fun y ↦ a y
    let L : TrivialModel ℝ (GroupLieAlgebra J G) →L[ℝ] EG :=
      LinearMap.toContinuousLinearMap (TrivialModel.equiv ℝ (GroupLieAlgebra J G)).symm.toLinearMap
    have hL (v : GroupLieAlgebra J G) : L (TrivialModel.equiv ℝ (GroupLieAlgebra J G) v) = v :=
      (TrivialModel.equiv ℝ (GroupLieAlgebra J G)).symm_apply_apply v
    have hξ : ContMDiff (M' := EG) I 𝓘(ℝ, EG) ∞ (fun y ↦ -ξ y) :=
      ((L.contMDiff.comp (TrivialModel.contMDiff_mk_iff.1 a.contMDiff).2).congr
        fun y ↦ (hL (ξ y)).symm).neg
    have hfield : ⇑((ofMulAction J G I M).anchorField a) =
        fun y ↦ fundamentalVectorField I (-ξ y) y := by
      ext y
      rw [anchorField_apply, ofMulAction_anchor_apply, fundamentalVectorField_neg, Pi.neg_apply]
    obtain ⟨γ, b, c, hγ, rfl, h0, htbc, heq⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.1 ht)
    rw [flowOf_apply, heq, Setoid.comm', MulAction.orbitRel_apply]
    rw [hfield] at hγ
    exact mem_orbit_connectedComponentOfOne_of_isMIntegralCurveOn (hξ.of_le (by simp))
      isPreconnected_Ioo hγ h0 htbc
  · -- The elements of `G` moving every point within its algebroid orbit form a subgroup, which
    -- contains the exponential image and hence the identity component.
    let U : Subgroup G :=
      { carrier := {g | ∀ x : M, g • x ∈ (ofMulAction J G I M).orbit x}
        one_mem' := fun x ↦ by simp
        mul_mem' := fun {g h} hg hh x ↦ by
          rw [mul_smul, ← (ofMulAction J G I M).orbit_eq_iff.2 (hh x)]
          exact hg _
        inv_mem' := fun {g} hg x ↦ by
          have h := hg (g⁻¹ • x)
          rwa [smul_inv_smul, mem_orbit_symm] at h }
    have hU : Subgroup.connectedComponentOfOne G ≤ U := by
      rw [← closure_range_lieExp_eq_connectedComponentOfOne (I := J), Subgroup.closure_le]
      rintro _ ⟨X, rfl⟩ x
      rw [lieExp_eq_mulInvariantExp]
      exact mulInvariantExp_smul_mem_orbit_ofMulAction _ x
    refine Setoid.le_def.2 fun {x y} hxy ↦ ?_
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hxy
    exact (ofMulAction J G I M).mem_orbit_iff.1
      ((ofMulAction J G I M).mem_orbit_symm.1 (hU g.property y))

/-- **The orbits of a transformation Lie algebroid.** The orbit of `x` under the transformation
algebroid of a smooth action of `G` on `M` is its orbit under the identity component of `G`. -/
theorem orbit_ofMulAction (x : M) : (ofMulAction J G I M).orbit x =
    MulAction.orbit (Subgroup.connectedComponentOfOne G) x := by
  ext y
  rw [mem_orbit_iff, orbitRel_ofMulAction, Setoid.comm', MulAction.orbitRel_apply]

/-- **The orbits of a transformation Lie algebroid are homogeneous spaces.** For a smooth action of
`G` on a Hausdorff manifold without boundary, `[g] ↦ g • x` is an injective immersion of the
homogeneous space `G⁰ ⧸ G⁰_x` of the identity component onto the orbit of `x` under the
transformation algebroid. -/
theorem isImmersion_ofQuotientStabilizer_ofMulAction [I.Boundaryless]
    [T2Space M] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (d : Lie.EmbeddedLieSubgroupData J (Subgroup.connectedComponentOfOne G) E₀) {x : M}
    (hx : IsClosed (MulAction.stabilizer (Subgroup.connectedComponentOfOne G) x :
      Set (Subgroup.connectedComponentOfOne G))) :
    letI := d.chartedSpace
    letI := d.lieGroup
    letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, E₀) hx
    IsImmersion 𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, E₀)
        (MulAction.stabilizer (Subgroup.connectedComponentOfOne G) x)) I ∞
        (MulAction.ofQuotientStabilizer (Subgroup.connectedComponentOfOne G) x) ∧
      Injective (MulAction.ofQuotientStabilizer (Subgroup.connectedComponentOfOne G) x) ∧
      range (MulAction.ofQuotientStabilizer (Subgroup.connectedComponentOfOne G) x) =
        (ofMulAction J G I M).orbit x := by
  let _ := d.chartedSpace
  let _ := d.lieGroup
  have := d.contMDiffSMul (I'' := I) (M := M)
  refine ⟨isImmersion_ofQuotientStabilizer hx, MulAction.injective_ofQuotientStabilizer _ x, ?_⟩
  rw [orbit_ofMulAction, range_eq_orbit (MulAction.ofQuotientStabilizer_smul _ x),
    MulAction.ofQuotientStabilizer_mk, one_smul]

omit [IsTopologicalGroup G] in
/-- For a connected Lie group, the orbits of the transformation algebroid are the orbits of the
action. -/
theorem orbit_ofMulAction_of_preconnectedSpace [PreconnectedSpace G] (x : M) :
    (ofMulAction J G I M).orbit x = MulAction.orbit G x := by
  have := topologicalGroup_of_lieGroup J ∞ (G := G)
  ext y
  simp [orbit_ofMulAction, MulAction.mem_orbit_iff, Subgroup.connectedComponentOfOne_eq_top]

omit [IsTopologicalGroup G] in
/-- For a totally disconnected Lie group, the orbits of the transformation algebroid are points. For
instance, for `ℤ/2` acting on `ℝ` by `x ↦ -x`, the orbit of `x ≠ 0` under the algebroid is `{x}`
and not the orbit `{x, -x}` of the action. -/
theorem orbit_ofMulAction_of_totallyDisconnectedSpace [TotallyDisconnectedSpace G] (x : M) :
    (ofMulAction J G I M).orbit x = {x} := by
  have := topologicalGroup_of_lieGroup J ∞ (G := G)
  rw [orbit_ofMulAction, Subgroup.connectedComponentOfOne_eq_bot]
  refine eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self x, ?_⟩
  rintro _ ⟨g, rfl⟩
  simp [Subsingleton.elim g 1]

end TauCeti.LieAlgebroid
