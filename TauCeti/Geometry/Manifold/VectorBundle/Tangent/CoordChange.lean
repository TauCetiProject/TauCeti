/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Tangent vectors with constant coordinates in a chart

Fix a point `x₀` of a manifold `M` and a vector `u` of the model space `E`. Near `x₀`, the tangent
vector at `x` whose coordinates in the chart at `x₀` are `u` is `tangentCoordChange I x₀ x x u`,
read in the chart at `x`. These tangent vectors converge to `u` at `x₀` in the tangent bundle
(`TangentBundle.tendsto_mk_tangentCoordChange`): in the canonical trivialization at `x₀` their
fibre coordinates are eventually constant, equal to `u`.

The tangent coordinate changes in the two directions between two charts are inverse to each other,
so their product is the identity (`TauCeti.tangentCoordChange_mul_tangentCoordChange`) and
their determinants have product one
(`TauCeti.det_tangentCoordChange_mul_det_tangentCoordChange`). Reading a linear map between
tangent spaces in the canonical trivializations is unchanged when the target base points are
replaced by equal points (`TauCeti.Manifold.inCoordinates_tangentSpace_congr`).
If `c` and `c'` agree with the preferred charts at `α` and at `α'` on their sources, the derivative
of the change of charts `κ = c ∘ c'⁻¹` at `y` is the tangent coordinate change from the chart at
`α'` to the chart at `α` at `c'⁻¹ y` (`TauCeti.fderiv_symm_trans_eq_tangentCoordChange`). Hence
the Jacobian `|det Dκ|` cancels the determinant of the tangent coordinate change in the opposite
direction (`TauCeti.abs_det_fderiv_mul_abs_det_tangentCoordChange`).
-/

public section

open Filter Set Topology
open scoped Manifold

namespace TangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Tangent vectors with constant coordinates in the chart at `x₀`** converge in the tangent
bundle: `(x, B x u) → (x₀, u)` as `x → x₀`, where `B x` is the tangent coordinate change from the
chart at `x₀` to the chart at `x`. -/
theorem tendsto_mk_tangentCoordChange (x₀ : M) (u : E) :
    Tendsto (fun x ↦ (⟨x, tangentCoordChange I x₀ x x u⟩ : TangentBundle I M)) (𝓝 x₀)
      (𝓝 ⟨x₀, u⟩) := by
  set T := trivializationAt E (TangentSpace I) x₀
  refine (T.tendsto_mk_nhds_mk_iff 𝕜 (FiberBundle.mem_baseSet_trivializationAt E _ x₀)).2
    ⟨tendsto_id, tendsto_nhds_of_eventually_eq ?_⟩
  -- On the chart at `x₀`, the fibre coordinate in `T` is the tangent coordinate change back.
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
  exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) T
    (mem_trivializationAt_baseSet_of_mem_extChartAt_source hx) _).trans
    ((trivializationAt_snd_eq_tangentCoordChange _).trans
      ((TauCeti.tangentCoordChange_tangentCoordChange hx (mem_extChartAt_source x) u).trans
        (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x₀ u).symm))

/-- Tangent vectors with fixed coordinates in a chart form a continuous section over that
chart's source. -/
theorem continuousOn_mk_tangentCoordChange (x₀ : M) (u : E) :
    ContinuousOn (fun x ↦ (⟨x, tangentCoordChange I x₀ x x u⟩ : TangentBundle I M))
      (extChartAt I x₀).source := by
  let T := trivializationAt E (TangentSpace I) x₀
  have hbase x (hx : x ∈ (extChartAt I x₀).source) : x ∈ T.baseSet :=
    mem_trivializationAt_baseSet_of_mem_extChartAt_source hx
  refine (T.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun x hx ↦ ⟨hbase x hx, Set.mem_univ u⟩)).congr ?_
  intro x hx
  let tx : TangentBundle I M := ⟨x, tangentCoordChange I x₀ x x u⟩
  have hcoord : (T tx).2 = u := by
    exact (trivializationAt_snd_eq_tangentCoordChange (x := x₀) tx.snd).trans
      (TauCeti.tangentCoordChange_tangentCoordChange hx (mem_extChartAt_source x) u)
  have heq := (T.symm_apply_apply_mk (hbase x hx) tx.snd).symm
  rw [hcoord] at heq
  exact congrArg (Bundle.TotalSpace.mk' E x) heq

end TangentBundle

namespace TauCeti

/-! ### Products of tangent coordinate changes and reading maps in tangent coordinates -/

section CoordChange

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The tangent coordinate change from the chart at `y` to the chart at `x`, at a point `z` of
both chart sources, inverts the change in the opposite direction. -/
theorem tangentCoordChange_mul_tangentCoordChange {x y z : M} (hx : z ∈ (extChartAt I x).source)
    (hy : z ∈ (extChartAt I y).source) :
    tangentCoordChange I y x z * tangentCoordChange I x y z = 1 :=
  ContinuousLinearMap.ext (tangentCoordChange_tangentCoordChange hx hy)

/-- Reading a linear map between tangent spaces in the canonical trivializations is unchanged when
the target base points are replaced by equal points. Every tangent space is the model space, so the
same map can be read with either choice. -/
theorem Manifold.inCoordinates_tangentSpace_congr {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] {x₀ x : M}
    {y₀ y y₀' y' : M'} (hy : y = y') (hy₀ : y₀ = y₀')
    (ϕ : TangentSpace I x →L[𝕜] TangentSpace I' y) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace I') x₀ x y₀ y ϕ =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace I') x₀ x y₀' y' ϕ := by
  subst hy hy₀
  rfl

end CoordChange

/-! ### Determinants of tangent coordinate changes and the Jacobian of a change of charts -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The tangent coordinate changes in the two directions between the charts at `α` and at `α'`
are inverse to each other, so their determinants have product one. -/
theorem det_tangentCoordChange_mul_det_tangentCoordChange {α α' x : M}
    (hx : x ∈ (extChartAt I α).source ∩ (extChartAt I α').source) :
    (tangentCoordChange I α α' x).det * (tangentCoordChange I α' α x).det = 1 := by
  have hcomp : (tangentCoordChange I α α' x).comp (tangentCoordChange I α' α x) =
      ContinuousLinearMap.id ℝ E := by
    ext v
    exact tangentCoordChange_tangentCoordChange hx.2 hx.1 v
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
    ← ContinuousLinearMap.toLinearMap_comp, hcomp, ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- Let `c` and `c'` agree with the preferred charts at `α` and at `α'` on their sources. The
derivative of the change of charts `κ = c ∘ c'⁻¹` at a point `y` of its source is the tangent
coordinate change from the chart at `α'` to the chart at `α` at the point `c'⁻¹ y`. -/
theorem fderiv_symm_trans_eq_tangentCoordChange {α α' : M}
    {c c' : OpenPartialHomeomorph M E} (hcs' : c'.source ⊆ (extChartAt I α').source)
    (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hcα' : ∀ x ∈ c'.source, c' x = extChartAt I α' x) {y : E}
    (hy : y ∈ (c'.symm.trans c).source) :
    fderiv ℝ (c'.symm.trans c) y = tangentCoordChange I α' α (c'.symm y) := by
  have hyt : y ∈ c'.target := hy.1
  -- On the target of `c'`, the inverse of `c'` is the inverse of the preferred chart at `α'`.
  have hsymm : ∀ z ∈ c'.target, c'.symm z = (extChartAt I α').symm z := fun z hz ↦ by
    have hz' := c'.map_target hz
    have h1 : extChartAt I α' (c'.symm z) = z := by rw [← hcα' _ hz', c'.right_inv hz]
    conv_rhs => rw [← h1]
    rw [(extChartAt I α').left_inv (hcs' hz')]
  -- Near `y`, the change of charts is the change of preferred charts.
  have heq : c'.symm.trans c =ᶠ[𝓝 y] extChartAt I α ∘ (extChartAt I α').symm := by
    filter_upwards [(c'.symm.trans c).open_source.mem_nhds hy] with z hz
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hsymm z hz.1]
    exact hcα _ hz.2
  -- The target of `c'` lies in the range of the model, so `y` is an interior point of it.
  have hrange : range I ∈ 𝓝 y := by
    refine Filter.mem_of_superset (c'.open_target.mem_nhds hyt) fun z hz ↦ ?_
    have hz' := c'.map_target hz
    rw [← c'.right_inv hz, hcα' _ hz']
    exact extChartAt_target_subset_range α' ((extChartAt I α').map_source (hcs' hz'))
  have hext : extChartAt I α' (c'.symm y) = y := by
    rw [← hcα' _ (c'.map_target hyt), c'.right_inv hyt]
  rw [heq.fderiv_eq, tangentCoordChange_def, hext, fderivWithin_of_mem_nhds hrange]

/-- Let `c` and `c'` agree with the preferred charts at `α` and at `α'` on their sources. The
Jacobian of the change of charts `κ = c ∘ c'⁻¹` at `y` cancels the determinant of the tangent
coordinate change from the chart at `α` to the chart at `α'` at the point `c'⁻¹ y`: the latter is
the derivative of `κ⁻¹` at `κ y`. -/
theorem abs_det_fderiv_mul_abs_det_tangentCoordChange {α α' : M}
    {c c' : OpenPartialHomeomorph M E} (hcs : c.source ⊆ (extChartAt I α).source)
    (hcs' : c'.source ⊆ (extChartAt I α').source) (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hcα' : ∀ x ∈ c'.source, c' x = extChartAt I α' x) {y : E}
    (hy : y ∈ (c'.symm.trans c).source) :
    |(fderiv ℝ (c'.symm.trans c) y).det| * |(tangentCoordChange I α α' (c'.symm y)).det| = 1 := by
  rw [fderiv_symm_trans_eq_tangentCoordChange hcs' hcα hcα' hy, ← abs_mul, mul_comm,
    det_tangentCoordChange_mul_det_tangentCoordChange (x := c'.symm y)
      ⟨hcs hy.2, hcs' (c'.map_target hy.1)⟩,
    abs_one]

end TauCeti
