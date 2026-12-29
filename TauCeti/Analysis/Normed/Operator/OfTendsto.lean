/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Bounded linear maps characterised by limits

Let `e : X → Y` be an injective linear map from a seminormed space into a Hausdorff topological
module, and let `S i : V →ₗ[𝕜] Y` be linear maps on a seminormed space `V`. Suppose that for every
`v` the values `S i v` converge along a filter `l` to `e x` for some `x` with `‖x‖ ≤ C ‖v‖`. Then
`v ↦ x` is a continuous linear map `V →L[𝕜] X`
(`ContinuousLinearMap.ofTendstoOfInjective`): it is linear because limits are unique and `e` is
injective, and continuous by the bound.

This is how a map defined by a series, such as a sum of Littlewood–Paley blocks converging in
the tempered distributions, becomes a bounded operator into a normed space embedded in them. The
same holds for bilinear maps `S i : V →ₗ[𝕜] W →ₗ[𝕜] Y` whose values `S i v w` converge to `e x` with
`‖x‖ ≤ C ‖v‖ ‖w‖` (`ContinuousLinearMap.ofTendstoOfInjective₂`), such as the partial sums of a
paraproduct. When the `S i` are the terms of a series rather than its partial sums, use
`ContinuousLinearMap.ofHasSumOfInjective₂`.

## Main declarations

* `ContinuousLinearMap.ofTendstoOfInjective`: the continuous linear map `v ↦ x`.
* `ContinuousLinearMap.ofTendstoOfInjective_apply_eq_iff`: its value at `v` is the unique `x`
  with `S i v → e x`.
* `ContinuousLinearMap.norm_ofTendstoOfInjective_apply_le`: it satisfies `‖x‖ ≤ C ‖v‖`.
* `ContinuousLinearMap.ofTendstoOfInjective₂`: the continuous bilinear map `(v, w) ↦ x`, with
  `ContinuousLinearMap.tendsto_ofTendstoOfInjective₂`,
  `ContinuousLinearMap.ofTendstoOfInjective₂_apply_eq_iff`,
  `ContinuousLinearMap.norm_ofTendstoOfInjective₂_apply_le` and
  `ContinuousLinearMap.norm_ofTendstoOfInjective₂_le`.
* `ContinuousLinearMap.ofHasSumOfInjective₂`: the continuous bilinear map `(v, w) ↦ x` for
  `∑ᵢ S i v w = e x`, with `ContinuousLinearMap.hasSum_ofHasSumOfInjective₂`,
  `ContinuousLinearMap.ofHasSumOfInjective₂_apply_eq_iff`,
  `ContinuousLinearMap.norm_ofHasSumOfInjective₂_apply_le` and
  `ContinuousLinearMap.norm_ofHasSumOfInjective₂_le`.
-/

public section

noncomputable section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 V X Y G α : Type*} [Ring 𝕜] [SeminormedAddCommGroup V] [Module 𝕜 V]
  [SeminormedAddCommGroup X] [Module 𝕜 X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
  [T2Space Y] [ContinuousAdd Y] [ContinuousConstSMul 𝕜 Y] [FunLike G X Y]
  [LinearMapClass G 𝕜 X Y] (e : G) (he : Function.Injective e) {l : Filter α} [l.NeBot]
  (S : α → V →ₗ[𝕜] Y) {C : ℝ}
  (h : ∀ v, ∃ x : X, Tendsto (fun i ↦ S i v) l (𝓝 (e x)) ∧ ‖x‖ ≤ C * ‖v‖)

/-- A map from a seminormed space `V` to a seminormed space `X`, embedded injectively and linearly
in a Hausdorff topological module by `e`, characterised by `S i v → e x` along `l` for linear maps
`S i` and bounded by `‖x‖ ≤ C ‖v‖`, is a continuous linear map. -/
def ofTendstoOfInjective : V →L[𝕜] X :=
  have key (v : V) : Tendsto (fun i ↦ S i v) l (𝓝 (e (h v).choose)) := (h v).choose_spec.1
  LinearMap.mkContinuous
    { toFun v := (h v).choose
      map_add' u v := he <| tendsto_nhds_unique (key (u + v)) <| by
        simpa only [map_add] using (key u).add (key v)
      map_smul' c v := he <| tendsto_nhds_unique (key (c • v)) <| by
        simpa only [map_smul, RingHom.id_apply] using (key v).const_smul c }
    C fun v ↦ (h v).choose_spec.2

/-- The values `S i v` converge to `e` of `ofTendstoOfInjective e he S h v`. -/
theorem tendsto_ofTendstoOfInjective (v : V) :
    Tendsto (fun i ↦ S i v) l (𝓝 (e (ofTendstoOfInjective e he S h v))) :=
  (h v).choose_spec.1

/-- The value of `ofTendstoOfInjective e he S h` at `v` is the unique `x` with `S i v → e x`. -/
theorem ofTendstoOfInjective_apply_eq_iff {v : V} {x : X} :
    ofTendstoOfInjective e he S h v = x ↔ Tendsto (fun i ↦ S i v) l (𝓝 (e x)) :=
  ⟨fun hx ↦ hx ▸ tendsto_ofTendstoOfInjective e he S h v,
    fun hx ↦ he <| tendsto_nhds_unique (tendsto_ofTendstoOfInjective e he S h v) hx⟩

/-- `ofTendstoOfInjective e he S h` satisfies the bound `‖x‖ ≤ C ‖v‖` it was built from. -/
theorem norm_ofTendstoOfInjective_apply_le (v : V) :
    ‖ofTendstoOfInjective e he S h v‖ ≤ C * ‖v‖ :=
  (h v).choose_spec.2

section Bilinear

variable {𝕜 V W X Y G α : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V]
  [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [SeminormedAddCommGroup X]
  [NormedSpace 𝕜 X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y] [T2Space Y]
  [ContinuousAdd Y] [ContinuousConstSMul 𝕜 Y] [FunLike G X Y] [LinearMapClass G 𝕜 X Y] (e : G)
  (he : Function.Injective e) {l : Filter α} [l.NeBot] (S : α → V →ₗ[𝕜] W →ₗ[𝕜] Y) {C : ℝ}
  (h : ∀ v w, ∃ x : X, Tendsto (fun i ↦ S i v w) l (𝓝 (e x)) ∧ ‖x‖ ≤ C * ‖v‖ * ‖w‖)

/-- A map of two variables in seminormed spaces `V` and `W` with values in a seminormed space `X`,
embedded injectively and linearly in a Hausdorff topological module by `e`, characterised by
`S i v w → e x` along `l` for bilinear maps `S i` and bounded by `‖x‖ ≤ C ‖v‖ ‖w‖`, is a continuous
bilinear map. -/
def ofTendstoOfInjective₂ : V →L[𝕜] W →L[𝕜] X :=
  have key (v : V) (w : W) : Tendsto (fun i ↦ S i v w) l (𝓝 (e (h v w).choose)) :=
    (h v w).choose_spec.1
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun v w ↦ (h v w).choose)
      (fun v v' w ↦ he <| tendsto_nhds_unique (key (v + v') w) <| by
        simpa only [map_add, LinearMap.add_apply] using (key v w).add (key v' w))
      (fun c v w ↦ he <| tendsto_nhds_unique (key (c • v) w) <| by
        simpa only [map_smul, LinearMap.smul_apply] using (key v w).const_smul c)
      (fun v w w' ↦ he <| tendsto_nhds_unique (key v (w + w')) <| by
        simpa only [map_add] using (key v w).add (key v w'))
      (fun c v w ↦ he <| tendsto_nhds_unique (key v (c • w)) <| by
        simpa only [map_smul] using (key v w).const_smul c))
    C fun v w ↦ (h v w).choose_spec.2

/-- The values `S i v w` converge to `e x` for `x = ofTendstoOfInjective₂ e he S h v w`. -/
theorem tendsto_ofTendstoOfInjective₂ (v : V) (w : W) :
    Tendsto (fun i ↦ S i v w) l (𝓝 (e (ofTendstoOfInjective₂ e he S h v w))) :=
  (h v w).choose_spec.1

/-- The value of `ofTendstoOfInjective₂ e he S h` at `(v, w)` is the unique `x` with
`S i v w → e x`. -/
theorem ofTendstoOfInjective₂_apply_eq_iff {v : V} {w : W} {x : X} :
    ofTendstoOfInjective₂ e he S h v w = x ↔ Tendsto (fun i ↦ S i v w) l (𝓝 (e x)) :=
  ⟨fun hx ↦ hx ▸ tendsto_ofTendstoOfInjective₂ e he S h v w,
    fun hx ↦ he <| tendsto_nhds_unique (tendsto_ofTendstoOfInjective₂ e he S h v w) hx⟩

/-- `ofTendstoOfInjective₂ e he S h` satisfies the bound `‖x‖ ≤ C ‖v‖ ‖w‖` it was built from. -/
theorem norm_ofTendstoOfInjective₂_apply_le (v : V) (w : W) :
    ‖ofTendstoOfInjective₂ e he S h v w‖ ≤ C * ‖v‖ * ‖w‖ :=
  (h v w).choose_spec.2

/-- The operator norm of `ofTendstoOfInjective₂ e he S h` is at most the constant `C` in the bound
`‖x‖ ≤ C ‖v‖ ‖w‖` it was built from. -/
theorem norm_ofTendstoOfInjective₂_le (hC : 0 ≤ C) : ‖ofTendstoOfInjective₂ e he S h‖ ≤ C :=
  LinearMap.mkContinuous₂_norm_le _ hC fun v w ↦ (h v w).choose_spec.2

end Bilinear

section BilinearSeries

variable {𝕜 V W X Y G ι : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V]
  [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [SeminormedAddCommGroup X]
  [NormedSpace 𝕜 X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y] [T2Space Y]
  [ContinuousAdd Y] [ContinuousConstSMul 𝕜 Y] [FunLike G X Y] [LinearMapClass G 𝕜 X Y] (e : G)
  (he : Function.Injective e) (S : ι → V →ₗ[𝕜] W →ₗ[𝕜] Y) {C : ℝ}
  (h : ∀ v w, ∃ x : X, HasSum (fun i ↦ S i v w) (e x) ∧ ‖x‖ ≤ C * ‖v‖ * ‖w‖)

omit [T2Space Y] [ContinuousAdd Y] [ContinuousConstSMul 𝕜 Y] in
/-- An unconditional sum of values of bilinear maps is the limit of the values of the partial sums
over finsets. -/
private theorem hasSum_apply_apply_iff_tendsto {v : V} {w : W} {y : Y} :
    HasSum (fun i ↦ S i v w) y ↔
      Tendsto (fun t : Finset ι ↦ (∑ i ∈ t, S i) v w) atTop (𝓝 y) := by
  rw [HasSum, SummationFilter.unconditional_filter]
  simp only [LinearMap.sum_apply]

/-- A map of two variables in seminormed spaces `V` and `W` with values in a seminormed space `X`,
embedded injectively and linearly in a Hausdorff topological module by `e`, characterised by
`∑ᵢ S i v w = e x` for bilinear maps `S i` and bounded by `‖x‖ ≤ C ‖v‖ ‖w‖`, is a continuous
bilinear map. -/
def ofHasSumOfInjective₂ : V →L[𝕜] W →L[𝕜] X :=
  ofTendstoOfInjective₂ (l := atTop) e he (fun t : Finset ι ↦ ∑ i ∈ t, S i) fun v w ↦
    (h v w).imp fun _ hx ↦ hx.imp_left (hasSum_apply_apply_iff_tendsto S).1

/-- The value of `ofHasSumOfInjective₂ e he S h` at `(v, w)` is the unique `x` with
`∑ᵢ S i v w = e x`. -/
theorem ofHasSumOfInjective₂_apply_eq_iff {v : V} {w : W} {x : X} :
    ofHasSumOfInjective₂ e he S h v w = x ↔ HasSum (fun i ↦ S i v w) (e x) :=
  (ofTendstoOfInjective₂_apply_eq_iff ..).trans (hasSum_apply_apply_iff_tendsto S).symm

/-- The series `∑ᵢ S i v w` has sum `e x` for `x = ofHasSumOfInjective₂ e he S h v w`. -/
theorem hasSum_ofHasSumOfInjective₂ (v : V) (w : W) :
    HasSum (fun i ↦ S i v w) (e (ofHasSumOfInjective₂ e he S h v w)) :=
  (ofHasSumOfInjective₂_apply_eq_iff e he S h).1 rfl

/-- `ofHasSumOfInjective₂ e he S h` satisfies the bound `‖x‖ ≤ C ‖v‖ ‖w‖` it was built from. -/
theorem norm_ofHasSumOfInjective₂_apply_le (v : V) (w : W) :
    ‖ofHasSumOfInjective₂ e he S h v w‖ ≤ C * ‖v‖ * ‖w‖ :=
  norm_ofTendstoOfInjective₂_apply_le ..

/-- The operator norm of `ofHasSumOfInjective₂ e he S h` is at most the constant `C` in the bound
`‖x‖ ≤ C ‖v‖ ‖w‖` it was built from. -/
theorem norm_ofHasSumOfInjective₂_le (hC : 0 ≤ C) : ‖ofHasSumOfInjective₂ e he S h‖ ≤ C :=
  norm_ofTendstoOfInjective₂_le _ _ _ _ hC

end BilinearSeries

end ContinuousLinearMap
