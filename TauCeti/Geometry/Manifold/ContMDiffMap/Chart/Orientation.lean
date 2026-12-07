/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Preserving orientation at a point is an open condition on `C^n` maps

Let `M` and `N` be manifolds of the same finite dimension with orientations `o` and `o'`, and let
`1 ≤ n`. For a point `x` of `M`, the `C^n` maps `M → N` that preserve the orientations at `x` form
an open set for the weak Whitney topology
(`ContMDiffMap.isOpen_setOf_isOrientationPreservingAt`), and so do those that reverse them
(`ContMDiffMap.isOpen_setOf_isOrientationReversingAt`).

Read in the extended chart of `M` at `x` and the chart of `N` at `f₀ x`, the derivatives at `x` of
the maps near `f₀` form a continuous family of linear maps
(`TauCeti.tendsto_fderivWithin_extChartAt`). Near an equivalence, such a family transports a fixed
orientation of the model as its value at `f₀` does
(`Orientation.eventually_map_eq_map_of_continuousAt`). In the preferred trivialization of the
tangent bundle at `f₀ x` the orientations of `o'` are locally constant, and nearby maps send `x`
near `f₀ x`, so the orientation equation at `f₀` persists.

This is the local input for the topology of the orientation-preserving diffeomorphisms of a
compact oriented manifold, which form an open and closed subgroup.

## Main results

* `ContMDiffMap.isOpen_setOf_isOrientationPreservingAt`: the `C^n` maps preserving the
  orientations at `x` form an open set.
* `ContMDiffMap.isOpen_setOf_isOrientationReversingAt`: the `C^n` maps reversing the orientations
  at `x` form an open set.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1 (the weak topology).
-/

public section

open Set Filter Topology Bundle
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N] [IsManifold I 1 M] [IsManifold J 1 N]
  {ι : Type*} [Fintype ι]

open TauCeti.Manifold.Orientation

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I n M] [IsManifold J n N] in
/-- Read in the extended chart of `M` at `x` and the chart of `N` at `y`, the derivative at `x`
of a `C^n` map `g`, `1 ≤ n`, with `g x` in the preferred trivialization at `y`, is the manifold
derivative of `g` at `x` followed by that trivialization. -/
private theorem fderivWithin_extChartAt_target_apply (hn : 1 ≤ n) (g : C^n⟮I, M; J, N⟯) (x : M)
    {y : N} (hy : g x ∈ (trivializationAt F (TangentSpace J) y).baseSet) (v : E) :
    fderivWithin ℝ (extChartAt J y ∘ g ∘ (extChartAt I x).symm) (extChartAt I x).target
        (extChartAt I x x) v =
      (trivializationAt F (TangentSpace J) y).continuousLinearEquivAt ℝ (g x) hy
        (mfderiv I J g x v) := by
  have hy' : g x ∈ (chartAt G y).source := hy
  have hd : MDifferentiableAt I J g x :=
    (g.contMDiff x).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn)
  -- The derivative within the chart target is the derivative within `range I`, which is the
  -- manifold derivative read through the tangent coordinate changes.
  rw [fderivWithin_of_mem_nhdsWithin
      (nhdsWithin_mono _ (extChartAt_target_subset_range x) self_mem_nhdsWithin)
      ((uniqueDiffOn_extChartAt_target x) _ (mem_extChartAt_target x))
      ((mdifferentiableAt_iff_of_mem_source (mem_chart_source H x) hy').1 hd).2,
    g.contMDiff.continuous.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm
      (mem_extChartAt_source x) (by simpa only [extChartAt_source] using hy'),
    Trivialization.coe_continuousLinearEquivAt_eq,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy']
  -- The coordinate change of the chart at `x` to itself is the identity at `x`, and the tangent
  -- coordinate change at `g x` is the coordinate change of the tangent bundle core.
  have h : tangentCoordChange I x x x v = v := tangentCoordChange_self (mem_extChartAt_source x)
  exact congrArg (tangentCoordChange J (g x) y (g x)) (congrArg (mfderiv I J g x) h)

omit [IsManifold I n M] [IsManifold J n N] in
/-- A map `g` preserves the orientations `o` and `o'` at `x` when its derivative at `x`, followed
by the preferred trivialization at `y`, is a linear equivalence `A` carrying the orientation of `o`
at `x` to that of `o'` at `g x` read in the trivialization. -/
private theorem isOrientationPreservingAt_of_trivializationAt {g : M → N} {x : M} {y : N}
    (o : TauCeti.Manifold.Orientation I M ι) (o' : TauCeti.Manifold.Orientation J N ι)
    (hy : g x ∈ (trivializationAt F (TangentSpace J) y).baseSet) (A : E ≃L[ℝ] F)
    (hA : ∀ v, A v = (trivializationAt F (TangentSpace J) y).continuousLinearEquivAt ℝ (g x) hy
      (mfderiv I J g x v))
    (ho : Orientation.map ι A.toLinearEquiv (o.orientationAt x : Orientation ℝ E ι) =
      Orientation.map ι ((trivializationAt F (TangentSpace J) y).linearEquivAt ℝ (g x) hy)
        (o'.orientationAt (g x))) :
    IsOrientationPreservingAt o o' g x := by
  -- The derivative of `g` at `x` is `A` followed by the inverse of the trivialization at `g x`.
  set T := (trivializationAt F (TangentSpace J) y).continuousLinearEquivAt ℝ (g x) hy
  let D : TangentSpace I x ≃L[ℝ] TangentSpace J (g x) := A.trans T.symm
  have hD : (D : TangentSpace I x →L[ℝ] TangentSpace J (g x)) = mfderiv I J g x :=
    ContinuousLinearMap.ext fun v ↦ (congrArg T.symm (hA v)).trans (T.symm_apply_apply _)
  refine (isOrientationPreservingAt_iff_of_coe_eq o o' g x D hD).2 ?_
  calc Orientation.map ι D.toLinearEquiv (o.orientationAt x)
      = Orientation.map ι T.symm.toLinearEquiv
          (Orientation.map ι A.toLinearEquiv (o.orientationAt x : Orientation ℝ E ι)) :=
        Orientation.map_trans A.toLinearEquiv T.symm.toLinearEquiv _
    _ = Orientation.map ι T.symm.toLinearEquiv
          (Orientation.map ι T.toLinearEquiv (o'.orientationAt (g x))) := congrArg _ ho
    _ = o'.orientationAt (g x) := Orientation.map_symm_map _ _

/-- **Preserving orientation at a point is an open condition.** For `1 ≤ n`, the `C^n` maps
`M → N` preserving the orientations `o` and `o'` at `x` form an open set in the weak Whitney
topology. -/
theorem isOpen_setOf_isOrientationPreservingAt (hn : 1 ≤ n)
    (o : TauCeti.Manifold.Orientation I M ι) (o' : TauCeti.Manifold.Orientation J N ι) (x : M) :
    IsOpen {f : C^n⟮I, M; J, N⟯ | IsOrientationPreservingAt o o' f x} := by
  refine isOpen_iff_mem_nhds.2 fun f₀ hf₀ ↦ ?_
  obtain ⟨e₀, he₀, ho₀⟩ := (isOrientationPreservingAt_iff o o' f₀ x).1 hf₀
  set e' := trivializationAt F (TangentSpace J) (f₀ x)
  have hy : f₀ x ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f₀ x)
  have hw₀ : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hf₀y : f₀ ((extChartAt I x).symm (extChartAt I x x)) ∈ (extChartAt J (f₀ x)).source := by
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source (f₀ x)
  -- The derivatives at `x` read in the charts at `x` and at `f₀ x` vary continuously with the map.
  let L : C^n⟮I, M; J, N⟯ → E →L[ℝ] F := fun g ↦
    fderivWithin ℝ (extChartAt J (f₀ x) ∘ g ∘ (extChartAt I x).symm) (extChartAt I x).target
      (extChartAt I x x)
  have hL : ContinuousAt L f₀ := (TauCeti.tendsto_fderivWithin_extChartAt hn hw₀ hf₀y).comp
    (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, .of_forall fun _ ↦ hw₀⟩))
  -- At `f₀`, this reading is the derivative of `f₀` followed by the trivialization at `f₀ x`.
  let A₀ : E ≃L[ℝ] F := e₀.trans (e'.continuousLinearEquivAt ℝ (f₀ x) hy)
  have hA₀ : L f₀ = (A₀ : E →L[ℝ] F) := ContinuousLinearMap.ext fun v ↦
    (fderivWithin_extChartAt_target_apply hn f₀ x hy v).trans
      (by rw [← he₀]; exact (e₀.trans_apply _ v).symm)
  have hmap := Orientation.eventually_map_eq_map_of_continuousAt o.card_eq
    (o.orientationAt x : Orientation ℝ E ι) (fun _ ↦ hL) hA₀
  have hinv : ∀ᶠ g in 𝓝 f₀, L g ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
    hL.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A₀, hA₀.symm⟩)
  -- Nearby maps send `x` into the trivialization at `f₀ x`, where `o'` is locally constant.
  have heval : ContinuousAt (fun g : C^n⟮I, M; J, N⟯ ↦ g x) f₀ :=
    (continuous_eval_const_manifoldWeakWhitney x).continuousAt
  have hbase : ∀ᶠ g in 𝓝 f₀, g x ∈ e'.baseSet :=
    heval.preimage_mem_nhds (e'.open_baseSet.mem_nhds hy)
  have hloc := o'.toVectorBundleOrientation.eventually_mapOrientation_eq o'.card_eq e' hy
  simp only [toVectorBundleOrientation_apply, Trivialization.mapOrientation_apply] at hloc
  filter_upwards [hmap, hinv, hbase, heval.eventually hloc] with g hgA ⟨A, hA⟩ hgb hgo
  -- Transported along `A`, the orientation of `o` at `x` is that of `o'` at `f₀ x` read in the
  -- trivialization, which is also that of `o'` at `g x` read there.
  exact isOrientationPreservingAt_of_trivializationAt o o' hgb A
    (fun v ↦ (congrArg (fun K : E →L[ℝ] F ↦ K v) hA).trans
      (fderivWithin_extChartAt_target_apply hn g x hgb v))
    ((hgA A hA).trans ((Orientation.map_trans e₀.toLinearEquiv (e'.linearEquivAt ℝ (f₀ x) hy)
      (o.orientationAt x)).trans ((congrArg _ ho₀).trans (hgo hgb).symm)))

/-- **Reversing orientation at a point is an open condition.** For `1 ≤ n`, the `C^n` maps
`M → N` reversing the orientations `o` and `o'` at `x` form an open set in the weak Whitney
topology. -/
theorem isOpen_setOf_isOrientationReversingAt (hn : 1 ≤ n)
    (o : TauCeti.Manifold.Orientation I M ι) (o' : TauCeti.Manifold.Orientation J N ι) (x : M) :
    IsOpen {f : C^n⟮I, M; J, N⟯ | IsOrientationReversingAt o o' f x} := by
  simpa only [isOrientationPreservingAt_neg_right] using
    isOpen_setOf_isOrientationPreservingAt hn o (-o') x

end ContMDiffMap
