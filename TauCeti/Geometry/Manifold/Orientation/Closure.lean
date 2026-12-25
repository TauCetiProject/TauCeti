/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# Orientations and derivatives within a set

Let `f : M → M'` be a map between oriented manifolds which is `C¹` within a set `t` with unique
derivatives, for instance a closed top simplex of a smooth triangulation of `M`. The derivative of
`f` within `t` is continuous, so if it is invertible at a point `a ∈ t` and carries the orientation
of `M` to that of `M'` at points of `t` accumulating at `a`, then it does so at `a`. This is the
form for derivatives within a set of
`TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_mem_closure`, which asks for a map that
is `C¹` in a neighbourhood of `a`. A map that is only piecewise `C¹` has in general no derivative at
the points where the pieces meet, but it has a derivative within each piece there.

## Main results

* `TauCeti.Manifold.Orientation.map_orientationAt_eq_of_mem_closure`: if the derivatives of `f`
  within `t` at the points of `s ⊆ t` carry the one orientation to the other, so does an invertible
  derivative of `f` within `t` at a point of `t` in the closure of `s`.
-/

public section

open Bundle Filter Module Set
open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [FiniteDimensional ℝ E]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] [FiniteDimensional ℝ E']
  {ι : Type*} [Fintype ι]

/-- **Orientation preservation extends to the closure within a set.** Let `f` be `C¹` within a set
`t` with unique derivatives, at a point `a ∈ t` in the closure of `s ⊆ t`, and suppose that at every
point of `s` the derivative of `f` within `t` is an equivalence carrying the orientation `o` to
`o'`. If the derivative of `f` within `t` at `a` is an equivalence `D`, then `D` carries `o` to `o'`
as well. -/
theorem map_orientationAt_eq_of_mem_closure {f : M → M'} {s t : Set M} {a : M}
    (ht : UniqueMDiffOn I t) (hst : s ⊆ t) (hat : a ∈ t) (ha : a ∈ closure s)
    (hf : ContMDiffWithinAt I I' 1 f t a) (o : Orientation I M ι) (o' : Orientation I' M' ι)
    (h : ∀ x ∈ s, ∃ D : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x),
      (D : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderivWithin I I' f t x ∧
        _root_.Orientation.map ι D.toLinearEquiv (o.orientationAt x) = o'.orientationAt (f x))
    (D : TangentSpace I a ≃L[ℝ] TangentSpace I' (f a))
    (hD : (D : TangentSpace I a →L[ℝ] TangentSpace I' (f a)) = mfderivWithin I I' f t a) :
    _root_.Orientation.map ι D.toLinearEquiv (o.orientationAt a) = o'.orientationAt (f a) := by
  set e := trivializationAt E (TangentSpace I) a
  set e' := trivializationAt E' (TangentSpace I') (f a)
  have hae : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' a
  have hfa : f a ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f a)
  -- An equivalence of tangent spaces read in the two trivializations.
  let T (x : M) (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet)
      (A : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x)) : E ≃L[ℝ] E' :=
    ((e.continuousLinearEquivAt ℝ x hx).symm.trans A).trans
      (e'.continuousLinearEquivAt ℝ (f x) hfx)
  have hread (x : M) (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet)
      (A : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x)) :
      _root_.Orientation.map ι (T x hx hfx A).toLinearEquiv
          (e.mapOrientation ι hx (o.orientationAt x)) =
        e'.mapOrientation ι hfx (_root_.Orientation.map ι A.toLinearEquiv (o.orientationAt x)) := by
    rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply,
      ← _root_.Orientation.map_trans, ← _root_.Orientation.map_trans]
    exact congrArg (fun L ↦ _root_.Orientation.map ι L (o.orientationAt x))
      (LinearEquiv.ext fun v ↦ by simp [T, e.symm_apply_apply_mk hx])
  -- In the trivializations the derivative within `t` varies continuously.
  let c := inTangentCoordinates I I' id f (mfderivWithin I I' f t) a
  have hc : ContinuousWithinAt c t a :=
    (hf.mfderivWithin_const (m := 0) (by simp) hat ht).continuousWithinAt
  have hcT (x : M) (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet)
      (A : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
      (hA : (A : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderivWithin I I' f t x) :
      c x = (T x hx hfx A : E →L[ℝ] E') := by
    simp only [c, inTangentCoordinates, id]
    rw [ContinuousLinearMap.inCoordinates_eq hx hfx]
    ext v
    simp [T, ← hA, e, e']
  -- So near `a` its readings transport orientations as its reading at `a` does.
  have hS := (hc.tendsto.mono_left (nhdsWithin_mono a hst)).eventually
    (_root_.Orientation.eventually_map_eq_map_of_continuousAt o.card_eq
      (e.mapOrientation ι hae (o.orientationAt a)) (L := id) (fun _ ↦ continuousAt_id)
      (hcT a hae hfa D hD))
  have hM := o.toVectorBundleOrientation.eventually_mapOrientation_eq o.card_eq e hae
  have hM' := o'.toVectorBundleOrientation.eventually_mapOrientation_eq o'.card_eq e' hfa
  simp only [toVectorBundleOrientation_apply] at hM hM'
  have hfs : Tendsto f (𝓝[s] a) (𝓝 (f a)) :=
    hf.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono a hst)
  have : (𝓝[s] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ha
  obtain ⟨x, hxs, hxS, hxM, hxM', hx, hfx⟩ := (eventually_mem_nhdsWithin.and <| hS.and <|
    (hM.filter_mono nhdsWithin_le_nhds).and <| (hfs.eventually hM').and <|
    ((e.open_baseSet.eventually_mem hae).filter_mono nhdsWithin_le_nhds).and
      (hfs.eventually (e'.open_baseSet.mem_nhds hfa))).exists
  obtain ⟨A, hA, hAo⟩ := h x hxs
  refine (e'.mapOrientation ι hfa).injective ?_
  rw [← hread a hae hfa D, ← hxS (T x hx hfx A) (hcT x hx hfx A hA).symm, ← hxM hx,
    hread x hx hfx A, hAo, hxM' hfx]

end TauCeti.Manifold.Orientation
