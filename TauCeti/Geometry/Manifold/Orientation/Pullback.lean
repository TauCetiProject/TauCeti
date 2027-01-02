/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# Pulling back orientations

Let `f : M → M'` be a `C¹` map between manifolds with corners whose manifold derivative is
invertible at every point. An orientation `o'` of `M'` pulls back to an orientation of `M`: the
tangent orientation at `x` is the one carried to `o'`'s tangent orientation at `f x` by the
derivative of `f` at `x`. It is the unique orientation of `M` for which `f` preserves orientation
at every point [Lee, Prop. 15.15].

Local diffeomorphisms of class `C^n`, `n ≠ 0`, are the main examples, through
`IsLocalDiffeomorph.isInvertible_mfderiv`. The weaker hypothesis also covers maps that are not
local diffeomorphisms at boundary points, such as the inclusion of a closed ball into its ambient
space, whose image is not open.

The local constancy of the pulled-back tangent orientations holds for any family of orientations
of the tangent spaces of `M'` along `f` that is locally constant in trivializations
(`TauCeti.Manifold.Orientation.eventually_mapOrientation_map_symm_eq`), not only for those of an
orientation of `M'`; this is the form needed for orientations defined fibrewise, such as the
canonical orientation of an orientation double cover.

Conversely, orientations descend along local diffeomorphisms: a family of orientations of the
tangent spaces of `M'` which is carried, near `a`, from an orientation of `M` by the derivative of a
local diffeomorphism `f` at `a` is locally constant near `f a`
(`IsLocalDiffeomorphAt.eventually_mapOrientation_eq`). This is the form needed for orientations of
spaces glued from oriented pieces, such as the connected sum.

## Main definitions

* `TauCeti.Manifold.Orientation.pullback`: the pullback of an orientation along a `C¹` map with
  everywhere invertible derivative.

## Main results

* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback`: `f` preserves orientation
  from the pullback orientation.
* `TauCeti.Manifold.Orientation.eq_pullback_iff`: the pullback is the only orientation from which
  `f` preserves orientation everywhere.
* `TauCeti.Manifold.Orientation.eq_neg_pullback_iff`: its opposite is the only orientation from
  which `f` reverses orientation everywhere.
* `TauCeti.Manifold.Orientation.pullback_id`, `TauCeti.Manifold.Orientation.pullback_comp`:
  functoriality.
* `IsLocalDiffeomorph.orientable`, `Diffeomorph.orientable_iff`: orientability pulls back along
  local diffeomorphisms, and is invariant under diffeomorphisms.
* `IsLocalDiffeomorphAt.eventually_mapOrientation_eq`: tangent orientations carried from an
  orientation by a local diffeomorphism are locally constant.
* `TauCeti.Manifold.Orientation.eventually_isOrientationPreservingAt`,
  `TauCeti.Manifold.Orientation.eventually_isOrientationReversingAt`: a `C¹` map that preserves
  (reverses) orientation at a point does so at every nearby point.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_mem_closure`: a map that is `C¹`
  with invertible derivative at a point of the closure of `s`, and preserves orientation on `s`,
  preserves it at that point.
* `TauCeti.Manifold.Orientation.map_orientationAt_eq_of_mem_closure`: the same for derivatives
  within a set `t` with unique derivatives, for a map that is `C¹` within `t`. A map that is only
  piecewise `C¹` has in general no derivative at the points where the pieces meet, but it has a
  derivative within each piece there.
* `IsPreconnected.isOrientationPreservingAt_iff`: on a preconnected set where a `C¹` map has
  invertible derivative, it preserves orientation at one point exactly when it does at any other.
* `Diffeomorph.isOrientationPreservingAt_iff_of_isPreconnected`: the same for a diffeomorphism.
* `TauCeti.Manifold.Orientation.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`
  and `Diffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`: on a
  preconnected manifold a `C¹` map with invertible derivatives, such as a diffeomorphism, preserves
  the orientations everywhere or reverses them everywhere.
* `TauCeti.Manifold.Orientation.exists_eventually_isOrientationPreservingAt`: a map into the model
  space with invertible derivative at a point, such as a chart, preserves orientations near that
  point for one of the orientations of the model space.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 15.15.
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [FiniteDimensional ℝ E]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] [FiniteDimensional ℝ E']
  {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M'']
  [ChartedSpace H'' M''] [IsManifold I'' 1 M''] [FiniteDimensional ℝ E'']
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Let `f` be a map that is `C¹` at `a` and whose derivative at each `x` near `a` is the
equivalence `D x`, and let `ω x` be an orientation of the tangent space of `M'` at `f x`, locally
constant near `a` when read in the preferred trivialization at `f a`. Then the orientations of the
tangent spaces of `M` obtained by transporting `ω x` back along `D x` are locally constant near `a`
when read in the preferred trivialization at `a`. -/
theorem eventually_mapOrientation_map_symm_eq {f : M → M'} {a : M}
    (hf : ContMDiffAt I I' 1 f a)
    (D : ∀ x, TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
    (hD : ∀ᶠ x in 𝓝 a, (D x : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x)
    (hι : Fintype.card ι = finrank ℝ E)
    (ω : ∀ x, _root_.Orientation ℝ (TangentSpace I' (f x)) ι)
    (hω : ∀ᶠ x in 𝓝 a, ∀ hx : f x ∈ (trivializationAt E' (TangentSpace I') (f a)).baseSet,
      (trivializationAt E' (TangentSpace I') (f a)).mapOrientation ι hx (ω x) =
        (trivializationAt E' (TangentSpace I') (f a)).mapOrientation ι
          (FiberBundle.mem_baseSet_trivializationAt' (f a)) (ω a)) :
    ∀ᶠ x in 𝓝 a, ∀ hx : x ∈ (trivializationAt E (TangentSpace I) a).baseSet,
      (trivializationAt E (TangentSpace I) a).mapOrientation ι hx
          (_root_.Orientation.map ι (D x).symm.toLinearEquiv (ω x)) =
        (trivializationAt E (TangentSpace I) a).mapOrientation ι
          (FiberBundle.mem_baseSet_trivializationAt' a)
          (_root_.Orientation.map ι (D a).symm.toLinearEquiv (ω a)) := by
  set e := trivializationAt E (TangentSpace I) a
  set e' := trivializationAt E' (TangentSpace I') (f a)
  have ha : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' a
  have hfa : f a ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f a)
  -- The derivative read in the two trivializations.
  let T (x : M) (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet) : E ≃L[ℝ] E' :=
    ((e.continuousLinearEquivAt ℝ x hx).symm.trans (D x)).trans
      (e'.continuousLinearEquivAt ℝ (f x) hfx)
  -- Reading in the trivializations transports `ω x` back along `T`.
  have hread (x : M) (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet) :
      e.mapOrientation ι hx (_root_.Orientation.map ι (D x).symm.toLinearEquiv (ω x)) =
        _root_.Orientation.map ι (T x hx hfx).symm.toLinearEquiv
          (e'.mapOrientation ι hfx (ω x)) := by
    have hT : (T x hx hfx).symm = ((e'.continuousLinearEquivAt ℝ (f x) hfx).symm.trans
        (D x).symm).trans (e.continuousLinearEquivAt ℝ x hx) := by
      ext v
      simp only [T, ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.symm_symm]
    rw [hT]
    exact e'.mapOrientation_map_continuousLinearEquiv e hfx hx (D x).symm (ω x)
  let c := inTangentCoordinates I I' id f (mfderiv I I' f) a
  have hc : ContinuousAt c a := (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have hcT (x : M) (hDx : (D x : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x)
      (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet) : c x = (T x hx hfx : E →L[ℝ] E') :=
    inTangentCoordinates_eq_continuousLinearEquivAt_trans (f := id) hx hfx (D x) hDx
  -- In the two trivializations the derivative varies continuously, so near `a` its readings
  -- transport orientations as its reading at `a` does.
  set ω' := e'.mapOrientation ι hfa (ω a)
  have hS := _root_.Orientation.eventually_map_eq_map_of_continuousAt hι
    (_root_.Orientation.map ι (T a ha hfa).symm.toLinearEquiv ω') (L := c) (fun _ ↦ hc)
    (hcT a hD.self_of_nhds ha hfa)
  have hbase : ∀ᶠ x in 𝓝 a, x ∈ e.baseSet := e.open_baseSet.mem_nhds ha
  have hfbase : ∀ᶠ x in 𝓝 a, f x ∈ e'.baseSet :=
    hf.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hfa)
  filter_upwards [hω, hS, hbase, hfbase, hD] with x hωx hSx hx hfx hDx _
  rw [hread x hx hfx, hread a ha hfa, hωx hfx]
  -- `T x` carries the right-hand side to `ω'`, as `T a` does.
  rw [ContinuousLinearEquiv.toLinearEquiv_symm (T x hx hfx), ← _root_.Orientation.map_symm,
    Equiv.symm_apply_eq, hSx (T x hx hfx) (hcT x hDx hx hfx).symm,
    ContinuousLinearEquiv.toLinearEquiv_symm, ← _root_.Orientation.map_symm,
    Equiv.apply_symm_apply]

open Classical in
/-- The pullback of an orientation `o'` of `M'` along a `C¹` map `f : M → M'` whose manifold
derivative is invertible at every point: the tangent orientation at `x` is carried to that of `o'`
at `f x` by the derivative of `f` (`map_orientationAt_pullback`). It is the unique orientation
from which `f` preserves orientation everywhere (`eq_pullback_iff`). For a `C^n` local
diffeomorphism, `n ≠ 0`, invertibility of the derivative is
`IsLocalDiffeomorph.isInvertible_mfderiv`.

The hypothesis `hι` says that `ι` indexes orientations of the model of `M`; it follows from the
invertibility of the derivative unless `M` is empty. -/
def pullback (o' : Orientation I' M' ι) {f : M → M'} (hf : ContMDiff I I' 1 f)
    (hdf : ∀ x, (mfderiv I I' f x).IsInvertible) (hι : Fintype.card ι = finrank ℝ E) :
    Orientation I M ι :=
  -- The model orientation only selects a representative lift, which the quotient forgets.
  ofVectorBundleOrientation
    (((finBasisOfFinrankEq ℝ E hι.symm).reindex (Fintype.equivFin ι).symm).orientation) hι
    ⟨fun x ↦ _root_.Orientation.map ι (hdf x).choose.symm.toLinearEquiv (o'.orientationAt (f x)),
      fun a ↦ by
        have h := o'.toVectorBundleOrientation.eventually_mapOrientation_eq o'.card_eq
          (trivializationAt E' (TangentSpace I') (f a))
          (FiberBundle.mem_baseSet_trivializationAt' (f a))
        simp only [toVectorBundleOrientation_apply] at h
        exact eventually_mapOrientation_map_symm_eq (hf a) (fun x ↦ (hdf x).choose)
          (.of_forall fun x ↦ (hdf x).choose_spec) hι _ ((hf.continuous.tendsto a).eventually h)⟩

variable (o' : Orientation I' M' ι) {f : M → M'} (hf : ContMDiff I I' 1 f)
  (hdf : ∀ x, (mfderiv I I' f x).IsInvertible) (hι : Fintype.card ι = finrank ℝ E)

/-- The derivative of `f` carries the tangent orientations of the pullback orientation to those of
the original orientation. -/
theorem map_orientationAt_pullback (x : M) (D : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
    (hD : (D : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x) :
    _root_.Orientation.map ι D.toLinearEquiv ((o'.pullback hf hdf hι).orientationAt x) =
      o'.orientationAt (f x) := by
  have hDx : (hdf x).choose = D :=
    ContinuousLinearEquiv.coe_injective ((hdf x).choose_spec.trans hD.symm)
  simp only [pullback, orientationAt_ofVectorBundleOrientation, VectorBundleOrientation.coe_mk,
    hDx, ContinuousLinearEquiv.toLinearEquiv_symm, ← _root_.Orientation.map_symm,
    Equiv.apply_symm_apply]

/-- A map preserves orientation at every point from the pullback orientation. -/
@[simp]
theorem isOrientationPreservingAt_pullback (x : M) :
    IsOrientationPreservingAt (o'.pullback hf hdf hι) o' f x :=
  (isOrientationPreservingAt_iff_of_coe_eq _ o' f x (hdf x).choose (hdf x).choose_spec).mpr
    (map_orientationAt_pullback o' hf hdf hι x _ (hdf x).choose_spec)

/-- The pullback orientation is the only orientation from which `f` preserves orientation at
every point. -/
theorem eq_pullback_iff {o : Orientation I M ι} :
    o = o'.pullback hf hdf hι ↔ ∀ x, IsOrientationPreservingAt o o' f x := by
  refine ⟨fun h ↦ h ▸ isOrientationPreservingAt_pullback o' hf hdf hι, fun h ↦ ?_⟩
  ext x
  obtain ⟨D, hD, hx⟩ := (isOrientationPreservingAt_iff o o' f x).mp (h x)
  apply (_root_.Orientation.map ι D.toLinearEquiv).injective
  rw [hx, map_orientationAt_pullback o' hf hdf hι x D hD]

/-- Two orientations with the same pullback along `f` agree at every point of the range of `f`. -/
theorem orientationAt_eq_of_pullback_eq {p' : Orientation I' M' ι}
    (h : o'.pullback hf hdf hι = p'.pullback hf hdf hι) (x : M) :
    o'.orientationAt (f x) = p'.orientationAt (f x) :=
  (isOrientationPreservingAt_pullback o' hf hdf hι x).orientationAt_eq
    (h ▸ isOrientationPreservingAt_pullback p' hf hdf hι x)

/-- The opposite of the pullback orientation is the only orientation from which `f` reverses
orientation at every point. -/
theorem eq_neg_pullback_iff {o : Orientation I M ι} :
    o = -o'.pullback hf hdf hι ↔ ∀ x, IsOrientationReversingAt o o' f x := by
  rw [← neg_eq_iff_eq_neg, eq_pullback_iff]
  simp only [isOrientationPreservingAt_neg_left]

/-- Pulling back the opposite orientation gives the opposite of the pullback orientation. -/
@[simp]
theorem pullback_neg : (-o').pullback hf hdf hι = -o'.pullback hf hdf hι :=
  (eq_neg_pullback_iff o' hf hdf hι).mpr fun x ↦
    (isOrientationPreservingAt_neg_right _ o' f x).mp
      (isOrientationPreservingAt_pullback (-o') hf hdf hι x)

/-- Pulling back along the identity does nothing. -/
@[simp]
theorem pullback_id (o : Orientation I M ι) (hf : ContMDiff I I 1 (id : M → M))
    (hdf : ∀ x, (mfderiv I I (id : M → M) x).IsInvertible) (hι : Fintype.card ι = finrank ℝ E) :
    o.pullback hf hdf hι = o :=
  ((eq_pullback_iff o hf hdf hι).mpr (isOrientationPreservingAt_id o)).symm

/-- Pulling back along a composite is pulling back successively. -/
theorem pullback_comp (o'' : Orientation I'' M'' ι) {g : M' → M''} (hg : ContMDiff I' I'' 1 g)
    (hdg : ∀ y, (mfderiv I' I'' g y).IsInvertible) (hι' : Fintype.card ι = finrank ℝ E') :
    (o''.pullback hg hdg hι').pullback hf hdf hι =
      o''.pullback (hg.comp hf) (fun x ↦ isInvertible_mfderiv_comp (hdg (f x)) (hdf x)) hι :=
  (eq_pullback_iff o'' (hg.comp hf) _ hι).mpr fun x ↦
    (isOrientationPreservingAt_pullback o'' hg hdg hι' (f x)).comp
      (isOrientationPreservingAt_pullback _ hf hdf hι x)

/-- **Orientability pulls back along local diffeomorphisms.** If `f : M → M'` is a `C^n` local
diffeomorphism, `n ≠ 0`, and `M'` is orientable, then so is `M`. -/
theorem _root_.IsLocalDiffeomorph.orientable {n : WithTop ℕ∞} {f : M → M'}
    (hf : IsLocalDiffeomorph I I' n f) (hn : n ≠ 0) [Orientable I' M'] : Orientable I M := by
  obtain h | ⟨⟨a⟩⟩ := isEmpty_or_nonempty M
  · obtain ⟨o⟩ := Orientable.nonempty_orientation (I := I) (M := H)
    exact ⟨⟨o.pullback (f := (isEmptyElim : M → H)) (fun x ↦ isEmptyElim x)
      (fun x ↦ isEmptyElim x) (by simp)⟩⟩
  obtain ⟨o⟩ := Orientable.nonempty_orientation (I := I') (M := M')
  have h := (hf.mfderivToContinuousLinearEquiv hn a).toLinearEquiv.finrank_eq
  exact ⟨⟨(o.reindex (finCongr h.symm)).pullback (hf.contMDiff.of_le
    (ENat.one_le_iff_ne_zero_withTop.mpr hn)) (hf.isInvertible_mfderiv hn) (by simp)⟩⟩

/-- **Orientability is invariant under diffeomorphisms.** -/
theorem _root_.Diffeomorph.orientable_iff {n : WithTop ℕ∞} (e : M ≃ₘ^n⟮I, I'⟯ M') (hn : n ≠ 0) :
    Orientable I M ↔ Orientable I' M' :=
  ⟨fun _ ↦ e.symm.isLocalDiffeomorph.orientable hn, fun _ ↦ e.isLocalDiffeomorph.orientable hn⟩

omit [FiniteDimensional ℝ E'] in
/-- **Orientations descend along local diffeomorphisms.** Let `f : M → M'` be a `C^n` local
diffeomorphism at `a`, `n ≠ 0`, and let `ω y` be an orientation of the tangent space of `M'` at
each `y`. If near `a` the derivative of `f` carries the tangent orientations of an orientation `o`
of `M` to `ω`, then `ω` is locally constant near `f a` when read in the preferred trivialization
at `f a`. -/
theorem _root_.IsLocalDiffeomorphAt.eventually_mapOrientation_eq {n : WithTop ℕ∞} [NeZero n]
    {f : M → M'} {a : M} (hf : IsLocalDiffeomorphAt I I' n f a) (o : Orientation I M ι)
    (ω : ∀ y, _root_.Orientation ℝ (TangentSpace I' y) ι)
    (hω : ∀ᶠ x in 𝓝 a, ∃ D : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x),
      (D : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x ∧
        _root_.Orientation.map ι D.toLinearEquiv (o.orientationAt x) = ω (f x)) :
    ∀ᶠ y in 𝓝 (f a), ∀ hy : y ∈ (trivializationAt E' (TangentSpace I') (f a)).baseSet,
      (trivializationAt E' (TangentSpace I') (f a)).mapOrientation ι hy (ω y) =
        (trivializationAt E' (TangentSpace I') (f a)).mapOrientation ι
          (FiberBundle.mem_baseSet_trivializationAt' (f a)) (ω (f a)) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hn1 : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  -- The model space of `M'` is linearly equivalent to that of `M` through the derivative of `f`.
  have : FiniteDimensional ℝ E' :=
    LinearEquiv.finiteDimensional (hf.mfderivToContinuousLinearEquiv hn).toLinearEquiv
  set g := hf.localInverse
  have hga : g (f a) = a := hf.localInverse_left_inv hf.localInverse_mem_target
  have hg : ContinuousAt g (f a) := hf.continuousAt_localInverse
  have hgt : Tendsto g (𝓝 (f a)) (𝓝 a) := by
    have := hg.tendsto
    rwa [hga] at this
  have hsrc : ∀ᶠ y in 𝓝 (f a), y ∈ g.source :=
    hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source
  -- The derivative of the local inverse `g`, an equivalence at every point of its source; off the
  -- source any equivalence will do, and we use the one at `f a`.
  classical
  let D : ∀ y, TangentSpace I' y ≃L[ℝ] TangentSpace I (g y) := fun y ↦
    if hy : y ∈ g.source then (g.isLocalDiffeomorphAt I' I n hy).mfderivToContinuousLinearEquiv hn
    else hf.localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv hn
  have hD : ∀ᶠ y in 𝓝 (f a), (D y : TangentSpace I' y →L[ℝ] TangentSpace I (g y)) =
      mfderiv I' I g y := hsrc.mono fun y hy ↦ by simp [D, hy]
  have hι : Fintype.card ι = finrank ℝ E' :=
    o.card_eq.trans (hf.mfderivToContinuousLinearEquiv hn).toLinearEquiv.finrank_eq
  -- Read back along `g`, the tangent orientations of `o` are locally constant near `f a`.
  have hloc := o.toVectorBundleOrientation.eventually_mapOrientation_eq o.card_eq
    (trivializationAt E (TangentSpace I) (g (f a)))
    (FiberBundle.mem_baseSet_trivializationAt' (g (f a)))
  simp only [toVectorBundleOrientation_apply] at hloc
  have hback := eventually_mapOrientation_map_symm_eq (hf.contMDiffAt_localInverse.of_le hn1)
    D hD hι (fun y ↦ o.orientationAt (g y)) (hg.tendsto.eventually hloc)
  -- Near `f a`, reading `o` back along `g` gives `ω`, since `D y` inverts the derivative of `f`.
  have hkey : ∀ᶠ y in 𝓝 (f a), _root_.Orientation.map ι (D y).symm.toLinearEquiv
      (o.orientationAt (g y)) = ω y := by
    filter_upwards [hsrc, hD, hgt.eventually hω, hgt.eventually ((contMDiffAt_iff_contMDiffAt_nhds
      (by simp)).1 (hf.contMDiffAt.of_le hn1))] with y hy hDy ⟨D₀, hD₀, hmap⟩ hfy
    have hfg : f (g y) = y := hf.localInverse_right_inv hy
    have hfd : MDifferentiableAt I I' f (g y) := hfy.mdifferentiableAt one_ne_zero
    have hgd : MDifferentiableAt I' I g y :=
      (g.isLocalDiffeomorphAt I' I n hy).mdifferentiableAt hn
    have hcomp : (mfderiv I I' f (g y)).comp (mfderiv I' I g y) = ContinuousLinearMap.id ℝ _ := by
      rw [← mfderiv_comp y hfd hgd, (Filter.eventuallyEq_of_mem
        (hf.localInverse_open_source.mem_nhds hy) hf.localInverse_eqOn_right).mfderiv_eq,
        mfderiv_id]
      -- `EventuallyEq.mfderiv_eq` composes with `tangentSpaceCast`, the identification of the
      -- tangent spaces at `y` and `f (g y)`, which is the identity map.
      rfl
    have hinv : (D y).symm.toLinearEquiv = D₀.toLinearEquiv := by
      ext v
      obtain ⟨w, rfl⟩ := (D y).surjective v
      have := congrArg (fun L ↦ L w) hcomp
      simp only [ContinuousLinearMap.comp_apply] at this
      have h : (D₀ : TangentSpace I (g y) →L[ℝ] TangentSpace I' (f (g y)))
          ((D y : TangentSpace I' y →L[ℝ] TangentSpace I (g y)) w) = w := by
        rw [hD₀, hDy]
        exact this
      exact ((D y).symm_apply_apply w).trans h.symm
    have hωy : ω (f (g y)) = ω y := by rw [hfg]
    exact (congrArg (fun L ↦ _root_.Orientation.map ι L (o.orientationAt (g y))) hinv).trans
      (hmap.trans hωy)
  filter_upwards [hback, hkey] with y hby hky hy
  rw [← hky, hby hy, hkey.self_of_nhds]

/-- **Orientation preservation is an open condition.** If a map `f` that is `C¹` at `a` preserves
the orientations `o` and `o'` at `a`, then it preserves them at every point near `a`. -/
theorem eventually_isOrientationPreservingAt {f : M → M'} {a : M} (hf : ContMDiffAt I I' 1 f a)
    {o : Orientation I M ι} {o' : Orientation I' M' ι}
    (ho : IsOrientationPreservingAt o o' f a) :
    ∀ᶠ x in 𝓝 a, IsOrientationPreservingAt o o' f x := by
  classical
  -- Near `a` the derivative stays invertible, since `M` and `M'` have the same dimension.
  have hdim : finrank ℝ E = finrank ℝ E' := o.card_eq.symm.trans o'.card_eq
  have hinv : ∀ᶠ x in 𝓝 a, (mfderiv I I' f x).IsInvertible :=
    (((isRegularPoint_iff_isInvertible_mfderiv hdim).mpr ho.isInvertible_mfderiv
      ).eventually_isRegularPoint hf le_rfl).mono fun x hx ↦
        (isRegularPoint_iff_isInvertible_mfderiv hdim).mp hx
  -- The derivative of `f` as an equivalence at the points where it is invertible; elsewhere any
  -- equivalence will do, and we use the one at `a`.
  let D : ∀ x, TangentSpace I x ≃L[ℝ] TangentSpace I' (f x) := fun x ↦
    if hx : (mfderiv I I' f x).IsInvertible then hx.choose
    else ho.isInvertible_mfderiv.choose
  have hD : ∀ᶠ x in 𝓝 a, (D x : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) =
      mfderiv I I' f x := hinv.mono fun x hx ↦ by
        simp only [D, hx, ↓reduceDIte]; exact hx.choose_spec
  -- Both `o` and the orientations read back from `o'` along `D` are locally constant near `a`
  -- in the preferred trivialization at `a`, and they agree at `a`.
  have h' := o'.toVectorBundleOrientation.eventually_mapOrientation_eq o'.card_eq
    (trivializationAt E' (TangentSpace I') (f a)) (FiberBundle.mem_baseSet_trivializationAt' (f a))
  simp only [toVectorBundleOrientation_apply] at h'
  have hback := eventually_mapOrientation_map_symm_eq hf D hD o.card_eq
    (fun x ↦ o'.orientationAt (f x)) ((hf.continuousAt.tendsto).eventually h')
  have hloc := o.toVectorBundleOrientation.eventually_mapOrientation_eq o.card_eq
    (trivializationAt E (TangentSpace I) a) (FiberBundle.mem_baseSet_trivializationAt' a)
  simp only [toVectorBundleOrientation_apply] at hloc
  have ha : _root_.Orientation.map ι (D a).symm.toLinearEquiv (o'.orientationAt (f a)) =
      o.orientationAt a := by
    rw [ContinuousLinearEquiv.toLinearEquiv_symm, ← _root_.Orientation.map_symm,
      Equiv.symm_apply_eq]
    exact ((isOrientationPreservingAt_iff_of_coe_eq o o' f a (D a) hD.self_of_nhds).mp ho).symm
  filter_upwards [hback, hloc, hD,
    (trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' a)] with x hbx hlx hDx hx
  refine (isOrientationPreservingAt_iff_of_coe_eq o o' f x (D x) hDx).mpr ?_
  have h₁ := hbx hx
  rw [ha, ← hlx hx] at h₁
  have h := ((trivializationAt E (TangentSpace I) a).mapOrientation ι hx).injective h₁
  rw [ContinuousLinearEquiv.toLinearEquiv_symm, ← _root_.Orientation.map_symm] at h
  exact (Equiv.symm_apply_eq _).mp h |>.symm

/-- **Orientation reversal is an open condition.** If a map `f` that is `C¹` at `a` reverses the
orientations `o` and `o'` at `a`, then it reverses them at every point near `a`. -/
theorem eventually_isOrientationReversingAt {f : M → M'} {a : M} (hf : ContMDiffAt I I' 1 f a)
    {o : Orientation I M ι} {o' : Orientation I' M' ι}
    (ho : IsOrientationReversingAt o o' f a) :
    ∀ᶠ x in 𝓝 a, IsOrientationReversingAt o o' f x := by
  simpa only [isOrientationPreservingAt_neg_right] using
    eventually_isOrientationPreservingAt hf ((isOrientationPreservingAt_neg_right o o' f a).mpr ho)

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
        e'.mapOrientation ι hfx (_root_.Orientation.map ι A.toLinearEquiv (o.orientationAt x)) :=
    (e.mapOrientation_map_continuousLinearEquiv e' hx hfx A (o.orientationAt x)).symm
  -- In the trivializations the derivative within `t` varies continuously.
  let c := inTangentCoordinates I I' id f (mfderivWithin I I' f t) a
  have hc : ContinuousWithinAt c t a :=
    (hf.mfderivWithin_const (m := 0) (by simp) hat ht).continuousWithinAt
  have hcT (x : M) (hx : x ∈ e.baseSet) (hfx : f x ∈ e'.baseSet)
      (A : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
      (hA : (A : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderivWithin I I' f t x) :
      c x = (T x hx hfx A : E →L[ℝ] E') :=
    inTangentCoordinates_eq_continuousLinearEquivAt_trans (f := id) hx hfx A hA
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

/-- **Orientation preservation extends to the closure.** A map `f` that is `C¹` with invertible
derivative at a point `a` of the closure of `s` preserves the orientations `o` and `o'` at `a` once
it preserves them at every point of `s`. -/
theorem isOrientationPreservingAt_of_mem_closure {f : M → M'} {s : Set M} {a : M}
    (ha : a ∈ closure s) (hf : ContMDiffAt I I' 1 f a) (hd : (mfderiv I I' f a).IsInvertible)
    {o : Orientation I M ι} {o' : Orientation I' M' ι}
    (h : ∀ x ∈ s, IsOrientationPreservingAt o o' f x) : IsOrientationPreservingAt o o' f a := by
  obtain ⟨e, he⟩ := hd
  refine (isOrientationPreservingAt_iff_of_coe_eq o o' f a e he).2 ?_
  refine map_orientationAt_eq_of_mem_closure uniqueMDiffOn_univ (Set.subset_univ s) (Set.mem_univ a)
    ha hf.contMDiffWithinAt o o' (fun x hx ↦ ?_) e (by rw [mfderivWithin_univ, he])
  simpa only [mfderivWithin_univ] using (isOrientationPreservingAt_iff o o' f x).1 (h x hx)

/-- **Orientation preservation is constant on preconnected sets.** If a map `f` is `C¹` with
invertible derivative at every point of a preconnected set `s`, then it preserves the orientations
`o` and `o'` at one point of `s` exactly when it does at any other: the points where it preserves
them and those where it reverses them cover `s`, and both conditions are open. -/
theorem _root_.IsPreconnected.isOrientationPreservingAt_iff {f : M → M'} {s : Set M}
    (hs : IsPreconnected s) (hf : ∀ x ∈ s, ContMDiffAt I I' 1 f x)
    (hd : ∀ x ∈ s, (mfderiv I I' f x).IsInvertible) (o : Orientation I M ι)
    (o' : Orientation I' M' ι) {a b : M} (ha : a ∈ s) (hb : b ∈ s) :
    IsOrientationPreservingAt o o' f a ↔ IsOrientationPreservingAt o o' f b := by
  -- The interiors of the two conditions are open, disjoint, and cover `s`.
  have hcover : s ⊆ {x | ∀ᶠ y in 𝓝 x, IsOrientationPreservingAt o o' f y} ∪
      {x | ∀ᶠ y in 𝓝 x, IsOrientationReversingAt o o' f y} := fun x hx ↦ by
    obtain ⟨e, he⟩ := hd x hx
    rcases isOrientationPreservingAt_or_isOrientationReversingAt o o' f x e he with h | h
    · exact .inl (eventually_isOrientationPreservingAt (hf x hx) h)
    · exact .inr (eventually_isOrientationReversingAt (hf x hx) h)
  have hdisj : Disjoint {x | ∀ᶠ y in 𝓝 x, IsOrientationPreservingAt o o' f y}
      {x | ∀ᶠ y in 𝓝 x, IsOrientationReversingAt o o' f y} :=
    Set.disjoint_left.2 fun x h h' ↦
      not_isOrientationPreservingAt_and_isOrientationReversingAt o o' f x
        ⟨h.self_of_nhds, h'.self_of_nhds⟩
  rcases hs.subset_or_subset isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds hdisj
    hcover with h | h
  · exact iff_of_true (h ha).self_of_nhds (h hb).self_of_nhds
  · exact iff_of_false
      (fun h' ↦ not_isOrientationPreservingAt_and_isOrientationReversingAt o o' f a
        ⟨h', (h ha).self_of_nhds⟩)
      (fun h' ↦ not_isOrientationPreservingAt_and_isOrientationReversingAt o o' f b
        ⟨h', (h hb).self_of_nhds⟩)

/-- On a preconnected manifold `M`, a `C¹` map with invertible derivative at every point either
preserves the orientations `o` and `o'` at every point or reverses them at every point. -/
theorem forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt [PreconnectedSpace M]
    {f : M → M'} (hf : ContMDiff I I' 1 f) (hdf : ∀ x, (mfderiv I I' f x).IsInvertible)
    (o : Orientation I M ι) (o' : Orientation I' M' ι) :
    (∀ x, IsOrientationPreservingAt o o' f x) ∨ ∀ x, IsOrientationReversingAt o o' f x := by
  refine or_iff_not_imp_left.2 fun h x ↦ ?_
  obtain ⟨x₀, hx₀⟩ := not_forall.1 h
  obtain ⟨e, he⟩ := hdf x
  exact (isOrientationPreservingAt_or_isOrientationReversingAt o o' f x e he).resolve_left fun hx ↦
    hx₀ ((isPreconnected_univ.isOrientationPreservingAt_iff (fun _ _ ↦ hf.contMDiffAt)
      (fun y _ ↦ hdf y) o o' (Set.mem_univ x) (Set.mem_univ x₀)).1 hx)

/-- **A map into the model space preserves orientations near a point, for an orientation of the
model space.** If `g : M → E` is `C¹` at `a` with invertible derivative there, then for some
orientation `oE` of `E`, `g` preserves the orientations `o` and `oE` at every point near `a`: the
constant orientation of `E` given by the image of `o` at `a`. -/
theorem exists_eventually_isOrientationPreservingAt {g : M → E} {a : M}
    (hg : ContMDiffAt I 𝓘(ℝ, E) 1 g a) (hd : (mfderiv I 𝓘(ℝ, E) g a).IsInvertible)
    (o : Orientation I M ι) :
    ∃ oE : Orientation 𝓘(ℝ, E) E ι, ∀ᶠ x in 𝓝 a, IsOrientationPreservingAt o oE g x := by
  obtain ⟨e, he⟩ := hd
  refine ⟨model (I := 𝓘(ℝ, E))
    (_root_.Orientation.map ι e.toLinearEquiv (o.orientationAt a) : _root_.Orientation ℝ E ι)
    o.card_eq, eventually_isOrientationPreservingAt hg
      ((isOrientationPreservingAt_iff_of_coe_eq _ _ g a e he).2 (orientationAt_model _ _ _).symm)⟩

end TauCeti.Manifold.Orientation

namespace Diffeomorph

open Set TauCeti.Manifold.Orientation
open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N]
  {ι : Type*} [Fintype ι] {n : ℕ∞ω}

/-- On a preconnected set `s`, a `C^n` diffeomorphism, `n ≠ 0`, preserves the orientations `o` and
`o'` at one point of `s` exactly when it does at any other. -/
theorem isOrientationPreservingAt_iff_of_isPreconnected (Φ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    {s : Set M} (hs : IsPreconnected s) (o : TauCeti.Manifold.Orientation I M ι)
    (o' : TauCeti.Manifold.Orientation J N ι) {a b : M} (ha : a ∈ s) (hb : b ∈ s) :
    IsOrientationPreservingAt o o' Φ a ↔ IsOrientationPreservingAt o o' Φ b :=
  hs.isOrientationPreservingAt_iff
    (fun _ _ ↦ (Φ.contMDiff.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)).contMDiffAt)
    (fun _ _ ↦ Φ.isInvertible_mfderiv hn) o o' ha hb

variable [PreconnectedSpace M]

/-- On a preconnected manifold `M`, a `C^n` diffeomorphism onto `N`, `n ≠ 0`, either preserves
the orientations `o` and `o'` at every point or reverses them at every point. -/
theorem forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
    (Φ : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (o : TauCeti.Manifold.Orientation I M ι)
    (o' : TauCeti.Manifold.Orientation J N ι) :
    (∀ x, IsOrientationPreservingAt o o' Φ x) ∨ ∀ x, IsOrientationReversingAt o o' Φ x :=
  TauCeti.Manifold.Orientation.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
    (Φ.contMDiff.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn))
    (fun _ ↦ Φ.isInvertible_mfderiv hn) o o'

/-- A `C^n` diffeomorphism of a preconnected manifold, `n ≠ 0`, outside `Diff⁺(M)` reverses the
orientation at every point. -/
theorem isOrientationReversingAt_of_notMem_orientationPreservingSubgroup {hn : n ≠ 0}
    {o : TauCeti.Manifold.Orientation I M ι} {Φ : TauCeti.Diff I M n}
    (h : Φ ∉ orientationPreservingSubgroup hn o) (x : M) :
    IsOrientationReversingAt o o Φ x :=
  (Φ.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt hn o o).resolve_left
    (mt mem_orientationPreservingSubgroup_iff.2 h) x

end Diffeomorph
