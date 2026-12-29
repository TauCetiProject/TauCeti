/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Instances.Quotient

/-!
# Orientations of quotient manifolds

Let a group `G` act freely and properly discontinuously by `C¹` maps on a manifold `M`, so that the
orbit space `M ⧸ G` is a manifold and the orbit projection `π : M → M ⧸ G` is a local
diffeomorphism (`TauCeti.isLocalDiffeomorph_quotientMk`). If every element of `G` preserves an
orientation `o` of `M`, then `o` descends to an orientation `o.quotient ho` of `M ⧸ G`
(`TauCeti.Manifold.Orientation.quotient`): its tangent orientation at the orbit of `x` is the image
of the tangent orientation of `o` at `x` under the derivative of `π`. This does not depend on the
point `x` of the orbit, because `π ∘ (g • ·) = π` and `g • ·` carries the tangent orientation of `o`
at `x` to that at `g • x`. The tangent orientations are locally constant since `π` is a local
diffeomorphism (`IsLocalDiffeomorphAt.eventually_mapOrientation_eq`).

The descended orientation is characterised by the orbit projection preserving orientation at every
point (`TauCeti.Manifold.Orientation.eq_quotient_iff`). This is how the mapping torus of an
orientation-preserving diffeomorphism is oriented. The same holds for additive actions
(`TauCeti.Manifold.Orientation.addQuotient`), such as the translations of a vector space by a
lattice, which orient the flat torus.

## Main definitions

* `TauCeti.Manifold.Orientation.quotient o ho`: the orientation of `M ⧸ G` descended from an
  orientation `o` of `M` preserved by every element of `G`.
* `TauCeti.Manifold.Orientation.addQuotient o ho`: the same for an additive action.

## Main results

* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_quotientMk`: the orbit projection
  preserves orientation from `o` to the descended orientation.
* `TauCeti.Manifold.Orientation.eq_quotient_iff`: the descended orientation is the only orientation
  of `M ⧸ G` from which the orbit projection preserves orientation everywhere.
* `TauCeti.Manifold.Orientation.pullback_quotient`, `TauCeti.Manifold.Orientation.quotient_neg`:
  the descended orientation pulls back to `o`, and descent commutes with negation.
* `TauCeti.Manifold.Orientation.forall_isOrientationPreservingAt_smul_iff_exists`: `o` descends to
  `M ⧸ G` exactly when every element of `G` preserves it.
* `TauCeti.Manifold.Orientation.nonempty_orientation_quotient_iff`,
  `TauCeti.Manifold.Orientation.orientable_quotient_iff_forall_isOrientationPreservingAt`: for
  connected `M`, the orbit space is orientable exactly when every element of `G` preserves `o`.
* `TauCeti.Manifold.Orientation.eq_quotient_or_eq_neg_quotient`: for connected `M`, the only
  orientations of the orbit space are then the descended one and its negative.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 15 (orientations and local diffeomorphisms) and
  Chapter 21 (quotients by discrete group actions).
-/

public section

noncomputable section

open Filter Module
open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M]
  [LocallyCompactSpace M] {ι : Type*} [Fintype ι]

local notation "π" => Quotient.mk (MulAction.orbitRel G M)

/-- The derivative of the orbit projection at `x`, as a continuous linear equivalence. -/
@[to_additive addQuotientMkDerivEquiv /-- The derivative of the additive orbit projection at `x`,
as a continuous linear equivalence. -/]
private def quotientMkDerivEquiv (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I (π x) :=
  (isLocalDiffeomorph_quotientMk (G := G) (I := I) (n := 1) x).mfderivToContinuousLinearEquiv
    one_ne_zero

omit [FiniteDimensional ℝ E] in
@[to_additive coe_addQuotientMkDerivEquiv]
private theorem coe_quotientMkDerivEquiv (x : M) :
    (quotientMkDerivEquiv (G := G) (I := I) x : TangentSpace I x →L[ℝ] TangentSpace I (π x)) =
      mfderiv I I π x :=
  IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe _ _

variable (o : Orientation I M ι) (ho : ∀ (g : G) x, IsOrientationPreservingAt o o (g • ·) x)
include ho

/-- Over a point of the orbit space, the derivatives of the orbit projection carry the tangent
orientations of `o` at any two points of the orbit to the same orientation. -/
@[to_additive map_addQuotientMkDerivEquiv_eq]
private theorem map_quotientMkDerivEquiv_eq {x x' : M} (h : π x = π x') :
    _root_.Orientation.map ι (quotientMkDerivEquiv (G := G) (I := I) x).toLinearEquiv
        (o.orientationAt x) =
      _root_.Orientation.map ι (quotientMkDerivEquiv (G := G) (I := I) x').toLinearEquiv
        (o.orientationAt x') := by
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h.symm)
  obtain ⟨D, hD, hDo⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp (ho g x)
  have hcomp :
      D.toLinearEquiv.trans (quotientMkDerivEquiv (G := G) (I := I) (g • x)).toLinearEquiv =
        (quotientMkDerivEquiv (G := G) (I := I) x).toLinearEquiv := by
    ext v
    have := mfderiv_quotientMk_smul_apply (G := G) (I := I) (n := 1) one_ne_zero
      ((isLocalDiffeomorph_quotientMk (G := G) (I := I) (n := 1) (g • x)).mdifferentiableAt
        one_ne_zero) v
    rw [← hD, ← coe_quotientMkDerivEquiv, ← coe_quotientMkDerivEquiv] at this
    exact this
  rw [← hDo, ← _root_.Orientation.map_trans, hcomp]
  -- The two sides differ only in how the tangent space at the common orbit is written.
  rfl

open Classical in
/-- The tangent orientations of the descended orientation: at an orbit `y`, the image of the
tangent orientation of `o` at a chosen point of `y` under the derivative of the orbit
projection. -/
@[to_additive addQuotientOrientationAt]
private def quotientOrientationAt (y : MulAction.orbitRel.Quotient G M) :
    _root_.Orientation ℝ (TangentSpace I y) ι :=
  -- The tangent spaces at `y` and at the orbit of its chosen point are both the model space.
  _root_.Orientation.map ι (quotientMkDerivEquiv (G := G) (I := I) y.out).toLinearEquiv
    (o.orientationAt y.out)

/-- The derivative of the orbit projection at `x` carries the tangent orientation of `o` at `x`
to the descended tangent orientation at the orbit of `x`. -/
@[to_additive map_addQuotientMkDerivEquiv_eq_addQuotientOrientationAt]
private theorem map_quotientMkDerivEquiv_eq_quotientOrientationAt (x : M) :
    _root_.Orientation.map ι (quotientMkDerivEquiv (G := G) (I := I) x).toLinearEquiv
        (o.orientationAt x) = quotientOrientationAt o (π x) :=
  map_quotientMkDerivEquiv_eq o ho (Quotient.out_eq _).symm

open Classical in
/-- The orientation of the orbit space `M ⧸ G` of a free, properly discontinuous action by
orientation-preserving maps, descended from an orientation `o` of `M`: its tangent orientation at
the orbit of `x` is the image of that of `o` at `x` under the derivative of the orbit projection,
which does not depend on the point `x` of the orbit. -/
@[to_additive addQuotient /-- The orientation of the orbit space `M ⧸ G` of a free, properly
discontinuous additive action by orientation-preserving maps, descended from an orientation `o` of
`M`: its tangent orientation at the orbit of `x` is the image of that of `o` at `x` under the
derivative of the orbit projection, which does not depend on the point `x` of the orbit. -/]
def quotient : Orientation I (MulAction.orbitRel.Quotient G M) ι :=
  -- The model orientation only selects a representative lift, which the quotient forgets.
  ofVectorBundleOrientation
    (((finBasisOfFinrankEq ℝ E o.card_eq.symm).reindex (Fintype.equivFin ι).symm).orientation)
    o.card_eq
    ⟨quotientOrientationAt o, fun y₀ ↦ by
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective y₀
      exact (isLocalDiffeomorph_quotientMk (G := G) (I := I) (n := 1)
        a).eventually_mapOrientation_eq o _ (.of_forall fun x ↦
          ⟨quotientMkDerivEquiv x, coe_quotientMkDerivEquiv x,
            map_quotientMkDerivEquiv_eq_quotientOrientationAt o ho x⟩)⟩

/-- The orbit projection preserves orientation from `o` to the descended orientation. -/
@[to_additive (attr := simp) isOrientationPreservingAt_addQuotientMk /-- The additive orbit
projection preserves orientation from `o` to the descended orientation. -/]
theorem isOrientationPreservingAt_quotientMk (x : M) :
    IsOrientationPreservingAt o (o.quotient ho) π x := by
  rw [isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ _ (coe_quotientMkDerivEquiv x), quotient,
    orientationAt_ofVectorBundleOrientation, VectorBundleOrientation.coe_mk]
  exact map_quotientMkDerivEquiv_eq_quotientOrientationAt o ho x

/-- The descended orientation is the only orientation of the orbit space from which the orbit
projection preserves orientation at every point. -/
@[to_additive eq_addQuotient_iff /-- The descended orientation is the only orientation of the
additive orbit space from which the orbit projection preserves orientation at every point. -/]
theorem eq_quotient_iff {o' : Orientation I (MulAction.orbitRel.Quotient G M) ι} :
    o' = o.quotient ho ↔ ∀ x, IsOrientationPreservingAt o o' π x := by
  refine ⟨fun h ↦ h ▸ isOrientationPreservingAt_quotientMk o ho, fun h ↦ ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  exact (h x).orientationAt_eq (isOrientationPreservingAt_quotientMk o ho x)

/-- The pullback of the descended orientation along the orbit projection is the original
orientation. -/
@[to_additive (attr := simp) pullback_addQuotient /-- The pullback of the descended orientation
along the additive orbit projection is the original orientation. -/]
theorem pullback_quotient (hf : ContMDiff I I 1 π) (hdf : ∀ x, (mfderiv I I π x).IsInvertible)
    (hι : Fintype.card ι = finrank ℝ E) : (o.quotient ho).pullback hf hdf hι = o :=
  (((o.quotient ho).eq_pullback_iff hf hdf hι).mpr
    (isOrientationPreservingAt_quotientMk o ho)).symm

omit ho in
/-- Negation commutes with descent to the orbit space. -/
@[to_additive (attr := simp) addQuotient_neg /-- Negation commutes with descent to the additive
orbit space. -/]
theorem quotient_neg (ho : ∀ (g : G) x, IsOrientationPreservingAt (-o) (-o) (g • ·) x) :
    (-o).quotient ho = -o.quotient (fun g x ↦ by simpa using ho g x) :=
  ((eq_quotient_iff (-o) ho).mpr fun x ↦ by simp).symm

omit ho in
/-- If the orbit projection preserves orientation from `o` to some orientation of the orbit space,
then every element of the group preserves `o`. -/
@[to_additive isOrientationPreservingAt_vadd_of_addQuotientMk /-- If the additive orbit projection
preserves orientation from `o` to some orientation of the orbit space, then every element of the
group preserves `o`. -/]
theorem isOrientationPreservingAt_smul_of_quotientMk
    {o' : Orientation I (MulAction.orbitRel.Quotient G M) ι}
    (h : ∀ x, IsOrientationPreservingAt o o' π x) (g : G) (x : M) :
    IsOrientationPreservingAt o o (g • ·) x := by
  have hcomp : π ∘ (g • ·) = π := funext fun y ↦
    MulAction.orbitRel.Quotient.quotient_smul_eq (g := g) (a := y)
  have hx : IsOrientationPreservingAt o o' (π ∘ (g • ·)) x := by
    rw [hcomp]
    exact h x
  exact (h (g • x)).of_comp hx
    ((contMDiff_const_smul g).mdifferentiableAt one_ne_zero)

omit ho in
/-- An orientation of `M` is preserved by every element of the group exactly when it descends to
the orbit space. -/
@[to_additive /-- An orientation of `M` is
preserved by every element of the additive group exactly when it descends to the orbit space. -/]
theorem forall_isOrientationPreservingAt_smul_iff_exists :
    (∀ (g : G) x, IsOrientationPreservingAt o o (g • ·) x) ↔
      ∃ o' : Orientation I (MulAction.orbitRel.Quotient G M) ι,
        ∀ x, IsOrientationPreservingAt o o' π x :=
  ⟨fun ho ↦ ⟨o.quotient ho, isOrientationPreservingAt_quotientMk o ho⟩,
    fun ⟨_, h⟩ ↦ isOrientationPreservingAt_smul_of_quotientMk o h⟩

omit ho in
/-- The orbit space of a free, properly discontinuous action is orientable exactly when the
source admits an orientation preserved by every element. -/
@[to_additive orientable_addQuotient_iff /-- The orbit space of a free, properly discontinuous
additive action is orientable exactly when the source admits an orientation preserved by every
element. -/]
theorem orientable_quotient_iff :
    Orientable I (MulAction.orbitRel.Quotient G M) ↔
      ∃ o : Orientation I M (Fin (finrank ℝ E)),
        ∀ (g : G) x, IsOrientationPreservingAt o o (g • ·) x := by
  refine ⟨fun h ↦ ?_, fun ⟨o, ho⟩ ↦ ⟨⟨o.quotient ho⟩⟩⟩
  obtain ⟨o'⟩ := h.nonempty_orientation
  have hπ : IsLocalDiffeomorph I I 1 π := isLocalDiffeomorph_quotientMk
  exact ⟨o'.pullback hπ.contMDiff (hπ.isInvertible_mfderiv one_ne_zero) o'.card_eq,
    isOrientationPreservingAt_smul_of_quotientMk _ (o'.isOrientationPreservingAt_pullback _ _ _)⟩

omit ho in
/-- For a preconnected manifold `M` with an orientation `o`, the orbit space of a free, properly
discontinuous action carries an orientation exactly when every element of the group preserves `o`.
Connectedness is needed: if `ℤ/2` exchanges two copies of an oriented manifold by an
orientation-reversing diffeomorphism, the orbit space is one copy, which is orientable. -/
@[to_additive nonempty_orientation_addQuotient_iff /-- For a preconnected manifold `M` with an
orientation `o`, the orbit space of a free, properly discontinuous additive action carries an
orientation exactly when every element of the group preserves `o`. -/]
theorem nonempty_orientation_quotient_iff [PreconnectedSpace M] (o : Orientation I M ι) :
    Nonempty (Orientation I (MulAction.orbitRel.Quotient G M) ι) ↔
      ∀ (g : G) x, IsOrientationPreservingAt o o (g • ·) x := by
  refine ⟨fun ⟨o'⟩ ↦ ?_, fun h ↦ ⟨o.quotient h⟩⟩
  have hπ : IsLocalDiffeomorph I I 1 π := isLocalDiffeomorph_quotientMk
  have h := isOrientationPreservingAt_smul_of_quotientMk (G := G) _
    (o'.isOrientationPreservingAt_pullback hπ.contMDiff (hπ.isInvertible_mfderiv one_ne_zero)
      o'.card_eq)
  obtain ho' | ho' := (o'.pullback hπ.contMDiff (hπ.isInvertible_mfderiv one_ne_zero)
    o'.card_eq).eq_or_eq_neg o
  · rwa [ho'] at h
  · simpa [ho'] using h

/-- For a preconnected manifold `M`, the only orientations of the orbit space are the descended
orientation and its negative. -/
@[to_additive eq_addQuotient_or_eq_neg_addQuotient /-- For a preconnected manifold `M`, the only
orientations of the additive orbit space are the descended orientation and its negative. -/]
theorem eq_quotient_or_eq_neg_quotient [PreconnectedSpace M]
    (o' : Orientation I (MulAction.orbitRel.Quotient G M) ι) :
    o' = o.quotient ho ∨ o' = -o.quotient ho :=
  have : PreconnectedSpace (MulAction.orbitRel.Quotient G M) :=
    (Quotient.mk_surjective (s := MulAction.orbitRel G M)).denseRange.preconnectedSpace
      continuous_quotient_mk'
  o'.eq_or_eq_neg _

omit ho in
/-- For a preconnected manifold `M` with an orientation `o`, the orbit space of a free, properly
discontinuous action is orientable exactly when every element of the group preserves `o`. This is
`TauCeti.Manifold.Orientation.nonempty_orientation_quotient_iff` for the index type in the
definition of orientability. -/
@[to_additive orientable_addQuotient_iff_forall_isOrientationPreservingAt /-- For a preconnected
manifold `M` with an orientation `o`, the orbit space of a free, properly discontinuous additive
action is orientable exactly when every element of the group preserves `o`. -/]
theorem orientable_quotient_iff_forall_isOrientationPreservingAt [PreconnectedSpace M]
    (o : Orientation I M (Fin (finrank ℝ E))) :
    Orientable I (MulAction.orbitRel.Quotient G M) ↔
      ∀ (g : G) x, IsOrientationPreservingAt o o (g • ·) x :=
  ⟨fun h ↦ (nonempty_orientation_quotient_iff o).1 h.nonempty_orientation,
    fun h ↦ ⟨(nonempty_orientation_quotient_iff o).2 h⟩⟩

end TauCeti.Manifold.Orientation
