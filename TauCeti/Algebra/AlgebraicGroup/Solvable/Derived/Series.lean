/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Series.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Derived.Series.PointClosure
public import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic

/-!
# Solvability and termination of the derived series

If the scheme-theoretic derived series of an affine group reaches the identity, then so does the
derived series of its group of points over every value algebra, at the same index. In particular
the geometric points are solvable. This direction needs no hypothesis on the group.

For an affine group with schematically dense rational points, the scheme-theoretic and abstract
derived series reach the identity at the same index. Thus the scheme-theoretic series terminates
exactly when the rational-point group is solvable. This applies in particular to reduced finite-type
affine groups over algebraically closed fields.

Over an arbitrary field `k`, the same comparison holds for a geometrically reduced finite-type
affine group, with the group of points over an algebraic closure of `k` in place of the rational
points: the derived series commutes with extension of the base field
(`CommHopfAlgCat.derivedSeriesDefiningIdeal_baseChange_eq_augmentation_iff`), which reduces the
statement to the algebraically closed case. So such a group has solvable geometric points exactly
when its scheme-theoretic derived series terminates. This covers smooth groups over any field,
and reduced finite-type groups over a perfect field
(`TauCeti.instIsGeometricallyReducedOfPerfectField`).

Geometric reducedness cannot be dropped. In characteristic `p > 2` the kernel of the Frobenius
endomorphism of `SL₂` has a single geometric point, while its scheme-theoretic derived subgroup
is the whole kernel, as the Lie algebra `𝔰𝔩₂` is perfect.

## Main results

* `CommHopfAlgCat.derivedSeries_points_eq_bot_of_derivedSeriesDefiningIdeal_eq_augmentation`: if
  the scheme-theoretic derived series reaches the identity at index `n`, so does the derived
  series of every group of points.
* `CommHopfAlgCat.derivedSeriesDefiningIdeal_eq_augmentation_iff_of_isGeometricallyReduced`: for a
  geometrically reduced finite-type affine group over a field, the scheme-theoretic derived series
  and the derived series of the geometric points reach the identity at the same index.
* `iff_exists_derivedSeriesDefiningIdeal_eq_augmentation`, in the namespace
  `TauCeti.geometricallySolvablePointsCommHopfAlgProperty`: such a group has solvable geometric
  points exactly when its scheme-theoretic derived series terminates.
* `iff_exists_derivedSeriesDefiningIdeal_eq_augmentation_of_smooth`, in the same namespace: the
  same equivalence for a smooth affine group over any field.

## References

* A. Borel, *Linear Algebraic Groups*, §10.5.
* J. S. Milne, *Algebraic Groups* (2017), §6d.
-/

public section

open TauCeti TauCeti.CommHopfAlgCat WithConv
open scoped TensorProduct

namespace CommHopfAlgCat

/-- If the scheme-theoretic derived series reaches the identity at index `n`, then so does the
derived series of the group of points over every commutative value algebra. No hypothesis on the
affine group or on the base ring is needed. -/
theorem derivedSeries_points_eq_bot_of_derivedSeriesDefiningIdeal_eq_augmentation
    {R : Type*} [CommRing R] (H : _root_.CommHopfAlgCat R) (A : CommAlgCat R) {n : ℕ}
    (hn : derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation R H) :
    Subgroup.derivedSeries (HopfAlgebra.points (R := R) (H := H) A) n = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  apply eq_one_of_mem_quotientPointsSubgroup_augmentation H A
  rw [← hn]
  exact derivedSeries_points_le_quotientPointsSubgroup_derivedSeriesDefiningIdeal H A n hg

end CommHopfAlgCat

variable {k : Type*} [Field k] (H : _root_.CommHopfAlgCat k)

namespace CommHopfAlgCat

/-- With schematically dense rational points, scheme-theoretic and abstract derived series
reach the identity at the same index. -/
@[simp] theorem derivedSeriesDefiningIdeal_eq_augmentation_iff_of_dense_points
    (h : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥) (n : ℕ) :
    derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation k H ↔
      Subgroup.derivedSeries (WithConv (H →ₐ[k] k)) n = ⊥ := by
  rw [derivedSeriesDefiningIdeal_eq_vanishingIdeal_derivedSeries_of_dense_points H h,
    HopfIdeal.vanishingIdeal_eq_augmentation_iff]

/-- With schematically dense rational points, rational-point solvability is equivalent to
termination of the scheme-theoretic derived series. -/
theorem isSolvable_points_iff_exists_derivedSeriesDefiningIdeal_eq_augmentation_of_dense_points
    (h : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥) :
    Group.IsSolvable (WithConv (H →ₐ[k] k)) ↔
      ∃ n, derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation k H := by
  simp only [derivedSeriesDefiningIdeal_eq_augmentation_iff_of_dense_points H h]
  exact ⟨fun h ↦ h.solvable, fun h ↦ ⟨h⟩⟩

section IsAlgClosed

variable [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]

/-- Scheme-theoretic and abstract derived series reach the identity at the same index. -/
theorem derivedSeriesDefiningIdeal_eq_augmentation_iff (n : ℕ) :
    derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation k H ↔
      Subgroup.derivedSeries (WithConv (H →ₐ[k] k)) n = ⊥ :=
  H.derivedSeriesDefiningIdeal_eq_augmentation_iff_of_dense_points
    HopfIdeal.vanishingIdeal_top n

/-- A reduced finite-type affine group over an algebraically closed field has solvable
rational points exactly when its scheme-theoretic derived series reaches the identity. -/
theorem isSolvable_points_iff_exists_derivedSeriesDefiningIdeal_eq_augmentation :
    Group.IsSolvable (WithConv (H →ₐ[k] k)) ↔
      ∃ n, derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation k H :=
  H.isSolvable_points_iff_exists_derivedSeriesDefiningIdeal_eq_augmentation_of_dense_points
    HopfIdeal.vanishingIdeal_top

end IsAlgClosed

/-- For a geometrically reduced finite-type affine group over any field, the scheme-theoretic
derived series and the abstract derived series of the group of points over an algebraic closure
reach the identity at the same index. -/
theorem derivedSeriesDefiningIdeal_eq_augmentation_iff_of_isGeometricallyReduced
    [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H] (n : ℕ) :
    derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation k H ↔
      Subgroup.derivedSeries (WithConv (H →ₐ[k] AlgebraicClosure k)) n = ⊥ := by
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := AlgebraicClosure k) (A := H)
    (R := AlgebraicClosure k)
  -- Instance search does not see through the bundled carrier of `baseChange H`.
  have : Algebra.FiniteType (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H) := inferInstance
  have : IsReduced (AlgebraicClosure k ⊗[k] H) := inferInstance
  rw [← derivedSeriesDefiningIdeal_baseChange_eq_augmentation_iff (K := AlgebraicClosure k),
    derivedSeriesDefiningIdeal_eq_augmentation_iff,
    ← Subgroup.map_derivedSeries_eq (f := e.toMonoidHom) e.surjective n,
    Subgroup.map_eq_bot_iff_of_injective _ e.injective]

end CommHopfAlgCat

open CommHopfAlgCat

namespace TauCeti.geometricallySolvablePointsCommHopfAlgProperty

/-- An affine group over a field whose scheme-theoretic derived series reaches the identity has
solvable geometric points. No finite-type or reducedness hypothesis is needed. -/
theorem of_derivedSeriesDefiningIdeal_eq_augmentation {n : ℕ}
    (hn : derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation k H) :
    geometricallySolvablePointsCommHopfAlgProperty k H :=
  (geometricallySolvablePointsCommHopfAlgProperty_iff k H).mpr
    ⟨⟨n, H.derivedSeries_points_eq_bot_of_derivedSeriesDefiningIdeal_eq_augmentation
      (CommAlgCat.of k (AlgebraicClosure k)) hn⟩⟩

/-- A geometrically reduced finite-type affine group over any field has solvable geometric points
exactly when its scheme-theoretic derived series reaches the identity. -/
theorem iff_exists_derivedSeriesDefiningIdeal_eq_augmentation
    [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H] :
    geometricallySolvablePointsCommHopfAlgProperty k H ↔
      ∃ n, derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation k H := by
  simp only [geometricallySolvablePointsCommHopfAlgProperty_iff,
    derivedSeriesDefiningIdeal_eq_augmentation_iff_of_isGeometricallyReduced H]
  exact ⟨fun h ↦ h.solvable, fun h ↦ ⟨h⟩⟩

/-- A smooth affine group over any field has solvable geometric points exactly when its
scheme-theoretic derived series reaches the identity. -/
theorem iff_exists_derivedSeriesDefiningIdeal_eq_augmentation_of_smooth
    (hH : smoothCommHopfAlgProperty k H) :
    geometricallySolvablePointsCommHopfAlgProperty k H ↔
      ∃ n, derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation k H := by
  have : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff H).mp hH
  have := (geometricallyReducedCommHopfAlgProperty_of_smooth k H hH).isGeometricallyReduced
  exact iff_exists_derivedSeriesDefiningIdeal_eq_augmentation H

end TauCeti.geometricallySolvablePointsCommHopfAlgProperty
