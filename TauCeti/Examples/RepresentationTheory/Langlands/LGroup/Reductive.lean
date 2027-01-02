/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.AbsoluteRootData
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.GraphAutomorphism
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.AbsoluteRootData
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Pinning.RootModel
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.DualCenter
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.AbsoluteRootData
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pinning.RootModel
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.AbsoluteRootData
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Pinning.RootModel
import TauCeti.RepresentationTheory.Langlands.LGroup.GeneralLinear
import TauCeti.RepresentationTheory.Langlands.LGroup.ProjectiveGeneralLinear
import TauCeti.RepresentationTheory.Langlands.LGroup.Reductive
import TauCeti.RepresentationTheory.Langlands.LGroup.SpecialLinear

/-!
# Checks for the L-group of a reductive group

These checks compare the L-group of a reductive group, which is defined by the pinned lift of the
action on the dual based root datum, with explicit descriptions.

* The L-group of `GL_{n+1}` is `GL_{n+1}(A) × W`, as a topological group.
* The L-group of `SL_{n+1}` is `PGL(n+1, A) × W` for a topological field `A`, and the L-group of
  `PGL_{n+1}` is `SL_{n+1}(A) × W`.
* The L-group of `GSp₄` is `GSp₄(A) × W`, where `GSp₄` is its own dual group.
* For the action of a quasi-split unitary group through a sign `ε`, the pinned lift is the action on
  `GL_{n+1}` through `ε` and the graph automorphism `g ↦ Q (g⁻¹)ᵀ Q⁻¹`. An element of sign `-1`
  takes `1 + c e_{j,j+1}` to `1 + c e_{j',j'+1}` for the opposite simple root `j'`, with the same
  parameter `c`.
* The Weil form of the L-group maps to the Galois form, compatibly with the projections.
* The characters of the `W`-fixed part of the centre of the dual group are the coinvariants of
  `π₁(G)`, for the action in the definition of the L-group.
* On the points in an infinite field an element of `W` has the same order as on the based root
  datum.

## References

* A. Borel, *Automorphic L-functions*, §§1–2.
* B. Conrad, *Reductive Group Schemes* (2014), Examples 7.1.5 and 7.1.10.
-/

namespace TauCeti.Langlands.LGroup.ReductiveChecks

open CategoryTheory SemidirectProduct TauCeti.GeneralLinear TauCeti.SplitMaximalTorus.RootModel

universe u

variable {k K : Type u} [Field k] [Field K] [CharZero K] {W : Type*} [Group W]

/-- The L-group of `GL_{n+1}` is `GL_{n+1}(A) × W`. The base of the absolute root datum is by
definition the diagonal base, so `dualRootModel K n` realizes its dual. -/
noncomputable example [TopologicalSpace W] (n : ℕ) (f : W →* Field.absoluteGaloisGroup k)
    (A : Type*) [CommRing A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A] :
    (absoluteRootData k n).LGroup (dualRootModel K n) f A ≃ₜ*
      Matrix.GeneralLinearGroup (Fin (n + 1)) A × W :=
  generalLinearContinuousMulEquiv
    (((absoluteRootData k n).pinnedAction_coordinate_eq_one_iff _).mpr (by
      rw [galoisAction_absoluteRootData, MonoidHom.one_comp])) A

/-- The L-group of `SL_{n+1}` is `PGL(n+1, A) × W` for a topological field `A`. The base of the
absolute root datum is by definition the diagonal base, so `dualRootModel K n` realizes its dual. -/
noncomputable example [TopologicalSpace W] (n : ℕ) (f : W →* Field.absoluteGaloisGroup k)
    (A : Type*) [Field A] [Algebra K A] [TopologicalSpace A] [IsTopologicalDivisionRing A]
    [T1Space A] :
    (SpecialLinear.absoluteRootData k n).LGroup (ProjectiveGeneralLinear.dualRootModel K n) f A ≃ₜ*
      Matrix.ProjGenLinGroup (Fin (n + 1)) A × W :=
  projGenLinGroupContinuousMulEquiv
    (((SpecialLinear.absoluteRootData k n).pinnedAction_coordinate_eq_one_iff _).mpr (by
      rw [SpecialLinear.galoisAction_absoluteRootData, MonoidHom.one_comp])) A

/-- The L-group of `PGL_{n+1}` is `SL_{n+1}(A) × W`. The base of the absolute root datum is by
definition the diagonal base, so `dualRootModel K n` realizes its dual. -/
noncomputable example [TopologicalSpace W] (n : ℕ) (f : W →* Field.absoluteGaloisGroup k)
    (A : Type*) [CommRing A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A] :
    (ProjectiveGeneralLinear.absoluteRootData k n).LGroup (SpecialLinear.dualRootModel K n) f A ≃ₜ*
      Matrix.SpecialLinearGroup (Fin (n + 1)) A × W :=
  specialLinearContinuousMulEquiv
    (((ProjectiveGeneralLinear.absoluteRootData k n).pinnedAction_coordinate_eq_one_iff _).mpr (by
      rw [ProjectiveGeneralLinear.galoisAction_absoluteRootData, MonoidHom.one_comp])) A

/-- The L-group of `GSp₄` is `GSp₄(A) × W`. The base of the absolute root datum is by definition
`splitBase 2`, so `splitDualRootModel K` realizes its dual. -/
noncomputable example [TopologicalSpace W] (f : W →* Field.absoluteGaloisGroup k) (A : Type*)
    [CommRing A] [Algebra K A] [TopologicalSpace A] :
    (SymplecticSimilitude.absoluteRootData k 2).LGroup
        (SymplecticSimilitude.splitDualRootModel K) f A ≃ₜ*
      WithConv (SymplecticSimilitude.coordinateHopfAlgebra K 2 →ₐ[K] A) × W :=
  (SymplecticSimilitude.absoluteRootData k 2).lGroupContinuousMulEquivProd _ A (by
    rw [SymplecticSimilitude.galoisAction_absoluteRootData, MonoidHom.one_comp])

section Unitary

variable (ε : W →* ℤˣ) (n : ℕ)

/-- The pinned lift of the dual of the quasi-split unitary action is the action through `ε` and the
graph automorphism. -/
example : ((dualRootModel K n).pinnedLift ((diagonalRootBase.{u} n).dualGaloisAction
    ((diagonalRootBase.{u} n).oppositionAction.comp ε))).coordinate =
      (typeAGraphAction K n).comp ε := by
  rw [Subsingleton.elim (pinnedLift _ _) (unitaryDualPinnedAction K n ε),
    unitaryDualPinnedAction_coordinate]

/-- An element of sign `-1` takes `1 + c e_{j,j+1}` to `1 + c e_{j',j'+1}` for the opposite simple
root `j'`. This uses only that the action is a lift, and no formula for it. -/
example {w : W} (hw : ε w = -1) (j : Fin n) {A : Type*} [CommRing A] [Algebra K A]
    (c : WithConv (AdditiveGroup.coordinateHopfAlgebra K →ₐ[K] A)) :
    CommHopfAlgCat.pointsAction ((rootModel K n).pinnedLift
        ((diagonalRootBase.{u} n).oppositionAction.comp ε)).coordinate A w
        ((rootSubgroupCoordinateMap (R := K) (Fin.castSucc_lt_succ (i := j)).ne).hom.mapDomain c) =
      (rootSubgroupCoordinateMap (R := K)
        (Fin.castSucc_lt_succ (i := j.rev)).ne).hom.mapDomain c :=
  PinnedAction.pointsAction_simpleRootHom _ w
    (isSimpleRootHom_rootModel K n ((diagonalSupportEquiv n).symm j)
      (coe_diagonalSupportEquiv_symm n j))
    (isSimpleRootHom_rootModel K n _ (by simp [hw])) c

end Unitary

section Forms

variable {G : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData G ι X Y) {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H]
  [Algebra.Smooth K H] {r : ℕ} {p : Pinning K H r} (N : p.torus.RootModel p.borel D.base.flip)
  (f : W →* Field.absoluteGaloisGroup k) (A : Type*) [CommRing A] [Algebra K A]

/-- The homomorphism from the Weil form of the L-group to the Galois form lies over `f`. -/
example (x : D.LGroup N f A) :
    (D.lGroupMap N A f (MonoidHom.id_comp f) x).right = f x.right := by
  simp

/-- If `W` acts trivially on the based root datum of `G`, then the two factors of the L-group
commute, for example over the splitting field of `G`. -/
example [Nontrivial A] (w : W) (hw : D.galoisAction (f w) = 1)
    (x : WithConv (H →ₐ[K] A)) : Commute (inl x : D.LGroup N f A) (inr w) :=
  (D.forall_commute_inl_inr_iff N f).mpr hw x

/-- The results on lifts of the dual action apply to the action in the definition of the L-group,
for example the description of the characters of `Z(G^∨)^W`. -/
noncomputable example (hZ : p.torus.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H) :
    GroupLike K (H ⧸ (CommHopfAlgCat.fixedCenterHopfIdeal
        (D.dualGroupAction N f).coordinate).toIdeal) ≃*
      Multiplicative (Representation.Coinvariants (D.fundamentalGroupRepresentation.comp f)) :=
  D.fixedCenterDualCharacterMulEquiv hZ (D.dualGroupAction N f)

/-- An element of `W` has the same order on the points of the dual group in a field as on the based
root datum. The simplifier finds that the unit group of the field has exponent zero. -/
example (w : W) : orderOf (CommHopfAlgCat.pointsAction (D.dualGroupAction N f).coordinate K w) =
    orderOf (D.basedGaloisAction (f w)) := by
  simp

end Forms

end TauCeti.Langlands.LGroup.ReductiveChecks
