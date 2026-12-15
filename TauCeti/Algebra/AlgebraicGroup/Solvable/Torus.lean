/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.PointClosure
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Commutative
public import TauCeti.Algebra.AlgebraicGroup.Solvable.CharacterKernel
public import TauCeti.Algebra.AlgebraicGroup.Torus.Recognition
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Semisimple
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.Coalgebra.BaseChange

/-!
# Connected solvable groups without unipotent points are tori

Let `G` be a reduced connected affine group of finite type over an algebraically closed field
whose group of rational points is solvable. Then `G` is a torus exactly when its only unipotent
rational point is the identity, equivalently when every rational point is semisimple. This holds
in every characteristic.

Every character of `G` is trivial on a commutator of rational points, and in a connected
solvable group a point on which every character is trivial is unipotent
(`TauCeti.HopfAlgebra.isUnipotentPoint_iff_forall_apply_groupLike_eq_one`). So if the identity
is the only unipotent point, the rational points commute; since they are dense, `G` is
commutative, and a reduced connected commutative group whose points are semisimple is a torus.

Over an arbitrary field this gives a recognition criterion in which solvability replaces
commutativity: a geometrically reduced, geometrically connected affine group of finite type is a
torus exactly when its geometric points form a solvable group of semisimple points.

The criterion applies to the Borel subgroups of a group without unipotent points, for instance
of a linearly reductive group in positive characteristic.

## Main declarations

* `TauCeti.HopfAlgebra.isUnipotentPoint_of_mem_commutator`: a product of commutators of rational
  points of a connected solvable group is unipotent.
* `TauCeti.HopfAlgebra.isCocomm_of_forall_isUnipotentPoint_eq_one`: a connected solvable group
  whose only unipotent rational point is the identity is commutative.
* `TauCeti.torusCommHopfAlgProperty_iff_forall_isUnipotentPoint_eq_one_of_isSolvable` and
  `TauCeti.torusCommHopfAlgProperty_iff_forall_isSemisimplePoint_of_isSolvable`: **a connected
  solvable group is a torus exactly when it has no nontrivial unipotent rational point**,
  equivalently when all its rational points are semisimple.
* `TauCeti.torusCommHopfAlgProperty_iff_geometricallySolvable_and_geometricallySemisimplePoints`:
  the recognition criterion over an arbitrary field.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6 and §11.5.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), Theorem 19.3 and Exercise 21.4.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H]
  [ConnectedSpace (PrimeSpectrum H)] [Group.IsSolvable (WithConv (H →ₐ[k] k))]

/-- In a reduced connected solvable affine group over an algebraically closed field, every
element of the commutator subgroup of the group of rational points is unipotent.

This is the statement for the abstract commutator subgroup of the group of points;
`TauCeti.CommHopfAlgCat.isUnipotentPoint_derived_of_isSolvable` is its counterpart for the points
of the derived closed subgroup. -/
theorem isUnipotentPoint_of_mem_commutator {g : WithConv (H →ₐ[k] k)}
    (hg : g ∈ commutator (WithConv (H →ₐ[k] k))) : IsUnipotentPoint g := by
  rw [isUnipotentPoint_iff_forall_apply_groupLike_eq_one]
  intro x
  -- The value of the character `x` is a homomorphism to the commutative group `kˣ`.
  have hx : x.characterValue k g = 1 :=
    MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker (x.characterValue k) hg)
  simpa only [GroupLike.val_characterValue, Units.val_one] using congrArg Units.val hx

/-- A reduced connected solvable affine group over an algebraically closed field whose only
unipotent rational point is the identity is commutative. -/
theorem isCocomm_of_forall_isUnipotentPoint_eq_one
    (h : ∀ g : WithConv (H →ₐ[k] k), IsUnipotentPoint g → g = 1) :
    Coalgebra.IsCocomm k H := by
  rw [← CommHopfAlgCat.derivedDefiningIdeal_eq_augmentation_iff_isCocomm,
    CommHopfAlgCat.derivedDefiningIdeal_eq_vanishingIdeal_commutator,
    HopfIdeal.vanishingIdeal_eq_augmentation_iff, eq_bot_iff]
  exact fun g hg ↦ Subgroup.mem_bot.mpr (h g (isUnipotentPoint_of_mem_commutator hg))

end HopfAlgebra

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (G : FiniteTypeCommHopfAlgCat.{u, u} k)
variable [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
variable [Group.IsSolvable (WithConv (G →ₐ[k] k))]

/-- **A reduced connected solvable affine group of finite type over an algebraically closed field
is a torus exactly when its only unipotent rational point is the identity**, in every
characteristic. -/
theorem torusCommHopfAlgProperty_iff_forall_isUnipotentPoint_eq_one_of_isSolvable :
    torusCommHopfAlgProperty k G ↔
      ∀ g : WithConv (G →ₐ[k] k), HopfAlgebra.IsUnipotentPoint g → g = 1 := by
  refine ⟨fun hG g hg ↦ ?_, fun h ↦ ?_⟩
  · have hspan := (torusCommHopfAlgProperty.split k G hG).groupLikeSpanned k G
    rw [DiagonalizableGroup.groupLikeSpannedProperty_iff_isCocomm_and_forall_isSemisimplePoint]
      at hspan
    exact (hspan.2 g).eq_one_of_isUnipotent hg
  · let _ : Coalgebra.IsCocomm k G := HopfAlgebra.isCocomm_of_forall_isUnipotentPoint_eq_one h
    exact torusCommHopfAlgProperty_of_isSemisimplePoint G
      (HopfAlgebra.forall_isSemisimplePoint_iff_forall_isUnipotentPoint_eq_one.mpr h)

/-- A reduced connected solvable affine group of finite type over an algebraically closed field
is a torus exactly when every rational point is semisimple. -/
theorem torusCommHopfAlgProperty_iff_forall_isSemisimplePoint_of_isSolvable :
    torusCommHopfAlgProperty k G ↔
      ∀ g : WithConv (G →ₐ[k] k), HopfAlgebra.IsSemisimplePoint g := by
  rw [torusCommHopfAlgProperty_iff_forall_isUnipotentPoint_eq_one_of_isSolvable,
    HopfAlgebra.forall_isSemisimplePoint_iff_forall_isUnipotentPoint_eq_one]

end AlgClosed

variable {k : Type u} [Field k]
variable (H : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.IsGeometricallyReduced k H]

/-- A geometrically reduced, geometrically connected affine group of finite type whose geometric
points are semisimple and form a solvable group is commutative. -/
theorem geometricallySolvablePointsCommHopfAlgProperty.isCocomm_of_geometricallySemisimplePoints
    (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k H.obj)
    (hss : geometricallySemisimplePointsCommHopfAlgProperty k H.obj) :
    Coalgebra.IsCocomm k H := by
  let K := AlgebraicClosure k
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let _ : IsReduced G := inferInstanceAs (IsReduced (K ⊗[k] H))
  let _ : ConnectedSpace (PrimeSpectrum G) := hconn.connectedSpace_algebraicClosureBaseChange
  let _ : Group.IsSolvable (WithConv (H →ₐ[k] K)) :=
    (geometricallySolvablePointsCommHopfAlgProperty_iff k H.obj).mp hsolv
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K)
  let _ : Group.IsSolvable (WithConv (G →ₐ[K] K)) :=
    Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective
  -- A unipotent point of the geometric fibre is a unipotent geometric point, which is semisimple.
  have hu (g : WithConv (G →ₐ[K] K)) (hg : HopfAlgebra.IsUnipotentPoint g) : g = 1 := by
    obtain ⟨g, rfl⟩ := e.surjective g
    rw [HopfAlgebra.isUnipotentPoint_baseChangePointsMulEquiv_iff] at hg
    rw [((geometricallySemisimplePointsCommHopfAlgProperty_iff k H.obj).mp hss
      g).eq_one_of_isUnipotent hg, map_one]
  let _ : Coalgebra.IsCocomm K G := HopfAlgebra.isCocomm_of_forall_isUnipotentPoint_eq_one hu
  exact Coalgebra.IsCocomm.of_baseChange (K := K)

/-- **A geometrically reduced, geometrically connected affine group of finite type is a torus
exactly when its geometric points are semisimple and form a solvable group.** In particular this
holds for smooth groups, over every field and in every characteristic. -/
theorem torusCommHopfAlgProperty_iff_geometricallySolvable_and_geometricallySemisimplePoints
    (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj) :
    torusCommHopfAlgProperty k H ↔
      geometricallySolvablePointsCommHopfAlgProperty k H.obj ∧
        geometricallySemisimplePointsCommHopfAlgProperty k H.obj := by
  rw [torusCommHopfAlgProperty_iff_isCocomm_and_geometricallySemisimplePoints H hconn]
  refine ⟨fun h ↦ ⟨?_, h.2⟩, fun h ↦ ⟨h.1.isCocomm_of_geometricallySemisimplePoints H hconn h.2,
    h.2⟩⟩
  let _ : Coalgebra.IsCocomm k H := h.1
  exact geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k H.obj

end TauCeti
