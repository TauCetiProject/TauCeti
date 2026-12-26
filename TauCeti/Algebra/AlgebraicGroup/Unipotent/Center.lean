/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Connected
public import TauCeti.Algebra.AlgebraicGroup.Center.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Commutative
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Center.Nilpotent
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced

/-!
# The centre of a unipotent group

Let `U` be a unipotent closed subgroup of a finite-type affine group over a field `k`, cut out by
a Hopf ideal `I`, and let `Z(U)` be its centre, cut out by `I.center`. This file shows:

* every geometric point of `Z(U)` is unipotent, over any field;
* when `U` is smooth and geometrically connected, `Z(U)` is nontrivial as soon as `U` is: after
  base change to an algebraic closure, a nontrivial smooth connected unipotent group has a
  nontrivial central closed subgroup, and the centre commutes with base change;
* in characteristic zero, `Z(U)` is smooth and unipotent. It is then a vector group, the spectrum
  of the symmetric algebra on the primitive elements of its coordinate ring, by
  `TauCeti.HopfAlgebra.liftBialgHom_primitive_bijective` applied to
  `TauCeti.HopfIdeal.unipotent_center`.

Over an algebraically closed field `k`, let `Z(U)°_red` be the reduced connected centre of `U`, cut
out by `I.reducedConnectedCenter`. This file shows:

* `Z(U)°_red` is smooth and unipotent;
* in characteristic zero, `Z(U)°_red` is a vector group, the spectrum of the symmetric algebra on
  the primitive elements of its coordinate ring;
* when `U` is reduced and connected, `Z(U)°_red` is nontrivial as soon as `U` is: a nontrivial
  reduced connected unipotent group has nilpotent rational points, hence a nontrivial smooth
  connected central subgroup, which lies in its reduced connected centre.

In characteristic zero the centre `Z(U)` needs no algebraic closedness, which is what makes it
usable for inductions over a field that is not algebraically closed. In characteristic `p` it
need not be smooth, and there the reduced connected centre is the subgroup to use.

## Main declarations

* `TauCeti.HopfIdeal.geometricallyUnipotent_center`: over any field, every geometric point of the
  centre of a unipotent closed subgroup is unipotent.
* `TauCeti.HopfIdeal.center_eq_augmentation_iff_of_smoothUnipotent`: the centre of a smooth
  geometrically connected unipotent closed subgroup is trivial exactly when the subgroup is.
* `TauCeti.HopfIdeal.smoothUnipotent_center`: in characteristic zero, the centre of a unipotent
  closed subgroup is smooth and unipotent.
* `TauCeti.HopfIdeal.unipotent_center`: in characteristic zero, it is unipotent in the comodule
  sense. This is the hypothesis of `TauCeti.HopfAlgebra.symmetricAlgebraPrimitiveBialgEquiv`,
  which identifies its coordinate ring with the symmetric algebra on the primitive elements.
* `TauCeti.HopfIdeal.smoothUnipotent_reducedConnectedCenter`: the reduced connected centre of a
  unipotent closed subgroup is smooth and unipotent.
* `TauCeti.HopfIdeal.liftBialgHom_primitive_bijective_reducedConnectedCenter`: in characteristic
  zero, it is a vector group.
* `TauCeti.HopfIdeal.reducedConnectedCenter_eq_augmentation_iff_of_geometricallyUnipotent`: the
  reduced connected centre of a reduced connected unipotent closed subgroup is trivial exactly
  when the subgroup is.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 14.21 for the nilpotence of unipotent
  groups and §14.c for commutative unipotent groups in characteristic zero.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §10.6.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u

noncomputable section

variable {k : Type u} [Field k]

namespace HopfIdeal

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

section Center

/-- **The centre of a unipotent closed subgroup is unipotent.** Over any field, if every geometric
point of the closed subgroup cut out by `I` is unipotent, every geometric point of its centre is
unipotent. -/
theorem geometricallyUnipotent_center
    (hI : geometricallyUnipotentPointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    geometricallyUnipotentPointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I.center).obj :=
  geometricallyUnipotentPointsCommHopfAlgProperty_of_surjective k
    (CommHopfAlgCat.quotientMapOfLe H.obj I.le_center)
    (CommHopfAlgCat.quotientMapOfLe_surjective _ _) hI

/-- **The centre of a nontrivial connected unipotent group is nontrivial.** Over any field, if
the closed subgroup cut out by `I` is geometrically connected, smooth and unipotent, its centre
is trivial exactly when the subgroup is. -/
theorem center_eq_augmentation_iff_of_smoothUnipotent
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj)
    (hI : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    I.center = augmentation k H ↔ I = augmentation k H := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (le_augmentation k H _) (h ▸ I.le_center)⟩
  by_contra hne
  -- Over an algebraic closure `K`, the subgroup `U` cut out by `I` becomes a nontrivial reduced
  -- connected group `U_K` whose rational points are unipotent.
  let K := AlgebraicClosure k
  let U := FiniteTypeCommHopfAlgCat.quotient H I
  let UK := FiniteTypeCommHopfAlgCat.baseChange (K := K) U
  have hUK : smoothUnipotentCommHopfAlgProperty K UK := hI.baseChange U
  let _ : Algebra.Smooth K UK := ((smoothUnipotentCommHopfAlgProperty_iff K UK).mp hUK).1
  let _ : IsReduced UK := isReduced_of_smooth K UK
  have : ConnectedSpace (PrimeSpectrum UK) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k K U.obj).mp hconn
  have : Nontrivial (WithConv (UK →ₐ[K] K)) := by
    rw [← not_subsingleton_iff_nontrivial, ← augmentation_eq_bot_iff_subsingleton,
      ← CommHopfAlgCat.baseChangeHopfIdeal_augmentation, ← CommHopfAlgCat.baseChangeHopfIdeal_bot,
      CommHopfAlgCat.baseChangeHopfIdeal_injective.eq_iff, augmentation_quotient_eq_bot_iff]
    exact hne
  -- So `U_K` has a nontrivial central closed subgroup, although its centre, the base change of
  -- the centre of `U`, is trivial.
  obtain ⟨J, hJc, hJne, -⟩ :=
    exists_isCentral_isPrime_ne_augmentation_of_forall_isUnipotentPoint
      fun g : WithConv (UK →ₐ[K] K) ↦ hUK.isUnipotentPoint g
  refine hJne (le_antisymm (le_augmentation K UK J) ?_)
  rw [← (CommHopfAlgCat.centerDefiningIdeal_baseChange_eq_augmentation_iff (K := K) U.obj).mpr
    (I.center_eq_augmentation_iff.mp h)]
  exact (CommHopfAlgCat.centerDefiningIdeal_le_iff _ J).mpr hJc

variable [CharZero k]

/-- **The centre of a unipotent closed subgroup is smooth and unipotent in characteristic zero.**
Over a field of characteristic zero, if every geometric point of the closed subgroup cut out by
`I` is unipotent, the centre of that subgroup is a smooth unipotent group. -/
theorem smoothUnipotent_center
    (hI : geometricallyUnipotentPointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I.center) :=
  (smoothUnipotentCommHopfAlgProperty_iff k _).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _),
      (geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mp
        (geometricallyUnipotent_center hI)⟩

/-- In characteristic zero, the centre of a unipotent closed subgroup is unipotent in the
comodule sense: every nonzero comodule over its coordinate Hopf algebra has a nonzero fixed
vector. As the centre is commutative, it is therefore a vector group:
`TauCeti.HopfAlgebra.liftBialgHom_primitive_bijective` shows that the symmetric algebra on the
primitive elements of its coordinate Hopf algebra maps bijectively onto it. -/
theorem unipotent_center
    (hI : geometricallyUnipotentPointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    unipotentCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k (H ⧸ I.center.toIdeal)) :=
  ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
    (smoothUnipotent_center hI)).2

end Center

section ReducedConnectedCenter

variable [IsAlgClosed k]

/-- The reduced connected centre of a unipotent closed subgroup is unipotent. -/
private theorem geometricallyUnipotent_reducedConnectedCenter
    (hI : geometricallyUnipotentPointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    geometricallyUnipotentPointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I.reducedConnectedCenter).obj :=
  geometricallyUnipotentPointsCommHopfAlgProperty_of_surjective k
    (CommHopfAlgCat.quotientMapOfLe H.obj I.le_reducedConnectedCenter)
    (CommHopfAlgCat.quotientMapOfLe_surjective _ _) hI

/-- **The reduced connected centre of a unipotent closed subgroup is smooth and unipotent.** Over
an algebraically closed field, if every geometric point of the closed subgroup cut out by `I` is
unipotent, the reduced connected centre of that subgroup is a smooth unipotent group. -/
theorem smoothUnipotent_reducedConnectedCenter
    (hI : geometricallyUnipotentPointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    smoothUnipotentCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I.reducedConnectedCenter) :=
  (smoothUnipotentCommHopfAlgProperty_iff k _).mpr ⟨smooth_reducedConnectedCenter I,
    (geometricallyUnipotentPointsCommHopfAlgProperty_iff k _).mp
      (geometricallyUnipotent_reducedConnectedCenter hI)⟩

/-- **The reduced connected centre of a unipotent group is a vector group in characteristic
zero.** Over an algebraically closed field of characteristic zero, if every geometric point of
the closed subgroup cut out by `I` is unipotent, the symmetric algebra on the primitive elements
of the coordinate Hopf algebra of its reduced connected centre maps bijectively onto it. -/
theorem liftBialgHom_primitive_bijective_reducedConnectedCenter [CharZero k]
    (hI : geometricallyUnipotentPointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    Function.Bijective (SymmetricAlgebra.liftBialgHom
      (Coalgebra.skewPrimitive k (1 : H ⧸ I.reducedConnectedCenter.toIdeal) 1).subtype
      fun p ↦ p.property) :=
  HopfAlgebra.liftBialgHom_primitive_bijective_of_forall_isUnipotentPoint
    (geometricallyUnipotent_reducedConnectedCenter hI).forall_isUnipotentPoint

/-- **The centre of a nontrivial connected unipotent group is nontrivial.** Over an
algebraically closed field, if the closed subgroup cut out by `I` is reduced and geometrically
connected and all its geometric points are unipotent, its reduced connected centre is trivial
exactly when the subgroup is trivial. -/
theorem reducedConnectedCenter_eq_augmentation_iff_of_geometricallyUnipotent
    [IsReduced (FiniteTypeCommHopfAlgCat.quotient H I)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj)
    (hI : geometricallyUnipotentPointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    I.reducedConnectedCenter = augmentation k H ↔ I = augmentation k H := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (le_augmentation k H _)
    (h ▸ le_reducedConnectedCenter _)⟩
  by_contra hne
  -- The subgroup `U` cut out by `I` is a nontrivial reduced connected unipotent group.
  let U := FiniteTypeCommHopfAlgCat.quotient H I
  have : ConnectedSpace (PrimeSpectrum U) := hconn.connectedSpace
  have : Nontrivial (WithConv (U →ₐ[k] k)) := by
    rw [← not_subsingleton_iff_nontrivial, ← augmentation_eq_bot_iff_subsingleton,
      augmentation_quotient_eq_bot_iff]
    exact hne
  -- So `U` has a nontrivial smooth connected central subgroup, which lies in its reduced
  -- connected centre.
  obtain ⟨J, hJc, hJne, hJp⟩ :=
    exists_isCentral_isPrime_ne_augmentation_of_forall_isUnipotentPoint hI.forall_isUnipotentPoint
  have : IsDomain (U ⧸ J.toIdeal) := Ideal.Quotient.isDomain _
  have hle := FiniteTypeCommHopfAlgCat.reducedConnectedCenterDefiningIdeal_le_of_isCentral U hJc
    ((geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k _).mpr inferInstance)
  rw [reducedConnectedCenter_eq_augmentation_iff] at h
  exact hJne (le_antisymm (le_augmentation k U J) (h ▸ hle))

end ReducedConnectedCenter

end HopfIdeal

end

end TauCeti
