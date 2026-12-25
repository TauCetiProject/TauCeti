/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Functor
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality

/-!
# Representability of dynamic weight Levis

The weight-Levi subgroup scheme of `GL_N` represents the dynamic Levi attached to the
cocharacter `t ↦ diag(t ^ w i)`. On points, both descriptions say exactly that the `(i,j)`
entry vanishes whenever `w i ≠ w j`.

The construction and its naturality follow the representing interface for the weight parabolic
in `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic`, with the Levi
cut out as the intersection of the two opposite weight parabolics.

## Main declarations

* `TauCeti.GeneralLinear.Dynamic.mem_weightLeviDefiningPointsSubgroup_iff`: membership in the
  Hopf-ideal cut-out agrees with dynamic-Levi membership.
* `TauCeti.GeneralLinear.Dynamic.weightLeviPointsIso`: the natural representing isomorphism.
* `TauCeti.GeneralLinear.Dynamic.leviDefiningHopfIdeal_weightCocharacter`: the defining Hopf ideal
  of the dynamic Levi is the weight-Levi Hopf ideal.

## References

* G. R. Kempf, *Instability in invariant theory*, Annals of Mathematics 108 (1978), §2.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GeneralLinear.Dynamic

universe u v

variable (R : Type u) [CommRing R] {N : ℕ}

private theorem mem_weightLeviSubgroup_iff (w : Fin N → ℤ)
    (A : CommAlgCat.{v} R)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w) A ↔
      g ∈ Cocharacter.levi A (weightCocharacter (R := R) w) :=
  by
    rw [GeneralLinear.mem_weightLeviDefiningPointsSubgroup_iff_apply_eq_zero,
      mem_levi_weightCocharacter_iff]

section Points

variable {A : Type v} [CommRing A] [Algebra R A]

/-- The Hopf-ideal cut-out is exactly the dynamic Levi of the weight cocharacter. -/
theorem mem_weightLeviDefiningPointsSubgroup_iff (w : Fin N → ℤ)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N)
      (CommAlgCat.of R A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w) (CommAlgCat.of R A) ↔
      g ∈ Cocharacter.levi (CommAlgCat.of R A) (weightCocharacter (R := R) w) := by
  rw [GeneralLinear.mem_weightLeviDefiningPointsSubgroup_iff_apply_eq_zero,
    mem_levi_weightCocharacter_iff]

end Points

/-- The weight-Levi coordinate Hopf algebra represents the dynamic Levi functor of the weight
cocharacter, naturally in the commutative value algebra. -/
noncomputable def weightLeviPointsIso (w : Fin N → ℤ) :
    HopfAlgebra.pointsFunctor (R := R) (H := weightLeviCoordinateHopfAlgebra R w) ≅
      Cocharacter.leviFunctor (weightCocharacter (R := R) w) :=
  CommHopfAlgCat.quotientPointsSubgroupRepresentingIso
    (coordinateHopfAlgebra R N) (weightLeviDefiningHopfIdeal R w)
    (fun A ↦ Cocharacter.levi A (weightCocharacter (R := R) w))
    (mem_weightLeviSubgroup_iff R w)

/-- The ambient point underlying the represented dynamic-Levi point is induced by the quotient
coordinate map. -/
@[simp]
theorem coe_weightLeviPointsIso_hom_app_apply (w : Fin N → ℤ)
    {A : Type v} [CommRing A] [Algebra R A]
    (f : HopfAlgebra.points
      (R := R) (H := weightLeviCoordinateHopfAlgebra R w) (CommAlgCat.of R A)) :
    (((eqToHom (Cocharacter.leviFunctor_obj
        (weightCocharacter (R := R) w) (CommAlgCat.of R A)))
      ((weightLeviPointsIso R w).hom.app (CommAlgCat.of R A) f) :
        Cocharacter.levi (CommAlgCat.of R A) (weightCocharacter (R := R) w)) :
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) (CommAlgCat.of R A)) =
      CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w) (CommAlgCat.of R A) f := by
  unfold weightLeviPointsIso
  convert
    (CommHopfAlgCat.coe_quotientPointsSubgroupRepresentingIso_hom_app_apply
      (coordinateHopfAlgebra R N) (weightLeviDefiningHopfIdeal R w)
      (fun B ↦ Cocharacter.levi B (weightCocharacter (R := R) w))
      (mem_weightLeviSubgroup_iff R w)
      (CommAlgCat.of R A) f) using 1
  rfl

/-- Applying the quotient inclusion to the inverse representing isomorphism recovers the ambient
dynamic-Levi point. -/
@[simp]
theorem quotientPointsHom_weightLeviPointsIso_inv_app_apply (w : Fin N → ℤ)
    {A : Type v} [CommRing A] [Algebra R A]
    (g : Cocharacter.levi (CommAlgCat.of R A) (weightCocharacter (R := R) w)) :
    CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w) (CommAlgCat.of R A)
        ((weightLeviPointsIso R w).inv.app (CommAlgCat.of R A) g) = g.val := by
  unfold weightLeviPointsIso
  convert
    (CommHopfAlgCat.quotientPointsHom_quotientPointsSubgroupRepresentingIso_inv_app_apply
      (coordinateHopfAlgebra R N) (weightLeviDefiningHopfIdeal R w)
      (fun B ↦ Cocharacter.levi B (weightCocharacter (R := R) w))
      (mem_weightLeviSubgroup_iff R w)
      (CommAlgCat.of R A) g) using 1

/-- The dynamic Levi ideal of a diagonal weight cocharacter equals the explicit weight-Levi
matrix ideal, including its scheme structure. -/
@[simp]
theorem leviDefiningHopfIdeal_weightCocharacter (w : Fin N → ℤ) :
    Cocharacter.leviDefiningHopfIdeal (weightCocharacter (R := R) w) =
      weightLeviDefiningHopfIdeal R w := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
    (H := coordinateHopfAlgebra R N)
  intro A
  ext g
  rw [Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal]
  exact (mem_weightLeviDefiningPointsSubgroup_iff R w g).symm

end TauCeti.GeneralLinear.Dynamic
