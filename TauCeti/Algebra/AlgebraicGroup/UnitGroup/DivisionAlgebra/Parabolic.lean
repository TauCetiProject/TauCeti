/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.RegularComodule
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.Faithful
import TauCeti.Algebra.AlgebraicGroup.Parabolic.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.Faithful
import TauCeti.Algebra.AlgebraicGroup.Solvable.Reductive

/-!
# Parabolic and Borel subgroups of the unit group of a division algebra

Let `D` be a finite-dimensional division algebra over a field `k` of characteristic zero, and let
`G = GL₁(D)` be its affine group of units. We show that `G` is its only parabolic subgroup over `k`
(`TauCeti.UnitGroup.isParabolic_iff`). Hence `G` is quasi-split, that is, has a Borel subgroup over
`k`, exactly when `D` is commutative (`TauCeti.UnitGroup.exists_isBorel_iff`). For example the unit
group of a quaternion algebra without zero divisors is not quasi-split
(`TauCeti.UnitGroup.not_isBorel_quaternion`), although over an algebraic closure it becomes `GL₂`.

Let `P` be a closed subgroup of `G`, and let `W` be a simple `P`-subrepresentation of the left
regular representation `D`. Right multiplications commute with `P`, and `D` is the sum of the right
translates `W d`. So `D` is a completely reducible representation of `P`
(`TauCeti.UnitGroup.isCompletelyReducible_corestrict_regularComodule`). It is faithful, so in
characteristic zero every closed subgroup of `G` is linearly reductive
(`TauCeti.UnitGroup.linearlyReductive_quotient`). A linearly reductive parabolic subgroup is the
whole group, because the quotient by it is both affine and proper.

Characteristic zero is used to conclude that a group with a faithful completely reducible
representation is linearly reductive. In characteristic `p` the group `G` need not be reductive: a
purely inseparable field extension `D` of `k` is a counterexample. If the centre of `D` is separable
over `k`, then `G` is reductive in every characteristic, and by the theorem of Borel and Tits the
statements on parabolic and Borel subgroups still hold, but this is not proved here.

As everywhere for closed subgroups in Hopf coordinates, the zero Hopf ideal `⊥` cuts out the whole
group.

## Main results

* `TauCeti.UnitGroup.linearlyReductive_quotient`: every closed subgroup of `GL₁(D)` is linearly
  reductive.
* `TauCeti.UnitGroup.reductive_coordinateHopfAlgebra`: `GL₁(D)` is reductive.
* `TauCeti.UnitGroup.isParabolic_iff`: the only parabolic subgroup of `GL₁(D)` is `GL₁(D)`.
* `TauCeti.UnitGroup.isBorel_iff`, `TauCeti.UnitGroup.exists_isBorel_iff`: `GL₁(D)` has a Borel
  subgroup over `k` exactly when `D` is commutative.
* `TauCeti.UnitGroup.not_isBorel_quaternion`: the unit group of a quaternion division algebra has no
  Borel subgroup over the base field.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§20–21 and §23.
* J. S. Milne, *Algebraic Groups* (2017), §§17.c, 22.d and 25.a.
-/

public section

open WithConv

namespace TauCeti.UnitGroup

universe u

variable {k D : Type u} [Field k] [Ring D] [IsDomain D] [Algebra k D] [Module.Finite k D]

section Regular

attribute [local instance] regularComodule

variable (k D) in
/-- The left regular representation of the unit group of a division algebra is completely
reducible. -/
theorem isCompletelyReducible_regularComodule :
    Comodule.IsCompletelyReducible k (coordinateHopfAlgebra k D) D := by
  refine Comodule.isCompletelyReducible_of_forall_exists_hom_apply_eq fun v w hv ↦ ?_
  obtain ⟨d, rfl⟩ := (FiniteDimensional.isUnit k hv).dvd (a := w)
  exact ⟨mulRightHom k d, mulRightHom_apply d v⟩

/-- **The left regular representation of a division algebra is completely reducible on every
subgroup of its unit group.** The subgroup may be given by any morphism `f` of coalgebras out of the
coordinate algebra. -/
theorem isCompletelyReducible_corestrict_regularComodule {C : Type*} [AddCommGroup C] [Module k C]
    [Coalgebra k C] (f : coordinateHopfAlgebra k D →ₗc[k] C) :
    letI : Comodule k C D := Comodule.Corestrict f
    Comodule.IsCompletelyReducible k C D := by
  let : Comodule k C D := Comodule.Corestrict f
  refine Comodule.isCompletelyReducible_of_forall_exists_hom_apply_eq fun v w hv ↦ ?_
  obtain ⟨d, rfl⟩ := (FiniteDimensional.isUnit k hv).dvd (a := w)
  exact ⟨Comodule.corestrictHom f (mulRightHom k d), by simp⟩

variable [CharZero k]

/-- **Every closed subgroup of the unit group of a division algebra is linearly reductive**, over a
field of characteristic zero. -/
theorem linearlyReductive_quotient (I : HopfIdeal k (coordinateHopfAlgebra k D)) :
    linearlyReductiveCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k D) I) := by
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let : Comodule k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k D) I) D :=
    Comodule.Corestrict q.toCoalgHom
  exact linearlyReductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible
    (.of k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k D) I))
    (Comodule.isFaithful_corestrict_of_surjective q Ideal.Quotient.mk_surjective
      (isFaithful_regularComodule k D))
    (isCompletelyReducible_corestrict_regularComodule q.toCoalgHom)

variable (k D) in
/-- The unit group of a division algebra over a field of characteristic zero is reductive. -/
theorem reductive_coordinateHopfAlgebra :
    reductiveCommHopfAlgProperty k (.of k (coordinateHopfAlgebra k D)) :=
  reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible _
    (geometricallyConnected_coordinateHopfAlgebra k D) (isFaithful_regularComodule k D)
    (isCompletelyReducible_regularComodule k D)

end Regular

variable [CharZero k] {I : HopfIdeal k (coordinateHopfAlgebra k D)}

/-- **The unit group of a division algebra is its only parabolic subgroup**, over a field of
characteristic zero. -/
theorem isParabolic_iff : I.IsParabolic k (coordinateHopfAlgebra k D) ↔ I = ⊥ := by
  refine ⟨fun hI ↦ ?_, ?_⟩
  · exact hI.eq_bot_of_isLinearlyReductive (geometricallyConnected_coordinateHopfAlgebra k D)
      ((linearlyReductiveCommHopfAlgProperty_iff k _).mp (linearlyReductive_quotient I))
  · rintro rfl
    exact (HopfIdeal.isParabolic_bot_iff _).mpr
      ((smoothCommHopfAlgProperty_iff _).mpr inferInstance)

/-- **Borel subgroups of the unit group of a division algebra** `D` over a field of characteristic
zero: if `D` is commutative the whole group is one and the only one, and otherwise there is none. -/
theorem isBorel_iff :
    I.IsBorel k (coordinateHopfAlgebra k D) ↔ I = ⊥ ∧ IsMulCommutative D := by
  constructor
  · intro hI
    obtain rfl := isParabolic_iff.mp hI.isParabolic
    -- A reductive group with solvable geometric points is commutative.
    exact ⟨rfl, isCocomm_coordinateHopfAlgebra_iff.mp
      ((reductive_coordinateHopfAlgebra k D).isCocomm_of_geometricallySolvable
        (HopfIdeal.isBorel_bot_iff.mp hI).2.2)⟩
  · rintro ⟨rfl, _⟩
    exact HopfIdeal.isBorel_bot_iff.mpr ⟨(smoothCommHopfAlgProperty_iff _).mpr inferInstance,
      geometricallyConnected_coordinateHopfAlgebra k D,
      geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _⟩

variable (k D) in
/-- **The unit group of a division algebra is quasi-split exactly when the algebra is commutative**,
over a field of characteristic zero. Quasi-split means that there is a Borel subgroup over the base
field. -/
theorem exists_isBorel_iff :
    (∃ I, HopfIdeal.IsBorel k (coordinateHopfAlgebra k D) I) ↔ IsMulCommutative D := by
  simp only [isBorel_iff, exists_eq_left]

open Quaternion

/-- **The unit group of a quaternion division algebra is not quasi-split**: it has no Borel subgroup
over the base field. -/
theorem not_isBorel_quaternion {a b c : k} [IsDomain ℍ[k,a,b,c]]
    (I : HopfIdeal k (coordinateHopfAlgebra k ℍ[k,a,b,c])) :
    ¬ I.IsBorel k (coordinateHopfAlgebra k ℍ[k,a,b,c]) := by
  intro hI
  have := (isBorel_iff.mp hI).2
  -- The products `ij` and `ji` have different last coordinates `1` and `-1`.
  have h := mul_comm' (⟨0, 1, 0, 0⟩ : ℍ[k,a,b,c]) ⟨0, 0, 1, 0⟩
  simp [QuaternionAlgebra.ext_iff, eq_neg_iff_add_eq_zero, one_add_one_eq_two] at h

/-- The unit group of the rational Hamilton quaternions, the quaternion algebra over `ℚ` ramified at
`2` and `∞`, is not quasi-split. -/
example (I : HopfIdeal ℚ (coordinateHopfAlgebra ℚ ℍ[ℚ])) :
    ¬ I.IsBorel ℚ (coordinateHopfAlgebra ℚ ℍ[ℚ]) :=
  not_isBorel_quaternion I

end TauCeti.UnitGroup
