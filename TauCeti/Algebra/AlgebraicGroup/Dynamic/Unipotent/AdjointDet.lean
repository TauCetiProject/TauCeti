/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality

/-!
# The determinant of the adjoint action of a dynamic parabolic on the Lie algebra of `U(λ)`

Let `λ` be a cocharacter of an affine group `G` over a commutative ring `R`, with dynamic parabolic
`P(λ)` and dynamic unipotent subgroup `U(λ)`. The rational points of `P(λ)` normalize `U(λ)`, so
they act on its Lie algebra by the adjoint representation of `G`. If `Lie U(λ)` is a finite
projective module, the determinant of this action is a character of `P(λ)(R)` with values in `Rˣ`.
Over a field, if `U(λ)` is of finite type, it is trivial on `U(λ)(R)`.

Over a nonarchimedean local field, if `U(λ)` is smooth, as it is for smooth `G`, its absolute
value is the factor by which conjugation scales Haar measure on the points of `U(λ)`; see
`BialgHom.conjModulus_unipotent`.

## Main definitions

* `BialgHom.unipotentAdjointRepresentation`: the adjoint action of `P(λ)(R)` on `Lie U(λ)`.
* `BialgHom.unipotentAdjointDet`: the character `p ↦ det(Ad(p) | Lie U(λ))`.

## Main results

* `BialgHom.unipotentAdjointDet_eq_one_of_mem_unipotent`: over a field, if the cotangent space
  of `U(λ)` at the identity is finite-dimensional, it is trivial on `U(λ)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv

universe u

namespace BialgHom

section CommRing

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- The adjoint action of the rational points of the dynamic parabolic `P(λ)` on the Lie algebra of
the dynamic unipotent subgroup `U(λ)`. -/
noncomputable def unipotentAdjointRepresentation :
    Representation R (parabolic R l) (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)) :=
  l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation.comp
    (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal)

/-- `unipotentAdjointRepresentation` is the representation
`TauCeti.HopfIdeal.stabilizerAdjointRepresentation` of the closed subgroup `U(λ)`, at the rational
points of `P(λ)`. -/
theorem unipotentAdjointRepresentation_apply (p : parabolic R l) :
    l.unipotentAdjointRepresentation p =
      l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation
        ⟨p, l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p.property⟩ :=
  (rfl)

/-- On derivations of the coordinate ring of the ambient group, `unipotentAdjointRepresentation` is
the adjoint representation of that group. -/
@[simp]
theorem coe_unipotentAdjointRepresentation_apply (p : parabolic R l)
    (d : l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)) :
    (l.unipotentAdjointRepresentation p d : Derivation R H (Bialgebra.CounitAlgebra R H R)) =
      Derivation.adjointRepresentation R H R (p : WithConv (H →ₐ[R] R)) d := by
  rw [unipotentAdjointRepresentation_apply, HopfIdeal.coe_stabilizerAdjointRepresentation_apply,
    Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

variable [Module.Finite R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]
  [Module.Projective R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]

/-- The determinant of the adjoint action of the rational points of the dynamic parabolic `P(λ)` on
the Lie algebra of the dynamic unipotent subgroup `U(λ)`, which is assumed to be a finite projective
module. -/
noncomputable def unipotentAdjointDet : parabolic R l →* Rˣ :=
  l.unipotentDefiningHopfIdeal.stabilizerAdjointDet.comp
    (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal)

/-- `unipotentAdjointDet` is the character `TauCeti.HopfIdeal.stabilizerAdjointDet` of the closed
subgroup `U(λ)`, at the rational points of `P(λ)`. -/
theorem unipotentAdjointDet_apply (p : parabolic R l) :
    l.unipotentAdjointDet p = l.unipotentDefiningHopfIdeal.stabilizerAdjointDet
      ⟨p, l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p.property⟩ :=
  (rfl)

/-- `unipotentAdjointDet` is the determinant of `unipotentAdjointRepresentation`. -/
@[simp]
theorem val_unipotentAdjointDet_apply (p : parabolic R l) :
    (l.unipotentAdjointDet p : R) =
      LinearMap.projectiveDet (l.unipotentAdjointRepresentation p) := by
  rw [unipotentAdjointDet_apply, unipotentAdjointRepresentation_apply,
    HopfIdeal.val_stabilizerAdjointDet_apply]

end CommRing

section Field

-- The shared universe is required by `Cocharacter.isUnipotentPoint_quotient_of_le_unipotent`.
variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (l : H →ₐc[k] LaurentPolynomial k)
  [Module.Finite k (Bialgebra.CotangentSpace k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal))]

/-- The rational points of `U(λ)` act on the Lie algebra of `U(λ)` with determinant `1`, if the
cotangent space of `U(λ)` at the identity is finite-dimensional. -/
theorem unipotentAdjointDet_eq_one_of_mem_unipotent {p : parabolic k l}
    (hp : (p : WithConv (H →ₐ[k] k)) ∈ unipotent k l) : l.unipotentAdjointDet p = 1 := by
  rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hp
  obtain ⟨x, hxp⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).2 hp
  -- The points of `U(λ)` over an algebraic closure are unipotent, and this descends to `k`.
  have hxu : HopfAlgebra.IsUnipotentPoint x :=
    (HopfAlgebra.isUnipotentPoint_mapValue_iff_of_injective x
      (Algebra.ofId k (AlgebraicClosure k)) (algebraMap k (AlgebraicClosure k)).injective).1 <|
      isUnipotentPoint_quotient_of_le_unipotent (.of k H) _ l (AlgebraicClosure k)
        (quotientPointsSubgroup_unipotentDefiningHopfIdeal l).le _
  rw [unipotentAdjointDet_apply]
  exact HopfIdeal.stabilizerAdjointDet_eq_one_of_isUnipotentPoint _ hxp hxu

end Field

end BialgHom
