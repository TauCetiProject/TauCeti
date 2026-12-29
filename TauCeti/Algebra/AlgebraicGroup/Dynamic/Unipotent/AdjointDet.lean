/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Basic

/-!
# The determinant of the adjoint action of a dynamic parabolic on the Lie algebra of `U(λ)`

Let `λ` be a cocharacter of an affine group `G` over a commutative ring `R`, with dynamic parabolic
`P(λ)` and dynamic unipotent subgroup `U(λ)`. The rational points of `P(λ)` normalize `U(λ)`, so
they act on its Lie algebra by the adjoint representation of `G`. If `Lie U(λ)` is a finite
projective module, the determinant of this action is a character of `P(λ)(R)` with values in `Rˣ`.
Over a field, if `G` is of finite type, it is trivial on `U(λ)(R)`.

Over a nonarchimedean local field, if `G` is smooth, its absolute value is the factor by which
conjugation scales Haar measure on the points of `U(λ)`; see
`TauCeti.Cocharacter.conjModulus_unipotent`.

## Main definitions

* `TauCeti.Cocharacter.unipotentAdjointDet`: the character `p ↦ det(Ad(p) | Lie U(λ))`.

## Main results

* `TauCeti.Cocharacter.parabolic_le_normalizer_unipotent` and
  `TauCeti.Cocharacter.parabolic_le_stabilizer_unipotentDefiningHopfIdeal`: `P(λ)` normalizes
  `U(λ)`, on points and as a closed subgroup.
* `TauCeti.Cocharacter.unipotentAdjointDet_eq_one_of_mem_unipotent`: it is trivial on `U(λ)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti WithConv

universe u

namespace TauCeti.Cocharacter

section CommRing

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

variable {l} in
/-- The points of the dynamic parabolic `P(λ)`, with values in any algebra, normalize those of the
dynamic unipotent subgroup `U(λ)`. -/
theorem parabolic_le_normalizer_unipotent {A : Type*} [CommRing A] [Algebra R A] :
    parabolic A l ≤ Subgroup.normalizer (unipotent A l : Set (WithConv (H →ₐ[R] A))) :=
  Subgroup.le_normalizer_iff.mpr fun _ hp _ hu ↦ conj_mem_unipotent hp hu

/-- The rational points of the dynamic parabolic `P(λ)` normalize the closed subgroup `U(λ)`. -/
theorem parabolic_le_stabilizer_unipotentDefiningHopfIdeal :
    parabolic R l ≤
      MulAction.stabilizer (WithConv (H →ₐ[R] R)) l.unipotentDefiningHopfIdeal := fun _ hp ↦
  MulAction.mem_stabilizer_iff.mpr
    (l.conjugate_unipotentDefiningHopfIdeal_eq_self_of_mem_parabolic hp)

variable [Module.Finite R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]
  [Module.Projective R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]

/-- The determinant of the adjoint action of the rational points of the dynamic parabolic `P(λ)` on
the Lie algebra of the dynamic unipotent subgroup `U(λ)`, which is assumed to be a finite projective
module. -/
noncomputable def unipotentAdjointDet : parabolic R l →* Rˣ :=
  l.unipotentDefiningHopfIdeal.stabilizerAdjointDet.comp
    (Subgroup.inclusion (parabolic_le_stabilizer_unipotentDefiningHopfIdeal l))

/-- `unipotentAdjointDet` is the character `TauCeti.HopfIdeal.stabilizerAdjointDet` of the closed
subgroup `U(λ)`, at the rational points of `P(λ)`. -/
theorem unipotentAdjointDet_apply (p : parabolic R l) :
    unipotentAdjointDet l p = l.unipotentDefiningHopfIdeal.stabilizerAdjointDet
      ⟨p, parabolic_le_stabilizer_unipotentDefiningHopfIdeal l p.property⟩ :=
  (rfl)

end CommRing

section Field

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
  {l : H →ₐc[k] LaurentPolynomial k}

/-- The rational points of `U(λ)` act on the Lie algebra of `U(λ)` with determinant `1`. -/
theorem unipotentAdjointDet_eq_one_of_mem_unipotent {p : parabolic k l}
    (hp : (p : WithConv (H →ₐ[k] k)) ∈ unipotent k l) : unipotentAdjointDet l p = 1 := by
  rw [unipotentAdjointDet_apply]
  exact HopfIdeal.stabilizerAdjointDet_eq_one_of_isUnipotentPoint _
    (isUnipotentPoint_of_mem_unipotent l hp)

end Field

end TauCeti.Cocharacter
