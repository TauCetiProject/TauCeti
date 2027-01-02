/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.LinearAlgebra.Determinant.ConstantRank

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

The determinant `det(1 - Ad(p⁻¹) | Lie U(λ))` is a second function on `P(λ)(R)`. It is not a
character, but it is invariant under conjugation. Over a domain it vanishes exactly when `Ad(p)`
fixes a nonzero vector of `Lie U(λ)`.

## Main definitions

* `BialgHom.unipotentAdjointDet`: the character `p ↦ det(Ad(p) | Lie U(λ))`.
* `BialgHom.unipotentAdjointDetOneSubInv`: the function `p ↦ det(1 - Ad(p⁻¹) | Lie U(λ))`.

## Main results

* `BialgHom.unipotentAdjointDet_eq_one_of_mem_unipotent`: over a field, if the cotangent space
  of `U(λ)` at the identity is finite-dimensional, it is trivial on `U(λ)`.
* `BialgHom.unipotentAdjointDetOneSubInv_conj` and `BialgHom.unipotentAdjointDetOneSubInv_inv`: the
  values of `det(1 - Ad(p⁻¹) | Lie U(λ))` at conjugates and inverses.
* `BialgHom.unipotentAdjointDetOneSubInv_eq_zero_iff`: the criterion for its vanishing.
* `BialgHom.val_unipotentAdjointDet_eq_det` and `BialgHom.unipotentAdjointDetOneSubInv_eq_det`: both
  functions are given by `LinearMap.det` if `Lie U(λ)` is finite free.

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

section Det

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

end Det

/-- If `Lie U(λ)` is finite free, `unipotentAdjointDet` is the determinant `LinearMap.det` of the
adjoint action on it. -/
theorem val_unipotentAdjointDet_eq_det
    [Module.Free R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]
    [Module.Finite R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))] (p : parabolic R l) :
    (l.unipotentAdjointDet p : R) =
      LinearMap.det (l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)
        ⟨p, l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p.property⟩) := by
  rw [unipotentAdjointDet_apply, HopfIdeal.val_stabilizerAdjointDet_apply,
    LinearMap.projectiveDet_eq_det]

section DetOneSub

variable [Module.Finite R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]
  [Module.Projective R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]

/-- The determinant `det(1 - Ad(p⁻¹) | Lie U(λ))`, for a rational point `p` of the dynamic parabolic
`P(λ)`. As in `BialgHom.unipotentAdjointDet`, the Lie algebra of the dynamic unipotent subgroup
`U(λ)` is assumed to be a finite projective module. Over a domain the determinant vanishes exactly
when `Ad(p)` fixes a nonzero vector of `Lie U(λ)`; see
`BialgHom.unipotentAdjointDetOneSubInv_eq_zero_iff`. -/
noncomputable def unipotentAdjointDetOneSubInv (p : parabolic R l) : R :=
  LinearMap.projectiveDet (1 - l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)
    (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p⁻¹))

/-- `unipotentAdjointDetOneSubInv` in terms of the adjoint representation
`TauCeti.HopfIdeal.stabilizerAdjointRepresentation` of the closed subgroup `U(λ)`. -/
theorem unipotentAdjointDetOneSubInv_def (p : parabolic R l) :
    l.unipotentAdjointDetOneSubInv p = LinearMap.projectiveDet
      (1 - l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)
        ⟨(p : WithConv (H →ₐ[R] R))⁻¹,
          l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal (inv_mem p.property)⟩) :=
  (rfl)

/-- `det(1 - Ad(p⁻¹) | Lie U(λ))` is invariant under conjugation in `P(λ)`. -/
@[simp]
theorem unipotentAdjointDetOneSubInv_conj (q p : parabolic R l) :
    l.unipotentAdjointDetOneSubInv (q * p * q⁻¹) = l.unipotentAdjointDetOneSubInv p := by
  let ρ := (l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)).comp
    (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal)
  have h : 1 - ρ (q * p * q⁻¹)⁻¹ = ρ q * (1 - ρ p⁻¹) * ρ q⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  -- the left side is the definition, with `ρ` unfolded
  calc LinearMap.projectiveDet (1 - ρ (q * p * q⁻¹)⁻¹) = LinearMap.projectiveDet (1 - ρ p⁻¹) := by
        rw [h, map_mul, map_mul, mul_right_comm, ← map_mul LinearMap.projectiveDet, ← map_mul ρ,
          mul_inv_cancel, map_one, map_one, one_mul]

/-- The determinants for `p⁻¹` and `p`, if the finite projective module `Lie U(λ)` has constant rank
`d`: `det(1 - Ad(p)) = (-1) ^ d * det(Ad(p)) * det(1 - Ad(p⁻¹))` on `Lie U(λ)`. -/
theorem unipotentAdjointDetOneSubInv_inv {d : ℕ}
    (hd : ∀ x, Module.rankAtStalk (R := R)
      (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)) x = d) (p : parabolic R l) :
    l.unipotentAdjointDetOneSubInv p⁻¹ =
      (-1) ^ d * l.unipotentAdjointDet p * l.unipotentAdjointDetOneSubInv p := by
  let ρ := (l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)).comp
    (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal)
  have h : 1 - ρ p⁻¹⁻¹ = (-1 : R) • (ρ p * (1 - ρ p⁻¹)) := by
    rw [mul_sub, ← map_mul, mul_inv_cancel, map_one, inv_inv, mul_one]
    module
  rw [unipotentAdjointDet_apply, HopfIdeal.val_stabilizerAdjointDet_apply, mul_assoc]
  -- both sides are the definitions, with `ρ` unfolded
  calc LinearMap.projectiveDet (1 - ρ p⁻¹⁻¹)
      _ = (-1) ^ d * (LinearMap.projectiveDet (ρ p) * LinearMap.projectiveDet (1 - ρ p⁻¹)) := by
        rw [h, LinearMap.projectiveDet_smul hd, map_mul]

/-- Over a domain, and if `Lie U(λ)` is finite projective, the determinant
`det(1 - Ad(p⁻¹) | Lie U(λ))` vanishes exactly when `Ad(p)` fixes a nonzero vector of
`Lie U(λ)`. -/
theorem unipotentAdjointDetOneSubInv_eq_zero_iff [IsDomain R] {p : parabolic R l} :
    l.unipotentAdjointDetOneSubInv p = 0 ↔
      ∃ d ∈ l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R), d ≠ 0 ∧
        Derivation.adjointRepresentation R H R (p : WithConv (H →ₐ[R] R)) d = d := by
  have h (d : l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)) :
      d ∈ LinearMap.ker (1 - l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)
        (Subgroup.inclusion l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal p⁻¹)) ↔
      Derivation.adjointRepresentation R H R (p : WithConv (H →ₐ[R] R)) d = d := by
    simp [sub_eq_zero, eq_comm (a := d), Representation.inv_apply_eq_iff, Subtype.ext_iff,
      HopfIdeal.coe_stabilizerAdjointRepresentation_apply, Algebra.ofId_self,
      -Derivation.adjointRepresentation_apply]
  rw [unipotentAdjointDetOneSubInv, ← not_iff_not, ← ne_eq, ← mem_nonZeroDivisors_iff_ne_zero,
    LinearMap.projectiveDet_mem_nonZeroDivisors_iff, ← LinearMap.ker_eq_bot, ← not_iff_not,
    not_not, ← ne_eq, Submodule.ne_bot_iff]
  simp only [h, Subtype.exists, ne_eq, ← ZeroMemClass.coe_eq_zero, exists_and_left, exists_prop]
  exact exists_congr fun d ↦ by tauto

end DetOneSub

/-- If `Lie U(λ)` is finite free, `unipotentAdjointDetOneSubInv` is the determinant `LinearMap.det`
of `1 - Ad(p⁻¹)` on it. -/
theorem unipotentAdjointDetOneSubInv_eq_det
    [Module.Free R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))]
    [Module.Finite R (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R))] (p : parabolic R l) :
    l.unipotentAdjointDetOneSubInv p =
      LinearMap.det (1 - l.unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := R)
        ⟨(p : WithConv (H →ₐ[R] R))⁻¹,
          l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal (inv_mem p.property)⟩) := by
  rw [unipotentAdjointDetOneSubInv_def, LinearMap.projectiveDet_eq_det]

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
