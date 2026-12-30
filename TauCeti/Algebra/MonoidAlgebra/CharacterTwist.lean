/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Defs

/-!
# Twisting a monoid algebra by a character

Let `χ : G →* k` be a multiplicative map from a monoid `G` to a commutative semiring `k`.
Multiplying every basis element `g` of the monoid algebra `k[G]` by the scalar `χ g` is
multiplicative, because `χ (g * h) = χ g * χ h`, so it extends to an algebra endomorphism
`MonoidAlgebra.charTwistAlgHom χ` of `k[G]` (and similarly `AddMonoidAlgebra.charTwistAlgHom χ`
on `R[M]` for `χ : Multiplicative M →* R`). When `χ : G →* kˣ` takes values in the units of `k`,
twisting by `χ⁻¹` undoes it, yielding the algebra automorphism `MonoidAlgebra.charTwist χ` (and
`AddMonoidAlgebra.charTwist χ` for `χ : Multiplicative M →* Rˣ`). On
coefficients it is the pointwise product `(charTwist χ x).coeff g = χ g * x.coeff g`.

On a representation `ρ`, an element `x` acts on the twisted representation
`Representation.charTwist χ ρ` as `charTwist χ x` acts on `ρ`
(`Representation.asAlgebraHom_charTwist`). The twists compose like the characters,
`charTwist χ ∘ charTwist ψ = charTwist (χ * ψ)`, so the twist by a character of order two, such as
the sign character of a symmetric group, is an involution. The twist by the sign character is the
automorphism `σ ↦ sgn(σ) σ` of the group algebra of a symmetric group, which exchanges the row
symmetrizer and the column antisymmetrizer of a Young tableau and its transpose.

## Main definitions and results

* `MonoidAlgebra.charTwistAlgHom χ`: the algebra endomorphism of `k[G]` scaling `single g a` by
  `χ g` (`charTwistAlgHom_single`, `coeff_charTwistAlgHom`, `charTwistAlgHom_one`,
  `charTwistAlgHom_comp`, `mapDomainAlgHom_comp_charTwistAlgHom`).
* `MonoidAlgebra.charTwist χ`: the algebra automorphism of `k[G]` for unit-valued `χ : G →* kˣ`
  with `charTwist χ (single g a) = single g (χ g * a)` (`MonoidAlgebra.charTwist_single`).
* `MonoidAlgebra.coeff_charTwist`: its coefficients are `χ g * x.coeff g`.
* `MonoidAlgebra.charTwist_charTwist` and `MonoidAlgebra.charTwist_symm`: twists compose like
  characters, and the inverse twist is the twist by the inverse character.
* `TauCeti.DiagonalizableGroup.point_charTwist`: evaluation at `θ` after the twist by `χ` is
  evaluation at `χ * θ`.
* `MonoidAlgebra.comul_charTwist` and `MonoidAlgebra.comul_charTwistAlgHom`: the
  comultiplication of a twisted element is the comultiplication of the element, twisted in the
  first tensor factor (likewise `AddMonoidAlgebra.comul_charTwist` and
  `AddMonoidAlgebra.comul_charTwistAlgHom`).
* `AddMonoidAlgebra.charTwistAlgHom χ`: the additive-monoid-algebra analogue for
  `χ : Multiplicative M →* R` (`charTwistAlgHom_single`, `coeff_charTwistAlgHom`,
  `charTwistAlgHom_one`, `charTwistAlgHom_comp`, `mapDomainAlgHom_comp_charTwistAlgHom`).
* `AddMonoidAlgebra.charTwist χ`: the algebra automorphism of `R[M]` for unit-valued
  `χ : Multiplicative M →* Rˣ` (`charTwist_single`, `coeff_charTwist`, `charTwist_charTwist`,
  `charTwist_one`, `charTwist_symm`).

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 4, §4.1, for
  the twist by the sign character.

## Provenance

`AddMonoidAlgebra.charTwistAlgHom` and its compatibility with `mapDomainAlgHom` are adapted and
generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit `647eeedb4f`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean` (`New.Variety.PerfectLine.charTwist` and
`charTwist_comp_discToTorus`).
-/

public section

namespace MonoidAlgebra

variable {k G : Type*} [CommSemiring k] [Monoid G]

/-- The algebra endomorphism of `k[G]` scaling each basis element `g` by `χ g`. -/
noncomputable def charTwistAlgHom (χ : G →* k) :
    MonoidAlgebra k G →ₐ[k] MonoidAlgebra k G :=
  lift k (MonoidAlgebra k G) G
    { toFun := fun g ↦ single g (χ g)
      map_one' := by rw [map_one, one_def]
      map_mul' := fun g h ↦ by rw [single_mul_single, map_mul] }

/-- `charTwistAlgHom χ` scales `single g a` by `χ g`. -/
@[simp]
theorem charTwistAlgHom_single (χ : G →* k) (g : G) (a : k) :
    charTwistAlgHom χ (single g a) = single g (χ g * a) := by
  simp only [charTwistAlgHom, lift_single, MonoidHom.coe_mk, OneHom.coe_mk, smul_single,
    smul_eq_mul]
  rw [mul_comm]

/-- The `g`-th coefficient of `charTwistAlgHom χ x` is `χ g * x.coeff g`. -/
@[simp]
theorem coeff_charTwistAlgHom (χ : G →* k) (x : MonoidAlgebra k G) (g : G) :
    (charTwistAlgHom χ x).coeff g = χ g * x.coeff g := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single h a =>
    simp only [charTwistAlgHom_single, coeff_single, Finsupp.single_apply]
    by_cases hhg : g = h <;> simp [hhg]

/-- Twisting by `ψ` and then by `χ` is twisting by `χ * ψ`. -/
theorem charTwistAlgHom_comp (χ ψ : G →* k) :
    (charTwistAlgHom χ).comp (charTwistAlgHom ψ) = charTwistAlgHom (χ * ψ) := by
  refine algHom_ext (fun g ↦ ?_) (AlgHom.ext fun a ↦ ?_)
  · simp
  · simp

/-- Twisting by the trivial character is the identity endomorphism. -/
@[simp]
theorem charTwistAlgHom_one : charTwistAlgHom (1 : G →* k) = AlgHom.id k _ := by
  refine algHom_ext (fun g ↦ ?_) (AlgHom.ext fun a ↦ ?_)
  · simp
  · simp

/-- `charTwistAlgHom` commutes with `mapDomainAlgHom`. -/
theorem mapDomainAlgHom_comp_charTwistAlgHom {H : Type*} [Monoid H] (f : G →* H) (χ : H →* k) :
    (mapDomainAlgHom k k f).comp (charTwistAlgHom (χ.comp f)) =
      (charTwistAlgHom χ).comp (mapDomainAlgHom k k f) := by
  refine algHom_ext (fun g ↦ ?_) (AlgHom.ext fun a ↦ ?_)
  · simp
  · simp

/-- The comultiplication of `charTwistAlgHom χ x` is the comultiplication of `x`, twisted in the
first tensor factor. -/
theorem comul_charTwistAlgHom (χ : G →* k) (x : MonoidAlgebra k G) :
    Coalgebra.comul (R := k) (charTwistAlgHom χ x) =
      (charTwistAlgHom χ).toLinearMap.rTensor (MonoidAlgebra k G) (Coalgebra.comul (R := k) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    simpa using (TensorProduct.smul_tmul (χ g) (single g 1 : MonoidAlgebra k G)
      (single g a : MonoidAlgebra k G)).symm

/-- The **twist of `k[G]` by a character** `χ : G →* kˣ`: the algebra automorphism multiplying the
basis element `g` by the scalar `χ g`, with inverse the twist by `χ⁻¹`. -/
noncomputable def charTwist (χ : G →* kˣ) : MonoidAlgebra k G ≃ₐ[k] MonoidAlgebra k G :=
  AlgEquiv.ofAlgHom
    (charTwistAlgHom ((Units.coeHom k).comp χ))
    (charTwistAlgHom ((Units.coeHom k).comp χ⁻¹))
    (by
      rw [charTwistAlgHom_comp]
      have h : (Units.coeHom k).comp χ * (Units.coeHom k).comp χ⁻¹ = 1 := by
        ext g; simp
      rw [h, charTwistAlgHom_one])
    (by
      rw [charTwistAlgHom_comp]
      have h : (Units.coeHom k).comp χ⁻¹ * (Units.coeHom k).comp χ = 1 := by
        ext g; simp
      rw [h, charTwistAlgHom_one])

/-- The twist by `χ` scales the basis element `g` by `χ g`. -/
@[simp]
theorem charTwist_single (χ : G →* kˣ) (g : G) (a : k) :
    charTwist χ (single g a) = single g ((χ g : k) * a) :=
  charTwistAlgHom_single ((Units.coeHom k).comp χ) g a

/-- The twist by `χ` sends `of g` to `χ g • of g`. -/
theorem charTwist_of (χ : G →* kˣ) (g : G) : charTwist χ (of k G g) = (χ g : k) • of k G g := by
  rw [of_apply, charTwist_single, mul_one, smul_single, smul_eq_mul, mul_one]

/-- The coefficients of a twisted element are the coefficients of the element multiplied
pointwise by the character. -/
@[simp]
theorem coeff_charTwist (χ : G →* kˣ) (x : MonoidAlgebra k G) (g : G) :
    (charTwist χ x).coeff g = (χ g : k) * x.coeff g :=
  coeff_charTwistAlgHom ((Units.coeHom k).comp χ) x g

/-- Twists compose like the characters: twisting by `ψ` and then by `χ` is twisting by
`χ * ψ`. -/
@[simp]
theorem charTwist_charTwist (χ ψ : G →* kˣ) (x : MonoidAlgebra k G) :
    charTwist χ (charTwist ψ x) = charTwist (χ * ψ) x := by
  have h : (Units.coeHom k).comp χ * (Units.coeHom k).comp ψ =
      (Units.coeHom k).comp (χ * ψ) := by
    ext g; simp
  simpa only [charTwist, AlgEquiv.ofAlgHom_apply, AlgHom.comp_apply, h] using
    congr($(charTwistAlgHom_comp ((Units.coeHom k).comp χ) ((Units.coeHom k).comp ψ)) x)

/-- The twist by the trivial character is the identity. -/
@[simp]
theorem charTwist_one : charTwist (1 : G →* kˣ) = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ by
    have h : (Units.coeHom k).comp (1 : G →* kˣ) = 1 := by ext g; simp
    simpa only [charTwist, AlgEquiv.ofAlgHom_apply, h, AlgEquiv.coe_refl, AlgHom.id_apply,
      id_eq] using congr($(charTwistAlgHom_one (k := k) (G := G)) x)

/-- The inverse of the twist by `χ` is the twist by `χ⁻¹`. -/
@[simp]
theorem charTwist_symm (χ : G →* kˣ) : (charTwist χ).symm = charTwist χ⁻¹ :=
  (rfl)

/-- The twist by a character of order dividing two is an involution. -/
theorem charTwist_involutive {χ : G →* kˣ} (hχ : χ * χ = 1) :
    Function.Involutive (charTwist χ) := fun x ↦ by
  rw [charTwist_charTwist, hχ, charTwist_one, AlgEquiv.coe_refl, id_eq]

/-- The comultiplication of a twisted element is the comultiplication of the element, twisted in
the first tensor factor. -/
theorem comul_charTwist (χ : G →* kˣ) (x : MonoidAlgebra k G) :
    Coalgebra.comul (R := k) (charTwist χ x) =
      (charTwist χ).toLinearMap.rTensor (MonoidAlgebra k G) (Coalgebra.comul (R := k) x) :=
  comul_charTwistAlgHom ((Units.coeHom k).comp χ) x

/-- **Evaluation at a product of characters**: the value at `θ` of the twist of `x` by `χ` is the
value of `x` at `χ * θ`. -/
@[simp]
theorem _root_.TauCeti.DiagonalizableGroup.point_charTwist (χ θ : G →* kˣ)
    (x : MonoidAlgebra k G) :
    TauCeti.DiagonalizableGroup.point θ (charTwist χ x) =
      TauCeti.DiagonalizableGroup.point (χ * θ) x := by
  induction x using induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a => simp [mul_assoc, mul_left_comm]

end MonoidAlgebra

namespace AddMonoidAlgebra

variable {R M : Type*} [CommSemiring R] [AddMonoid M]

/-- The algebra endomorphism of `R[M]` scaling each monomial `single m r` by
`χ (Multiplicative.ofAdd m)`. -/
noncomputable def charTwistAlgHom (χ : Multiplicative M →* R) :
    AddMonoidAlgebra R M →ₐ[R] AddMonoidAlgebra R M :=
  lift R (AddMonoidAlgebra R M) M
    { toFun := fun m ↦ single m.toAdd (χ m)
      map_one' := by rw [toAdd_one, map_one, one_def]
      map_mul' := fun a b ↦ by rw [toAdd_mul, map_mul, single_mul_single] }

/-- `charTwistAlgHom χ` scales `single m r` by `χ (Multiplicative.ofAdd m)`. -/
@[simp]
theorem charTwistAlgHom_single (χ : Multiplicative M →* R) (m : M) (r : R) :
    charTwistAlgHom χ (single m r) = single m (χ (Multiplicative.ofAdd m) * r) := by
  simp only [charTwistAlgHom, lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    smul_single, smul_eq_mul]
  rw [mul_comm]

/-- The `m`-th coefficient of `charTwistAlgHom χ x` is `χ (Multiplicative.ofAdd m) * x.coeff m`. -/
@[simp]
theorem coeff_charTwistAlgHom (χ : Multiplicative M →* R) (x : AddMonoidAlgebra R M) (m : M) :
    (charTwistAlgHom χ x).coeff m = χ (Multiplicative.ofAdd m) * x.coeff m := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single a r =>
    simp only [charTwistAlgHom_single, coeff_single, Finsupp.single_apply]
    by_cases h : m = a <;> simp [h]

/-- Twisting by the trivial character is the identity endomorphism. -/
@[simp]
theorem charTwistAlgHom_one : charTwistAlgHom (1 : Multiplicative M →* R) = AlgHom.id R _ := by
  ext m; simp

/-- Twisting by `ψ` and then by `χ` is twisting by `χ * ψ`. -/
theorem charTwistAlgHom_comp (χ ψ : Multiplicative M →* R) :
    (charTwistAlgHom χ).comp (charTwistAlgHom ψ) = charTwistAlgHom (χ * ψ) := by
  ext m; simp

/-- `charTwistAlgHom` commutes with `mapDomainAlgHom`. -/
theorem mapDomainAlgHom_comp_charTwistAlgHom {N : Type*} [AddMonoid N] (f : M →+ N)
    (χ : Multiplicative N →* R) :
    (mapDomainAlgHom R R f).comp (charTwistAlgHom (χ.comp f.toMultiplicative)) =
      (charTwistAlgHom χ).comp (mapDomainAlgHom R R f) := by
  ext m; simp

/-- The comultiplication of `charTwistAlgHom χ x` is the comultiplication of `x`, twisted in the
first tensor factor. -/
theorem comul_charTwistAlgHom (χ : Multiplicative M →* R) (x : AddMonoidAlgebra R M) :
    Coalgebra.comul (R := R) (charTwistAlgHom χ x) =
      (charTwistAlgHom χ).toLinearMap.rTensor (AddMonoidAlgebra R M)
        (Coalgebra.comul (R := R) x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a =>
    simpa using (TensorProduct.smul_tmul (χ (Multiplicative.ofAdd m))
      (single m 1 : AddMonoidAlgebra R M) (single m a : AddMonoidAlgebra R M)).symm

/-- The **twist of `R[M]` by a character** `χ : Multiplicative M →* Rˣ`: the algebra automorphism
multiplying the monomial `single m r` by the unit `χ (Multiplicative.ofAdd m)`, with inverse the
twist by `χ⁻¹`. -/
noncomputable def charTwist (χ : Multiplicative M →* Rˣ) :
    AddMonoidAlgebra R M ≃ₐ[R] AddMonoidAlgebra R M :=
  AlgEquiv.ofAlgHom
    (charTwistAlgHom ((Units.coeHom R).comp χ))
    (charTwistAlgHom ((Units.coeHom R).comp χ⁻¹))
    (by ext m; simp)
    (by ext m; simp)

/-- The twist by `χ` scales the monomial `single m r` by `χ (Multiplicative.ofAdd m)`. -/
@[simp]
theorem charTwist_single (χ : Multiplicative M →* Rˣ) (m : M) (r : R) :
    charTwist χ (single m r) = single m ((χ (Multiplicative.ofAdd m) : R) * r) :=
  charTwistAlgHom_single ((Units.coeHom R).comp χ) m r

/-- The coefficients of a twisted element are the coefficients of the element multiplied
pointwise by the character. -/
@[simp]
theorem coeff_charTwist (χ : Multiplicative M →* Rˣ) (x : AddMonoidAlgebra R M) (m : M) :
    (charTwist χ x).coeff m = (χ (Multiplicative.ofAdd m) : R) * x.coeff m :=
  coeff_charTwistAlgHom ((Units.coeHom R).comp χ) x m

/-- Twists compose like the characters: twisting by `ψ` and then by `χ` is twisting by
`χ * ψ`. -/
@[simp]
theorem charTwist_charTwist (χ ψ : Multiplicative M →* Rˣ) (x : AddMonoidAlgebra R M) :
    charTwist χ (charTwist ψ x) = charTwist (χ * ψ) x := by
  have h : (Units.coeHom R).comp χ * (Units.coeHom R).comp ψ =
      (Units.coeHom R).comp (χ * ψ) := by
    ext m; simp
  simpa only [charTwist, AlgEquiv.ofAlgHom_apply, AlgHom.comp_apply, h] using
    congr($(charTwistAlgHom_comp ((Units.coeHom R).comp χ) ((Units.coeHom R).comp ψ)) x)

/-- The twist by the trivial character is the identity. -/
@[simp]
theorem charTwist_one : charTwist (1 : Multiplicative M →* Rˣ) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (by ext m; simp)

/-- The inverse of the twist by `χ` is the twist by `χ⁻¹`. -/
@[simp]
theorem charTwist_symm (χ : Multiplicative M →* Rˣ) : (charTwist χ).symm = charTwist χ⁻¹ :=
  (rfl)

/-- The comultiplication of a twisted element is the comultiplication of the element, twisted in
the first tensor factor. -/
theorem comul_charTwist (χ : Multiplicative M →* Rˣ) (x : AddMonoidAlgebra R M) :
    Coalgebra.comul (R := R) (charTwist χ x) =
      (charTwist χ).toLinearMap.rTensor (AddMonoidAlgebra R M) (Coalgebra.comul (R := R) x) :=
  comul_charTwistAlgHom ((Units.coeHom R).comp χ) x

end AddMonoidAlgebra
