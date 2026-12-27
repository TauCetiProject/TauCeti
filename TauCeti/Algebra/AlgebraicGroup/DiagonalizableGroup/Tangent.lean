/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map

/-!
# Tangent vectors at the counit of a monoid algebra

The dual numbers identify tangent derivations with additive functions on the
monoid of exponents. The differential of a character evaluates such a function.
On the tangent vector induced by a cocharacter the differential is the value
of the integral character-cocharacter pairing in the coefficient algebra.
-/

public section

namespace TauCeti.DiagonalizableGroup

open TauCeti.Bialgebra

noncomputable section

variable {R B : Type*}

section

variable {X : Type*} [CommMonoid X] [CommSemiring R] [Semiring B] [Algebra R B]

local notation "A" => MonoidAlgebra R X
local notation "C" => CounitAlgebra R A B

private def monomialDerivative (d : Derivation R A C) : Additive X →+ C where
  toFun m := d (MonoidAlgebra.single m.toMul 1)
  map_zero' := by
    simpa only [toMul_zero, ← MonoidAlgebra.one_def] using d.map_one_eq_zero
  map_add' m n := by
    rw [toMul_add, ← mul_one (1 : R), ← MonoidAlgebra.single_mul_single,
      Derivation.leibniz]
    simp only [Algebra.smul_def, CounitAlgebra.algebraMap_apply,
      MonoidAlgebra.counit_single, _root_.Bialgebra.counit_one, map_one]
    -- The counit calculation leaves `1 : B`, while derivation values lie in the synonym `C`.
    -- Display its identical multiplication on `C` so that `one_mul` applies.
    change (1 : C) * d _ + (1 : C) * d _ = d _ + d _
    simp only [one_mul, add_comm]

private theorem monomialDerivative_apply (d : Derivation R A C) (m : Additive X) :
    monomialDerivative d m = d (MonoidAlgebra.single m.toMul 1) :=
  rfl

variable (R B) in
/-- Differentiation at the identity takes a monomial to a linear functional on the tangent space.
Multiplication of monomials becomes addition of functionals. -/
def characterToTangentDual : Additive X →+ Module.Dual B (Derivation R A C) where
  toFun m :=
    { toFun := fun d ↦ CounitAlgebra.algEquivSelf R A B (d (MonoidAlgebra.single m.toMul 1))
      map_add' := fun _ _ ↦ (CounitAlgebra.algEquivSelf R A B).map_add _ _
      map_smul' := fun b d ↦ algEquivSelf_derivation_smul_apply b d _ }
  map_zero' := by
    apply LinearMap.ext
    intro d
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    rw [← monomialDerivative_apply, map_zero, map_zero]
  map_add' m n := by
    apply LinearMap.ext
    intro d
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← monomialDerivative_apply, map_add, map_add, monomialDerivative_apply,
      monomialDerivative_apply]

@[simp]
theorem characterToTangentDual_apply (m : Additive X) (d : Derivation R A C) :
    characterToTangentDual R B m d = CounitAlgebra.algEquivSelf R A B
      (d (MonoidAlgebra.single m.toMul 1)) := by
  simp only [characterToTangentDual, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]

private def monomialValues : Derivation R A C →ₗ[B] (Additive X →+ B) where
  toFun d := (LinearMap.evalAddMonoidHom d).comp (characterToTangentDual R B)
  map_add' d e := by
    apply AddMonoidHom.ext
    intro m
    simp only [add_apply, AddMonoidHom.comp_apply, LinearMap.evalAddMonoidHom_apply,
      map_add]
  map_smul' b d := by
    apply AddMonoidHom.ext
    intro m
    simp only [AddMonoidHom.comp_apply, LinearMap.evalAddMonoidHom_apply, AddMonoidHom.smul_apply,
      map_smul, RingHom.id_apply]

private theorem monomialValues_apply (d : Derivation R A C) (m : Additive X) :
    monomialValues d m = characterToTangentDual R B m d := by
  simp only [monomialValues, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.comp_apply,
    LinearMap.evalAddMonoidHom_apply]

private theorem monomialValues_injective :
    Function.Injective (monomialValues (R := R) (B := B) (X := X)) := by
  intro d e h
  apply Derivation.ext
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r =>
    have hm : d (MonoidAlgebra.single m 1) = e (MonoidAlgebra.single m 1) := by
      apply (CounitAlgebra.algEquivSelf R A B).injective
      simpa only [monomialValues_apply, characterToTangentDual_apply, toMul_ofMul] using
        DFunLike.congr_fun h (Additive.ofMul m)
    have hs : MonoidAlgebra.single m r = r • MonoidAlgebra.single m (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, Derivation.map_smul, Derivation.map_smul, hm]

open TrivSqZeroExt in
private theorem monomialValues_surjective :
    Function.Surjective (monomialValues (R := R) (B := B) (X := X)) := by
  intro f
  let c := (CounitAlgebra.algEquivSelf R A B).symm
  -- The lift only needs a monoid map, so neither negatives nor units are needed.
  let v : X →* DualNumber C :=
    { toFun := fun m ↦ 1 + inr (c (f (Additive.ofMul m)))
      map_one' := by rw [ofMul_one, map_zero, map_zero, inr_zero, add_zero]
      map_mul' := by
        intro m n
        rw [ofMul_mul, map_add, map_add, inr_add, add_mul, one_mul, mul_add, mul_one,
          inr_mul_inr, add_zero, add_assoc,
          add_comm (inr (c (f (Additive.ofMul n))) : DualNumber C)] }
  let q : A →ₐ[R] DualNumber C := MonoidAlgebra.lift R _ _ v
  have hq : (fstHom R C C).comp q = IsScalarTower.toAlgHom R A C := by
    apply MonoidAlgebra.algHom_ext
    · intro m
      simp only [q, AlgHom.comp_apply, MonoidAlgebra.lift_single, one_smul, v, MonoidHom.coe_mk,
        OneHom.coe_mk, fstHom_apply, fst_add, fst_one, fst_inr, add_zero,
        IsScalarTower.toAlgHom_apply, CounitAlgebra.algebraMap_apply,
        MonoidAlgebra.counit_single, _root_.Bialgebra.counit_one,
        ← CounitAlgebra.algebraMap_base R A B, map_one]
    · ext
  refine ⟨(derivationToTrivSqZeroExtEquivLift R A C).symm ⟨q, hq⟩, ?_⟩
  apply AddMonoidHom.ext
  intro m
  rw [monomialValues_apply, characterToTangentDual_apply,
    derivationToTrivSqZeroExtEquivLift_symm_apply]
  simp only [q, MonoidAlgebra.lift_single, one_smul, v, MonoidHom.coe_mk, OneHom.coe_mk,
    snd_add, snd_one, snd_inr, zero_add, ofMul_toMul, c, AlgEquiv.apply_symm_apply]

/-- At the counit of a monoid algebra, a tangent derivation is the same as an additive
function on the exponents. This applies to commutative monoids with no chosen generators. -/
def tangentAddHomEquiv : Derivation R A C ≃ₗ[B] (Additive X →+ B) :=
  LinearEquiv.ofBijective monomialValues ⟨monomialValues_injective, monomialValues_surjective⟩

/-- The additive function takes each exponent to the derivative of its monomial. -/
@[simp]
theorem tangentAddHomEquiv_apply (d : Derivation R A C) (m : Additive X) :
    tangentAddHomEquiv d m = characterToTangentDual R B m d := by
  exact monomialValues_apply d m


/-- The tangent vector associated to an additive function differentiates each
monomial to the value of that function on its exponent. -/
@[simp↓]
theorem tangentAddHomEquiv_symm_apply_single (f : Additive X →+ B) (x : X) :
    CounitAlgebra.algEquivSelf R A B
      (tangentAddHomEquiv.symm f (MonoidAlgebra.single x 1)) = f (.ofMul x) := by
  simpa only [LinearEquiv.apply_symm_apply, characterToTangentDual_apply, toMul_ofMul] using
    (tangentAddHomEquiv_apply ((tangentAddHomEquiv (R := R)).symm f) (.ofMul x)).symm

end

section

variable {X : Type*} [CommMonoid X]

local notation "A" => MonoidAlgebra R X

variable (R B) in
/-- Pairing a character differential with a cocharacter differential gives the integral
character–cocharacter pairing in the coefficient algebra. -/
@[simp↓]
theorem characterToTangentDual_cocharacter [CommSemiring R] [Ring B] [Algebra R B]
    (m : Additive X) (ψ : X →* Multiplicative ℤ) :
    characterToTangentDual R B m (derivationComp
      ((BialgHom.id R A).cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1)) =
        ((ψ m.toMul).toAdd : B) := by
  rw [characterToTangentDual_apply, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    BialgHom.cocharacter_id_single, ← LaurentPolynomial.T,
    MultiplicativeGroup.tangentLinearEquiv_symm_apply_T]
  simp

variable (R B) in
/-- Pairing a character differential with the image of the Laurent tangent vector
under the Lie algebra homomorphism of a cocharacter gives the integral pairing in B. -/
-- Apply before the simplifier expands the character differential.
@[simp↓]
theorem characterToTangentDual_derivationCompLieHom_cocharacter
    [CommRing R] [CommRing B] [Algebra R B] (m : Additive X) (ψ : X →* Multiplicative ℤ) :
    characterToTangentDual R B m (derivationCompLieHom
      ((BialgHom.id R A).cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm 1)) =
        ((ψ m.toMul).toAdd : B) := by
  rw [derivationCompLieHom_apply, characterToTangentDual_cocharacter]

end

end

end TauCeti.DiagonalizableGroup
