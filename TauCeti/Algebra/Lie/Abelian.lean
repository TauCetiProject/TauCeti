/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian

/-!
# The abelian Lie algebra on a module

`TauCeti.AbelianLieAlgebra M` equips an additive group with the zero Lie bracket, retaining
its module structure. This allows a vector space, for example a space of extra central
directions, to occur as an abelian factor in a product of Lie algebras.

`TauCeti.isLieAbelian_of_commRing` records that a commutative ring is an abelian Lie algebra
under the commutator bracket `LieRing.ofAssociativeRing`. A Lie algebra linearly equivalent to
its scalar ring is abelian by `TauCeti.isLieAbelian_of_linearEquiv_self`.

The homomorphisms into an abelian Lie algebra form an additive group under pointwise addition. For
the scalar ring these are the characters `LieAlgebra.LieCharacter`.

`LieRingModule.trivial L M` is the zero action of a Lie ring `L` on an additive group `M`. It is not
an instance, since `L` may act on `M` in another way. Mathlib's `TrivialLieModule` puts the zero
action on a copy of a module instead, which does not apply when `L` has to act on `M` itself.
-/

public section

/-- The zero action of a Lie ring `L` on an additive group `M`. -/
abbrev LieRingModule.trivial (L M : Type*) [LieRing L] [AddCommGroup M] : LieRingModule L M where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

/-- The zero action is trivial. -/
instance LieRingModule.isTrivial_trivial (L M : Type*) [LieRing L] [AddCommGroup M] :
    letI := LieRingModule.trivial L M
    LieModule.IsTrivial L M :=
  letI := LieRingModule.trivial L M
  ⟨fun _ _ ↦ rfl⟩

namespace LieHom

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing A] [LieAlgebra R A]
  [IsLieAbelian A]

instance instAdd : Add (L →ₗ⁅R⁆ A) where
  add f g := { (f + g : L →ₗ[R] A) with map_lie' := by simp [LieModule.IsTrivial.trivial] }

instance : IsAddApply (L →ₗ⁅R⁆ A) where

instance instSub : Sub (L →ₗ⁅R⁆ A) where
  sub f g := { (f - g : L →ₗ[R] A) with map_lie' := by simp [LieModule.IsTrivial.trivial] }

instance : IsSubApply (L →ₗ⁅R⁆ A) where

instance instNeg : Neg (L →ₗ⁅R⁆ A) where
  neg f := { (-f : L →ₗ[R] A) with map_lie' := by simp [LieModule.IsTrivial.trivial] }

instance : IsNegApply (L →ₗ⁅R⁆ A) where

instance instSMul {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass R S A] :
    SMul S (L →ₗ⁅R⁆ A) where
  smul s f := { (s • f : L →ₗ[R] A) with map_lie' := by simp [LieModule.IsTrivial.trivial] }

instance {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass R S A] :
    IsSMulApply S (L →ₗ⁅R⁆ A) where

/-- Homomorphisms into an abelian Lie algebra form an additive group under pointwise addition. -/
instance instAddCommGroup : AddCommGroup (L →ₗ⁅R⁆ A) := fast_instance% FunLike.addCommGroup

instance instModule {S : Type*} [Semiring S] [Module S A] [SMulCommClass R S A] :
    Module S (L →ₗ⁅R⁆ A) :=
  fast_instance% FunLike.module

end LieHom

namespace TauCeti

/-- An additive group regarded as a Lie algebra with zero bracket. -/
@[expose]
def AbelianLieAlgebra (M : Type*) := M

namespace AbelianLieAlgebra

variable (R M : Type*) [AddCommGroup M]

instance : AddCommGroup (AbelianLieAlgebra M) := inferInstanceAs (AddCommGroup M)

instance : LieRing (AbelianLieAlgebra M) where
  bracket _ _ := 0
  add_lie _ _ _ := (zero_add _).symm
  lie_add _ _ _ := (zero_add _).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (zero_add _).symm

variable {M} in
@[simp]
theorem lie_eq_zero (x y : AbelianLieAlgebra M) : ⁅x, y⁆ = 0 := rfl

instance : IsLieAbelian (AbelianLieAlgebra M) := ⟨fun _ _ => rfl⟩

section Semiring

variable [Semiring R] [Module R M]

instance : Module R (AbelianLieAlgebra M) := inferInstanceAs (Module R M)

instance {S : Type*} [Semiring S] [SMul R S] [Module S M] [IsScalarTower R S M] :
    IsScalarTower R S (AbelianLieAlgebra M) :=
  inferInstanceAs (IsScalarTower R S M)

/-- The underlying module of the abelian Lie algebra is the original module. -/
def equiv : AbelianLieAlgebra M ≃ₗ[R] M := LinearEquiv.refl R M

variable {R M} in
/-- The identification with the original module does not depend on the scalars, so it is linear over
every semiring acting on the module. -/
@[simp]
theorem equiv_smul {S : Type*} [Semiring S] [Module S M] (s : S) (x : AbelianLieAlgebra M) :
    equiv R M (s • x) = s • equiv R M x :=
  (rfl)

variable {R M} in
/-- The inverse of the identification with the original module is linear over every semiring acting
on the module. -/
@[simp]
theorem equiv_symm_smul {S : Type*} [Semiring S] [Module S M] (s : S) (x : M) :
    (equiv R M).symm (s • x) = s • (equiv R M).symm x :=
  (rfl)

end Semiring

instance [CommRing R] [Module R M] : LieAlgebra R (AbelianLieAlgebra M) where
  lie_smul _ _ _ := (smul_zero _).symm

end AbelianLieAlgebra

section CommRing

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A commutative ring is an abelian Lie algebra under the commutator bracket. Since
`LieRing.ofAssociativeRing` is not a global instance, neither is this; enable it with
`attribute [local instance]` where that bracket is in use. -/
theorem isLieAbelian_of_commRing (R : Type*) [CommRing R] : IsLieAbelian R :=
  isMulCommutative_iff_isLieAbelian.mp inferInstance

end CommRing

/-- A Lie algebra whose underlying module is linearly equivalent to its scalar ring is abelian. -/
theorem isLieAbelian_of_linearEquiv_self {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (e : R ≃ₗ[R] L) : IsLieAbelian L := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  have h : ⁅e (a • (1 : R)), e (b • (1 : R))⁆ = 0 := by
    simp only [map_smul, smul_lie, lie_smul, lie_self, smul_zero]
  simpa only [smul_eq_mul, mul_one] using h

end TauCeti
