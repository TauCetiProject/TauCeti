/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SemiDirect
public import TauCeti.Algebra.Lie.Abelian
public import TauCeti.Algebra.Lie.Derivation.Abelian
public import TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.Module

/-!
# The semidirect sum of a Lie–Rinehart algebra and a representation

Let `(A, L)` be a Lie–Rinehart algebra over `R` and `M` a representation of it. The semidirect sum
`M ⋊ L` of Lie algebras, in which `M` is an abelian ideal on which `L` acts through the
representation, is again a Lie–Rinehart algebra over `A`: `A` acts componentwise and the anchor is
that of `L`. The inclusion of `L` and the projection to `L` are morphisms of Lie–Rinehart algebras,
and as an `A`-module the semidirect sum is `M × L`.

## Main definitions

* `TauCeti.LieRinehartAlgebra.Representation.SemiDirectSum`: the semidirect sum, with its structure
  of a Lie–Rinehart algebra.
* `TauCeti.LieRinehartAlgebra.Representation.semiDirectSumEquivProd`: the `A`-linear equivalence
  with `M × L`.
* `TauCeti.LieRinehartAlgebra.Representation.inr` and
  `TauCeti.LieRinehartAlgebra.Representation.projr`: the inclusion of `L` and the projection to it.
-/

public section

namespace TauCeti.LieRinehartAlgebra.Representation

open LieAlgebra (SemiDirectSum)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [Module A L] [LieRingModule L A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The action of `L` on a representation `M`, as derivations of the abelian Lie algebra on `M`. -/
def toLieDerivation (ρ : Representation R A L M) :
    L →ₗ⁅R⁆ LieDerivation R (AbelianLieAlgebra M) (AbelianLieAlgebra M) where
  toFun x := .ofIsLieAbelian ((AbelianLieAlgebra.equiv R M).symm.conj (ρ.toLieHom x))
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp
  map_lie' {x y} := by ext; simp [LieRing.of_associative_ring_bracket]

@[simp]
theorem toLieDerivation_apply (ρ : Representation R A L M) (x : L) (m : AbelianLieAlgebra M) :
    ρ.toLieDerivation x m =
      (AbelianLieAlgebra.equiv R M).symm (ρ.toLieHom x (AbelianLieAlgebra.equiv R M m)) := by
  simp [toLieDerivation]

/-- The semidirect sum `M ⋊ L` of a Lie–Rinehart algebra `(A, L)` and a representation `M` of it. -/
abbrev SemiDirectSum (ρ : Representation R A L M) : Type _ :=
  AbelianLieAlgebra M ⋊⁅ρ.toLieDerivation⁆ L

namespace SemiDirectSum

variable (ρ : Representation R A L M)

/-- The algebra `A` acts componentwise on the semidirect sum. -/
instance : Module A ρ.SemiDirectSum :=
  { LieAlgebra.SemiDirectSum.toProd with
    map_add' _ _ := rfl : ρ.SemiDirectSum ≃+ AbelianLieAlgebra M × L }.module A

@[simp]
theorem smul_left (a : A) (z : ρ.SemiDirectSum) : (a • z).left = a • z.left :=
  (rfl)

@[simp]
theorem smul_right (a : A) (z : ρ.SemiDirectSum) : (a • z).right = a • z.right :=
  (rfl)

/-- The semidirect sum acts on `A` through its projection to `L`. -/
instance : LieRingModule ρ.SemiDirectSum A :=
  LieRingModule.compLieHom A (LieAlgebra.SemiDirectSum.projr ρ.toLieDerivation)

@[simp]
theorem lie_apply (z : ρ.SemiDirectSum) (a : A) : ⁅z, a⁆ = ⁅z.right, a⁆ :=
  (rfl)

instance [LieRinehartRing A L] : LieRinehartRing A ρ.SemiDirectSum where
  lie_smul_eq_mul' _ _ _ := by simp
  leibniz_mul_right' _ _ _ := by simp
  leibniz_smul_right' z w a := by
    ext
    · simp [smul_sub]
      abel
    · simp

instance [LieRinehartRing A L] [LieRinehartAlgebra R A L] :
    LieRinehartAlgebra R A ρ.SemiDirectSum where
  smul_assoc r a z := by ext <;> simp
  smul_lie r z a := by simp
  lie_smul r z a := by simp

end SemiDirectSum

variable (ρ : Representation R A L M)

/-- As a module over `A`, the semidirect sum `M ⋊ L` is `M × L`. -/
def semiDirectSumEquivProd : ρ.SemiDirectSum ≃ₗ[A] M × L where
  toFun z := (AbelianLieAlgebra.equiv A M z.left, z.right)
  invFun z := ⟨(AbelianLieAlgebra.equiv A M).symm z.1, z.2⟩
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv _ := by simp
  right_inv _ := by simp

@[simp]
theorem semiDirectSumEquivProd_apply (z : ρ.SemiDirectSum) :
    ρ.semiDirectSumEquivProd z = (AbelianLieAlgebra.equiv A M z.left, z.right) :=
  (rfl)

@[simp]
theorem semiDirectSumEquivProd_symm_apply (z : M × L) :
    ρ.semiDirectSumEquivProd.symm z = ⟨(AbelianLieAlgebra.equiv A M).symm z.1, z.2⟩ :=
  (rfl)

/-- The inclusion of a Lie–Rinehart algebra `(A, L)` into its semidirect sum with a representation,
as a morphism of Lie–Rinehart algebras. -/
def inr : LieRinehartAlgebra.Hom (.id R A) L ρ.SemiDirectSum where
  toLieHom := LieAlgebra.SemiDirectSum.inr ρ.toLieDerivation
  map_smul_apply' a x := by ext <;> simp
  apply_lie' a x := by simp

@[simp]
theorem inr_apply (x : L) : ρ.inr x = ⟨0, x⟩ :=
  (rfl)

/-- The projection of the semidirect sum of a Lie–Rinehart algebra `(A, L)` and a representation
to `(A, L)`, as a morphism of Lie–Rinehart algebras. -/
def projr : LieRinehartAlgebra.Hom (.id R A) ρ.SemiDirectSum L where
  toLieHom := LieAlgebra.SemiDirectSum.projr ρ.toLieDerivation
  map_smul_apply' a z := by simp
  apply_lie' a z := by simp

@[simp]
theorem projr_apply (z : ρ.SemiDirectSum) : ρ.projr z = z.right :=
  (rfl)

/-- The projection of the semidirect sum to `L` is a retraction of the inclusion of `L`. -/
@[simp]
theorem inr_comp_projr : ρ.inr.comp ρ.projr = LieRinehartAlgebra.Hom.id := by
  ext x
  simp

end TauCeti.LieRinehartAlgebra.Representation
