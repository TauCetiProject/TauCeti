/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive

/-!
# The endomorphism ring of a comodule

The comodule endomorphisms of a right comodule `M` over a coalgebra `C` form a ring under
composition, and an algebra over the base ring. For the coordinate Hopf algebra of an affine
group `G` this is the ring `End_G(M)` of endomorphisms of the representation `M`.

The comodule `M` is a left module over this ring, by evaluation, and its dual `M*` is a right
module, by precomposition: `φ · f = φ ∘ f`. These are the two actions over which the tensor
product of `M*` and `M` is balanced in the description of the coefficient space of a simple
comodule over a field which is not algebraically closed, where the endomorphism ring is a
division algebra which can be larger than the field.

## Main declarations

* `TauCeti.Comodule.Hom.instSemiring`, `TauCeti.Comodule.Hom.instRing`,
  `TauCeti.Comodule.Hom.instAlgebra`: the comodule endomorphisms of `M` form a semiring, a ring
  when the base ring is a ring, and an algebra over the base ring.
* `TauCeti.Comodule.Hom.toEndAlgHom`: the inclusion of the comodule endomorphisms into the linear
  endomorphisms of `M`, as an algebra homomorphism.
* `TauCeti.Comodule.Hom.applyModule`: `M` is a left module over its comodule endomorphisms.
* `TauCeti.Comodule.Hom.dualOppositeModule`: `M*` is a right module over the comodule
  endomorphisms of `M`.

## References

* M. Sweedler, *Hopf Algebras* (1969), Chapter II.
-/

public section

namespace TauCeti.Comodule.Hom

open MulOpposite

section CommSemiring

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Comodule endomorphisms multiply by composition. -/
instance instMul : Mul (Hom R C M M) where
  mul := comp

/-- The identity is the unit of the comodule endomorphisms. -/
instance instOne : One (Hom R C M M) where
  one := id R C M

/-- The product of two comodule endomorphisms is their composite. -/
theorem mul_eq_comp (f g : Hom R C M M) : f * g = f.comp g :=
  rfl

/-- The unit comodule endomorphism is the identity. -/
theorem one_eq_id : (1 : Hom R C M M) = id R C M :=
  rfl

/-- The product of two comodule endomorphisms applies the second, then the first. -/
@[simp]
theorem mul_apply (f g : Hom R C M M) (m : M) : (f * g) m = f (g m) :=
  rfl

/-- The unit comodule endomorphism fixes every vector. -/
@[simp]
theorem one_apply (m : M) : (1 : Hom R C M M) m = m :=
  rfl

/-- The underlying linear map of a product of comodule endomorphisms is the composite. -/
@[simp]
theorem mul_toLinearMap (f g : Hom R C M M) :
    (f * g).toLinearMap = f.toLinearMap ∘ₗ g.toLinearMap :=
  rfl

/-- The underlying linear map of the unit comodule endomorphism is the identity. -/
@[simp]
theorem one_toLinearMap : (1 : Hom R C M M).toLinearMap = LinearMap.id :=
  rfl

/-- The comodule endomorphisms of a comodule form a semiring under composition. -/
instance instSemiring : Semiring (Hom R C M M) where
  __ := instAddCommMonoid
  left_distrib := comp_add
  right_distrib f g h := add_comp f g h
  zero_mul := zero_comp
  mul_zero := comp_zero
  mul_assoc f g h := comp_assoc f g h
  one_mul := id_comp
  mul_one := comp_id

/-- The comodule endomorphisms of a comodule form an algebra over the base ring. -/
instance instAlgebra : Algebra R (Hom R C M M) :=
  Algebra.ofModule smul_comp comp_smul

/-- The underlying linear map of a comodule endomorphism, as an algebra homomorphism. -/
def toEndAlgHom : Hom R C M M →ₐ[R] Module.End R M where
  toFun f := f.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

/-- The algebra homomorphism `toEndAlgHom` takes the underlying linear map. -/
@[simp]
theorem toEndAlgHom_apply (f : Hom R C M M) : toEndAlgHom f = f.toLinearMap := (rfl)

/-- A comodule endomorphism is determined by its underlying linear map. -/
theorem toEndAlgHom_injective :
    Function.Injective (toEndAlgHom : Hom R C M M →ₐ[R] Module.End R M) :=
  toLinearMap_injective

/-- A comodule is a left module over its ring of comodule endomorphisms, which act by
evaluation. -/
instance applyModule : Module (Hom R C M M) M where
  smul f m := f m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero f := map_zero f
  smul_add f := map_add f
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- A comodule endomorphism acts on a vector by evaluation. -/
@[simp]
theorem smul_def (f : Hom R C M M) (m : M) : f • m = f m :=
  rfl

/-- The actions of the base ring on a comodule and on its comodule endomorphisms are compatible. -/
instance applyIsScalarTower : IsScalarTower R (Hom R C M M) M where
  smul_assoc := smul_apply

/-- The dual of a comodule is a right module over the ring of comodule endomorphisms, which act
by precomposition. -/
instance dualOppositeModule : Module (Hom R C M M)ᵐᵒᵖ (Module.Dual R M) where
  smul f φ := φ ∘ₗ f.unop.toLinearMap
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ φ := LinearMap.comp_add _ _ φ
  zero_smul φ := LinearMap.comp_zero φ

/-- A comodule endomorphism acts on a functional on the right by precomposition. -/
@[simp]
theorem op_smul_dual (f : Hom R C M M) (φ : Module.Dual R M) :
    op f • φ = φ ∘ₗ f.toLinearMap :=
  rfl

end CommSemiring

section CommRing

variable {R C M : Type*} [CommRing R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- Over a commutative ring, the comodule endomorphisms of a comodule form a ring. -/
instance instRing : Ring (Hom R C M M) where
  __ := instSemiring
  __ := instAddCommGroup

end CommRing

end TauCeti.Comodule.Hom
