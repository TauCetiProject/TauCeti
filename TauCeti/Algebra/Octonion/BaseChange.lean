/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.IsTensorProduct

import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Base change for split octonions

The split Zorn algebra commutes with extension of scalars over arbitrary commutative rings.
`TauCeti.Octonion.baseChangeEquiv` identifies `A ⊗[R] Octonion R` with `Octonion A` as
`A`-modules and preserves the unit and the ordered product, including over nonreduced
coefficient rings such as the dual numbers.

The equivalence is obtained from base change for the two scalar and two finite-vector entries.
Its characteristic equation on pure tensors specifies the comparison independently of that
construction.
-/

public section

namespace TauCeti.Octonion

open TensorProduct

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Apply a coefficient homomorphism to all entries of a Zorn vector matrix. -/
def map (f : R →+* S) : Octonion R →+* Octonion S where
  toFun x := ⟨f x.a, f x.b, f ∘ x.v, f ∘ x.w⟩
  map_zero' := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;> simp
  map_one' := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;> simp
  map_add' x y := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;> simp
  map_mul' x y := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_)
    · simp [RingHom.map_dotProduct]
    · simp [RingHom.map_dotProduct]
    · fin_cases i <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail, smul_eq_mul]
    · fin_cases i <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail, smul_eq_mul]

@[simp] theorem map_a (f : R →+* S) (x : Octonion R) : (map f x).a = f x.a := (rfl)
@[simp] theorem map_b (f : R →+* S) (x : Octonion R) : (map f x).b = f x.b := (rfl)
@[simp] theorem map_v (f : R →+* S) (x : Octonion R) : (map f x).v = f ∘ x.v := (rfl)
@[simp] theorem map_w (f : R →+* S) (x : Octonion R) : (map f x).w = f ∘ x.w := (rfl)

@[simp] theorem map_id : map (RingHom.id R) = RingHom.id (Octonion R) := by
  ext x <;> rfl

@[simp] theorem map_comp (f : S →+* T) (g : R →+* S) :
    map (f.comp g) = (map f).comp (map g) := by
  ext x <;> rfl

@[simp] theorem map_smul (f : R →+* S) (r : R) (x : Octonion R) :
    map f (r • x) = f r • map f x := by
  refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [smul_eq_mul]

/-- The induced `K`-action on coefficients is compatible with their `A`-action. -/
instance {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] :
    IsScalarTower K A (Octonion A) where
  smul_assoc r a x := by
    refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;>
      simp

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The coefficient map associated to an extension of scalars, as an `R`-linear map. -/
def baseChangeMap : Octonion R →ₗ[R] Octonion A where
  toFun := map (algebraMap R A)
  map_add' := (map (algebraMap R A)).map_add
  map_smul' r x := by
    rw [map_smul, RingHom.id_apply, algebraMap_smul]

@[simp] theorem baseChangeMap_apply (x : Octonion R) :
    baseChangeMap R A x = map (algebraMap R A) x := (rfl)

/-- Entrywise extension of coefficients realizes scalar extension of the octonion module. -/
theorem isBaseChange_baseChangeMap : IsBaseChange A (baseChangeMap R A) := by
  let f := Algebra.linearMap R A
  have hf : IsBaseChange A f := IsBaseChange.linearMap R A
  have hv := IsBaseChange.finitePow (Fin 3) hf
  have hp := IsBaseChange.prodMap f _ hf
    (IsBaseChange.prodMap f _ hf (IsBaseChange.prodMap _ _ hv hv))
  apply (IsBaseChange.iff_of_equiv_comm (linearEquivProd R R) (linearEquivProd A A) ?_).mpr hp
  ext x <;> simp [f, baseChangeMap, map]

/-- The canonical comparison from the base change of the split octonions to split octonions
with extended coefficients. It is an `A`-linear equivalence that preserves `1` and multiplication
by `baseChangeEquiv_one` and `baseChangeEquiv_mul`. -/
noncomputable def baseChangeEquiv : A ⊗[R] Octonion R ≃ₗ[A] Octonion A :=
  (isBaseChange_baseChangeMap R A).equiv

@[simp] theorem baseChangeEquiv_tmul (a : A) (x : Octonion R) :
    baseChangeEquiv R A (a ⊗ₜ[R] x) = a • map (algebraMap R A) x :=
  IsBaseChange.equiv_tmul _ _ _

@[simp] theorem baseChangeEquiv_one : baseChangeEquiv R A 1 = 1 := by
  simp [Algebra.TensorProduct.one_def]

/-- The comparison preserves the nonassociative ordered multiplication on arbitrary tensors. -/
@[simp] theorem baseChangeEquiv_mul (x y : A ⊗[R] Octonion R) :
    baseChangeEquiv R A (x * y) = baseChangeEquiv R A x * baseChangeEquiv R A y := by
  induction x with
  | tmul a u =>
    induction y with
    | tmul b v =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, smul_mul_smul_comm]
    | add y z hy hz => simp [mul_add, hy, hz]
  | add x z hx hz => simp [add_mul, hx, hz]

/-- The comparison commutes with a further homomorphism of coefficient algebras. -/
theorem baseChangeEquiv_naturality {B : Type*} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (x : A ⊗[R] Octonion R) :
    baseChangeEquiv R B (f.toLinearMap.rTensor (Octonion R) x) =
      map f.toRingHom (baseChangeEquiv R A x) := by
  induction x with
  | tmul a u =>
    simp only [LinearMap.rTensor_tmul, baseChangeEquiv_tmul, map_smul]
    congr 1
    rw [← RingHom.comp_apply, ← map_comp, AlgHom.toRingHom_eq_coe, f.comp_algebraMap]
  | add x y hx hy => simp [hx, hy]

end TauCeti.Octonion
