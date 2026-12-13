/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SymbolAlgebra.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Scalar extension of symbol algebras

Using the universal property in `TauCeti.Algebra.SymbolAlgebra.Basic`, `baseChangeAlgEquiv`
identifies the tensor product with the symbol algebra on the transported parameters.
It preserves the monomial basis and is compatible with identity extensions and towers.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymbolAlgebra

open _root_.Algebra.TensorProduct

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable {n : ℕ} {ζ a b : R}

local notation "Sym" => SymbolAlgebra n ζ a b
local notation "Sym[" K "]" =>
  SymbolAlgebra n (algebraMap R K ζ) (algebraMap R K a) (algebraMap R K b)

/-- Two algebra maps from a scalar-extended symbol algebra agree if they agree on the images of
`x` and `y`. -/
@[ext]
theorem tensor_algHom_ext {B : Type*} [Semiring B] [Algebra S B]
    {f g : S ⊗[R] Sym →ₐ[S] B}
    (hx : f (1 ⊗ₜ[R] x) = g (1 ⊗ₜ[R] x)) (hy : f (1 ⊗ₜ[R] y) = g (1 ⊗ₜ[R] y)) :
    f = g := by
  let : Algebra R B := Algebra.compHom B (algebraMap R S)
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  apply Algebra.TensorProduct.ext_ring
  exact algHom_ext hx hy

/-- Extension of scalars for the presented symbol algebra, with no root or unit assumptions. -/
noncomputable def baseChangeAlgEquiv (S : Type*) [CommSemiring S] [Algebra R S] :
    S ⊗[R] Sym ≃ₐ[S] Sym[S] :=
  letI : Algebra R Sym[S] := Algebra.compHom _ (algebraMap R S)
  letI : IsScalarTower R S Sym[S] := IsScalarTower.of_algebraMap_eq' rfl
  let r : Sym →ₐ[R] Sym[S] := SymbolAlgebra.lift x y
    (by rw [x_pow]; exact (IsScalarTower.algebraMap_apply R S Sym[S] a).symm)
    (by rw [y_pow]; exact (IsScalarTower.algebraMap_apply R S Sym[S] b).symm)
    (by rw [y_mul_x, Algebra.smul_def, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply R S Sym[S] ζ])
  let f : S ⊗[R] Sym →ₐ[S] Sym[S] := AlgHom.liftEquiv R S Sym Sym[S] r
  let t : Sym →ₐ[R] S ⊗[R] Sym := includeRight
  let g : Sym[S] →ₐ[S] S ⊗[R] Sym := SymbolAlgebra.lift (t x) (t y)
    (by rw [← map_pow, x_pow, AlgHom.commutes, ← IsScalarTower.algebraMap_apply R S])
    (by rw [← map_pow, y_pow, AlgHom.commutes, ← IsScalarTower.algebraMap_apply R S])
    (by rw [← map_mul, y_mul_x, map_smul, map_mul, algebraMap_smul])
  AlgEquiv.ofAlgHom f g
    (by apply algHom_ext <;> simp [f, g, r, t])
    (by apply tensor_algHom_ext <;> simp [f, g, r, t])

/-- The inverse sends the extended generator `x` to `1 ⊗ x`. -/
@[simp]
theorem baseChangeAlgEquiv_symm_x : (baseChangeAlgEquiv S).symm x = (1 ⊗ₜ[R] (x : Sym)) :=
  lift_x _ _ _ _ _

/-- The inverse sends the extended generator `y` to `1 ⊗ y`. -/
@[simp]
theorem baseChangeAlgEquiv_symm_y : (baseChangeAlgEquiv S).symm y = (1 ⊗ₜ[R] (y : Sym)) :=
  lift_y _ _ _ _ _

/-- The scalar extension equivalence sends `1 ⊗ x` to the extended generator `x`. -/
@[simp]
theorem baseChangeAlgEquiv_one_tmul_x : baseChangeAlgEquiv S (1 ⊗ₜ[R] (x : Sym)) = x :=
  ((baseChangeAlgEquiv S).symm_apply_eq.mp baseChangeAlgEquiv_symm_x).symm

/-- The scalar extension equivalence sends `1 ⊗ y` to the extended generator `y`. -/
@[simp]
theorem baseChangeAlgEquiv_one_tmul_y : baseChangeAlgEquiv S (1 ⊗ₜ[R] (y : Sym)) = y :=
  ((baseChangeAlgEquiv S).symm_apply_eq.mp baseChangeAlgEquiv_symm_y).symm

/-- Over commutative rings, assuming `n ≠ 0` and `ζ ^ n = 1`, scalar extension carries each
monomial basis vector to the vector with the same index. -/
theorem baseChangeAlgEquiv_one_tmul_basis {F L : Type*} [CommRing F] [CommRing L]
    [Algebra F L] {ζ a b : F} [NeZero n] (hζ : ζ ^ n = 1)
    (p : Fin n × Fin n) :
    baseChangeAlgEquiv L (1 ⊗ₜ[F] basis (a := a) (b := b) hζ p) =
      basis (a := algebraMap F L a) (b := algebraMap F L b)
        (by rw [← map_pow, hζ, map_one]) p := by
  have h : (1 ⊗ₜ[F] basis (a := a) (b := b) hζ p) =
      (includeRight (A := L) (x : SymbolAlgebra n ζ a b)) ^ (p.1 : ℕ) *
        (includeRight (A := L) (y : SymbolAlgebra n ζ a b)) ^ (p.2 : ℕ) := by
    rw [← map_pow, ← map_pow, ← map_mul, includeRight_apply, basis_apply]
  rw [h, map_mul, map_pow, map_pow]
  simp

/-- The inverse of scalar extension sends each extended monomial basis vector to the tensor
of one with the original vector of the same index. -/
theorem baseChangeAlgEquiv_symm_basis {F L : Type*} [CommRing F] [CommRing L]
    [Algebra F L] {ζ a b : F} [NeZero n] (hζ : ζ ^ n = 1)
    (p : Fin n × Fin n) :
    (baseChangeAlgEquiv L).symm
        (basis (a := algebraMap F L a) (b := algebraMap F L b)
          (by rw [← map_pow, hζ, map_one]) p) =
      1 ⊗ₜ[F] basis (a := a) (b := b) hζ p :=
  (baseChangeAlgEquiv L).symm_apply_eq.mpr (baseChangeAlgEquiv_one_tmul_basis hζ p).symm

/-- Scalar extension along the identity is the left unit equivalence of the tensor product. -/
@[simp]
theorem baseChangeAlgEquiv_refl :
    baseChangeAlgEquiv (n := n) (ζ := ζ) (a := a) (b := b) R =
      Algebra.TensorProduct.lid R Sym := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply tensor_algHom_ext <;>
    simp only [AlgEquiv.toAlgHom_apply, lid_tmul, one_smul,
      baseChangeAlgEquiv_one_tmul_x, baseChangeAlgEquiv_one_tmul_y]

/-- In a tower, successive extensions agree with direct extension after the canonical tensor
identifications and transport of the three parameters by `IsScalarTower.algebraMap_apply`. -/
theorem baseChangeAlgEquiv_trans (T : Type*) [CommSemiring T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] :
    ((TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R S Sym T).symm.trans
      (congr (AlgEquiv.refl : T ≃ₐ[T] T)
        (baseChangeAlgEquiv (n := n) (ζ := ζ) (a := a) (b := b) S))).trans
      (baseChangeAlgEquiv (n := n) (ζ := algebraMap R S ζ) (a := algebraMap R S a)
        (b := algebraMap R S b) T) =
    (baseChangeAlgEquiv (n := n) (ζ := ζ) (a := a) (b := b) T).trans
      (AlgEquiv.cast (R := T) (A := fun p : T × T × T => SymbolAlgebra n p.1 p.2.1 p.2.2)
        (i := (algebraMap R T ζ, algebraMap R T a, algebraMap R T b))
        (j := (algebraMap S T (algebraMap R S ζ), algebraMap S T (algebraMap R S a),
          algebraMap S T (algebraMap R S b)))
        (Prod.ext (IsScalarTower.algebraMap_apply R S T ζ)
          (Prod.ext (IsScalarTower.algebraMap_apply R S T a)
            (IsScalarTower.algebraMap_apply R S T b)))) := by
  apply AlgEquiv.coe_toAlgHom_injective
  have e : (algebraMap R T ζ, algebraMap R T a, algebraMap R T b) =
      (algebraMap S T (algebraMap R S ζ), algebraMap S T (algebraMap R S a),
        algebraMap S T (algebraMap R S b)) :=
    Prod.ext (IsScalarTower.algebraMap_apply R S T ζ)
      (Prod.ext (IsScalarTower.algebraMap_apply R S T a) (IsScalarTower.algebraMap_apply R S T b))
  apply tensor_algHom_ext <;> simp [cast_x (n := n) e, cast_y (n := n) e]

end TauCeti.SymbolAlgebra
