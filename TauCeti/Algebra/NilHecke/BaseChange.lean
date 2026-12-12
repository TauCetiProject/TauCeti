/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of the presented nilHecke algebra

The nilHecke presentation has integral coefficients. A ring homomorphism `f : R →+* S`
therefore induces `NilHeckeAlgebra.map f`, fixing dots and crossings. These maps preserve
identities and composition. For any commutative `R`-algebra `S`, `baseChangeAlgEquiv` identifies
`S ⊗[R] NilHeckeAlgebra R n` with `NilHeckeAlgebra S n`.

The inverse sends each generator to its tensor with one. Thus an integral basis expressed in
dots and crossings extends to the same family over every commutative coefficient ring. The
comparison uses the presentation alone and requires neither flatness nor a faithful action
on polynomials.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the integral nilHecke presentation.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open scoped TensorProduct

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}

/-- Change coefficients in the nilHecke presentation, leaving every dot and crossing fixed. -/
def map (f : R →+* S) : NilHeckeAlgebra R n →+* NilHeckeAlgebra S n := by
  letI : Algebra R (NilHeckeAlgebra S n) := Algebra.compHom _ f
  exact (lift x d relations).toRingHom

-- Unfold coefficient change once, with the same restricted scalar action as in its definition.
private theorem map_apply (f : R →+* S) (z : NilHeckeAlgebra R n) :
    map f z = (letI : Algebra R (NilHeckeAlgebra S n) := Algebra.compHom _ f
      lift x d relations) z := rfl

/-- Coefficient change fixes the dot generators. -/
@[simp]
theorem map_x (f : R →+* S) (i : Fin n) : map f (x i) = x i := by
  let : Algebra R (NilHeckeAlgebra S n) := Algebra.compHom _ f
  rw [map_apply]
  exact lift_x relations i

/-- Coefficient change fixes the crossing generators. -/
@[simp]
theorem map_d (f : R →+* S) (r : Fin (n - 1)) : map f (d r) = d r := by
  let : Algebra R (NilHeckeAlgebra S n) := Algebra.compHom _ f
  rw [map_apply]
  exact lift_d relations r

/-- The coefficient map acts on scalars by the given ring homomorphism. -/
@[simp]
theorem map_algebraMap (f : R →+* S) (a : R) :
    map (n := n) f (algebraMap R _ a) = algebraMap S _ (f a) := by
  let : Algebra R (NilHeckeAlgebra S n) := Algebra.compHom _ f
  rw [map_apply]
  exact (lift x d relations).commutes a

/-- Coefficient change is semilinear for the given coefficient homomorphism. -/
@[simp]
theorem map_smul (f : R →+* S) (a : R) (z : NilHeckeAlgebra R n) :
    map f (a • z) = f a • map f z := by
  simp only [Algebra.smul_def, map_mul, map_algebraMap]

/-- Changing coefficients along the identity does nothing. -/
@[simp]
theorem map_id : map (n := n) (RingHom.id R) = RingHom.id _ := by
  apply ringHom_ext <;> simp

/-- Successive changes of coefficients agree with their composite. -/
theorem map_comp (f : R →+* S) (g : S →+* T) :
    map (n := n) (g.comp f) = (map g).comp (map f) := by
  apply ringHom_ext <;> simp

/-- Successive coefficient changes on an element combine into a single change. -/
@[simp]
theorem map_map (f : R →+* S) (g : S →+* T) (z : NilHeckeAlgebra R n) :
    map g (map f z) = map (g.comp f) z := by
  rw [map_comp, RingHom.comp_apply]

section ScalarExtension

variable [Algebra R S]

-- Restrict scalars only inside the comparison construction; no global algebra instance on
-- nilHecke algebras over a different coefficient ring is needed.
private local instance coefficientAlgebra : Algebra R (NilHeckeAlgebra S n) :=
  Algebra.compHom _ (algebraMap R S)

private local instance coefficientScalarTower : IsScalarTower R S (NilHeckeAlgebra S n) :=
  IsScalarTower.of_algebraMap_eq' rfl

private def coefficientAlgHom : NilHeckeAlgebra R n →ₐ[R] NilHeckeAlgebra S n where
  __ := map (algebraMap R S)
  commutes' a := (map_algebraMap _ a).trans (IsScalarTower.algebraMap_apply R S _ a).symm

/-- The scalar-extension comparison sends `a ⊗ z` to `a` times the coefficient image of `z`. -/
def baseChangeAlgHom : S ⊗[R] NilHeckeAlgebra R n →ₐ[S] NilHeckeAlgebra S n :=
  AlgHom.liftEquiv R S _ _ coefficientAlgHom

/-- The scalar-extension comparison on pure tensors. -/
@[simp]
theorem baseChangeAlgHom_tmul (a : S) (z : NilHeckeAlgebra R n) :
    baseChangeAlgHom (a ⊗ₜ[R] z) = a • map (algebraMap R S) z :=
  AlgHom.liftEquiv_tmul coefficientAlgHom a z

private def baseChangeInverse : NilHeckeAlgebra S n →ₐ[S] S ⊗[R] NilHeckeAlgebra R n :=
  lift (fun i ↦ Algebra.TensorProduct.includeRight (x i))
    (fun r ↦ Algebra.TensorProduct.includeRight (d r))
    (relations.map Algebra.TensorProduct.includeRight.toRingHom)

private theorem baseChangeInverse_x (i : Fin n) :
    baseChangeInverse (x i) = (1 : S) ⊗ₜ[R] x i := lift_x _ i

private theorem baseChangeInverse_d (r : Fin (n - 1)) :
    baseChangeInverse (d r) = (1 : S) ⊗ₜ[R] d r := lift_d _ r

/-- Scalar extension commutes with the presented nilHecke algebra over arbitrary commutative
rings. No flatness or nontriviality hypothesis is needed. -/
def baseChangeAlgEquiv : S ⊗[R] NilHeckeAlgebra R n ≃ₐ[S] NilHeckeAlgebra S n :=
  AlgEquiv.ofAlgHom baseChangeAlgHom baseChangeInverse
    (by apply hom_ext <;> intros <;> simp [baseChangeInverse_x, baseChangeInverse_d])
    (by
      apply Algebra.TensorProduct.ext_ring
      apply hom_ext <;> intros <;>
        simp [baseChangeInverse_x, baseChangeInverse_d])

/-- The scalar-extension equivalence is the canonical comparison map. -/
@[simp]
theorem baseChangeAlgEquiv_toAlgHom :
    (baseChangeAlgEquiv (R := R) (S := S) (n := n)).toAlgHom = baseChangeAlgHom :=
  AlgEquiv.toAlgHom_ofAlgHom _ _ _ _

/-- On pure tensors, the equivalence multiplies the coefficient image by the left factor. -/
@[simp]
theorem baseChangeAlgEquiv_tmul (a : S) (z : NilHeckeAlgebra R n) :
    baseChangeAlgEquiv (a ⊗ₜ[R] z) = a • map (algebraMap R S) z := by
  rw [← AlgEquiv.toAlgHom_apply, baseChangeAlgEquiv_toAlgHom, baseChangeAlgHom_tmul]

/-- The inverse equivalence sends a dot to its tensor with one. -/
@[simp]
theorem baseChangeAlgEquiv_symm_x (i : Fin n) :
    (baseChangeAlgEquiv (R := R) (S := S)).symm (x i) = 1 ⊗ₜ[R] x i := by
  rw [baseChangeAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, baseChangeInverse_x]

/-- The inverse equivalence sends a crossing to its tensor with one. -/
@[simp]
theorem baseChangeAlgEquiv_symm_d (r : Fin (n - 1)) :
    (baseChangeAlgEquiv (R := R) (S := S)).symm (d r) = 1 ⊗ₜ[R] d r := by
  rw [baseChangeAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, baseChangeInverse_d]

/-- The inverse equivalence recovers the tensor with one of any coefficient image. -/
@[simp]
theorem baseChangeAlgEquiv_symm_map (z : NilHeckeAlgebra R n) :
    (baseChangeAlgEquiv (R := R) (S := S)).symm (map (algebraMap R S) z) = 1 ⊗ₜ[R] z := by
  apply baseChangeAlgEquiv.injective
  simp

/-- Extending scalars along the identity gives the tensor product's left unit equivalence. -/
@[simp]
theorem baseChangeAlgEquiv_self_eq_lid :
    baseChangeAlgEquiv (R := R) (S := R) (n := n) =
      Algebra.TensorProduct.lid R (NilHeckeAlgebra R n) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext_ring
  apply hom_ext <;> intros <;> simp

end ScalarExtension

end TauCeti.NilHeckeAlgebra
