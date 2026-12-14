/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Central base change of a bilinear form

For commutative `R`-algebras `E` and `A`, an `E`-bilinear form on `M` induces an
`A ⊗[R] E`-bilinear form on `A ⊗[R] M`. We use the action of `TauCeti.CentralBaseChange`
so that the extended form and the ordinary base change of its trace have the same domain.
On pure tensors the pairing sends `(a ⊗ x, b ⊗ y)` to `ab ⊗ B(x, y)`.
-/

public section

open TensorProduct TauCeti.CentralBaseChange

attribute [local instance low] TauCeti.CentralBaseChange.module

namespace LinearMap.BilinForm

variable {R A E M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring E] [Algebra R E] [AddCommMonoid M] [Module R M] [Module E M] [IsScalarTower R E M]

private theorem baseChange_restrictScalars_smul (B : LinearMap.BilinForm E M) (t : A ⊗[R] E)
    (x y : A ⊗[R] M) :
    let C := BilinMap.baseChange A (B.restrictScalars₁₂ R R)
    C (t • x) y = t • C x y ∧ C x (t • y) = t • C x y := by
  dsimp only
  induction t using TensorProduct.inductionOn with
  | add t u ht hu =>
    simp only [add_smul, map_add, LinearMap.add_apply, ht.1, ht.2, hu.1, hu.2, and_self]
  | tmul a e =>
    induction x using TensorProduct.inductionOn with
    | add x z hx hz =>
      simp only [smul_add, map_add, LinearMap.add_apply, hx.1, hx.2, hz.1, hz.2, and_self]
    | tmul b m =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz =>
        simp only [smul_add, map_add, hy.1, hy.2, hz.1, hz.2, and_self]
      | tmul c n =>
        simp [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, mul_left_comm]

variable (R A) in
/-- Central base change of an `E`-bilinear form along `R → A`, with values in `A ⊗[R] E`. -/
noncomputable def centralBaseChange (B : LinearMap.BilinForm E M) :
    LinearMap.BilinForm (A ⊗[R] E) (A ⊗[R] M) :=
  let C := BilinMap.baseChange A (B.restrictScalars₁₂ R R)
  LinearMap.mk₂ _ (fun x y ↦ C x y)
    (fun x y z ↦ by rw [map_add, LinearMap.add_apply])
    (fun t x y ↦ (baseChange_restrictScalars_smul B t x y).1)
    (fun x y z ↦ map_add (C x) y z)
    (fun t x y ↦ (baseChange_restrictScalars_smul B t x y).2)

/-- The extended pairing on pure tensors multiplies the coefficients in `A`. -/
@[simp]
theorem centralBaseChange_tmul (B : LinearMap.BilinForm E M) (a b : A) (x y : M) :
    B.centralBaseChange R A (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) = (a * b) ⊗ₜ[R] B x y :=
  (rfl)

variable (R A) in
/-- Central base change preserves alternation, including in characteristic two. -/
theorem IsAlt.centralBaseChange {B : LinearMap.BilinForm E M}
    (hB : LinearMap.BilinForm.IsAlt B) :
    LinearMap.BilinForm.IsAlt (B.centralBaseChange R A) := by
  let C := B.centralBaseChange R A
  have skew (x y : A ⊗[R] M) : C x y + C y x = 0 := by
    induction x using TensorProduct.inductionOn with
    | add x z hx hz =>
      rw [map_add, LinearMap.add_apply, map_add, add_add_add_comm, hx, hz, add_zero]
    | tmul a m =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz =>
        rw [map_add, map_add, LinearMap.add_apply, add_add_add_comm, hy, hz, add_zero]
      | tmul b n =>
        have h : B m n + B n m = 0 := by
          simpa [hB m, hB n] using hB (m + n)
        simp [C, mul_comm b a, ← tmul_add, h]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp [hB m]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, add_zero, zero_add]
    exact skew y x

variable (R A) in
/-- Central base change along a free extension of the ground ring preserves nondegeneracy.
The coefficient algebra need not be finite or étale. -/
theorem Nondegenerate.centralBaseChange [Module.Free R A] {B : LinearMap.BilinForm E M}
    (hB : B.Nondegenerate) : (B.centralBaseChange R A).Nondegenerate := by
  classical
  let b := Module.Free.chooseBasis R A
  let u := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
  let v := TensorProduct.equivFinsuppOfBasisLeft (N := E) b
  let C := B.centralBaseChange R A
  have coord (x : A ⊗[R] M) (i) (y : M) :
      B (u x i) y = v (C x (1 ⊗ₜ[R] y)) i ∧ B y (u x i) = v (C (1 ⊗ₜ[R] y) x) i := by
    induction x using TensorProduct.inductionOn with
    | tmul a m => simp [u, v, C, map_smul_of_tower]
    | add x z hx hz => simp [hx.1, hx.2, hz.1, hz.2]
  constructor
  · intro x hx
    apply u.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    exact hB.1 _ (fun y ↦ by simpa [C, hx] using (coord x i y).1)
  · intro x hx
    apply u.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    exact hB.2 _ (fun y ↦ by simpa [C, hx] using (coord x i y).2)

end LinearMap.BilinForm
