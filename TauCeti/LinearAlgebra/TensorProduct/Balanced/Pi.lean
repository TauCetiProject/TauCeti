/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Balanced tensor products with a finite free left module

Tensoring a right module `M` with the free left module `P → A` on a finite set `P` returns the
module `P → M` of `M`-valued functions on `P`: the identification sends `m ⊗ g` to
`fun y ↦ m · g y`, and its inverse sends `f` to `∑ x, f x ⊗ e_x` with `e_x` the coordinate
functions. It is the finite specialization of `finsuppScalarRight` through
`Finsupp.linearEquivFunOnFinite`. For `P` a point this is the unit identification
`TauCeti.BalancedTensorProduct.rid`.

Symmetrically, tensoring the free right module `P → Aᵐᵒᵖ` with a left module `N` returns
`P → N`, through `g ⊗ n ↦ fun y ↦ g y · n`.

For `piRight`, the ground-ring action on `A` only needs to be compatible with its right action on
`M`: the two actions on `M` commute and form a scalar tower, and an algebra structure on `A` is not
required. `piLeft` uses one, so that the ground ring acts compatibly on `Aᵐᵒᵖ`.

## Main definitions

* `TauCeti.BalancedTensorProduct.piRight`: the linear equivalence
  `BalancedTensorProduct k A M (P → A) ≃ₗ[k] (P → M)`, with `piRight_tmul`, `piRight_tmul_single`
  and `piRight_symm_apply`.
* `TauCeti.BalancedTensorProduct.piLeft`: the linear equivalence
  `BalancedTensorProduct k A (P → Aᵐᵒᵖ) N ≃ₗ[k] (P → N)`, natural in `N` (`piLeft_lTensor` and
  `piLeft_symm_comp`).

## References

* B. Keller, *Deriving DG categories*, Section 6.1.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable (k A : Type*) [CommRing k] [Ring A] [Module k A]
  (M : Type*) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  (P : Type*) [Fintype P]

variable [SMulCommClass k Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]

open scoped Classical in
/-- **Tensoring a right module with a finite free left module gives the functions into it**:
`m ⊗ g ↦ fun y ↦ m · g y`, with inverse `f ↦ ∑ x, f x ⊗ e_x`.  This is
`TauCeti.BalancedTensorProduct.rid` with a finite set of coordinates. -/
noncomputable def piRight : BalancedTensorProduct k A M (P → A) ≃ₗ[k] (P → M) :=
  (congr (LinearEquiv.refl k M) (Finsupp.linearEquivFunOnFinite k A P)
      (by intros; rfl) (by intros; rfl)).symm ≪≫ₗ
    finsuppScalarRight k A M P ≪≫ₗ Finsupp.linearEquivFunOnFinite k M P

open scoped Classical in
/-- `piRight` is the finite specialization of `finsuppScalarRight` through the
finite-support/function equivalences. -/
theorem piRight_eq_finsuppScalarRight :
    piRight k A M P =
      (congr (LinearEquiv.refl k M) (Finsupp.linearEquivFunOnFinite k A P)
        (by intros; rfl) (by intros; rfl)).symm ≪≫ₗ
        finsuppScalarRight k A M P ≪≫ₗ Finsupp.linearEquivFunOnFinite k M P := (rfl)

/-- A pure tensor `m ⊗ g` goes to the function `y ↦ m · g y`. -/
@[simp]
theorem piRight_tmul (m : M) (g : P → A) :
    piRight k A M P (tmul k A m g) = fun y ↦ op (g y) • m := by
  ext y
  simp only [piRight, LinearEquiv.trans_apply]
  -- Reduce the identity equivalence in the equivariance proof when matching `congr`.
  erw [congr_symm_tmul]
  simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    Finsupp.linearEquivFunOnFinite_apply, finsuppScalarRight_tmul_apply,
    Finsupp.linearEquivFunOnFinite_symm_apply]

/-- A tensor with a coordinate function is the function supported at that coordinate.  Not a
`simp` lemma: `piRight_tmul` already normalizes its left-hand side. -/
theorem piRight_tmul_single [DecidableEq P] (x : P) (m : M) :
    piRight k A M P (tmul k A m (Pi.single x 1)) = Pi.single x m := by
  ext y
  simp +contextual [piRight_tmul, Pi.single_apply, apply_ite]

/-- The inverse of `piRight` sends `f` to the sum `∑ x, f x ⊗ e_x` over the coordinate
functions. -/
@[simp]
theorem piRight_symm_apply [DecidableEq P] (f : P → M) :
    (piRight k A M P).symm f = ∑ x : P, tmul k A (f x) (Pi.single x 1) := by
  rw [LinearEquiv.symm_apply_eq, map_sum]
  simp only [piRight_tmul_single]
  exact (Finset.univ_sum_single f).symm

end TauCeti.BalancedTensorProduct

namespace TauCeti.BalancedTensorProduct

open MulOpposite

section Left

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
  (N : Type*) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  (P : Type*)

/-- The balanced bilinear map `g ⊗ n ↦ fun y ↦ g y · n` underlying `piLeft`. -/
private def piLeftBilinear : (P → Aᵐᵒᵖ) →ₗ[k] N →ₗ[k] (P → N) :=
  LinearMap.mk₂ k (fun g n y ↦ (g y).unop • n)
    (fun g g' n ↦ by ext y; simp [add_smul])
    (fun c g n ↦ by ext y; simp [smul_assoc])
    (fun g n n' ↦ by ext y; simp)
    (fun c g n ↦ by ext y; exact smul_comm (g y).unop c n)

private theorem piLeftBilinear_apply (g : P → Aᵐᵒᵖ) (n : N) (y : P) :
    piLeftBilinear k A N P g n y = (g y).unop • n :=
  (rfl)

private theorem piLeftBilinear_balanced (a : A) (g : P → Aᵐᵒᵖ) (n : N) :
    piLeftBilinear k A N P (op a • g) n = piLeftBilinear k A N P g (a • n) := by
  ext y
  simp [piLeftBilinear_apply, mul_smul]

variable [Fintype P]

open scoped Classical in
/-- **Tensoring a finite free right module with a left module gives the functions into it**:
`g ⊗ n ↦ fun y ↦ g y · n`, with inverse `f ↦ ∑ x, e_x ⊗ f x`. The free right `A`-module on `P` is
`P → Aᵐᵒᵖ`, on which `Aᵐᵒᵖ` acts by left multiplication. For `P` a point this is the unit
identification `TauCeti.BalancedTensorProduct.lid`. -/
noncomputable def piLeft : BalancedTensorProduct k A (P → Aᵐᵒᵖ) N ≃ₗ[k] (P → N) :=
  LinearEquiv.ofLinearMap
    (lift (piLeftBilinear k A N P) (piLeftBilinear_balanced k A N P))
    (∑ x : P, (mk k A (Pi.single x 1)).comp (LinearMap.proj x))
    (by
      ext f y
      simp [piLeftBilinear_apply, Pi.single_apply, apply_ite unop])
    (by
      apply hom_ext
      intro g n
      have h (x : P) : tmul k A (Pi.single x 1 : P → Aᵐᵒᵖ) ((g x).unop • n) =
          tmul k A (Pi.single x (g x) : P → Aᵐᵒᵖ) n := by
        rw [← balance, ← Pi.single_smul', smul_eq_mul, op_unop, mul_one]
      simp only [LinearMap.comp_apply, lift_tmul, LinearMap.sum_apply, LinearMap.proj_apply,
        mk_apply, piLeftBilinear_apply, h, ← sum_tmul, Finset.univ_sum_single, LinearMap.id_apply])

/-- A pure tensor `g ⊗ n` goes to the function `y ↦ g y · n`. -/
@[simp]
theorem piLeft_tmul (g : P → Aᵐᵒᵖ) (n : N) :
    piLeft k A N P (tmul k A g n) = fun y ↦ (g y).unop • n := by
  ext y
  simp [piLeft, piLeftBilinear_apply]

/-- The inverse of `piLeft` sends `f` to the sum `∑ x, e_x ⊗ f x` over the coordinate
functions. -/
@[simp]
theorem piLeft_symm_apply [DecidableEq P] (f : P → N) :
    (piLeft k A N P).symm f = ∑ x : P, tmul k A (Pi.single x 1 : P → Aᵐᵒᵖ) (f x) := by
  rw [LinearEquiv.symm_apply_eq, map_sum]
  ext y
  simp [Pi.single_apply, apply_ite unop]

variable {k A N P} in
/-- `piLeft` is natural in the left module: an `A`-linear map `φ` acts on the functions by
postcomposition. -/
theorem piLeft_lTensor {N' : Type*} [AddCommGroup N'] [Module k N'] [Module A N']
    [IsScalarTower k A N'] (φ : N →ₗ[A] N') (x : BalancedTensorProduct k A (P → Aᵐᵒᵖ) N) :
    piLeft k A N' P (lTensor k (P → Aᵐᵒᵖ) φ x) = φ ∘ piLeft k A N P x := by
  induction x using induction_on with
  | ht g n => ext y; simp [lTensor_tmul]
  | ha x x' hx hx' => rw [map_add, map_add, hx, hx', map_add]; ext y; simp

variable {k A N P} in
/-- The inverse of `piLeft` is natural in the left module: postcomposition of the functions with an
`A`-linear map `φ` corresponds to `1 ⊗ φ`. -/
theorem piLeft_symm_comp {N' : Type*} [AddCommGroup N'] [Module k N'] [Module A N']
    [IsScalarTower k A N'] (φ : N →ₗ[A] N') (v : P → N) :
    (piLeft k A N' P).symm (φ ∘ v) = lTensor k (P → Aᵐᵒᵖ) φ ((piLeft k A N P).symm v) := by
  rw [LinearEquiv.symm_apply_eq, piLeft_lTensor, LinearEquiv.apply_symm_apply]

end Left

end TauCeti.BalancedTensorProduct
