/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.DualNumber

/-!
# Products, nilpotency and ring homomorphisms out of trivial square-zero extensions

When the left and right actions of `R` on `M` agree, the `M`-component of a product in
`TrivSqZeroExt R M` is `x.fst • y.snd + y.fst • x.snd`
(`TrivSqZeroExt.snd_mul_of_isCentralScalar`).

Every element `y : TrivSqZeroExt R M` differs from `TrivSqZeroExt.inl y.fst` by
`TrivSqZeroExt.inr y.snd`, which is nilpotent by Mathlib's `TrivSqZeroExt.isNilpotent_inr`
(`TauCeti/Algebra/TrivSqZeroExt/Basic.lean`: `TrivSqZeroExt.isNilpotent_sub_inl_fst`).

For a finite type `ι`, a ring homomorphism `φ : B →+* C` of commutative rings and elements `L j`
of `C` with pairwise products zero, for instance elements of the kernel of a surjection with
square-zero kernel, sending `(b, v)` to `φ b + ∑ j, φ (v j) * L j` is a ring homomorphism
`TrivSqZeroExt B (ι → B) →+* C`.

## Main definitions

* `TrivSqZeroExt.liftOfMulEqZero`: the ring homomorphism `B ⊕ B ^ ι →+* C` extending
  `φ` and sending the `j`-th basis vector to `L j`.

## Main results

* `TrivSqZeroExt.snd_mul_of_isCentralScalar`: the `M`-component of a product when the two actions
  of `R` on `M` agree.
* `TrivSqZeroExt.fstHom_comp_inlAlgHom`: `(fstHom k R M).comp (inlAlgHom k R M) = AlgHom.id k R`.
* `TrivSqZeroExt.isNilpotent_sub_inl_fst`: `y - inl y.fst` is nilpotent.
* `TrivSqZeroExt.liftOfMulEqZero_apply`: the value of the lift at `(b, v)` is
  `φ b + ∑ j, φ (v j) * L j`.
* `TrivSqZeroExt.liftOfMulEqZero_comp_inlHom` and
  `TrivSqZeroExt.liftOfMulEqZero_inr_single`: the lift extends `φ` and sends the basis
  vectors to the `L j`.
-/

public section

namespace TrivSqZeroExt

/-- When the left and right actions of `R` on `M` agree, the `M`-component of a product in
`TrivSqZeroExt R M` is `x.fst • y.snd + y.fst • x.snd`. -/
theorem snd_mul_of_isCentralScalar {R M : Type*} [Mul R] [Add M] [SMul R M] [SMul Rᵐᵒᵖ M]
    [IsCentralScalar R M] (x y : TrivSqZeroExt R M) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [snd_mul, op_smul_eq_smul]

/-- Projecting the trivial square-zero extension `R ⊕ M` back to `R` after embedding `R` is the
identity algebra homomorphism. -/
@[simp]
theorem fstHom_comp_inlAlgHom (k R M : Type*) [CommSemiring k] [Semiring R] [AddCommMonoid M]
    [Algebra k R] [Module k M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower k R M] [IsScalarTower k Rᵐᵒᵖ M] :
    (fstHom k R M).comp (inlAlgHom k R M) = AlgHom.id k R := by
  ext
  simp

/-- Every element `y : TrivSqZeroExt R M` differs from `inl y.fst` by a nilpotent element. -/
theorem isNilpotent_sub_inl_fst {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] (y : TrivSqZeroExt R M) :
    IsNilpotent (y - inl y.fst) := by
  have hy : y - inl y.fst = inr y.snd := by ext <;> simp
  rw [hy]
  exact isNilpotent_inr y.snd

variable {B C ι : Type*} [CommRing B] [CommRing C] [Fintype ι]

/-- The ring homomorphism from the trivial square-zero extension `B ⊕ B ^ ι` to `C` that extends
`φ : B →+* C` and sends the `j`-th basis vector of `B ^ ι` to `L j`, for elements `L j` of `C`
whose pairwise products vanish. -/
noncomputable def liftOfMulEqZero (φ : B →+* C) (L : ι → C) (hL : ∀ i j, L i * L j = 0) :
    TrivSqZeroExt B (ι → B) →+* C :=
  letI := φ.toAlgebra
  (liftEquivOfComm ⟨Fintype.linearCombination B L, fun v w ↦ by
    simp only [Fintype.linearCombination_apply, Finset.sum_mul_sum, Algebra.smul_def]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [mul_mul_mul_comm, hL, mul_zero]⟩).toRingHom

/-- The value of `TrivSqZeroExt.liftOfMulEqZero φ L hL` at `(b, v)` is
`φ b + ∑ j, φ (v j) * L j`. -/
theorem liftOfMulEqZero_apply (φ : B →+* C) (L : ι → C) (hL : ∀ i j, L i * L j = 0)
    (e : TrivSqZeroExt B (ι → B)) :
    liftOfMulEqZero φ L hL e = φ e.fst + ∑ j, φ (e.snd j) * L j := by
  let := φ.toAlgebra
  simp [liftOfMulEqZero, lift_def, Fintype.linearCombination_apply, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra]

/-- `TrivSqZeroExt.liftOfMulEqZero φ L hL` extends `φ`. -/
@[simp]
theorem liftOfMulEqZero_comp_inlHom (φ : B →+* C) (L : ι → C) (hL : ∀ i j, L i * L j = 0) :
    (liftOfMulEqZero φ L hL).comp (inlHom B (ι → B)) = φ :=
  RingHom.ext fun b ↦ by simp [liftOfMulEqZero_apply]

/-- `TrivSqZeroExt.liftOfMulEqZero φ L hL` sends the `j`-th basis vector to `L j`. -/
@[simp]
theorem liftOfMulEqZero_inr_single [DecidableEq ι] (φ : B →+* C) (L : ι → C)
    (hL : ∀ i j, L i * L j = 0) (j : ι) :
    liftOfMulEqZero φ L hL (inr (Pi.single j 1)) = L j := by
  simp [liftOfMulEqZero_apply, Pi.single_apply]

end TrivSqZeroExt
