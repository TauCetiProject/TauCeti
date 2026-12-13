/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import TauCeti.Algebra.Group.Equiv.Pi

/-!
# Families of pairs, and functions on pairs

A family of pairs `x : ∀ i, M i × N i` is the pair of families `(fun i ↦ (x i).1, fun i ↦ (x i).2)`.
This is the additive equivalence `TauCeti.AddEquiv.arrowProdEquivProdArrow`, which is also linear:
`(∀ i, M i × N i) ≃ₗ[R] (∀ i, M i) × (∀ i, N i)` (`TauCeti.LinearEquiv.arrowProdEquivProdArrow`).
It sends a one-point family of pairs to the pair of one-point families
(`TauCeti.LinearEquiv.arrowProdEquivProdArrow_single`).

Similarly, a function on a product `Y × X` is a function of `x` with values functions of `y`:
`φ ↦ fun x y ↦ φ (y, x)` is the linear equivalence `LinearEquiv.curryProdComm`, Mathlib's
`LinearEquiv.curry` after swapping the factors.
-/

public section

namespace TauCeti.LinearEquiv

variable (R : Type*) [Semiring R] {ι : Type*} (M N : ι → Type*) [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

/-- `TauCeti.AddEquiv.arrowProdEquivProdArrow` as a linear equivalence: a family of pairs is a pair
of families. -/
def arrowProdEquivProdArrow : ((i : ι) → M i × N i) ≃ₗ[R] ((i : ι) → M i) × ((i : ι) → N i) :=
  (TauCeti.AddEquiv.arrowProdEquivProdArrow M N).toLinearEquiv fun _ _ ↦ by
    ext <;> simp

variable {R M N}

@[simp]
theorem arrowProdEquivProdArrow_apply (x : (i : ι) → M i × N i) :
    arrowProdEquivProdArrow R M N x = (fun i ↦ (x i).1, fun i ↦ (x i).2) := by
  simp [arrowProdEquivProdArrow]

@[simp]
theorem arrowProdEquivProdArrow_symm_apply (y : ((i : ι) → M i) × ((i : ι) → N i)) :
    (arrowProdEquivProdArrow R M N).symm y = fun i ↦ (y.1 i, y.2 i) := by
  simp [arrowProdEquivProdArrow]

/-- A one-point family of pairs is the pair of one-point families. This is not a simp lemma:
`TauCeti.LinearEquiv.arrowProdEquivProdArrow_apply` already rewrites its left-hand side. -/
theorem arrowProdEquivProdArrow_single [DecidableEq ι] (i : ι) (m : M i) (n : N i) :
    arrowProdEquivProdArrow R M N (Pi.single i (m, n)) = (Pi.single i m, Pi.single i n) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
    · by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]

variable (R M N) in
@[simp]
theorem toAddEquiv_arrowProdEquivProdArrow :
    (arrowProdEquivProdArrow R M N).toAddEquiv = TauCeti.AddEquiv.arrowProdEquivProdArrow M N :=
  AddEquiv.ext fun _ ↦ by simp

end TauCeti.LinearEquiv

namespace LinearEquiv

variable (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M] [Module R M] (X Y : Type*)

/-- Functions on `Y × X` are functions of `x` with values functions of `y`:
`φ ↦ fun x y ↦ φ (y, x)`. This is `LinearEquiv.curry` after swapping the factors of `Y × X`. -/
def curryProdComm : (Y × X → M) ≃ₗ[R] X → Y → M :=
  (LinearEquiv.funCongrLeft R M (Equiv.prodComm X Y)).trans (LinearEquiv.curry R M X Y)

variable {R M X Y}

@[simp]
theorem curryProdComm_apply (φ : Y × X → M) :
    curryProdComm R M X Y φ = fun x y ↦ φ (y, x) :=
  (rfl)

@[simp]
theorem curryProdComm_symm_apply (ψ : X → Y → M) :
    (curryProdComm R M X Y).symm ψ = fun p ↦ ψ p.2 p.1 :=
  (rfl)

end LinearEquiv
