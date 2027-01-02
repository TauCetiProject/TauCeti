/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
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

A family `x` indexed by `Option ι` is the pair of `x none` and the family `fun i ↦ x (some i)`. This
is Mathlib's `LinearEquiv.piOptionEquivProd`; its values and those of its inverse are given here
(`LinearEquiv.piOptionEquivProd_apply`), and its values on one-point families.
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

section Option

variable (R : Type*) [Semiring R] {ι : Type*} {M : Option ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]

@[simp]
theorem piOptionEquivProd_apply (x : ∀ i, M i) :
    piOptionEquivProd R x = (x none, fun i ↦ x (some i)) :=
  (rfl)

@[simp]
theorem piOptionEquivProd_symm_apply_none (x : M none × ∀ i, M (some i)) :
    (piOptionEquivProd R).symm x none = x.1 :=
  (rfl)

@[simp]
theorem piOptionEquivProd_symm_apply_some (x : M none × ∀ i, M (some i)) (i : ι) :
    (piOptionEquivProd R).symm x (some i) = x.2 i :=
  (rfl)

variable [DecidableEq ι]

/-- A one-point family at `some i` is `0` at `none` and a one-point family on `ι`. This is not a
simp lemma: `LinearEquiv.piOptionEquivProd_apply` already rewrites its left-hand side. -/
theorem piOptionEquivProd_single_some (i : ι) (m : M (some i)) :
    piOptionEquivProd R (Pi.single (some i) m) = (0, Pi.single i m) :=
  Prod.ext (Pi.single_eq_of_ne (Option.some_ne_none i).symm m) <|
    funext (Function.update_apply_of_injective (0 : ∀ i, M i) (Option.some_injective ι) i m)

/-- A one-point family at `none` is `0` on `ι`. This is not a simp lemma:
`LinearEquiv.piOptionEquivProd_apply` already rewrites its left-hand side. -/
theorem piOptionEquivProd_single_none (m : M none) :
    piOptionEquivProd R (Pi.single none m) = (m, 0) :=
  Prod.ext (Pi.single_eq_same none m) (funext fun i ↦ Pi.single_eq_of_ne (Option.some_ne_none i) m)

end Option

end LinearEquiv
