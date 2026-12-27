/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finitely supported functions into a finite product

For a finite family `M o`, a finitely supported function `ι →₀ ∀ o, M o` is a family of finitely
supported functions `ι →₀ M o`, by exchanging the two arguments. This is the companion of Mathlib's
`Finsupp.sigmaFinsuppAddEquivPiFinsupp`, where the product comes from the source.

## Main definitions

* `Finsupp.finsuppPiAddEquivPiFinsupp`: the additive equivalence `(ι →₀ ∀ o, M o) ≃+ ∀ o, ι →₀ M o`.
* `Finsupp.finsuppPiLinearEquivPiFinsupp`: the same exchange as an `R`-linear equivalence.
-/

public section

namespace Finsupp

variable {ι η : Type*} [Finite η] {M : η → Type*} [∀ o, AddZeroClass (M o)]

/-- For a finite index type `η`, finitely supported functions into a product over `η` are families
over `η` of finitely supported functions. -/
noncomputable def finsuppPiAddEquivPiFinsupp : (ι →₀ ∀ o, M o) ≃+ ∀ o, ι →₀ M o where
  toFun f o := f.mapRange (fun m ↦ m o) rfl
  invFun g := .ofSupportFinite (fun i o ↦ g o i) <|
    (Set.finite_iUnion fun o ↦ (g o).support.finite_toSet).subset fun i hi ↦ by
      obtain ⟨o, ho⟩ := Function.ne_iff.1 hi
      exact Set.mem_iUnion.2 ⟨o, mem_support_iff.2 ho⟩
  left_inv f := by ext i o; simp [ofSupportFinite_coe]
  right_inv g := by ext o i; simp [ofSupportFinite_coe]
  map_add' f g := by ext o i; simp

@[simp]
theorem finsuppPiAddEquivPiFinsupp_apply (f : ι →₀ ∀ o, M o) (o : η) (i : ι) :
    finsuppPiAddEquivPiFinsupp f o i = f i o :=
  (rfl)

@[simp]
theorem finsuppPiAddEquivPiFinsupp_symm_apply (g : ∀ o, ι →₀ M o) (i : ι) (o : η) :
    finsuppPiAddEquivPiFinsupp.symm g i o = g o i :=
  (rfl)

section Module

variable (R : Type*) [Semiring R] {N : η → Type*} [∀ o, AddCommMonoid (N o)]
  [∀ o, Module R (N o)]

/-- For a finite index type `η`, exchanging the arguments of a finitely supported function into a
product over `η` is an `R`-linear equivalence. -/
noncomputable def finsuppPiLinearEquivPiFinsupp : (ι →₀ ∀ o, N o) ≃ₗ[R] ∀ o, ι →₀ N o where
  __ := finsuppPiAddEquivPiFinsupp
  map_smul' c f := by
    ext o i
    simp only [AddEquiv.toFun_eq_coe, finsuppPiAddEquivPiFinsupp_apply, smul_apply,
      Pi.smul_apply, RingHom.id_apply]

@[simp]
theorem finsuppPiLinearEquivPiFinsupp_apply (f : ι →₀ ∀ o, N o) (o : η) (i : ι) :
    finsuppPiLinearEquivPiFinsupp R f o i = f i o :=
  (rfl)

@[simp]
theorem finsuppPiLinearEquivPiFinsupp_symm_apply (g : ∀ o, ι →₀ N o) (i : ι) (o : η) :
    (finsuppPiLinearEquivPiFinsupp R).symm g i o = g o i :=
  (rfl)

end Module

end Finsupp
