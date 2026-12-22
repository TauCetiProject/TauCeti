/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.Basic

/-!
# Module algebras from generators

An action of a bialgebra `H` on an algebra `A` is a module algebra as soon as the unit and product
laws hold for a set of algebra generators of `H`: the elements satisfying them form a subalgebra,
because the counit and the coproduct are algebra maps.

## Main definitions

* `TauCeti.LeftModuleAlgebra.ofAdjoinEqTop`: the module algebra of an action whose laws hold on
  algebra generators.
-/

public section

open scoped TensorProduct
open Coalgebra

namespace TauCeti.LeftModuleAlgebra

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]

/-- An action `H →ₐ[R] Module.End R A` is a module algebra structure once the unit and product laws
hold on a set `s` generating `H` as an algebra. -/
def ofAdjoinEqTop (action : H →ₐ[R] Module.End R A) {s : Set H} (hs : Algebra.adjoin R s = ⊤)
    (one : ∀ h ∈ s, action h 1 = counit (R := R) h • (1 : A))
    (mul : ∀ h ∈ s, ∀ a b, action h (a * b) =
      LinearMap.mul' R A (((Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
        (Algebra.TensorProduct.map action action)).comp
          (Bialgebra.comulAlgHom R H) h (a ⊗ₜ[R] b))) :
    LeftModuleAlgebra R H A where
  action := action
  action_one h := by
    have hh : h ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
    induction hh using Algebra.adjoin_induction with
    | mem h hh => exact one h hh
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy => simp [hx, hy, add_smul]
    | mul x y _ _ hx hy => simp [hx, hy, smul_smul, mul_comm]
  action_mul h a b := by
    set Φ := ((Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
      (Algebra.TensorProduct.map action action)).comp (Bialgebra.comulAlgHom R H)
    -- The law for `h` on all tensors, rather than on pure ones, is stable under products.
    suffices H : action h ∘ₗ LinearMap.mul' R A = LinearMap.mul' R A ∘ₗ Φ h by
      simpa using LinearMap.congr_fun H (a ⊗ₜ b)
    have hh : h ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
    induction hh using Algebra.adjoin_induction with
    | mem h hh => exact TensorProduct.ext' fun a b => by simpa using mul h hh a b
    | algebraMap r => ext a b; simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
        hy, ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc]

@[simp]
theorem ofAdjoinEqTop_action (action : H →ₐ[R] Module.End R A) {s : Set H}
    (hs : Algebra.adjoin R s = ⊤) (one) (mul) :
    (ofAdjoinEqTop action hs one mul).action = action :=
  (rfl)

end TauCeti.LeftModuleAlgebra
