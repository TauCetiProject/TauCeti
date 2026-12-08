/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom

/-!
# Coalgebra homomorphisms from factorizations

A linear map is a coalgebra homomorphism if its composite with a coalgebra homomorphism
is one and the latter map has injective tensor square.
-/

public section

namespace CoalgHom

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
  [AddCommMonoid B] [Module R B] [CoalgebraStruct R B]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

/-- A linear map whose composite with a coalgebra homomorphism is a coalgebra homomorphism
preserves the coalgebra operations if the latter homomorphism has injective tensor square. -/
def ofComp (j : B →ₗc[R] C) (f : A →ₗ[R] B) (h : A →ₗc[R] C)
    (hjj : Function.Injective (TensorProduct.map j.toLinearMap j.toLinearMap))
    (hf : j.toLinearMap ∘ₗ f = h.toLinearMap) : A →ₗc[R] B where
  toLinearMap := f
  counit_comp := by
    calc
      Coalgebra.counit ∘ₗ f = (Coalgebra.counit ∘ₗ j.toLinearMap) ∘ₗ f := by
        rw [j.counit_comp]
      _ = Coalgebra.counit ∘ₗ h.toLinearMap := by rw [LinearMap.comp_assoc, hf]
      _ = Coalgebra.counit := h.counit_comp
  map_comp_comul := by
    ext x
    apply hjj
    simp only [LinearMap.comp_apply]
    rw [TensorProduct.map_map, hf]
    calc
      TensorProduct.map h.toLinearMap h.toLinearMap (Coalgebra.comul x) =
          Coalgebra.comul (h x) := LinearMap.congr_fun h.map_comp_comul x
      _ = Coalgebra.comul (j (f x)) :=
        congrArg (Coalgebra.comul (R := R)) (LinearMap.congr_fun hf x).symm
      _ = TensorProduct.map j.toLinearMap j.toLinearMap (Coalgebra.comul (f x)) :=
        (LinearMap.congr_fun j.map_comp_comul (f x)).symm

/-- The coalgebra homomorphism obtained from a factorization has the original linear map. -/
@[simp]
theorem ofComp_toLinearMap (j : B →ₗc[R] C) (f : A →ₗ[R] B) (h : A →ₗc[R] C)
    (hjj : Function.Injective (TensorProduct.map j.toLinearMap j.toLinearMap))
    (hf : j.toLinearMap ∘ₗ f = h.toLinearMap) :
    (j.ofComp f h hjj hf : A →ₗ[R] B) = f := (rfl)

end CoalgHom
