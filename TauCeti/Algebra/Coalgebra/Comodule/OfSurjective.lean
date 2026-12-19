/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-!
# Comodule structures along surjective linear maps

Let `M` be a right comodule over a coalgebra `C`, and let `π : M → N` be a surjective linear map. If
a linear map `ρ : N → N ⊗ C` is compatible with the coaction of `M`, then `ρ` is a coaction. No
flatness is needed, and `R` is only a commutative semiring.

## Main definitions

* `TauCeti.Comodule.ofSurjective`: the comodule structure on `N` with the coaction `ρ`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R C M N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N]

/-- The comodule structure on the target of a surjective linear map `π`, whose coaction is a given
linear map `ρ` that is compatible with the coaction of the source. -/
@[expose, implicit_reducible]
def ofSurjective (π : M →ₗ[R] N) (hπ : Function.Surjective π) (ρ : N →ₗ[R] N ⊗[R] C)
    (hρ : ρ ∘ₗ π = π.rTensor C ∘ₗ coact (R := R) (C := C)) : Comodule R C N where
  coact := ρ
  coassoc := by
    rw [← LinearMap.cancel_right hπ]
    calc (TensorProduct.assoc R N C C ∘ₗ ρ.rTensor C ∘ₗ ρ) ∘ₗ π
        = TensorProduct.assoc R N C C ∘ₗ ρ.rTensor C ∘ₗ ρ ∘ₗ π := rfl
      _ = TensorProduct.assoc R N C C ∘ₗ (ρ ∘ₗ π).rTensor C ∘ₗ coact (R := R) (C := C) := by
          rw [hρ, ← LinearMap.comp_assoc _ _ (ρ.rTensor C), ← LinearMap.rTensor_comp, hρ]
      _ = π.rTensor (C ⊗[R] C) ∘ₗ
            (TensorProduct.assoc R M C C ∘ₗ (coact (R := R) (C := C)).rTensor C ∘ₗ
              coact (R := R) (C := C)) := by
          rw [hρ, LinearMap.rTensor_comp]
          ext m
          simp [LinearMap.rTensor_tensor]
      _ = (Coalgebra.comul.lTensor N ∘ₗ ρ) ∘ₗ π := by
          rw [coassoc, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor,
            ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_assoc, LinearMap.comp_assoc, hρ]
  lTensor_counit_comp_coact := by
    rw [← LinearMap.cancel_right hπ, LinearMap.comp_assoc, hρ, ← LinearMap.comp_assoc,
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_assoc,
      lTensor_counit_comp_coact]
    ext m
    simp

end TauCeti.Comodule
