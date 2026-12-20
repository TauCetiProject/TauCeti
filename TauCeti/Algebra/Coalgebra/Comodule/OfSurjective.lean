/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-!
# Comodule structures along surjective linear maps

Let `M` be a right comodule over a coalgebra `C`, and let `f : M → N` be a surjective linear map. If
a linear map `δ : N → N ⊗ C` satisfies `(f ⊗ id) ∘ coact = δ ∘ f`, then `δ` is a coaction on `N`,
and `f` is a morphism of comodules. The comodule laws do not need a separate proof. The quotient by
a subcomodule and the tensor product of relative Hopf modules are obtained in this way.

## Main definitions

* `TauCeti.Comodule.ofSurjective`: the comodule structure on `N` with the coaction `δ`.
* `TauCeti.Comodule.ofSurjectiveHom`: the map `f` as a morphism of comodules.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R C M N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N]

/-- The comodule structure on the target of a surjective linear map `f` out of a comodule, for a
linear map `δ` that is compatible with the coaction along `f`. It is not an instance, because a
module can carry many coactions. -/
@[expose, implicit_reducible]
def ofSurjective (f : M →ₗ[R] N) (hf : Function.Surjective f) (δ : N →ₗ[R] N ⊗[R] C)
    (h : TensorProduct.map f LinearMap.id ∘ₗ coact = δ ∘ₗ f) : Comodule R C N where
  coact := δ
  coassoc := by
    have h₁ : (TensorProduct.assoc R N C C).toLinearMap ∘ₗ (f.rTensor C).rTensor C =
        f.rTensor (C ⊗[R] C) ∘ₗ (TensorProduct.assoc R M C C).toLinearMap :=
      TensorProduct.ext_threefold fun _ _ _ ↦ by simp
    rw [← LinearMap.rTensor_def] at h
    -- It is enough to compare the two composites with the surjection `f`.
    refine LinearMap.cancel_right hf |>.1 ?_
    calc
      -- Compatibility of `δ` with `f`, used for both coactions on the left side.
      _ = (TensorProduct.assoc R N C C).toLinearMap ∘ₗ (δ ∘ₗ f).rTensor C ∘ₗ coact := by
        rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← h, ← LinearMap.comp_assoc (coact),
          ← LinearMap.rTensor_comp, ← h]
      -- Compatibility again, and naturality of the associator in `f`.
      _ = f.rTensor (C ⊗[R] C) ∘ₗ
          (TensorProduct.assoc R M C C).toLinearMap ∘ₗ coact.rTensor C ∘ₗ coact := by
        rw [← h, LinearMap.rTensor_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc, h₁,
          LinearMap.comp_assoc]
      -- Coassociativity on `M`, the exchange of `f` with `Δ`, and compatibility.
      _ = _ := by
        rw [coassoc, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor,
          ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_assoc, h, LinearMap.comp_assoc]
  lTensor_counit_comp_coact := by
    rw [← LinearMap.rTensor_def] at h
    refine LinearMap.cancel_right hf |>.1 ?_
    rw [LinearMap.comp_assoc, ← h, ← LinearMap.comp_assoc, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_assoc, lTensor_counit_comp_coact]
    ext m
    simp

section

variable (f : M →ₗ[R] N) (hf : Function.Surjective f) (δ : N →ₗ[R] N ⊗[R] C)
  (h : TensorProduct.map f LinearMap.id ∘ₗ coact = δ ∘ₗ f)

/-- The coaction of `TauCeti.Comodule.ofSurjective` is `δ`. -/
@[simp]
theorem ofSurjective_coact :
    letI := ofSurjective f hf δ h
    coact (R := R) (C := C) (M := N) = δ :=
  (rfl)

/-- The surjection is a morphism of comodules onto `TauCeti.Comodule.ofSurjective`. -/
def ofSurjectiveHom :
    letI := ofSurjective f hf δ h
    Hom R C M N :=
  letI := ofSurjective f hf δ h
  { toLinearMap := f
    map_coact := h }

/-- The underlying linear map of `TauCeti.Comodule.ofSurjectiveHom` is the surjection. -/
@[simp]
theorem ofSurjectiveHom_toLinearMap :
    letI := ofSurjective f hf δ h
    (ofSurjectiveHom f hf δ h).toLinearMap = f :=
  (rfl)

/-- The value of `TauCeti.Comodule.ofSurjectiveHom` is the value of the surjection. -/
@[simp]
theorem ofSurjectiveHom_apply (x : M) :
    letI := ofSurjective f hf δ h
    ofSurjectiveHom f hf δ h x = f x :=
  (rfl)

end

end TauCeti.Comodule
