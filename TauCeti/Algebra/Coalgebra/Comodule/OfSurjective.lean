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
a linear map `δ : N → N ⊗ C` satisfies `δ ∘ f = (f ⊗ id) ∘ coact`, then `δ` is a coaction on `N`.
The comodule laws do not need a separate proof.

## Main definitions

* `TauCeti.Comodule.ofSurjective`: the comodule structure on `N` with the coaction `δ`.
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
    (h : δ ∘ₗ f = f.rTensor C ∘ₗ coact) : Comodule R C N where
  coact := δ
  coassoc := by
    refine LinearMap.cancel_right hf |>.1 ?_
    have h₁ (z : M ⊗[R] C) : TensorProduct.assoc R N C C (δ.rTensor C (f.rTensor C z)) =
        f.rTensor (C ⊗[R] C) (TensorProduct.assoc R M C C (coact.rTensor C z)) := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h]
      induction z with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul m c =>
        simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply]
        induction coact (R := R) (C := C) m with
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul m' c' => simp
    refine LinearMap.ext fun m ↦ ?_
    have hm : δ (f m) = f.rTensor C (coact m) := LinearMap.congr_fun h m
    have hc := LinearMap.congr_fun (coassoc (R := R) (C := C) (M := M)) m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc ⊢
    rw [hm, h₁, hc]
    exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor _ _ _).trans
      (LinearMap.lTensor_comp_rTensor _ _ _).symm) _
  lTensor_counit_comp_coact := by
    refine LinearMap.cancel_right hf |>.1 (LinearMap.ext fun m ↦ ?_)
    have hm : δ (f m) = f.rTensor C (coact m) := LinearMap.congr_fun h m
    have hc := LinearMap.congr_fun (lTensor_counit_comp_coact (R := R) (C := C) (M := M)) m
    simp only [LinearMap.comp_apply] at hc ⊢
    rw [hm]
    refine (LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ _ _).trans
      (LinearMap.rTensor_comp_lTensor _ _ _).symm) _).trans ?_
    rw [LinearMap.comp_apply, hc]
    simp

end TauCeti.Comodule
