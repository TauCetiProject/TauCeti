/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom
import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-!
# Coalgebra homomorphisms from factorizations

A linear map is a coalgebra homomorphism if its composite with a coalgebra homomorphism
is one and the latter map has injective tensor square.

For a coalgebra morphism `f` and a linear map `g`, `CoalgHom.mapComul` applies `f ⊗ g`
after comultiplication. `CoalgHom.lTensor_mapComul` expresses its compatibility with
the left coactions.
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

open scoped TensorProduct

namespace CoalgHom

section

variable {R C D W : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
variable [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
variable [AddCommMonoid W] [Module R W]

/-- The map `(f ⊗ g) ∘ Δ : C → D ⊗ W`, `c ↦ ∑ f c₁ ⊗ g c₂`, for a morphism of coalgebras
`f : C → D` and a linear map `g : C → W`. -/
noncomputable def mapComul (f : C →ₗc[R] D) (g : C →ₗ[R] W) : C →ₗ[R] D ⊗[R] W :=
  TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul

/-- The linear map defining the product coordinates. -/
theorem mapComul_def (f : C →ₗc[R] D) (g : C →ₗ[R] W) :
    mapComul f g = TensorProduct.map (f : C →ₗ[R] D) g ∘ₗ Coalgebra.comul := (rfl)

/-- The value of `(f ⊗ g) ∘ Δ`. -/
theorem mapComul_apply (f : C →ₗc[R] D) (g : C →ₗ[R] W) (c : C) :
    mapComul f g c = TensorProduct.map (f : C →ₗ[R] D) g (Coalgebra.comul (R := R) c) :=
  (rfl)

/-- The map `(f ⊗ g) ∘ Δ` commutes with the two coaction maps. When `D` is a
coalgebra, this makes it a morphism of left `D`-comodules. -/
theorem lTensor_mapComul {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (f : C →ₗc[R] D) (g : C →ₗ[R] W) (c : C) :
    (mapComul f g).lTensor D ((f : C →ₗ[R] D).rTensor C (Coalgebra.comul c)) =
      TensorProduct.assoc R D D W
        ((Coalgebra.comul (R := R) (A := D)).rTensor W (mapComul f g c)) := by
  have h := TauCeti.Comodule.lTensor_map_comp_comul_rTensor_coact
    (C := C) (f : C →ₗ[R] D) (f : C →ₗ[R] D) g c
  rw [TauCeti.Comodule.instSelf_coact, CoalgHomClass.map_comp_comul,
    LinearMap.rTensor_comp_apply, ← LinearMap.comp_apply (g := g.lTensor C),
    LinearMap.rTensor_comp_lTensor] at h
  exact h

end

section

variable {R C D W : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
variable [AddCommMonoid W] [Module R W]

/-- The counit of `D` recovers `g` from `(f ⊗ g) ∘ Δ`. -/
@[simp]
theorem lid_rTensor_counit_mapComul (f : C →ₗc[R] D) (g : C →ₗ[R] W) (c : C) :
    TensorProduct.lid R W ((Coalgebra.counit (R := R) (A := D)).rTensor W (mapComul f g c)) =
      g c := by
  rw [mapComul_apply, LinearMap.rTensor_map, CoalgHomClass.counit_comp,
    ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

end

end CoalgHom
