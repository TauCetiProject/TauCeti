/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom

/-!
# Coalgebra homomorphisms and linear maps on coalgebras

A linear map is a coalgebra homomorphism if its composite with a coalgebra homomorphism
is one and the latter map has injective tensor square.

For linear maps `f` and `g` on a coalgebra, `LinearMap.mapComul` applies `f ⊗ g` after
comultiplication. If `f` preserves the counit or the comultiplication, `f.mapComul g` satisfies the
corresponding law (`LinearMap.lid_rTensor_counit_mapComul`,
`LinearMap.lTensor_mapComul_rTensor_comul`).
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

namespace LinearMap

variable {R C D W : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
variable [AddCommMonoid D] [Module R D] [AddCommMonoid W] [Module R W]

/-- The map `(f ⊗ g) ∘ Δ : C → D ⊗ W`, `c ↦ ∑ f c₁ ⊗ g c₂`, for linear maps `f : C → D` and
`g : C → W`. -/
noncomputable def mapComul (f : C →ₗ[R] D) (g : C →ₗ[R] W) : C →ₗ[R] D ⊗[R] W :=
  TensorProduct.map f g ∘ₗ Coalgebra.comul

/-- `f.mapComul g` is `(f ⊗ g) ∘ Δ`. -/
theorem mapComul_def (f : C →ₗ[R] D) (g : C →ₗ[R] W) :
    f.mapComul g = TensorProduct.map f g ∘ₗ Coalgebra.comul := (rfl)

/-- `f.mapComul g` sends `c` to `(f ⊗ g) (Δ c)`. -/
theorem mapComul_apply (f : C →ₗ[R] D) (g : C →ₗ[R] W) (c : C) :
    f.mapComul g c = TensorProduct.map f g (Coalgebra.comul (R := R) c) :=
  (rfl)

/-- `(id ⊗ g) ∘ (f ⊗ id) ∘ Δ` is `f.mapComul g`. -/
theorem lTensor_comp_rTensor_comp_comul (f : C →ₗ[R] D) (g : C →ₗ[R] W) :
    g.lTensor D ∘ₗ f.rTensor C ∘ₗ Coalgebra.comul = f.mapComul g := by
  rw [← comp_assoc, lTensor_comp_rTensor, mapComul_def]

/-- If `f` preserves the counit, the counit of `D` on the first factor of `(f ⊗ g) (Δ c)`
gives `g c`. -/
@[simp]
theorem lid_rTensor_counit_mapComul {C D : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [AddCommMonoid D] [Module R D] [CoalgebraStruct R D] {f : C →ₗ[R] D}
    (hf : Coalgebra.counit ∘ₗ f = Coalgebra.counit) (g : C →ₗ[R] W) (c : C) :
    TensorProduct.lid R W ((Coalgebra.counit (R := R) (A := D)).rTensor W (f.mapComul g c)) =
      g c := by
  rw [mapComul_apply, rTensor_map, hf, ← lTensor_comp_rTensor, comp_apply,
    Coalgebra.rTensor_counit_comul, lTensor_tmul, TensorProduct.lid_tmul, one_smul]

/-- If `f` preserves the comultiplication, `h = (f ⊗ g) ∘ Δ` satisfies
`(id ⊗ h) ∘ (f ⊗ id) ∘ Δ = (Δ ⊗ id) ∘ h`, up to the associator. -/
theorem lTensor_mapComul_rTensor_comul {C D : Type*} [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid D] [Module R D] [CoalgebraStruct R D] {f : C →ₗ[R] D}
    (hf : TensorProduct.map f f ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ f) (g : C →ₗ[R] W)
    (c : C) :
    (f.mapComul g).lTensor D (f.rTensor C (Coalgebra.comul c)) =
      TensorProduct.assoc R D D W
        ((Coalgebra.comul (R := R) (A := D)).rTensor W (f.mapComul g c)) := by
  rw [mapComul_apply, rTensor_map, ← hf, ← map_rTensor, ← TensorProduct.map_map_assoc,
    Coalgebra.coassoc_apply, map_lTensor, ← mapComul_def, ← comp_apply, lTensor_comp_rTensor]

end LinearMap
