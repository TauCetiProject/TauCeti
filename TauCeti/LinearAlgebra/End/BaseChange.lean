/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Lift

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Extending endomorphisms from a spanning submodule by base change

Let `E` and `B` be commutative semirings with `[Algebra E B]`, `M` a `B`-module with
`[Module E M] [IsScalarTower E B M]`, and `D : Submodule E M` an `E`-submodule whose base-change
comparison map `D.subtype.liftBaseChange B : B ⊗[E] D →ₗ[B] M` is bijective. Extending an
`E`-linear endomorphism `T` of `D` by `B`-linearity defines an injective `E`-algebra homomorphism
`Submodule.liftBaseChangeEnd D B hbij : Module.End E D →ₐ[E] Module.End B M`, uniquely
characterized by its restriction to `D` and preserving annihilating polynomials over any semiring
`R`.

## Main definitions

* `Submodule.liftBaseChangeEnd`: the `E`-algebra homomorphism `Module.End E D →ₐ[E] Module.End B M`
  extending `E`-linear endomorphisms of `D` by `B`-linearity when `D.subtype.liftBaseChange B` is
  bijective.
* `Submodule.restrictTensorMap` (`Submodule.restrictTensorMap_apply_coe`): restricting
  `TensorProduct.map ψ.toLinearMap f` to an `E`-submodule `D ⊆ B ⊗[F] V` when `ψ : B →ₐ[F] B`
  fixes `E` pointwise and `ψ ⊗ f` preserves `D`.

## Main results

* `Submodule.liftBaseChangeEnd_apply_coe`: evaluation of `D.liftBaseChangeEnd B hbij T` on
  elements of `D`.
* `Submodule.eq_liftBaseChangeEnd_iff`: a `B`-linear endomorphism of `M` equals
  `D.liftBaseChangeEnd B hbij T` iff it agrees with `T` on `D`.
* `Submodule.liftBaseChangeEnd_injective`: `D.liftBaseChangeEnd B hbij` is injective.
* `Submodule.eval₂_liftBaseChangeEnd_eq_zero_iff`: a polynomial `P ∈ R[X]` annihilates the
  `B`-linear extension of `T` on `M` iff it annihilates `T` on `D`.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Submodule

variable {E B M : Type*} [CommSemiring E] [CommSemiring B] [Algebra E B]
  [AddCommMonoid M] [Module E M] [Module B M] [IsScalarTower E B M]

/-- When `D.subtype.liftBaseChange B : B ⊗[E] D →ₗ[B] M` is bijective, extending an `E`-linear
endomorphism of `D` by `B`-linearity defines an `E`-algebra homomorphism
`Module.End E D →ₐ[E] Module.End B M`. -/
noncomputable def liftBaseChangeEnd (D : Submodule E M) (B : Type*) [CommSemiring B] [Algebra E B]
    [Module B M] [IsScalarTower E B M]
    (hbij : Function.Bijective (D.subtype.liftBaseChange B)) :
    Module.End E D →ₐ[E] Module.End B M :=
  ((LinearEquiv.ofBijective (D.subtype.liftBaseChange B) hbij).conjAlgEquiv E).toAlgHom.comp
    (Module.End.baseChangeHom E B D)

/-- On elements of `D`, `D.liftBaseChangeEnd B hbij T` agrees with `T`. -/
@[simp]
theorem liftBaseChangeEnd_apply_coe (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (T : Module.End E D) (x : D) :
    D.liftBaseChangeEnd B hbij T x = T x := by
  let e := LinearEquiv.ofBijective (D.subtype.liftBaseChange B) hbij
  have hsymm : e.symm (x : M) = 1 ⊗ₜ[E] x := e.injective (by simp [e])
  have hbc : Module.End.baseChangeHom E B D T (1 ⊗ₜ[E] x) = 1 ⊗ₜ[E] T x :=
    LinearMap.baseChange_tmul T 1 x
  rw [liftBaseChangeEnd, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply]
  simp [hsymm, hbc, e]

/-- A `B`-linear endomorphism of `M` equals `D.liftBaseChangeEnd B hbij T` iff it agrees with `T`
on `D`. -/
theorem eq_liftBaseChangeEnd_iff (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (T : Module.End E D) (β : Module.End B M) :
    β = D.liftBaseChangeEnd B hbij T ↔ ∀ x : D, β x = T x := by
  refine ⟨fun h x ↦ by simp [h], fun h ↦ ?_⟩
  ext m
  obtain ⟨y, rfl⟩ := hbij.surjective m
  induction y using TensorProduct.inductionOn with
  | tmul b x => simp [h x]
  | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]

/-- The `B`-linear extension homomorphism `D.liftBaseChangeEnd B hbij` is injective. -/
theorem liftBaseChangeEnd_injective (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B)) :
    Function.Injective (D.liftBaseChangeEnd B hbij) := fun _ _ h ↦
  LinearMap.ext fun x ↦ Subtype.ext <| by simpa using LinearMap.congr_fun h (x : M)

/-- A polynomial `P` over a semiring `R` annihilates the `B`-linear extension of `T` on `M` if and
only if it annihilates `T` on `D`. -/
theorem eval₂_liftBaseChangeEnd_eq_zero_iff {R : Type*} [Semiring R] (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (c : R →+* Module.End E D) (T : Module.End E D) (P : Polynomial R) :
    Polynomial.eval₂ ((D.liftBaseChangeEnd B hbij).toRingHom.comp c)
        (D.liftBaseChangeEnd B hbij T) P = 0 ↔ Polynomial.eval₂ c T P = 0 := by
  have heval : Polynomial.eval₂ ((D.liftBaseChangeEnd B hbij).toRingHom.comp c)
      (D.liftBaseChangeEnd B hbij T) P =
      D.liftBaseChangeEnd B hbij (Polynomial.eval₂ c T P) :=
    (Polynomial.hom_eval₂ P c (D.liftBaseChangeEnd B hbij).toRingHom T).symm
  rw [heval, ← map_zero (D.liftBaseChangeEnd B hbij), (D.liftBaseChangeEnd_injective hbij).eq_iff]

/-- The `E`-linear endomorphism of an `E`-submodule `D ⊆ B ⊗[F] V` obtained by restricting
`TensorProduct.map ψ.toLinearMap f`, where `ψ : B →ₐ[F] B` fixes `E` pointwise and `ψ ⊗ f`
preserves `D`. -/
def restrictTensorMap {F B E V : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B]
    [AddCommMonoid V] [Module F V] [CommSemiring E] [Algebra E B] [SMulCommClass F E B]
    (D : Submodule E (B ⊗[F] V)) (ψ : B →ₐ[F] B) (f : Module.End F V)
    (hψE : ∀ e : E, ψ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ D, TensorProduct.map ψ.toLinearMap f x ∈ D) :
    Module.End E D :=
  LinearMap.restrict
    { toFun := TensorProduct.map ψ.toLinearMap f
      map_add' := map_add _
      map_smul' := fun e x ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul B e, ← algebraMap_smul B e,
          ψ.tensorProduct_map_smul, hψE] }
    hmem

/-- Evaluation of `restrictTensorMap` on an element of `D`. -/
@[simp]
theorem restrictTensorMap_apply_coe {F B E V : Type*} [CommSemiring F] [CommSemiring B]
    [Algebra F B] [AddCommMonoid V] [Module F V] [CommSemiring E] [Algebra E B]
    [SMulCommClass F E B] (D : Submodule E (B ⊗[F] V)) (ψ : B →ₐ[F] B) (f : Module.End F V)
    (hψE : ∀ e : E, ψ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ D, TensorProduct.map ψ.toLinearMap f x ∈ D) (x : D) :
    (D.restrictTensorMap ψ f hψE hmem x : B ⊗[F] V) =
      TensorProduct.map ψ.toLinearMap f x :=
  LinearMap.coe_restrict_apply hmem x

end Submodule
