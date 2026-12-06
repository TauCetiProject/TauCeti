/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Lift

import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import TauCeti.Algebra.Polynomial.Eval.Injective
import TauCeti.RingTheory.TensorProduct.IsBaseChange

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
  let hD := IsBaseChange.iff_liftBaseChange_bijective.2 hbij
  { toFun := hD.endHom
    map_one' := hD.endHom_one
    map_mul' := fun f g ↦ hD.algHom_ext _ _ fun x ↦ by
      simp only [mul_apply_eq_comp, hD.endHom_comp_apply]
    map_zero' := hD.algHom_ext _ _ fun x ↦ by simp
    map_add' := fun f g ↦ hD.algHom_ext _ _ fun x ↦ by simp
    commutes' := fun e ↦ hD.algHom_ext _ _ fun x ↦ by
      simp only [hD.endHom_comp_apply, Module.algebraMap_end_apply, map_smul] }

/-- On elements of `D`, `D.liftBaseChangeEnd B hbij T` agrees with `T`. -/
@[simp]
theorem liftBaseChangeEnd_apply_coe (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (T : Module.End E D) (x : D) :
    D.liftBaseChangeEnd B hbij T x = T x :=
  (IsBaseChange.iff_liftBaseChange_bijective.2 hbij).endHom_comp_apply T x

/-- A `B`-linear endomorphism of `M` equals `D.liftBaseChangeEnd B hbij T` iff it agrees with `T`
on `D`. -/
theorem eq_liftBaseChangeEnd_iff (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (T : Module.End E D) (β : Module.End B M) :
    β = D.liftBaseChangeEnd B hbij T ↔ ∀ x : D, β x = T x :=
  ⟨fun h x ↦ by simp [h], fun h ↦
    (IsBaseChange.iff_liftBaseChange_bijective.2 hbij).algHom_ext _ _ fun x ↦ by
      simpa [liftBaseChangeEnd_apply_coe] using h x⟩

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
        (D.liftBaseChangeEnd B hbij T) P = 0 ↔ Polynomial.eval₂ c T P = 0 :=
  Polynomial.eval₂_comp_eq_zero_iff_of_injective (D.liftBaseChangeEnd_injective hbij) c T P

end Submodule
