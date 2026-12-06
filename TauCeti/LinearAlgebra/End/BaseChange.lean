/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.IsTensorProduct

import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import TauCeti.Algebra.Polynomial.Eval.Injective
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Extending endomorphisms along base change as an algebra homomorphism

Let `E` and `B` be commutative semirings with `[Algebra E B]`, `N` an `E`-semimodule, `M` a
`B`-semimodule with `[Module E M] [IsScalarTower E B M]`, and `α : N →ₗ[E] M` an `E`-linear map
exhibiting `M` as the base change of `N` along `E → B` (`IsBaseChange B α`). Packaging Mathlib's
`IsBaseChange.endHom` via `AlgHom.ofLinearMap` yields an `E`-algebra homomorphism
`IsBaseChange.endAlgHom : Module.End E N →ₐ[E] Module.End B M`, uniquely characterized by its
intertwining with `α`; when `α` is injective, `endAlgHom` is injective and preserves and reflects
annihilating polynomials over any semiring `R`.

Specializing to `α = D.subtype` for a submodule `D : Submodule E M` whose comparison map
`D.subtype.liftBaseChange B : B ⊗[E] D →ₗ[B] M` is bijective gives `Submodule.liftBaseChangeEnd`.

## Main definitions

* `IsBaseChange.endAlgHom`: the `E`-algebra homomorphism `Module.End E N →ₐ[E] Module.End B M`
  extending `E`-linear endomorphisms along a base change `IsBaseChange B α`.
* `Submodule.liftBaseChangeEnd`: the specialization of `IsBaseChange.endAlgHom` to
  `D.subtype` when `D.subtype.liftBaseChange B` is bijective.

## Main results

* `IsBaseChange.endAlgHom_apply_apply`: intertwining of `h.endAlgHom T` with `α`.
* `IsBaseChange.eq_endAlgHom_iff`: a `B`-linear endomorphism of `M` equals `h.endAlgHom T` iff it
  intertwines `T` with `α`.
* `IsBaseChange.endAlgHom_injective`: `h.endAlgHom` is injective when `α` is injective.
* `IsBaseChange.eval₂_endAlgHom_eq_zero_iff`: polynomial annihilation transfer along `h.endAlgHom`
  when `α` is injective.
* `Submodule.liftBaseChangeEnd_apply_coe`, `Submodule.eq_liftBaseChangeEnd_iff`,
  `Submodule.liftBaseChangeEnd_injective`, `Submodule.eval₂_liftBaseChangeEnd_eq_zero_iff`:
  the corresponding submodule specializations.
-/

public section

open Module

section IsBaseChange

variable {E B N M : Type*} [CommSemiring E] [CommSemiring B] [Algebra E B]
  [AddCommMonoid N] [Module E N] [AddCommMonoid M] [Module E M] [Module B M] [IsScalarTower E B M]

/-- Extending `E`-linear endomorphisms along a base change `h : IsBaseChange B α` as an
`E`-algebra homomorphism `Module.End E N →ₐ[E] Module.End B M`. -/
noncomputable def IsBaseChange.endAlgHom {α : N →ₗ[E] M} (h : IsBaseChange B α) :
    Module.End E N →ₐ[E] Module.End B M :=
  AlgHom.ofLinearMap h.endHom h.endHom_one fun _ _ ↦
    h.algHom_ext _ _ fun _ ↦ by simp only [mul_apply_eq_comp, h.endHom_comp_apply]

/-- `h.endAlgHom T` intertwines `T` with `α`. -/
@[simp]
theorem IsBaseChange.endAlgHom_apply_apply {α : N →ₗ[E] M} (h : IsBaseChange B α)
    (T : Module.End E N) (x : N) :
    h.endAlgHom T (α x) = α (T x) :=
  h.endHom_comp_apply T x

/-- A `B`-linear endomorphism of `M` equals `h.endAlgHom T` iff it intertwines `T` with `α`. -/
theorem IsBaseChange.eq_endAlgHom_iff {α : N →ₗ[E] M} (h : IsBaseChange B α)
    (T : Module.End E N) (β : Module.End B M) :
    β = h.endAlgHom T ↔ ∀ x : N, β (α x) = α (T x) :=
  ⟨fun hβ x ↦ by simp [hβ], fun hβ ↦
    h.algHom_ext _ _ fun x ↦ by simpa [IsBaseChange.endAlgHom_apply_apply] using hβ x⟩

/-- If `α` is injective, then `h.endAlgHom` is injective. -/
theorem IsBaseChange.endAlgHom_injective {α : N →ₗ[E] M} (h : IsBaseChange B α)
    (hα : Function.Injective α) :
    Function.Injective h.endAlgHom := fun _ _ hT ↦
  LinearMap.ext fun x ↦ hα <| by simpa using LinearMap.congr_fun hT (α x)

/-- If `α` is injective, a polynomial `P` over a semiring `R` annihilates `h.endAlgHom T` if and
only if it annihilates `T`. -/
theorem IsBaseChange.eval₂_endAlgHom_eq_zero_iff {R : Type*} [Semiring R] {α : N →ₗ[E] M}
    (h : IsBaseChange B α) (hα : Function.Injective α)
    (c : R →+* Module.End E N) (T : Module.End E N) (P : Polynomial R) :
    Polynomial.eval₂ (h.endAlgHom.toRingHom.comp c) (h.endAlgHom T) P = 0 ↔
      Polynomial.eval₂ c T P = 0 :=
  Polynomial.eval₂_comp_eq_zero_iff_of_injective (h.endAlgHom_injective hα) c T P

end IsBaseChange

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
  (IsBaseChange.iff_liftBaseChange_bijective.2 hbij).endAlgHom

/-- On elements of `D`, `D.liftBaseChangeEnd B hbij T` agrees with `T`. -/
@[simp]
theorem liftBaseChangeEnd_apply_coe (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (T : Module.End E D) (x : D) :
    D.liftBaseChangeEnd B hbij T x = T x :=
  (IsBaseChange.iff_liftBaseChange_bijective.2 hbij).endAlgHom_apply_apply T x

/-- A `B`-linear endomorphism of `M` equals `D.liftBaseChangeEnd B hbij T` iff it agrees with `T`
on `D`. -/
theorem eq_liftBaseChangeEnd_iff (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (T : Module.End E D) (β : Module.End B M) :
    β = D.liftBaseChangeEnd B hbij T ↔ ∀ x : D, β x = T x :=
  (IsBaseChange.iff_liftBaseChange_bijective.2 hbij).eq_endAlgHom_iff T β

/-- The `B`-linear extension homomorphism `D.liftBaseChangeEnd B hbij` is injective. -/
theorem liftBaseChangeEnd_injective (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B)) :
    Function.Injective (D.liftBaseChangeEnd B hbij) :=
  (IsBaseChange.iff_liftBaseChange_bijective.2 hbij).endAlgHom_injective Subtype.val_injective

/-- A polynomial `P` over a semiring `R` annihilates the `B`-linear extension of `T` on `M` if and
only if it annihilates `T` on `D`. -/
theorem eval₂_liftBaseChangeEnd_eq_zero_iff {R : Type*} [Semiring R] (D : Submodule E M)
    (hbij : Function.Bijective (D.subtype.liftBaseChange B))
    (c : R →+* Module.End E D) (T : Module.End E D) (P : Polynomial R) :
    Polynomial.eval₂ ((D.liftBaseChangeEnd B hbij).toRingHom.comp c)
        (D.liftBaseChangeEnd B hbij T) P = 0 ↔ Polynomial.eval₂ c T P = 0 :=
  (IsBaseChange.iff_liftBaseChange_bijective.2 hbij).eval₂_endAlgHom_eq_zero_iff
    Subtype.val_injective c T P

end Submodule
