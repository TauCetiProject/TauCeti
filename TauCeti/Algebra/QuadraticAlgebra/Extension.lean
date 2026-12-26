/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Homomorphisms from a quadratic extension

Let `K/F` be a quadratic extension of fields and let `x ∈ K` be a generator with `x * x = d`, where
`d ∈ F`. Then `K` is the quadratic algebra `F[ω]` with `ω * ω = d`, and the homomorphisms from `K`
to an `F`-algebra `A` correspond to the elements `y` of `A` with `y * y = d`.

## Main results

* `TauCeti.QuadraticAlgebra.nonempty_algHom_iff_exists_mul_self_eq`: there is an `F`-algebra
  homomorphism from `K` to `A` if and only if `d` is the square of an element of `A`.
-/

public section

namespace TauCeti.QuadraticAlgebra

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Let `K/F` be a quadratic extension and let `x` be an element of `K` outside `F` with
`x * x = d`. There is a homomorphism of `F`-algebras from `K` to `A` if and only if `d` is the
square of an element of `A`. -/
theorem nonempty_algHom_iff_exists_mul_self_eq {A : Type*} [Ring A] [Algebra F A]
    (hK : Module.finrank F K = 2) {x : K} (hx : x ∉ Set.range (algebraMap F K)) {d : F}
    (hxd : x * x = algebraMap F K d) :
    Nonempty (K →ₐ[F] A) ↔ ∃ y : A, y * y = algebraMap F A d := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f x, by rw [← map_mul, hxd, AlgHom.commutes]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  have h : x * x = d • 1 + (0 : F) • x := by
    rw [hxd, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]
  have hinj : Function.Injective (QuadraticAlgebra.lift ⟨x, h⟩) :=
    (QuadraticAlgebra.lift_injective_iff h).2 <| (LinearIndependent.pair_iff' one_ne_zero).2
      fun a ha ↦ hx ⟨a, by rw [Algebra.algebraMap_eq_smul_one, ha]⟩
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have hbij : Function.Bijective (QuadraticAlgebra.lift ⟨x, h⟩) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (QuadraticAlgebra.lift ⟨x, h⟩).toLinearMap)
      ((QuadraticAlgebra.finrank_eq_two d 0).trans hK.symm)).1 hinj⟩
  exact ⟨(QuadraticAlgebra.lift ⟨y, by
    rw [hy, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩).comp
      (AlgEquiv.ofBijective _ hbij).symm.toAlgHom⟩

end TauCeti.QuadraticAlgebra
