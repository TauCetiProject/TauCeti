/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Homomorphisms from a quadratic extension

Let `K` be an algebra of dimension two over a field `F` and let `x ∈ K` be an element outside `F`
with `x * x = d • 1 + e • x`, where `d, e ∈ F`. Then `K` is the quadratic algebra `F[ω]` with
`ω * ω = d + e ω`, and the homomorphisms from `K` to an `F`-algebra `A` correspond to the elements
`y` of `A` with `y * y = d • 1 + e • y`.

## Main results

* `TauCeti.QuadraticAlgebra.nonempty_algHom_iff_exists_mul_self_eq`: there is an `F`-algebra
  homomorphism from `K` to `A` if and only if `A` has an element that satisfies the quadratic
  relation of `x`.
-/

public section

namespace TauCeti.QuadraticAlgebra

variable {F K : Type*} [Field F] [Semiring K] [Algebra F K]

/-- Let `K` be an `F`-algebra of dimension two and let `x` be an element of `K` outside `F` with
`x * x = d • 1 + e • x`. There is a homomorphism of `F`-algebras from `K` to `A` if and only if
there is an element `y` of `A` with `y * y = d • 1 + e • y`. -/
theorem nonempty_algHom_iff_exists_mul_self_eq {A : Type*} [Semiring A] [Algebra F A]
    (hK : Module.finrank F K = 2) {x : K} (hx : x ∉ Set.range (algebraMap F K)) {d e : F}
    (h : x * x = d • 1 + e • x) :
    Nonempty (K →ₐ[F] A) ↔ ∃ y : A, y * y = d • 1 + e • y := by
  let _ : Ring K := Algebra.semiringToRing F
  let _ : Ring A := Algebra.semiringToRing F
  refine ⟨fun ⟨f⟩ ↦ ⟨f x, by rw [← map_mul, h, map_add, map_smul, map_smul, map_one]⟩,
    fun ⟨y, hy⟩ ↦ ?_⟩
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have hinj : Function.Injective (QuadraticAlgebra.lift ⟨x, h⟩) :=
    (QuadraticAlgebra.lift_injective_iff h).2
      ((TauCeti.linearIndependent_one_iff_notMem_range_algebraMap F K).2 hx)
  have hbij : Function.Bijective (QuadraticAlgebra.lift ⟨x, h⟩) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (QuadraticAlgebra.lift ⟨x, h⟩).toLinearMap)
      ((QuadraticAlgebra.finrank_eq_two d e).trans hK.symm)).1 hinj⟩
  exact ⟨(QuadraticAlgebra.lift ⟨y, hy⟩).comp
      (AlgEquiv.ofBijective _ hbij).symm.toAlgHom⟩

end TauCeti.QuadraticAlgebra
