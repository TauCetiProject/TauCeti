/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
import TauCeti.Algebra.Algebra.Hom

/-!
# Lifting families of algebra homomorphisms along jointly injective projections

Let `π i : B →ₐ[R] C i` be algebra homomorphisms that are jointly injective, so that an element of
`B` is determined by its images in the `C i`. A family of algebra homomorphisms
`φ i : A →ₐ[R] C i` comes from an algebra homomorphism `A →ₐ[R] B` as soon as it does so pointwise:
for every `a`, the elements `φ i a` are the images of some element of `B`
(`AlgHom.exists_forall_comp_eq_of_injective_pi`). This gives the algebra homomorphisms into a
ring described as a limit, such as a ring of power series, from the gluing of its elements.
-/

public section

namespace AlgHom

variable {R A B ι : Type*} {C : ι → Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [∀ i, Semiring (C i)] [∀ i, Algebra R (C i)]

/-- **Lifting along jointly injective projections**: if the algebra homomorphisms
`π i : B →ₐ[R] C i` are jointly injective and, for every `a : A`, the elements `φ i a` are the
images under the `π i` of a single element of `B`, then the algebra homomorphisms
`φ i : A →ₐ[R] C i` are the composites with the `π i` of a single algebra homomorphism
`A →ₐ[R] B`. -/
theorem exists_forall_comp_eq_of_injective_pi {π : ∀ i, B →ₐ[R] C i}
    (hπ : Function.Injective (AlgHom.pi π)) {φ : ∀ i, A →ₐ[R] C i}
    (h : ∀ a, ∃ b, ∀ i, π i b = φ i a) : ∃ ψ : A →ₐ[R] B, ∀ i, (π i).comp ψ = φ i := by
  obtain ⟨ψ, hψ⟩ : AlgHom.pi φ ∈ Set.range fun ψ : A →ₐ[R] B => (AlgHom.pi π).comp ψ :=
    (range_comp_left_of_injective _ hπ).ge fun a => (h a).imp fun b hb => funext hb
  exact ⟨ψ, fun i => AlgHom.ext fun a => congrFun (DFunLike.congr_fun hψ a) i⟩

end AlgHom
