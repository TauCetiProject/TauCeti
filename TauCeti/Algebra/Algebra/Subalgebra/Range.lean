/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The range of an algebra map and its image under an automorphism

Let `φ : A → B` be a map of algebras and `e` an automorphism of `B`. This file describes the
intersection of `φ(A)` with `e(φ(A))` as the image of a subalgebra of `A`.

## Main results

* `AlgHom.range_inf_map_range_of_forall_exists`: `φ(A) ∩ e(φ(A)) = φ(S)` if `e⁻¹(φ x) ∈ φ(A)` for
  `x ∈ S`, and every `x` with `e⁻¹(φ x) ∈ φ(A)` has the same image as an element of `S`.
* `AlgHom.range_inf_map_range`: if `S` consists of the `x` with `e⁻¹(φ x) ∈ φ(A)`, then
  `φ(A) ∩ e(φ(A)) = φ(S)`.
-/

public section

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

namespace AlgHom

variable {φ : A →ₐ[R] B} {e : B ≃ₐ[R] B} {S : Subalgebra R A}

/-- If `e⁻¹(φ x) ∈ φ(A)` for all `x ∈ S`, and every `x` with `e⁻¹(φ x) ∈ φ(A)` has the same image
under `φ` as an element of `S`, then `φ(A) ∩ e(φ(A)) = φ(S)`. -/
theorem range_inf_map_range_of_forall_exists
    (h : ∀ x, e.symm (φ x) ∈ φ.range → ∃ y ∈ S, φ y = φ x)
    (h' : ∀ x ∈ S, e.symm (φ x) ∈ φ.range) :
    φ.range ⊓ φ.range.map (e : B →ₐ[R] B) = S.map φ := by
  ext u
  simp only [Algebra.mem_inf, Subalgebra.mem_map, AlgEquiv.coe_toAlgHom]
  constructor
  · rintro ⟨hu, v, hv, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range _).1 hu
    rw [← hx]
    exact h x (by rwa [hx, e.symm_apply_apply])
  · rintro ⟨x, hx, rfl⟩
    exact ⟨φ.mem_range_self x, _, h' x hx, e.apply_symm_apply _⟩

/-- If `S` consists of the `x` with `e⁻¹(φ x) ∈ φ(A)`, then `φ(A) ∩ e(φ(A)) = φ(S)`. -/
theorem range_inf_map_range (h : ∀ x, e.symm (φ x) ∈ φ.range ↔ x ∈ S) :
    φ.range ⊓ φ.range.map (e : B →ₐ[R] B) = S.map φ :=
  range_inf_map_range_of_forall_exists (fun x hx => ⟨x, (h x).1 hx, rfl⟩) fun x => (h x).2

end AlgHom
