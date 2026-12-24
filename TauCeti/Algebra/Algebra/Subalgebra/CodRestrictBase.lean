/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Algebra maps with values in the image of the base ring

Let `A` be an `R`-algebra such that `R → A` is injective. An algebra map `S → A` over `R` whose
values lie in the image of `R` is the composite of an algebra map `S → R` with `R → A`. An example
is the counit of a Hopf algebra over the fraction field of `R`, restricted to a form over `R`.

## Main definitions

* `AlgHom.codRestrictBase`: the map `S → R`.

## Main results

* `AlgHom.algebraMap_codRestrictBase`: its composite with `R → A` is the given map.
-/

public section

namespace AlgHom

variable {R A S : Type*} [CommSemiring R] [Semiring A] [Semiring S] [Algebra R A] [Algebra R S]
  [FaithfulSMul R A]

/-- An algebra map `φ : S → A` over `R` with values in the image of `R`, as a map to `R`, for an
injective map `R → A`. -/
noncomputable def codRestrictBase (φ : S →ₐ[R] A) (h : ∀ x, φ x ∈ (⊥ : Subalgebra R A)) :
    S →ₐ[R] R :=
  (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective R A)).toAlgHom.comp
    (φ.codRestrict _ h)

/-- The composite of `φ.codRestrictBase h : S → R` with `R → A` is `φ`. -/
@[simp]
theorem algebraMap_codRestrictBase (φ : S →ₐ[R] A) (h : ∀ x, φ x ∈ (⊥ : Subalgebra R A)) (x : S) :
    algebraMap R A (φ.codRestrictBase h x) = φ x := by
  rw [codRestrictBase, comp_apply]
  exact (Algebra.algebraMap_botEquivOfInjective _ _).trans (coe_codRestrict φ _ h x)

end AlgHom
