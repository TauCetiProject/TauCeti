/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.Charpoly

/-!
# Characteristic polynomials of base-changed representations

The characteristic polynomials of a representation on a finite free module are compatible with
scalar extension: `charpoly ((A ⊗ ρ) g)` is the image of `charpoly (ρ g)` in `A[X]`. Hence two
finite free representations whose scalar extensions along an injective ring map are equivalent
have the same characteristic polynomials.
-/

public section

namespace Representation

variable {R G V W : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

/-- The characteristic polynomials of a base-changed representation are those of the original
representation, read in the larger ring of scalars. -/
theorem charpoly_baseChange_apply (ρ : Representation R G V) (A : Type*) [CommRing A]
    [Algebra R A] (g : G) :
    (baseChange A ρ g).charpoly = (ρ g).charpoly.map (algebraMap R A) := by
  rw [baseChange_apply, LinearMap.charpoly_baseChange]

/-- **Characteristic polynomials descend along an injective scalar extension.** Two finite free
representations whose scalar extensions along an injective ring map `R → K` are equivalent have the
same characteristic polynomial at every element. -/
theorem charpoly_apply_eq_of_baseChange_equiv [AddCommGroup W] [Module R W] [Module.Free R W]
    [Module.Finite R W] {ρ : Representation R G V} {σ : Representation R G W} {K : Type*}
    [CommRing K] [Algebra R K]
    (hK : Function.Injective (algebraMap R K)) (e : (baseChange K ρ).Equiv (baseChange K σ))
    (g : G) : (ρ g).charpoly = (σ g).charpoly :=
  Polynomial.map_injective _ hK <| by
    rw [← charpoly_baseChange_apply, ← charpoly_baseChange_apply, e.charpoly_apply_eq]

end Representation
