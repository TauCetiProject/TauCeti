/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Unitization

/-!
# Tests: reduced `K₀` of a nonunital complex algebra

Let `A` be a nonunital complex algebra. Its reduced `K₀` is the relative `K₀` of its Dorroh
unitization `Unitization ℤ A`, the kernel of `K₀(A⁺) → K₀(ℤ)`. Computing it on the unitization
`Unitization ℂ A` over `ℂ` gives the same group: the change of scalars along `ℤ → ℂ` is an
isomorphism (`TauCeti.relativeKZero.mapScalarsEquiv`), natural in homomorphisms of nonunital
complex algebras (`TauCeti.relativeKZero.mapScalars_map`). No hypothesis beyond the complex
algebra structure is needed: the `ℤ`-module structure of `A` and its compatibilities are
instances.

For a unital complex algebra `B`, both groups are identified with `K₀(B)`
(`TauCeti.relativeKZero.equivKZero`), through `(r, b) ↦ r • 1 + b` on either unitization, and the
isomorphism becomes the identity of `K₀(B)` (`TauCeti.relativeKZero.equivKZero_mapScalars`). In
particular, for `B = ℂ` the comparison is the identity of `K₀(ℂ)`.
-/

namespace TauCeti

/-- The reduced `K₀` of a nonunital complex algebra, computed on its Dorroh unitization over `ℤ`,
maps bijectively to its relative `K₀` over `ℂ`. -/
example (A : Type) [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    Function.Bijective (relativeKZero.mapScalars ℂ : relativeKZero ℤ A →+ relativeKZero ℂ A) :=
  relativeKZero.mapScalars_bijective

/-- The isomorphism commutes with the maps induced by a homomorphism of nonunital complex
algebras. -/
example {A B : Type} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (f : A →ₙₐ[ℂ] B) (x : relativeKZero ℤ A) :
    relativeKZero.mapScalarsEquiv ℂ (relativeKZero.map (f.restrictScalars ℤ) x) =
      relativeKZero.map f (relativeKZero.mapScalarsEquiv ℂ x) := by
  simp only [relativeKZero.mapScalarsEquiv_apply, relativeKZero.mapScalars_map]

/-- For a unital complex algebra `B`, the isomorphism is the identity of `K₀(B)` once both groups
are identified with `K₀(B)`. -/
example {B : Type} [Ring B] [Algebra ℂ B] (x : relativeKZero ℤ B) :
    relativeKZero.equivKZero ℂ B (relativeKZero.mapScalarsEquiv ℂ x) =
      relativeKZero.equivKZero ℤ B x := by
  rw [relativeKZero.mapScalarsEquiv_apply, relativeKZero.equivKZero_mapScalars]

/-- For `B = ℂ` the comparison is the identity of `K₀(ℂ)`. -/
example (x : relativeKZero ℤ ℂ) :
    relativeKZero.equivKZero ℂ ℂ (relativeKZero.mapScalarsEquiv ℂ x) =
      relativeKZero.equivKZero ℤ ℂ x := by
  rw [relativeKZero.mapScalarsEquiv_apply, relativeKZero.equivKZero_mapScalars]

end TauCeti
