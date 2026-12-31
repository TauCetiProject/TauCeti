/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import TauCeti.Analysis.Complex.Cardinality
public import TauCeti.RepresentationTheory.Smooth.CentralCharacter
public import TauCeti.RepresentationTheory.Smooth.Schur

/-!
# Examples of central characters

For a commutative group, the central character of the line of a character `χ` is `χ`. The trivial
line has trivial central character. Twisting a representation of `GL n F` by `χ ∘ det` multiplies
the value of the central character at the scalar matrix `a` by `χ a ^ Fintype.card n`; in
particular, for a representation whose intertwining endomorphisms are scalars (for example an
irreducible smooth one, by Schur's lemma), a twist by `χ ∘ det` which fixes the representation up
to equivalence satisfies `χ ^ Fintype.card n = 1`.
-/

public section

open Matrix

namespace Representation

variable {k : Type*} [CommSemiring k]

/-- For a commutative group the central character of the line of `χ` is `χ`. -/
example {G : Type*} [CommGroup G] (χ : G →* kˣ) (g : G) :
    (ofLinearCharacter χ).centralCharacterOfBijectiveAlgebraMap
      (algebraMap_intertwiningMap_ofLinearCharacter_bijective χ)
        ⟨g, by simp [CommGroup.center_eq_top]⟩ = χ g := by
  simp

/-- The trivial line has trivial central character. -/
example {G : Type*} [Group G] :
    (ofLinearCharacter (1 : G →* kˣ)).centralCharacterOfBijectiveAlgebraMap
      (algebraMap_intertwiningMap_ofLinearCharacter_bijective 1) = 1 := by
  rw [centralCharacterOfBijectiveAlgebraMap_ofLinearCharacter, MonoidHom.one_comp]

section GeneralLinear

variable {F V n : Type*} [CommRing F] [Fintype n] [DecidableEq n] [AddCommMonoid V] [Module k V]
  {ρ : Representation k (GL n F) V}
  (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) (χ : Fˣ →* kˣ)

/-- Twisting a representation of `GL n F` by `χ ∘ det` multiplies the value of the central
character at the scalar matrix `a` by `χ a ^ Fintype.card n`. -/
theorem centralCharacterOfBijectiveAlgebraMap_charTwist_det_scalar (a : Fˣ) :
    (charTwist (χ.comp GeneralLinearGroup.det) ρ).centralCharacterOfBijectiveAlgebraMap
        ((algebraMap_intertwiningMap_charTwist_bijective_iff _).2 h)
        ⟨_, GeneralLinearGroup.center_eq_range_scalar.ge ⟨a, rfl⟩⟩ =
      χ a ^ Fintype.card n * ρ.centralCharacterOfBijectiveAlgebraMap h
        ⟨_, GeneralLinearGroup.center_eq_range_scalar.ge ⟨a, rfl⟩⟩ := by
  simp [GeneralLinearGroup.det_scalar]

include h in
/-- For a representation of `GL n F` whose intertwining endomorphisms are scalars, a twist by
`χ ∘ det` which fixes it up to equivalence satisfies `χ ^ Fintype.card n = 1`, by comparing
central characters. -/
example (e : ρ.Equiv (charTwist (χ.comp GeneralLinearGroup.det) ρ)) :
    χ ^ Fintype.card n = 1 := by
  ext a
  have := centralCharacterOfBijectiveAlgebraMap_charTwist_det_scalar h χ a
  rw [← e.centralCharacterOfBijectiveAlgebraMap_eq h, right_eq_mul] at this
  simp [this]

end GeneralLinear

/-- The irreducible smooth complex representations of a commutative group whose open subgroups
have countable index, such as `Fˣ` for a nonarchimedean local field `F`, are lines. -/
example {G V : Type*} [CommGroup G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U))
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] [ρ.IsSmooth] : Module.finrank ℂ V = 1 :=
  IsIrreducible.finrank_eq_one_of_isMulCommutative_of_isSmooth ρ hG

end Representation
