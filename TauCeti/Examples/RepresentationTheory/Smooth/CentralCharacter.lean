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
public import TauCeti.RepresentationTheory.Smooth.Character

/-!
# Examples of central characters

For a commutative group, the central character of the line of a character `χ` is `χ`. The trivial
line has trivial central character. Twisting a representation of `GLₙ` by `χ ∘ det` multiplies the
value of the central character at the scalar matrix `a` by `χ(a) ^ n`; in particular a twist by
`χ ∘ det` which fixes the representation up to equivalence satisfies `χ ^ n = 1`.
-/

public section

open Matrix

namespace Representation

variable {k : Type*} [Field k]

/-- For a commutative group the central character of the line of `χ` is `χ`. -/
example {G : Type*} [CommGroup G] (χ : G →* kˣ) (g : G) :
    (ofLinearCharacter χ).centralCharacter
      (algebraMap_intertwiningMap_ofLinearCharacter_bijective χ)
        ⟨g, by simp [CommGroup.center_eq_top]⟩ = χ g := by
  simp [centralCharacter_ofLinearCharacter]

/-- The trivial line has trivial central character. -/
example {G : Type*} [Group G] :
    (ofLinearCharacter (1 : G →* kˣ)).centralCharacter
      (algebraMap_intertwiningMap_ofLinearCharacter_bijective 1) = 1 := by
  rw [centralCharacter_ofLinearCharacter, MonoidHom.one_comp]

section GeneralLinear

variable {F V : Type*} [Field F] [AddCommGroup V] [Module k V] {n : ℕ}
  {ρ : Representation k (GL (Fin n) F) V}
  (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) (χ : Fˣ →* kˣ)

/-- Twisting by `χ ∘ det` multiplies the value of the central character at the scalar matrix `a`
by `χ(a) ^ n`. -/
theorem centralCharacter_charTwist_det_scalar (a : Fˣ)
    (ha : GeneralLinearGroup.scalar (Fin n) a ∈ Subgroup.center (GL (Fin n) F)) :
    (charTwist (χ.comp GeneralLinearGroup.det) ρ).centralCharacter
        ((algebraMap_intertwiningMap_charTwist_bijective_iff _).2 h) ⟨_, ha⟩ =
      χ a ^ n * ρ.centralCharacter h ⟨_, ha⟩ := by
  rw [centralCharacter_charTwist h]
  have : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) a) = a ^ n := by
    ext
    simp
  simp [this]

include h in
/-- A twist by `χ ∘ det` which fixes a representation of `GLₙ` up to equivalence satisfies
`χ ^ n = 1`, by comparing central characters. -/
example (e : ρ.Equiv (charTwist (χ.comp GeneralLinearGroup.det) ρ)) : χ ^ n = 1 := by
  ext a
  have ha : GeneralLinearGroup.scalar (Fin n) a ∈ Subgroup.center (GL (Fin n) F) :=
    (GeneralLinearGroup.center_eq_range_scalar (n := Fin n) (R := F)) ▸ ⟨a, rfl⟩
  have := centralCharacter_charTwist_det_scalar h χ a ha
  rw [← e.centralCharacter_eq h, right_eq_mul] at this
  simp [this]

end GeneralLinear

/-- The irreducible smooth complex representations of a commutative group whose open subgroups
have countable index, such as `Fˣ` for a nonarchimedean local field `F`, are lines. -/
example {G V : Type*} [CommGroup G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U))
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] [ρ.IsSmooth] : Module.finrank ℂ V = 1 :=
  IsIrreducible.finrank_eq_one_of_isSmooth ρ hG

end Representation
