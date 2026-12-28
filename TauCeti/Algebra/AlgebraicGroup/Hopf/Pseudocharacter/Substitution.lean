/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Substitution
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Pseudocharacter.Basic

/-!
# Pseudocharacters and substitution of words

The axioms of a pseudocharacter are the compatibility with the reindexing of tuples and with the
multiplication of the last two entries. For a pseudocharacter of a group, this file proves the
compatibility with each substitution of words, including inverse letters and the empty word.

## Main result

* `TauCeti.HopfAlgebra.Pseudocharacter.toAlgHom_substituteInvariants`

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Lemma 3.18 and Proposition 3.19.
-/

public section

namespace TauCeti.HopfAlgebra.Pseudocharacter

/-- **A pseudocharacter of a group is compatible with all words.** Its value at the pullback of `f`
along the words `t` is the value of `f` at the words `t` in `γ`. -/
@[simp]
theorem toAlgHom_substituteInvariants {O C Γ A : Type*} [CommSemiring O] [CommSemiring C]
    [HopfAlgebra O C] [Group Γ] [Semiring A] [Algebra O A] (Θ : Pseudocharacter O C Γ A) {m n : ℕ}
    (t : Fin m → FreeGroup (Fin n)) (f : tupleInvariants O C (Fin m)) (γ : Fin n → Γ) :
    Θ.toAlgHom n (substituteInvariants t f) γ = Θ.toAlgHom m f (FreeGroup.lift γ ∘ t) :=
  FreeGroup.apply_pull_eq_of_reindex_of_mulLast (C := fun n ↦ tupleInvariants O C (Fin n))
    (fun t f ↦ substituteInvariants t f) (fun f ↦ by simp) (fun s t f ↦ by simp)
    (fun n f ↦ Θ.toAlgHom n f) (fun ζ f γ ↦ by simp) (fun f γ ↦ by simp) t f γ

end TauCeti.HopfAlgebra.Pseudocharacter
