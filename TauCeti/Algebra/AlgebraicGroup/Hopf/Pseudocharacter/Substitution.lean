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

It follows that a pseudocharacter of the free group on `n` letters is determined by its values at
the tuple of the letters, and that these values are arbitrary: the pseudocharacters with values in
`A` are the algebra homomorphisms `O[Hⁿ]^H → A`.

## Main definitions and results

* `TauCeti.HopfAlgebra.Pseudocharacter.toAlgHom_substituteInvariants`: compatibility with words.
* `TauCeti.HopfAlgebra.Pseudocharacter.freeGroup`: the generic pseudocharacter of a free group.
* `TauCeti.HopfAlgebra.Pseudocharacter.freeGroupEquiv`: the pseudocharacters of a free group.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Lemma 3.18 and Proposition 3.19.
-/

public section

noncomputable section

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

section FreeGroup

variable (O C : Type*) [CommSemiring O] [CommSemiring C] [HopfAlgebra O C]

/-- The generic pseudocharacter of the free group on `ι`, with values in `O[H^ι]^H`. Its value at
`f` and a tuple of words `t` is the pullback of `f` along the map `H^ι → Hᵐ` that evaluates the
words `t`. -/
def freeGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Pseudocharacter O C (FreeGroup ι) (tupleInvariants O C ι) where
  toAlgHom _ := AlgHom.pi fun t ↦ substituteInvariants t
  toAlgHom_reindexInvariants ζ f t := by simp
  toAlgHom_mergeInvariants f t := by simp [FreeGroup.lift_comp_mulLast]

@[simp]
theorem freeGroup_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : tupleInvariants O C (Fin m)) (t : Fin m → FreeGroup ι) :
    (freeGroup O C ι).toAlgHom m f t = substituteInvariants t f :=
  (rfl)

variable {O C} {A : Type*} [Semiring A] [Algebra O A] {n : ℕ}

/-- **Pseudocharacters of a free group.** The pseudocharacters of the free group on `n` letters with
values in `A` are in bijection with the algebra homomorphisms `O[Hⁿ]^H → A`. A homomorphism `ψ`
gives the image of the generic pseudocharacter under `ψ`, and a pseudocharacter gives its values at
the tuple of the letters. -/
def freeGroupEquiv :
    (tupleInvariants O C (Fin n) →ₐ[O] A) ≃ Pseudocharacter O C (FreeGroup (Fin n)) A where
  toFun ψ := (freeGroup O C (Fin n)).map ψ
  invFun Θ := (Pi.evalAlgHom O _ FreeGroup.of).comp (Θ.toAlgHom n)
  left_inv ψ := AlgHom.ext fun f ↦ by simp
  right_inv Θ := RelativePseudocharacter.ext_apply fun _ f t ↦ by
    simp [FreeGroup.lift_of_eq_id]

/-- The pseudocharacter of `ψ` is the image of the generic one under `ψ`. -/
theorem freeGroupEquiv_apply (ψ : tupleInvariants O C (Fin n) →ₐ[O] A) :
    freeGroupEquiv ψ = (freeGroup O C (Fin n)).map ψ :=
  (rfl)

/-- The value at a tuple of words `t` of the pseudocharacter of `ψ` is the value of `ψ` at the
pullback along these words. -/
@[simp]
theorem freeGroupEquiv_toAlgHom_apply (ψ : tupleInvariants O C (Fin n) →ₐ[O] A) {m : ℕ}
    (f : tupleInvariants O C (Fin m)) (t : Fin m → FreeGroup (Fin n)) :
    (freeGroupEquiv ψ).toAlgHom m f t = ψ (substituteInvariants t f) := by
  rw [freeGroupEquiv_apply, RelativePseudocharacter.map_apply, freeGroup_apply]

/-- The homomorphism of `Θ` gives the values of `Θ` at the tuple of the letters. -/
@[simp]
theorem freeGroupEquiv_symm_apply (Θ : Pseudocharacter O C (FreeGroup (Fin n)) A)
    (f : tupleInvariants O C (Fin n)) :
    freeGroupEquiv.symm Θ f = Θ.toAlgHom n f FreeGroup.of :=
  (rfl)

end FreeGroup

end TauCeti.HopfAlgebra.Pseudocharacter
