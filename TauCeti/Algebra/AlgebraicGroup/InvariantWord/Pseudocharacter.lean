/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Pseudocharacter.Substitution
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.PointInvariants

/-!
# The invariant word algebra represents pseudocharacters

Let `C` be a commutative Hopf algebra over a commutative ring `O`. It represents an affine group
`H`. Let `Γ` be a group. This file proves that the invariant word algebra of `Γ` for the group
functor of `H` is the representing ring of the `H`-pseudocharacters of `Γ`: for each commutative
`O`-algebra `A`, the `O`-algebra homomorphisms from the word algebra to `A` are in bijection with
the pseudocharacters with values in `A`, naturally in `A` and in `Γ`.

The invariant word algebra is defined for a homomorphism `q : Γ →* Q` and an action of `Q` on `H`.
Here `Q` is the trivial group, so that the word algebra depends on `Γ` only.

The bijection uses the comparison of the two forms of invariant functions
(`TauCeti.HopfAlgebra.pointInvariantsEquiv`).

A pseudocharacter is compatible with each substitution of words
(`TauCeti.HopfAlgebra.Pseudocharacter.toAlgHom_substituteInvariants`), and these are the relations
of the word algebra.

## Main definitions

* `TauCeti.HopfAlgebra.Pseudocharacter.WordAlgebra`: the invariant word algebra of `Γ` for the
  trivial group `Q`.
* `TauCeti.HopfAlgebra.Pseudocharacter.universal`: the universal pseudocharacter.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv`: the representing bijection.

## Main results

* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_comp`,
  `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_symm_map`: naturality in the coefficient
  algebra.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_comp_invariantWordAlgebraMap`,
  `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_symm_comap`: naturality in the group.
* `TauCeti.HopfAlgebra.Pseudocharacter.exists_universal_eq`,
  `TauCeti.HopfAlgebra.Pseudocharacter.adjoin_universal`: each element of the word algebra is a
  value of the universal pseudocharacter, so these values generate the algebra.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Theorem 3.20.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
-/

public section

noncomputable section

open CategoryTheory PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w

namespace Pseudocharacter

/-! ### The representing bijection -/

variable (O : Type u) (C : Type v) [CommRing O] [CommRing C] [HopfAlgebra O C]
  (Γ : Type*) {Γ' : Type*} [Group Γ] [Group Γ']

/-- The invariant word algebra of `Γ` for the functor of points of `H`, where `Q` is the trivial
group. It represents the `H`-pseudocharacters of `Γ` (`wordAlgebraHomEquiv`). -/
abbrev WordAlgebra :=
  InvariantWordAlgebra (pointsFunctor (R := O) (H := C) : CommAlgCat.{max u v} O ⥤ _)
    (fun _ ↦ (1 : Unit →* _))
    (fun _ _ _ _ _ ↦ by simp only [one_apply, MulAut.one_apply]) (1 : Γ →* Unit)

/-- The universal pseudocharacter of `Γ`. Its value at an invariant function and a tuple in `Γ` is
the class of this function at this tuple. -/
def universal : Pseudocharacter O C Γ (WordAlgebra O C Γ) where
  toAlgHom _ := AlgHom.pi fun γ ↦ (InvariantWordAlgebra.ι _ _ _ 1 γ).comp toPointInvariants
  toAlgHom_reindexInvariants ζ f γ := by
    simp only [AlgHom.pi_apply, AlgHom.comp_apply]
    rw [toPointInvariants_reindexInvariants, InvariantWordAlgebra.ι_reindex]
  toAlgHom_mergeInvariants f γ := by
    simp only [AlgHom.pi_apply, AlgHom.comp_apply]
    rw [toPointInvariants_mergeInvariants, InvariantWordAlgebra.ι_substitute,
      FreeGroup.lift_comp_mulLast]

variable {O C Γ} {n : ℕ}

/-- The value of the universal pseudocharacter is the class of the invariant function. -/
theorem universal_apply (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (universal O C Γ).toAlgHom n f γ =
      InvariantWordAlgebra.ι _ _ _ 1 γ (toPointInvariants f) :=
  (rfl)

/-- The homomorphism of word algebras that `g : Γ →* Γ'` induces sends the value of the universal
pseudocharacter at `γ` to the value at `g ∘ γ`. -/
@[simp]
theorem invariantWordAlgebraMap_universal (g : Γ →* Γ') (f : tupleInvariants O C (Fin n))
    (γ : Fin n → Γ) :
    InvariantWordAlgebra.map _ _ _ g (MonoidHom.one_comp g) ((universal O C Γ).toAlgHom n f γ) =
      (universal O C Γ').toAlgHom n f (g ∘ γ) := by
  rw [universal_apply, universal_apply, InvariantWordAlgebra.map_ι]

/-- The class of a natural function `F` at `γ` is the value of the universal pseudocharacter at the
function in the tensor power that `F` gives. -/
@[simp]
theorem universal_ofPointInvariants (s : Fin n → Unit) (F : pointInvariants O C Unit n)
    (γ : Fin n → Γ) :
    (universal O C Γ).toAlgHom n (ofPointInvariants s F) γ =
      InvariantWordAlgebra.ι _ _ _ 1 γ F := by
  rw [universal_apply, toPointInvariants_ofPointInvariants]

/-- Each element of the word algebra is a value of the universal pseudocharacter. -/
theorem exists_universal_eq (b : WordAlgebra O C Γ) :
    ∃ (n : ℕ) (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ),
      (universal O C Γ).toAlgHom n f γ = b := by
  obtain ⟨n, γ, F, rfl⟩ := InvariantWordAlgebra.exists_ι_eq b
  exact ⟨n, _, γ, universal_ofPointInvariants 1 F γ⟩

/-- The values of the universal pseudocharacter generate the word algebra. -/
theorem adjoin_universal :
    Algebra.adjoin O {b | ∃ (n : ℕ) (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ),
      (universal O C Γ).toAlgHom n f γ = b} = ⊤ :=
  Algebra.eq_top_iff.mpr fun b ↦ Algebra.subset_adjoin (exists_universal_eq b)

section CommSemiring

variable {A B : Type*} [CommSemiring A] [Algebra O A] [CommSemiring B] [Algebra O B]

/-- The family of homomorphisms on natural functions that a pseudocharacter gives. -/
private def family (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ) :
    pointInvariants O C Unit n →ₐ[O] A :=
  (Pi.evalAlgHom O (fun _ : Fin n → Γ ↦ A) γ).comp ((Θ.toAlgHom n).comp (ofPointInvariants 1))

private theorem family_apply (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ)
    (F : pointInvariants O C Unit n) :
    family Θ γ F = Θ.toAlgHom n (ofPointInvariants 1 F) γ := by
  simp only [family, AlgHom.comp_apply, Pi.evalAlgHom_apply]

/-- The family of a pseudocharacter satisfies the word relations. -/
private theorem family_freeGroupLift_comp (Θ : Pseudocharacter O C Γ A) {m n : ℕ}
    (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n)) (f : pointInvariants O C Unit m)
    (h : pointInvariants O C Unit n)
    (pull : ∀ R x, (∀ i, (x i).right = (1 : Γ →* Unit) (γ i)) →
      f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    family Θ (FreeGroup.lift γ ∘ t) f = family Θ γ h := by
  have e : FreeGroup.lift (1 : Fin n → Unit) ∘ t = 1 := Subsingleton.elim _ _
  rw [family_apply, family_apply, ← substituteInvariants_ofPointInvariants 1 t f h pull,
    toAlgHom_substituteInvariants, e]

/-- The homomorphism from the word algebra that a pseudocharacter induces. -/
private def desc (Θ : Pseudocharacter O C Γ A) : WordAlgebra O C Γ →ₐ[O] A :=
  InvariantWordAlgebra.lift 1 (family Θ) (family_freeGroupLift_comp Θ)

private theorem desc_ι (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ)
    (F : pointInvariants O C Unit n) :
    desc Θ (InvariantWordAlgebra.ι _ _ _ 1 γ F) = Θ.toAlgHom n (ofPointInvariants 1 F) γ :=
  (InvariantWordAlgebra.lift_ι (family Θ) (family_freeGroupLift_comp Θ) γ F).trans
    (family_apply Θ γ F)

/-- **The word algebra represents pseudocharacters.** For each commutative `O`-algebra `A`, the
`O`-algebra homomorphisms from the invariant word algebra of `Γ` to `A` are in bijection with the
`H`-pseudocharacters of `Γ` with values in `A`. A homomorphism `ψ` gives the image of the universal
pseudocharacter under `ψ`. -/
def wordAlgebraHomEquiv : (WordAlgebra O C Γ →ₐ[O] A) ≃ Pseudocharacter O C Γ A where
  toFun ψ := (universal O C Γ).map ψ
  invFun := desc
  left_inv ψ := InvariantWordAlgebra.hom_ext fun γ F ↦ by
    rw [desc_ι, RelativePseudocharacter.map_apply, universal_ofPointInvariants]
  right_inv Θ := RelativePseudocharacter.ext_apply fun _ f γ ↦ by
    rw [RelativePseudocharacter.map_apply, universal_apply, desc_ι,
      ofPointInvariants_toPointInvariants]

/-- The pseudocharacter of a homomorphism `ψ` is the image of the universal one under `ψ`. -/
theorem wordAlgebraHomEquiv_apply (ψ : WordAlgebra O C Γ →ₐ[O] A) :
    wordAlgebraHomEquiv ψ = (universal O C Γ).map ψ :=
  (rfl)

/-- The value of the pseudocharacter of `ψ` is the value of `ψ` at the universal evaluation. -/
@[simp]
theorem wordAlgebraHomEquiv_toAlgHom_apply (ψ : WordAlgebra O C Γ →ₐ[O] A)
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (wordAlgebraHomEquiv ψ).toAlgHom n f γ = ψ ((universal O C Γ).toAlgHom n f γ) := by
  rw [wordAlgebraHomEquiv_apply, RelativePseudocharacter.map_apply]

/-- The homomorphism of `Θ` sends the universal evaluations to the values of `Θ`. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_universal (Θ : Pseudocharacter O C Γ A)
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    wordAlgebraHomEquiv.symm Θ ((universal O C Γ).toAlgHom n f γ) = Θ.toAlgHom n f γ := by
  rw [← wordAlgebraHomEquiv_toAlgHom_apply, Equiv.apply_symm_apply]

/-- The homomorphism of `Θ` sends the class of a natural function `F` at `γ` to the value of `Θ` at
the function in the tensor power that `F` gives. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_ι (Θ : Pseudocharacter O C Γ A) (γ : Fin n → Γ)
    (F : pointInvariants O C Unit n) :
    wordAlgebraHomEquiv.symm Θ (InvariantWordAlgebra.ι _ _ _ 1 γ F) =
      Θ.toAlgHom n (ofPointInvariants 1 F) γ :=
  desc_ι Θ γ F

/-- The identity of the word algebra corresponds to the universal pseudocharacter. -/
@[simp]
theorem wordAlgebraHomEquiv_id :
    wordAlgebraHomEquiv (AlgHom.id O (WordAlgebra O C Γ)) = universal O C Γ := by
  rw [wordAlgebraHomEquiv_apply, RelativePseudocharacter.map_id]

/-- The representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem wordAlgebraHomEquiv_comp (φ : A →ₐ[O] B) (ψ : WordAlgebra O C Γ →ₐ[O] A) :
    wordAlgebraHomEquiv (φ.comp ψ) = (wordAlgebraHomEquiv ψ).map φ := by
  rw [wordAlgebraHomEquiv_apply, wordAlgebraHomEquiv_apply, RelativePseudocharacter.map_map]

/-- The inverse of the representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_map (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) :
    wordAlgebraHomEquiv.symm (Θ.map φ) = φ.comp (wordAlgebraHomEquiv.symm Θ) := by
  rw [Equiv.symm_apply_eq, wordAlgebraHomEquiv_comp, Equiv.apply_symm_apply]

/-- The homomorphism of word algebras that `g : Γ →* Γ'` induces corresponds to the restriction of
the universal pseudocharacter of `Γ'` along `g`. -/
@[simp]
theorem wordAlgebraHomEquiv_invariantWordAlgebraMap (g : Γ →* Γ') :
    wordAlgebraHomEquiv (InvariantWordAlgebra.map _ _ _ g (MonoidHom.one_comp g)) =
      (universal O C Γ').comap g :=
  RelativePseudocharacter.ext_apply fun _ f γ ↦ by
    rw [RelativePseudocharacter.comap_apply, wordAlgebraHomEquiv_toAlgHom_apply,
      invariantWordAlgebraMap_universal]

/-- The representing bijection is natural in the group: the composite with the homomorphism of word
algebras that `g : Γ →* Γ'` induces corresponds to the restriction of pseudocharacters along `g`. -/
theorem wordAlgebraHomEquiv_comp_invariantWordAlgebraMap (g : Γ →* Γ')
    (ψ : WordAlgebra O C Γ' →ₐ[O] A) :
    wordAlgebraHomEquiv (ψ.comp (InvariantWordAlgebra.map _ _ _ g (MonoidHom.one_comp g))) =
      (wordAlgebraHomEquiv ψ).comap g := by
  rw [wordAlgebraHomEquiv_comp, wordAlgebraHomEquiv_invariantWordAlgebraMap,
    RelativePseudocharacter.map_comap,
    wordAlgebraHomEquiv_apply]

/-- The inverse of the representing bijection is natural in the group. -/
@[simp]
theorem wordAlgebraHomEquiv_symm_comap (g : Γ →* Γ') (Θ : Pseudocharacter O C Γ' A) :
    wordAlgebraHomEquiv.symm (Θ.comap g) =
      (wordAlgebraHomEquiv.symm Θ).comp
        (InvariantWordAlgebra.map _ _ _ g (MonoidHom.one_comp g)) := by
  rw [Equiv.symm_apply_eq, wordAlgebraHomEquiv_comp_invariantWordAlgebraMap, Equiv.apply_symm_apply]

end CommSemiring

end Pseudocharacter

end TauCeti.HopfAlgebra
