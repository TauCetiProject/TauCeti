/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Pseudocharacter.Substitution
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RelativePseudocharacter.Universal.Basic
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ExcursionFamily.Basic
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.PointInvariants

/-!
# The invariant word algebra represents pseudocharacters

Let `C` be a commutative Hopf algebra over a commutative ring `O`. It represents an affine group
`H`. Let `Γ` be a group. This file proves that the invariant word algebra of `Γ` for the group
functor of `H` is the representing ring of the `H`-pseudocharacters of `Γ`: for each `O`-algebra
`A`, the `O`-algebra homomorphisms from the word algebra to `A` are in bijection with
the pseudocharacters with values in `A`, naturally in `A` and in `Γ`.

The invariant word algebra is defined for a homomorphism `q : Γ →* Q` and an action of `Q` on `H`.
Here `Q` is the trivial group, so that the word algebra depends on `Γ` only.

The bijection is the case of trivial `Q` of the bijection for excursion families
(`TauCeti.InvariantWordAlgebra.ExcursionFamily.homEquiv`). For trivial `Q` the comparison of the two
forms of invariant functions (`TauCeti.HopfAlgebra.pointInvariantsEquiv`) identifies the excursion
families with the pseudocharacters.

## Main definitions

* `TauCeti.HopfAlgebra.Pseudocharacter.WordAlgebra`: the invariant word algebra of `Γ` for the
  trivial group `Q`.
* `TauCeti.HopfAlgebra.Pseudocharacter.excursionFamilyEquiv`: excursion families for trivial `Q` are
  pseudocharacters.
* `TauCeti.HopfAlgebra.Pseudocharacter.universal`: the universal pseudocharacter.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv`: the representing bijection.
* `TauCeti.HopfAlgebra.Pseudocharacter.universalAlgebraEquivWordAlgebra`: the isomorphism with the
  universal algebra of the relative pseudocharacters for the identity of `H`.

## Main results

* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_comp`,
  `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_symm_map`: naturality in the coefficient
  algebra.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_comp_invariantWordAlgebraMap`,
  `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraHomEquiv_symm_comap`: naturality in the group.
* `TauCeti.HopfAlgebra.Pseudocharacter.exists_universal_eq`,
  `TauCeti.HopfAlgebra.Pseudocharacter.adjoin_universal`: each element of the word algebra is a
  value of the universal pseudocharacter, so these values generate the algebra.
* `TauCeti.HopfAlgebra.Pseudocharacter.wordAlgebraFreeGroupEquiv`: the word algebra of the free
  group on `n` letters is `O[Hⁿ]^H`.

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
    (fun _ ↦ (1 : Unit →* _)) (InvariantWordAlgebra.map_one_apply _) (1 : Γ →* Unit)

variable {O C Γ} {n : ℕ}

/-- **Excursion families for trivial `Q` are pseudocharacters.** The two forms of invariant
functions correspond by `TauCeti.HopfAlgebra.pointInvariantsEquiv`. -/
def excursionFamilyEquiv {Γ A : Type*} [MulOne Γ] [Semiring A] [Algebra O A] :
    InvariantWordAlgebra.ExcursionFamily
      (pointsFunctor (R := O) (H := C) : CommAlgCat.{max u v} O ⥤ _) (fun _ ↦ (1 : Unit →* _))
      (InvariantWordAlgebra.map_one_apply _) (1 : Γ →* Unit) A ≃
    Pseudocharacter O C Γ A where
  toFun Θ :=
    { toAlgHom n := (Θ.toAlgHom n).comp toPointInvariants
      toAlgHom_reindexInvariants ζ f γ := by simp
      toAlgHom_mergeInvariants f γ := by simp }
  invFun Θ :=
    { toAlgHom n := (Θ.toAlgHom n).comp (ofPointInvariants 1)
      toAlgHom_componentFunctions g γ := by
        -- A function on the one-point type `Fin n → Unit` is a constant.
        obtain ⟨a, rfl⟩ : ∃ a, algebraMap O _ a = g :=
          ⟨g 1, funext fun s ↦ congrArg g (Subsingleton.elim 1 s)⟩
        simp
      toAlgHom_reindex ζ f γ := by simp
      toAlgHom_substitute_mulLast f γ := by
        rw [AlgHom.comp_apply, ofPointInvariants_substitute, substituteInvariants_mulLast,
          RelativePseudocharacter.toAlgHom_mergeInvariants, AlgHom.comp_apply]
        -- The two sides use different names for the element of `Fin (n + 1) → Unit`.
        exact congrArg (fun s ↦ Θ.toAlgHom _ (ofPointInvariants s f) _) (Subsingleton.elim _ _) }
  left_inv Θ := InvariantWordAlgebra.ExcursionFamily.ext_apply fun _ f γ ↦ by simp
  right_inv Θ := RelativePseudocharacter.ext_apply fun _ f γ ↦ by simp

@[simp]
theorem excursionFamilyEquiv_toAlgHom_apply {Γ A : Type*} [MulOne Γ] [Semiring A]
    [Algebra O A] (Θ : InvariantWordAlgebra.ExcursionFamily
      (pointsFunctor (R := O) (H := C) : CommAlgCat.{max u v} O ⥤ _) (fun _ ↦ (1 : Unit →* _))
      (InvariantWordAlgebra.map_one_apply _) (1 : Γ →* Unit) A)
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (excursionFamilyEquiv Θ).toAlgHom n f γ = Θ.toAlgHom n (toPointInvariants f) γ :=
  (rfl)

@[simp]
theorem excursionFamilyEquiv_symm_toAlgHom_apply {Γ A : Type*} [MulOne Γ] [Semiring A]
    [Algebra O A] (Θ : Pseudocharacter O C Γ A) (F : pointInvariants O C Unit n) (γ : Fin n → Γ) :
    (excursionFamilyEquiv.symm Θ).toAlgHom n F γ = Θ.toAlgHom n (ofPointInvariants 1 F) γ :=
  (rfl)

variable (O C Γ) in
/-- The universal pseudocharacter of `Γ`. Its value at an invariant function and a tuple in `Γ` is
the class of this function at this tuple. -/
def universal : Pseudocharacter O C Γ (WordAlgebra O C Γ) :=
  excursionFamilyEquiv (InvariantWordAlgebra.ExcursionFamily.universal _ _ _ 1)

/-- The value of the universal pseudocharacter is the class of the invariant function. -/
theorem universal_apply (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (universal O C Γ).toAlgHom n f γ =
      InvariantWordAlgebra.ι _ _ _ 1 γ (toPointInvariants f) := by
  rw [universal, excursionFamilyEquiv_toAlgHom_apply,
    InvariantWordAlgebra.ExcursionFamily.universal_apply]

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

section HomEquiv

variable {A B : Type*} [Semiring A] [Algebra O A] [Semiring B] [Algebra O B]

/-- **The word algebra represents pseudocharacters.** For each `O`-algebra `A`, the `O`-algebra
homomorphisms from the invariant word algebra of `Γ` to `A` are in bijection with the
`H`-pseudocharacters of `Γ` with values in `A`. A homomorphism `ψ` gives the image of the universal
pseudocharacter under `ψ`. -/
def wordAlgebraHomEquiv : (WordAlgebra O C Γ →ₐ[O] A) ≃ Pseudocharacter O C Γ A :=
  InvariantWordAlgebra.ExcursionFamily.homEquiv.trans excursionFamilyEquiv

/-- The pseudocharacter of a homomorphism `ψ` is the image of the universal one under `ψ`. -/
theorem wordAlgebraHomEquiv_apply (ψ : WordAlgebra O C Γ →ₐ[O] A) :
    wordAlgebraHomEquiv ψ = (universal O C Γ).map ψ :=
  RelativePseudocharacter.ext_apply fun _ f γ ↦ by simp [wordAlgebraHomEquiv, universal]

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
      Θ.toAlgHom n (ofPointInvariants 1 F) γ := by
  simp [wordAlgebraHomEquiv]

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

end HomEquiv

section UniversalAlgebra

variable (O C Γ) in
/-- The universal algebra of the relative pseudocharacters for the identity of `H` is isomorphic to
the word algebra, because both represent the pseudocharacters of `Γ`. -/
def universalAlgebraEquivWordAlgebra :
    RelativePseudocharacter.UniversalAlgebra (BialgHom.id O C) Γ ≃ₐ[O] WordAlgebra O C Γ :=
  .ofAlgHom (RelativePseudocharacter.homEquiv.symm (universal O C Γ))
    (wordAlgebraHomEquiv.symm (RelativePseudocharacter.universal (BialgHom.id O C) Γ))
    (wordAlgebraHomEquiv.injective <| RelativePseudocharacter.ext_apply fun _ f γ ↦ by simp)
    (RelativePseudocharacter.UniversalAlgebra.algHom_ext fun _ f γ ↦ by simp)

/-- The isomorphism sends the values of one universal pseudocharacter to those of the other one. -/
@[simp]
theorem universalAlgebraEquivWordAlgebra_universal (f : tupleInvariants O C (Fin n))
    (γ : Fin n → Γ) :
    universalAlgebraEquivWordAlgebra O C Γ
        ((RelativePseudocharacter.universal (BialgHom.id O C) Γ).toAlgHom n f γ) =
      (universal O C Γ).toAlgHom n f γ :=
  RelativePseudocharacter.homEquiv_symm_universal _ f γ

/-- The inverse isomorphism sends the values of the universal pseudocharacter of the word algebra to
those of the universal relative pseudocharacter. -/
@[simp]
theorem universalAlgebraEquivWordAlgebra_symm_universal (f : tupleInvariants O C (Fin n))
    (γ : Fin n → Γ) :
    (universalAlgebraEquivWordAlgebra O C Γ).symm ((universal O C Γ).toAlgHom n f γ) =
      (RelativePseudocharacter.universal (BialgHom.id O C) Γ).toAlgHom n f γ :=
  wordAlgebraHomEquiv_symm_universal _ f γ

end UniversalAlgebra

section FreeGroup

variable (O C n)

/-- **The word algebra of a free group.** For the free group on `n` letters, the word algebra is the
algebra `O[Hⁿ]^H` of invariant functions. The class of `f` at a tuple of words `t` corresponds to
the pullback of `f` along the map that evaluates these words. -/
def wordAlgebraFreeGroupEquiv :
    WordAlgebra O C (FreeGroup (Fin n)) ≃ₐ[O] tupleInvariants O C (Fin n) :=
  .ofAlgHom (wordAlgebraHomEquiv.symm (freeGroup O C (Fin n)))
    (freeGroupEquiv.symm (universal O C (FreeGroup (Fin n))))
    (AlgHom.ext fun f ↦ by simp)
    (wordAlgebraHomEquiv.injective <| RelativePseudocharacter.ext_apply fun _ f t ↦ by
      simp [FreeGroup.lift_of_eq_id])

variable {O C n}

@[simp]
theorem wordAlgebraFreeGroupEquiv_universal {m : ℕ} (f : tupleInvariants O C (Fin m))
    (t : Fin m → FreeGroup (Fin n)) :
    wordAlgebraFreeGroupEquiv O C n ((universal O C (FreeGroup (Fin n))).toAlgHom m f t) =
      substituteInvariants t f := by
  simp [wordAlgebraFreeGroupEquiv]

@[simp]
theorem wordAlgebraFreeGroupEquiv_symm_apply (f : tupleInvariants O C (Fin n)) :
    (wordAlgebraFreeGroupEquiv O C n).symm f =
      (universal O C (FreeGroup (Fin n))).toAlgHom n f FreeGroup.of := by
  simp [wordAlgebraFreeGroupEquiv]

end FreeGroup

end Pseudocharacter

end TauCeti.HopfAlgebra
