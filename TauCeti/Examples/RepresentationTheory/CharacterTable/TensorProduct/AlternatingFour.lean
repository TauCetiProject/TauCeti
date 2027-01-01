/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.GrothendieckRing
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.Cyclotomic.AlternatingFour
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.TensorMultiplicity
public import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Standard

/-!
# The fusion rules of the alternating group of degree four

The group `A₄` has three one-dimensional representations `1`, `ω`, `ω²` and one simple
representation `3` of dimension three. We compute all tensor product multiplicities of its simple
complex representations from the certified character table
`TauCeti.alternatingGroupFourExactCharacterTable`:

* the one-dimensional representations multiply as the cyclic group of order three;
* `a ⊗ 3 ≅ 3 ≅ 3 ⊗ a` for `a` one-dimensional;
* `3 ⊗ 3 ≅ 1 ⊕ ω ⊕ ω² ⊕ 3 ⊕ 3`.

The multiplicity two in the last line makes `FDRep ℂ A₄` a standard example of a fusion category
with multiplicities: `Hom(3 ⊗ 3, 3)` is two-dimensional.

## Main definitions

* `TauCeti.alternatingGroupFourFusionCoeff`: the table of multiplicities.

## Main results

* `TauCeti.finrank_tensor_hom_alternatingGroupFour`: representations whose characters are rows
  `i`, `j`, `l` of the character table have the tabulated multiplicity.
* `FDRep.nonempty_iso_of_finrank_eq_three_alternatingGroupFour`: the simple representation of
  dimension three, constructed in `TauCeti.alternatingGroupFourStandard`, is unique up to
  isomorphism.
* `FDRep.finrank_tensor_hom_self_alternatingGroupFour`,
  `TauCeti.fusionCoeff_self_alternatingGroupFour`: its multiplicity in its own tensor square is two.
* `TauCeti.finrank_tensor_hom_self_alternatingGroupFourStandard`: the same for the constructed
  representation.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §5.7.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

/-- The multiplicity of the simple representation `l` of `A₄` in `i ⊗ j`, where `0`, `1`, `2` are
the one-dimensional representations and `3` is the three-dimensional one, in the order of the rows
of `TauCeti.alternatingGroupFourExactCharacterTable`. -/
def alternatingGroupFourFusionCoeff (i j l : AlternatingGroupFourClassIndex) : ℕ :=
  (![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
     !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1],
     !![0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1],
     !![0, 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 1; 1, 1, 1, 2]] :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℕ) i j l

/-- The entries of the table of multiplicities. -/
@[simp]
theorem alternatingGroupFourFusionCoeff_apply (i j l : AlternatingGroupFourClassIndex) :
    alternatingGroupFourFusionCoeff i j l =
      (![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
         !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1],
         !![0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1],
         !![0, 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 1; 1, 1, 1, 2]] :
        Fin 4 → Matrix (Fin 4) (Fin 4) ℕ) i j l :=
  (rfl)

/-- The class-size weighted sums of products of rows of the exact character table of `A₄`, checked
by computation in the sixth cyclotomic ring. -/
private theorem alternatingGroupFour_sum_eq (i j l : AlternatingGroupFourClassIndex) :
    ∑ t, (alternatingGroupFourClassData.classFinset t).card *
        (alternatingGroupFourExactCharacterTable i t *
          alternatingGroupFourExactCharacterTable j t *
            star (alternatingGroupFourExactCharacterTable l t)) =
      ((12 : ℕ) : Cyclotomic 6) * alternatingGroupFourFusionCoeff i j l := by
  simp only [card_classFinset_alternatingGroupFourClassData,
    alternatingGroupFourExactCharacterTable_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> decide

/-- **The fusion rules of `A₄`**: if the characters of `X`, `Y`, `Z` are rows `i`, `j`, `l` of the
character table of `A₄`, the dimension of `X ⊗ Y ⟶ Z` is the tabulated multiplicity. -/
theorem finrank_tensor_hom_alternatingGroupFour {X Y Z : FDRep ℂ (alternatingGroup (Fin 4))}
    {i j l : AlternatingGroupFourClassIndex}
    (hX : ∀ g, X.character g = Cyclotomic.complexEmbedding
      (alternatingGroupFourExactCharacterTable i (alternatingGroupFourClassData.index g)))
    (hY : ∀ g, Y.character g = Cyclotomic.complexEmbedding
      (alternatingGroupFourExactCharacterTable j (alternatingGroupFourClassData.index g)))
    (hZ : ∀ g, Z.character g = Cyclotomic.complexEmbedding
      (alternatingGroupFourExactCharacterTable l (alternatingGroupFourClassData.index g))) :
    Module.finrank ℂ (X ⊗ Y ⟶ Z) = alternatingGroupFourFusionCoeff i j l := by
  refine alternatingGroupFourClassData.finrank_tensor_hom_of_sum_eq Cyclotomic.complexEmbedding
    Cyclotomic.complexEmbedding_star hX hY hZ ?_
  rw [← Nat.card_eq_fintype_card, natCard_alternatingGroup_four]
  exact alternatingGroupFour_sum_eq i j l

end TauCeti

namespace FDRep

open TauCeti

/-- A simple representation of `A₄` of dimension three has the last row of the character table as
its character. -/
theorem character_of_finrank_eq_three_alternatingGroupFour
    (X : FDRep ℂ (alternatingGroup (Fin 4))) [Simple X] (hX : Module.finrank ℂ X = 3)
    (g : alternatingGroup (Fin 4)) :
    X.character g = Cyclotomic.complexEmbedding (alternatingGroupFourExactCharacterTable
      ⟨3, by simp⟩ (alternatingGroupFourClassData.index g)) := by
  obtain ⟨i, hi, -⟩ :=
    isCyclotomicCharacterTableSpec_alternatingGroupFour.existsUnique_character_eq
      Cyclotomic.complexEmbedding Cyclotomic.complexEmbedding_star X
  have hdeg : alternatingGroupFourCharacterDegrees i = 3 :=
    (isCyclotomicCharacterTableSpec_alternatingGroupFour.finrank_eq_degree
      Cyclotomic.complexEmbedding hi).symm.trans hX
  have hlast : ∀ i : Fin 4, ![1, 1, 1, 3] i = 3 → i = 3 := by decide
  obtain rfl : i = ⟨3, by simp⟩ :=
    hlast i ((alternatingGroupFourCharacterDegrees_apply i).symm.trans hdeg)
  exact hi g

/-- Any two simple complex representations of `A₄` of dimension three are isomorphic. -/
theorem nonempty_iso_of_finrank_eq_three_alternatingGroupFour
    (X Y : FDRep ℂ (alternatingGroup (Fin 4))) [Simple X] [Simple Y]
    (hX : Module.finrank ℂ X = 3) (hY : Module.finrank ℂ Y = 3) : Nonempty (X ≅ Y) := by
  let _ : Invertible (Nat.card (alternatingGroup (Fin 4)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine nonempty_iso_of_character_eq_of_simple X Y (funext fun g ↦ ?_)
  rw [character_of_finrank_eq_three_alternatingGroupFour X hX,
    character_of_finrank_eq_three_alternatingGroupFour Y hY]

/-- **The three-dimensional simple representation of `A₄` occurs twice in its tensor square.** -/
theorem finrank_tensor_hom_self_alternatingGroupFour
    (X : FDRep ℂ (alternatingGroup (Fin 4))) [Simple X] (hX : Module.finrank ℂ X = 3) :
    Module.finrank ℂ (X ⊗ X ⟶ X) = 2 :=
  have h := character_of_finrank_eq_three_alternatingGroupFour X hX
  (finrank_tensor_hom_alternatingGroupFour h h h).trans (by decide)

end FDRep

namespace TauCeti

/-- **`N_{33}^3 = 2` for `FDRep ℂ A₄`**: the fusion coefficient of the class of three-dimensional
simple representations with itself is two. -/
theorem fusionCoeff_self_alternatingGroupFour
    (S : SimpleClasses (FDRep ℂ (alternatingGroup (Fin 4)))) (hS : Module.finrank ℂ S.repr = 3) :
    fusionCoeff ℂ S S S = 2 := by
  rw [fusionCoeff_def, S.repr.finrank_tensor_hom_self_alternatingGroupFour hS]

/-- The standard representation of `S₄`, restricted to `A₄`, occurs twice in its tensor square. -/
theorem finrank_tensor_hom_self_alternatingGroupFourStandard :
    Module.finrank ℂ (alternatingGroupFourStandard ℂ ⊗ alternatingGroupFourStandard ℂ ⟶
      alternatingGroupFourStandard ℂ) = 2 :=
  have := simple_alternatingGroupFourStandard ℂ
  FDRep.finrank_tensor_hom_self_alternatingGroupFour _ (finrank_alternatingGroupFourStandard ℂ)

end TauCeti
