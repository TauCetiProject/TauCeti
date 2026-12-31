/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RegularBimoduleRepresentations.Equivalence
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RegularBimoduleRepresentations.Monoidal
public import TauCeti.RepresentationTheory.Cyclic.Two

/-!
# Applications of the regular graded-bimodule equivalence

This file records the DSPS algebra-model comparison and the nonsplit cyclic-two augmentation in
characteristic two.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj
open CategoryTheory.GradedObject

universe u

namespace TauCeti.VecTwisted.RegularBimoduleRepresentations

variable (k G : Type u) [Field k] [Group G] [Finite G] [DecidableEq G]

section DSPSAlgebraModelConsumer

variable {k G}
variable {D : Type u} [Category.{u} D]

/-- Applying the regular graded-bimodule computation to a supplied DSPS algebra-model
equivalence identifies the represented balanced product with `FDRep k G`. The algebra-model
equivalence is an input because its designated universal functor belongs to the particular
module-category presentation, not to the intrinsic regular-bimodule computation. -/
def dspsAlgebraModelEquivalence
    (algebraModel : D ≌ Bimod (regularAlgebra k G) (regularAlgebra k G)) :
    D ≌ FDRep k G :=
  algebraModel.trans (regularBimoduleEquivalence k G)

/-- A supplied representing comparison from the designated DSPS universal functor to the
algebra-model functor transports to the neutral-component representation functor. -/
def dspsAlgebraModelComparison
    (algebraModel : D ≌ Bimod (regularAlgebra k G) (regularAlgebra k G))
    (designatedUniversal : D ⥤
      Bimod (regularAlgebra k G) (regularAlgebra k G))
    (representingComparison : designatedUniversal ≅ algebraModel.functor) :
    designatedUniversal ⋙ bimoduleToRepresentation ≅
      (dspsAlgebraModelEquivalence algebraModel).functor :=
  Functor.isoWhiskerRight representingComparison bimoduleToRepresentation

end DSPSAlgebraModelConsumer

section CyclicTwoConsumer

variable (k : Type) [Field k] [CharP k 2]

/-- The cyclic group of order two used by the modular-characteristic consumer. -/
abbrev CyclicTwo := Multiplicative (ZMod 2)

/-- The left regular representation of `C₂` as a finite-dimensional representation. -/
@[expose] def cyclicTwoRegularFDRep : FDRep k CyclicTwo :=
  FDRep.of (Representation.ofMulAction k CyclicTwo CyclicTwo)

/-- The trivial one-dimensional representation of `C₂`. -/
@[expose] def cyclicTwoTrivialFDRep : FDRep k CyclicTwo :=
  FDRep.of (Representation.trivial k CyclicTwo k)

/-- The equivariant augmentation of the regular representation of `C₂`. -/
@[expose] def cyclicTwoFDAugmentation :
    cyclicTwoRegularFDRep k ⟶ cyclicTwoTrivialFDRep k :=
  FDRep.forget₂HomLinearEquiv _ _ <|
    permutationAugmentation k CyclicTwo CyclicTwo

omit [CharP k 2] in
/-- The finite-dimensional augmentation is the coefficient sum. -/
@[simp]
lemma cyclicTwoFDAugmentation_apply (x : MonoidAlgebra k CyclicTwo) :
    (cyclicTwoFDAugmentation k).hom.hom.hom x =
      (MonoidAlgebra.basis CyclicTwo k).sumCoords x :=
  by
    change (permutationAugmentation k CyclicTwo CyclicTwo).hom x = _
    exact permutationAugmentation_apply k CyclicTwo CyclicTwo x

/-- In characteristic two, the finite-dimensional augmentation has no equivariant section. -/
theorem cyclicTwoFDAugmentation_no_section :
    ¬ ∃ s : cyclicTwoTrivialFDRep k ⟶ cyclicTwoRegularFDRep k,
      s ≫ cyclicTwoFDAugmentation k = 𝟙 _ := by
  rintro ⟨s, hs⟩
  apply cyclicTwoPermutationAugmentation_no_section (k := k)
  refine ⟨(FDRep.forget₂HomLinearEquiv _ _).symm s, ?_⟩
  have hs' := congrArg
    (fun q ↦ (forget₂ (FDRep k CyclicTwo) (Rep k CyclicTwo)).map q) hs
  rw [Functor.map_comp] at hs'
  rw [(forget₂ (FDRep k CyclicTwo) (Rep k CyclicTwo)).map_id] at hs'
  let a : (forget₂ (FDRep k CyclicTwo) (Rep k CyclicTwo)).obj
        (cyclicTwoRegularFDRep k) ⟶
      (forget₂ (FDRep k CyclicTwo) (Rep k CyclicTwo)).obj
        (cyclicTwoTrivialFDRep k) :=
    permutationAugmentation k CyclicTwo CyclicTwo
  change (forget₂ (FDRep k CyclicTwo) (Rep k CyclicTwo)).map s ≫
      (forget₂ (FDRep k CyclicTwo) (Rep k CyclicTwo)).map
        (FDRep.forget₂HomLinearEquiv _ _ a) = 𝟙 _ at hs'
  rw [FDRep.forget₂_map_forget₂HomLinearEquiv] at hs'
  change (forget₂ (FDRep k CyclicTwo) (Rep k CyclicTwo)).map s ≫ a =
    𝟙 ((forget₂ (FDRep k CyclicTwo) (Rep k CyclicTwo)).obj
      (cyclicTwoTrivialFDRep k))
  exact hs'

omit [CharP k 2] in
/-- Reconstructing the cyclic-two augmentation copies the coefficient sum into every homogeneous
degree of the regular graded bimodule. -/
@[simp]
lemma cyclicTwoBimoduleAugmentation_apply (g : Additive CyclicTwo)
    (x : MonoidAlgebra k CyclicTwo) :
    (((representationBimoduleMap (cyclicTwoFDAugmentation k)).hom.hom g).hom x) =
      (MonoidAlgebra.basis CyclicTwo k).sumCoords x :=
  by
    change (cyclicTwoFDAugmentation k).hom.hom.hom x = _
    exact cyclicTwoFDAugmentation_apply k x

omit [CharP k 2] in
/-- In the cyclic-two regular consumer, the quotient tensor comparison uses the actual diagonal
action on a homogeneous representative. -/
@[simp]
lemma cyclicTwoTensorComparison_homogeneous (g h n : Additive CyclicTwo)
    (hgh : g + h = n) (x y : MonoidAlgebra k CyclicTwo) :
    ((representationTensorMap (cyclicTwoRegularFDRep k) (cyclicTwoRegularFDRep k)).hom n).hom
        (tmul (representationObject (cyclicTwoRegularFDRep k))
          (representationObject (cyclicTwoRegularFDRep k)) hgh x y) =
      x ⊗ₜ[k] (cyclicTwoRegularFDRep k).ρ g.toMul y :=
  representationTensorMap_hom_tmul _ _ _ _ _ _ _ _

end CyclicTwoConsumer

end TauCeti.VecTwisted.RegularBimoduleRepresentations
