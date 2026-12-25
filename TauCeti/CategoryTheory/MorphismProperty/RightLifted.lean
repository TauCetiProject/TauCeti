/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Right-lifted morphism classes along right adjoints

The right-lifted pair associated to a morphism class `R` and a functor `U` has left class
`(R.inverseImage U).llp` and right class `R.inverseImage U`. When `R` is the right class of a
weak factorization system and `U` is a right adjoint, adjunction transposition shows that these
two classes satisfy the right-lifting identity of a weak factorization system. Once that exact
pair has factorizations, it is therefore a weak factorization system.
-/

public section

namespace CategoryTheory.MorphismProperty

open CategoryTheory

universe v v' u u'

variable {C : Type u} [Category.{v} C] {K : Type u'} [Category.{v'} K]

/-- The right class obtained by lifting `R` along `U`. This is definitionally the inverse image
of `R` under `U`. -/
abbrev rightLifted (R : MorphismProperty C) (U : K ⥤ C) : MorphismProperty K :=
  R.inverseImage U

/-- The right-lifted pair along `U`, with `(R.inverseImage U).llp` on the left and
`R.inverseImage U` on the right. -/
abbrev rightLiftedPair (R : MorphismProperty C) (U : K ⥤ C) :
    MorphismProperty K × MorphismProperty K :=
  ((rightLifted R U).llp, rightLifted R U)

/-- Membership in the right-lifted right class is membership after mapping by `U`. -/
lemma mem_rightLifted_iff (R : MorphismProperty C) (U : K ⥤ C) {X Y : K} (f : X ⟶ Y) :
    rightLifted R U f ↔ R (U.map f) :=
  Iff.rfl

/-- The first projection of the right-lifted pair is the left lifting class of its right class. -/
@[simp]
lemma rightLiftedPair_fst (R : MorphismProperty C) (U : K ⥤ C) :
    (rightLiftedPair R U).1 = (R.inverseImage U).llp :=
  rfl

/-- The second projection of the right-lifted pair is the inverse image of `R` under `U`. -/
@[simp]
lemma rightLiftedPair_snd (R : MorphismProperty C) (U : K ⥤ C) :
    (rightLiftedPair R U).2 = R.inverseImage U :=
  rfl

/-- For `V ⊣ U`, the inverse image under `U` of the right class of a weak factorization system
is unchanged by taking its left and then right lifting classes. -/
lemma rightLifted_llp_rlp_of_adjunction (L R : MorphismProperty C)
    [IsWeakFactorizationSystem L R] {V : C ⥤ K} {U : K ⥤ C} (adj : V ⊣ U) :
    (R.inverseImage U).llp.rlp = R.inverseImage U := by
  -- Replace `R` by `L.rlp`, then transpose this right lifting class through the adjunction.
  rw [← rlp_eq_of_wfs L R, ← adj.rlp_strictMap L]
  -- A right lifting class is unchanged by taking its left and then right lifting classes.
  exact rlp_llp_rlp _

/-- Along a right adjoint `U`, the inverse image of the right class of a weak factorization
system is unchanged by taking its left and then right lifting classes. -/
lemma rightLifted_llp_rlp (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]
    (U : K ⥤ C) [U.IsRightAdjoint] :
    (R.inverseImage U).llp.rlp = R.inverseImage U :=
  rightLifted_llp_rlp_of_adjunction L R (Adjunction.ofIsRightAdjoint U)

/-- The right-lifted pair is a weak factorization system whenever that exact pair has
factorizations. -/
lemma isWeakFactorizationSystem_rightLifted (L R : MorphismProperty C)
    [IsWeakFactorizationSystem L R] (U : K ⥤ C) [U.IsRightAdjoint]
    [HasFactorization (R.inverseImage U).llp (R.inverseImage U)] :
    IsWeakFactorizationSystem (R.inverseImage U).llp (R.inverseImage U) where
  -- The first class identity is precisely the adjunction-transposition result above.
  rlp := rightLifted_llp_rlp L R U
  -- The second holds by construction of the left class as the llp of the right class.
  llp := rfl

end CategoryTheory.MorphismProperty
