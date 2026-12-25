/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

import Mathlib.CategoryTheory.LiftingProperties.Over
import TauCeti.CategoryTheory.LiftingProperties.Products
import TauCeti.CategoryTheory.MorphismProperty.Factorization
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
import TauCeti.CategoryTheory.MorphismProperty.Retract

/-!
# Weak factorization systems

For a class of morphisms `T`, if every morphism factors as a morphism in `T.rlp.llp` followed by
one in `T.rlp`, then these two classes form a weak factorization system
(`CategoryTheory.MorphismProperty.isWeakFactorizationSystem_llp_rlp`).

Suppose that factorizations of all morphisms as a morphism in `L` followed by one in `R` are chosen,
and that the morphisms in `L` have the left lifting property against those in `R`. If `L` is stable
under retracts, then it consists of the retracts of the left parts of the chosen factorizations
(`FactorizationData.retracts_ofHoms_i`, in the namespace `CategoryTheory.MorphismProperty`), and if
`R` is stable under retracts, then it consists of the retracts of the right parts
(`FactorizationData.retracts_ofHoms_p`).

Hence a weak factorization system `(L, R)` is determined by any choice of factorizations
(`FactorizationData.retracts_ofHoms_i_of_wfs` and `FactorizationData.retracts_ofHoms_p_of_wfs`).
For a functorial factorization `h`, these apply to `h.factorizationData`. In particular, a
functorial factorization realizes at most one weak factorization system
(`IsWeakFactorizationSystem.eq_and_eq_of_hasFactorization_inf`).

A weak factorization system `(L, R)` on `C` induces weak factorization systems

* `(R.op, L.op)` on the opposite category `Cᵒᵖ` (`IsWeakFactorizationSystem.op`);
* `(L.over, R.over)` on `Over X` and `(L.under, R.under)` on `Under X`, whose classes are created by
  the forgetful functors (`IsWeakFactorizationSystem.over` and `IsWeakFactorizationSystem.under`).

Weak factorization systems on two categories, or on a family of categories, induce one on the
product category, whose classes are defined componentwise (`IsWeakFactorizationSystem.prod` and
`IsWeakFactorizationSystem.pi`).

## References

* R. Garner, M. Kędziorek, E. Riehl, *Lifting accessible model structures*, J. Topol. 13 (2020),
  59-76, Definition 2.1.
-/

public section

universe w v v' u u'

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- If every morphism factors as a morphism in `T.rlp.llp` followed by one in `T.rlp`, then these
two classes form a weak factorization system. -/
lemma isWeakFactorizationSystem_llp_rlp (T : MorphismProperty C)
    [HasFactorization T.rlp.llp T.rlp] : IsWeakFactorizationSystem T.rlp.llp T.rlp :=
  { rlp := rlp_llp_rlp T, llp := rfl }

namespace FactorizationData

variable {L R : MorphismProperty C}

/-- If `L` is stable under retracts and its morphisms have the left lifting property against `R`,
then `L` consists of the retracts of the left parts of any chosen factorizations of all morphisms
as a morphism in `L` followed by one in `R`. -/
lemma retracts_ofHoms_i [L.IsStableUnderRetracts] (h : FactorizationData L R) (hLR : L ≤ R.llp) :
    (ofHoms fun f : CategoryTheory.Arrow C ↦ (h f.hom).i).retracts = L := by
  refine le_antisymm (retracts_le_iff.2 ((ofHoms_le_iff _ _).2 fun f ↦ (h f.hom).hi))
    fun X Y f hf ↦ ?_
  have := hLR f hf (h f).p (h f).hp
  exact ⟨_, _, _, .ofLeftLiftingProperty (h f).fac, ⟨CategoryTheory.Arrow.mk f⟩⟩

/-- If `R` is stable under retracts and its morphisms have the right lifting property against `L`,
then `R` consists of the retracts of the right parts of any chosen factorizations of all morphisms
as a morphism in `L` followed by one in `R`. -/
lemma retracts_ofHoms_p [R.IsStableUnderRetracts] (h : FactorizationData L R) (hRL : R ≤ L.rlp) :
    (ofHoms fun f : CategoryTheory.Arrow C ↦ (h f.hom).p).retracts = R := by
  refine le_antisymm (retracts_le_iff.2 ((ofHoms_le_iff _ _).2 fun f ↦ (h f.hom).hp))
    fun X Y f hf ↦ ?_
  have := hRL f hf (h f).i (h f).hi
  exact ⟨_, _, _, .ofRightLiftingProperty (h f).fac, ⟨CategoryTheory.Arrow.mk f⟩⟩

end FactorizationData

variable (L R : MorphismProperty C) [IsWeakFactorizationSystem L R]

include R in
/-- The left class of a weak factorization system is stable under retracts. -/
lemma isStableUnderRetracts_left_of_wfs : L.IsStableUnderRetracts := by
  rw [← llp_eq_of_wfs L R]
  infer_instance

/-- The right class of a weak factorization system is stable under retracts. -/
lemma isStableUnderRetracts_right_of_wfs (R L : MorphismProperty C)
    [IsWeakFactorizationSystem L R] : R.IsStableUnderRetracts := by
  rw [← rlp_eq_of_wfs L R]
  infer_instance

section Uniqueness

variable {L R}

/-- The left class of a weak factorization system consists of the retracts of the left parts of any
chosen factorizations. -/
lemma FactorizationData.retracts_ofHoms_i_of_wfs (h : FactorizationData L R) :
    (ofHoms fun f : CategoryTheory.Arrow C ↦ (h f.hom).i).retracts = L := by
  have := isStableUnderRetracts_left_of_wfs L R
  exact h.retracts_ofHoms_i (llp_eq_of_wfs L R).ge

/-- The right class of a weak factorization system consists of the retracts of the right parts of
any chosen factorizations. -/
lemma FactorizationData.retracts_ofHoms_p_of_wfs (h : FactorizationData L R) :
    (ofHoms fun f : CategoryTheory.Arrow C ↦ (h f.hom).p).retracts = R := by
  have := isStableUnderRetracts_right_of_wfs R L
  exact h.retracts_ofHoms_p (rlp_eq_of_wfs L R).ge

namespace IsWeakFactorizationSystem

/-- If every morphism has a factorization which is suitable for both of the weak factorization
systems `(L, R)` and `(L', R')`, then these are equal. In particular, a functorial factorization
realizes at most one weak factorization system. -/
theorem eq_and_eq_of_hasFactorization_inf {L' R' : MorphismProperty C}
    [IsWeakFactorizationSystem L' R'] [HasFactorization (L ⊓ L') (R ⊓ R')] :
    L = L' ∧ R = R' := by
  let h : FactorizationData (L ⊓ L') (R ⊓ R') := factorizationData (L ⊓ L') (R ⊓ R')
  let h₁ : FactorizationData L R := fun f ↦
    { Z := (h f).Z, i := (h f).i, p := (h f).p, hi := (h f).hi.1, hp := (h f).hp.1 }
  let h₂ : FactorizationData L' R' := fun f ↦
    { Z := (h f).Z, i := (h f).i, p := (h f).p, hi := (h f).hi.2, hp := (h f).hp.2 }
  exact ⟨h₁.retracts_ofHoms_i_of_wfs.symm.trans h₂.retracts_ofHoms_i_of_wfs,
    h₁.retracts_ofHoms_p_of_wfs.symm.trans h₂.retracts_ofHoms_p_of_wfs⟩

end IsWeakFactorizationSystem

end Uniqueness

namespace IsWeakFactorizationSystem

/-- A weak factorization system `(L, R)` on `C` induces the weak factorization system
`(R.op, L.op)` on `Cᵒᵖ`. -/
instance op : IsWeakFactorizationSystem R.op L.op where
  rlp := by rw [rlp_op, llp_eq_of_wfs L R]
  llp := by rw [llp_op, rlp_eq_of_wfs L R]

/-- A weak factorization system on `C` induces one on `Over X`, whose classes are created by the
forgetful functor. -/
instance over (X : C) : IsWeakFactorizationSystem (L.over (X := X)) R.over := by
  have := isStableUnderRetracts_left_of_wfs L R
  have := isStableUnderRetracts_right_of_wfs R L
  exact mk' _ _ fun i p hi hp ↦
    have := hasLiftingProperty_of_wfs i.left p.left hi hp
    HasLiftingProperty.over i p

/-- A weak factorization system on `C` induces one on `Under X`, whose classes are created by the
forgetful functor. -/
instance under (X : C) : IsWeakFactorizationSystem (L.under (X := X)) R.under := by
  have := isStableUnderRetracts_left_of_wfs L R
  have := isStableUnderRetracts_right_of_wfs R L
  exact mk' _ _ fun i p hi hp ↦
    have := hasLiftingProperty_of_wfs i.right p.right hi hp
    HasLiftingProperty.under i p

/-- Weak factorization systems on `C` and `D` induce one on `C × D`. -/
instance prod {D : Type u'} [Category.{v'} D] (L' R' : MorphismProperty D)
    [IsWeakFactorizationSystem L' R'] : IsWeakFactorizationSystem (L.prod L') (R.prod R') := by
  have := isStableUnderRetracts_left_of_wfs L R
  have := isStableUnderRetracts_right_of_wfs R L
  have := isStableUnderRetracts_left_of_wfs L' R'
  have := isStableUnderRetracts_right_of_wfs R' L'
  exact mk' _ _ fun i p hi hp ↦
    have := hasLiftingProperty_of_wfs i.1 p.1 hi.1 hp.1
    have := hasLiftingProperty_of_wfs i.2 p.2 hi.2 hp.2
    HasLiftingProperty.prod i p

/-- Weak factorization systems on the categories of a family induce one on their product. -/
instance pi {J : Type w} {D : J → Type u'} [∀ j, Category.{v'} (D j)]
    (L R : ∀ j, MorphismProperty (D j)) [∀ j, IsWeakFactorizationSystem (L j) (R j)] :
    IsWeakFactorizationSystem (MorphismProperty.pi L) (MorphismProperty.pi R) := by
  have (j : J) := isStableUnderRetracts_left_of_wfs (L j) (R j)
  have (j : J) := isStableUnderRetracts_right_of_wfs (R j) (L j)
  exact mk' _ _ fun i p hi hp ↦
    have (j : J) := hasLiftingProperty_of_wfs (i j) (p j) (hi j) (hp j)
    HasLiftingProperty.pi i p

end IsWeakFactorizationSystem

end CategoryTheory.MorphismProperty
