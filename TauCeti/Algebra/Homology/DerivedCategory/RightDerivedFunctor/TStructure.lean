/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic

/-!
# The unbounded right derived functor is left t-exact

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough
injectives and K-injective replacements of unbounded complexes. The unbounded right derived
functor `F.rightDerivedFunctor` sends complexes in `D^{≥n}(C)` to complexes in `D^{≥n}(D)`
(`CategoryTheory.Functor.isGE_rightDerivedFunctor_obj`): a complex whose cohomology vanishes
below degree `n` is quasi-isomorphic to a complex of injective objects vanishing below degree
`n` (Mathlib's `CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective`), which is
K-injective, so the right derived functor is computed by applying `F` termwise to it.
In particular `H⁰ ∘ RF` vanishes on `D^{≥1}(C)`
(`CategoryTheory.Functor.isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE`).

## References

* [Stacks Project, Lemma 13.31.7 (Tag 070K)](https://stacks.math.columbia.edu/tag/070K): a right
  derived functor computed by K-injective complexes takes the value `F(I)` on a K-injective `I`.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Functor Limits

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- **The unbounded right derived functor is left t-exact.** It sends a complex whose
cohomology vanishes in degrees below `n` to a complex whose cohomology vanishes in degrees
below `n`. -/
instance isGE_rightDerivedFunctor_obj (X : DerivedCategory C) (n : ℤ) [X.IsGE n] :
    (F.rightDerivedFunctor.obj X).IsGE n := by
  obtain ⟨K, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE n
  obtain ⟨L, i, _, _, _⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K n
  have : L.IsKInjective := CochainComplex.isKInjective_of_injective L n
  have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex _).obj L) n :=
    (CochainComplex.isStrictlyGE_iff ((F.mapHomologicalComplex _).obj L) n).2 fun j hj ↦
      F.map_isZero (L.isZero_of_isStrictlyGE n j hj)
  exact TStructure.t.isGE_of_iso
    (F.rightDerivedFunctor.mapIso (e ≪≫ asIso (Q.map i)) ≪≫ F.rightDerivedFunctorObjIso L).symm n

/-- The functor `H⁰ ∘ RF` vanishes on complexes in `D^{≥1}`, as `RF` is left t-exact. -/
lemma isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE (Y : DerivedCategory C)
    (hY : TStructure.t.IsGE Y 1) :
    IsZero ((F.rightDerivedFunctor ⋙ homologyFunctor D 0).obj Y) := by
  have : Y.IsGE 1 := hY
  exact (F.rightDerivedFunctor.obj Y).isZero_of_isGE 1 0 (by lia)

end CategoryTheory.Functor
