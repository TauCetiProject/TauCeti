/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Homology.Ext.LerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Devissage

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.FunctorCategory

/-!
# The Leray–Hirsch theorem for functors

Let `φ : C ⥤ A` be a functor and `θᵢ ∈ Ext^{dᵢ}(φ ⋙ L, F)` a family of classes with finitely
many summands `(i, m)` in each total degree `n = m + dᵢ`, for functors `L : A ⥤ AddCommGrpCat`
and `F : C ⥤ AddCommGrpCat`, where `C ⥤ AddCommGrpCat` has enough injectives. For
restriction `φ* = (whiskeringLeft C A AddCommGrpCat).obj φ`, the Leray–Hirsch map at
`S : A ⥤ AddCommGrpCat` is `⨁ᵢ H*(S, L) ⟶ H*(φ ⋙ S, F)`, `(wᵢ) ↦ ∑ᵢ φ*(wᵢ) · θᵢ`.

## Main results

* `CategoryTheory.Abelian.TotalExt.isLerayHirschBasis_whiskeringLeft_of_free_uliftCoyoneda`: if
  the `θᵢ` form a Leray–Hirsch basis for `φ*` at the free abelian functor `ℤ[h_a]` on the
  corepresentable functor of every object `a` of `A`, they form one at every functor
  `S : A ⥤ AddCommGrpCat`.

The proof applies the dévissage `CategoryTheory.Abelian.bijective_of_coproduct_free_uliftCoyoneda`
to the degree-`n` parts of the Leray–Hirsch map; Leray–Hirsch bases at the `ℤ[h_a]` pass to their
coproducts by `CategoryTheory.Abelian.TotalExt.isLerayHirschBasis_of_isColimit`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 4D.1 (the
  Leray–Hirsch theorem).
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/LerayHirsch.lean` (declaration `New.Variety.isLerayHirschBasis_of_reprBy`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statement is adapted from this declaration.
-/

public section

open CategoryTheory Limits Opposite DirectSum Function TauCeti

universe t t' w v u v' u'

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]
  [HasExt.{t} (A ⥤ AddCommGrpCat.{max u' v' w})] [HasExt.{t'} (C ⥤ AddCommGrpCat.{max u' v' w})]
  [EnoughInjectives (C ⥤ AddCommGrpCat.{max u' v' w})]
  {L : A ⥤ AddCommGrpCat.{max u' v' w}} {F : C ⥤ AddCommGrpCat.{max u' v' w}} {I : Type*}
  {d : I → ℕ} [∀ n, Finite (LerayHirschIndex d n)]

/-- **The Leray–Hirsch theorem for functors.** Let `φ : C ⥤ A` be a functor and
`θᵢ ∈ Ext^{dᵢ}(φ ⋙ L, F)` classes with finitely many summands `(i, m)` in each total degree
`n = m + dᵢ`, where `C ⥤ AddCommGrpCat` has enough injectives. If the `θᵢ` form a
Leray–Hirsch basis for restriction along `φ` at the free abelian functor `ℤ[h_a]` of every object
`a` of `A`, that is, if `(wᵢ) ↦ ∑ᵢ φ*(wᵢ) · θᵢ` is a bijection
`⨁ᵢ H*(ℤ[h_a], L) ≃ H*(φ ⋙ ℤ[h_a], F)`, then they form a Leray–Hirsch basis at every functor
`S : A ⥤ AddCommGrpCat`. -/
theorem isLerayHirschBasis_whiskeringLeft_of_free_uliftCoyoneda (φ : C ⥤ A)
    (θ : ∀ i, Ext.{t'} (φ ⋙ L) F (d i))
    (h : ∀ a : A, IsLerayHirschBasis ((Functor.whiskeringLeft C A AddCommGrpCat).obj φ)
      (fun i ↦ of _ (d i) (θ i)) (uliftCoyoneda.{max u' w}.obj (op a) ⋙ AddCommGrpCat.free))
    (S : A ⥤ AddCommGrpCat.{max u' v' w}) :
    IsLerayHirschBasis ((Functor.whiskeringLeft C A AddCommGrpCat).obj φ)
      (fun i ↦ of _ (d i) (θ i)) S := by
  classical
  let Φ := (Functor.whiskeringLeft C A AddCommGrpCat.{max u' v' w}).obj φ
  rw [isLerayHirschBasis_iff_forall_bijective_lerayHirschDeg]
  refine bijective_of_coproduct_free_uliftCoyoneda (f := fun X n ↦ lerayHirschDeg Φ θ X n)
    (fun hS ↦ bijectiveUpTo_lerayHirschDeg_X₃_of_shortExact Φ θ hS) (fun ι c ↦ ?_) S
  exact (isLerayHirschBasis_iff_forall_bijective_lerayHirschDeg Φ θ _).1
    (isLerayHirschBasis_of_isColimit Φ θ (coproductIsCoproduct _) fun j ↦ h (c j))

end CategoryTheory.Abelian.TotalExt
