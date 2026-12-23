/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.HomGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.Modification

/-!
# Band-preserving transformations on slice sites

A band-preserving transformation restricts to every slice of the site, where it preserves the
restricted bandings. The modifications between two such restrictions are those between the
restrictions `StrongTrans.over` of the underlying strong transformations.

## Main declarations

* `CategoryTheory.Pseudofunctor.BandedMorphism.over`: the restriction of a band-preserving
  transformation to a slice site.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Lemma 31.3 and Remark 31.5
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}

/-- A band-preserving transformation restricted to a slice site. The underlying strong
transformation is `StrongTrans.over`. -/
abbrev over (X : HomCategory bF bG) (U : C) : HomCategory (bF.over U) (bG.over U) :=
  ⟨StrongTrans.over X.obj U, inferInstance⟩

end CategoryTheory.Pseudofunctor.BandedMorphism
