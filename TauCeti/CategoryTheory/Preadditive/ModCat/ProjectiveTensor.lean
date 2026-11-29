/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Preadditive.Transfer
import TauCeti.CategoryTheory.Functor.EpiMono
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Restriction

/-!
# Tensoring with projective modules over preadditive categories

Let `C` be a preadditive category that is essentially small in the universe `w` of the module
values, `EssentiallySmall.{w} C`; this is the condition under which the coend tensor product on
`ModCat.{w}` is defined. Tensoring with a projective module then preserves monomorphisms in the
other variable. Applied degreewise to a projective resolution, this keeps the first map of a short
exact sequence of modules injective after tensoring.

Tensoring with a representable computes evaluation (`TauCeti.ModCat.yonedaTensorIso` and
`TauCeti.ModCat.tensorYonedaIso`), which preserves monomorphisms. The tensor product is a left
adjoint in each variable (`TauCeti.ModCat.tensorHomRightAdjunction` and
`TauCeti.ModCat.tensorHomLeftAdjunction`), so it preserves coproducts. Since coproducts of
monomorphisms of abelian groups are monomorphisms, this passes to the coproduct of the
representables, a separator of the modules over a small category. A projective module is a
retract of a coproduct of copies of this separator
(`CategoryTheory.Functor.preservesMonomorphisms_obj_of_projective`). For an essentially small
category, restriction to a small model preserves the tensor product
(`TauCeti.ModCat.tensorRestrictIso`, which rests on
`CategoryTheory.Limits.Cowedge.isColimitOfWhiskerEquivalence`), so the argument applies in the
full module-value universe.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161,
  Proposition 10.1 and Corollary 10.2.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.ModCat

section Small

variable {S : Type v} [SmallCategory S] [Preadditive S]

/-- Tensoring with a projective right module over a small preadditive category preserves
monomorphisms of left modules. -/
private theorem preservesMonomorphisms_tensor_obj_of_projective_small (G : ModCat.{v} Sᵒᵖ)
    [Projective G] :
    (tensor.obj G).PreservesMonomorphisms := by
  have (X : Sᵒᵖ) : (tensor.obj ((yoneda Sᵒᵖ).obj X)).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (yonedaTensorIso X.unop).symm
  have : (tensor.obj (∐ (yoneda Sᵒᵖ).obj)).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_obj_sigma tensor _
  exact Functor.preservesMonomorphisms_obj_of_projective tensor
    isSeparating_yoneda.isSeparator_coproduct G

/-- Tensoring with a projective left module over a small preadditive category preserves
monomorphisms of right modules. -/
private theorem preservesMonomorphisms_tensor_flip_obj_of_projective_small (F : ModCat.{v} S)
    [Projective F] :
    (tensor.flip.obj F).PreservesMonomorphisms := by
  have {ι : Type v} (M : ι → ModCat.{v} S) (G : ModCat.{v} Sᵒᵖ) :
      PreservesColimit (Discrete.functor M) (tensor.flip.flip.obj G) :=
    inferInstanceAs (PreservesColimit _ (tensor.obj G))
  have (X : S) : (tensor.flip.obj ((yoneda S).obj X)).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (tensorYonedaIso X).symm
  have : (tensor.flip.obj (∐ (yoneda S).obj)).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_obj_sigma tensor.flip _
  exact Functor.preservesMonomorphisms_obj_of_projective tensor.flip
    isSeparating_yoneda.isSeparator_coproduct F

end Small

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Tensoring with a projective right module preserves monomorphisms of left modules, over a
preadditive category that is essentially small in the universe `w` of the module values. -/
instance preservesMonomorphisms_tensor_obj_of_projective (G : ModCat.{w} Cᵒᵖ) [Projective G] :
    (tensor.obj G).PreservesMonomorphisms := by
  let e := (equivSmallModel.{w} C).symm
  let : Preadditive (SmallModel.{w} C) := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  have : e.functor.Additive := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  let G' := (restrictRight e).functor.obj G
  have : Projective G' := ((restrictRight e).map_projective_iff G).2 inferInstance
  have := preservesMonomorphisms_tensor_obj_of_projective_small G'
  exact Functor.PreservesMonomorphisms.of_iso (F := (restrictLeft e).functor ⋙ tensor.obj G')
    ((tensorRestrictIso e).app G)

/-- Tensoring with a projective left module preserves monomorphisms of right modules, over a
preadditive category that is essentially small in the universe `w` of the module values. -/
instance preservesMonomorphisms_tensor_flip_obj_of_projective (F : ModCat.{w} C) [Projective F] :
    (tensor.flip.obj F).PreservesMonomorphisms := by
  let e := (equivSmallModel.{w} C).symm
  let : Preadditive (SmallModel.{w} C) := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  have : e.functor.Additive := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  let F' := (restrictLeft e).functor.obj F
  have : Projective F' := ((restrictLeft e).map_projective_iff F).2 inferInstance
  have := preservesMonomorphisms_tensor_flip_obj_of_projective_small F'
  exact Functor.PreservesMonomorphisms.of_iso (F := (restrictRight e).functor ⋙ tensor.flip.obj F')
    (((flipFunctor _ _ _).mapIso (tensorRestrictIso e)).app F)

end TauCeti.ModCat
