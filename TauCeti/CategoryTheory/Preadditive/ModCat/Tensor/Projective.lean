/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import TauCeti.CategoryTheory.Functor.EpiMono
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Restriction

/-!
# Tensoring with projective modules over preadditive categories

Let `C` be a preadditive category that is essentially small in the universe `w` of the module
values, `EssentiallySmall.{w} C`; this is the condition under which the coend tensor product on
`ModCat.{w}` is defined. Tensoring with a projective module then preserves monomorphisms in the
other variable and, since it also preserves cokernels, preserves homology.

Tensoring with a representable computes evaluation (`TauCeti.ModCat.yonedaTensorIso` and
`TauCeti.ModCat.tensorYonedaIso`), which preserves monomorphisms. The tensor product is a left
adjoint in each variable (`TauCeti.ModCat.tensorHomRightAdjunction` and
`TauCeti.ModCat.tensorHomLeftAdjunction`), so it preserves coproducts. Since coproducts of
monomorphisms of abelian groups are monomorphisms, this passes to the coproduct of the
representables, a separator of the modules over a small category. A projective module is a
retract of a coproduct of copies of this separator
(`CategoryTheory.Functor.preservesMonomorphisms_obj_of_projective`). For an essentially small
category, restriction to a small model preserves the tensor product
(`CategoryTheory.Equivalence.tensorRestrictIso`, which rests on
`CategoryTheory.Limits.Cowedge.isColimitOfWhiskerEquivalence`), so the argument applies in the
full module-value universe.

The same exactness lifts to the scalar-linear tensor product `TauCeti.ModCat.linearTensor R` over
an `R`-linear preadditive category, since forgetting the scalar action recovers `tensor`.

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
      PreservesColimit (Discrete.functor M) (tensor.flip.flip.obj G) := by
    rw [Functor.flip_flip]
    infer_instance
  have (X : S) : (tensor.flip.obj ((yoneda S).obj X)).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (tensorYonedaIso X).symm
  have : (tensor.flip.obj (∐ (yoneda S).obj)).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_obj_sigma tensor.flip _
  exact Functor.preservesMonomorphisms_obj_of_projective tensor.flip
    isSeparating_yoneda.isSeparator_coproduct F

end Small

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

open scoped SmallModel

/-- Tensoring with a projective right module preserves monomorphisms of left modules, over a
preadditive category that is essentially small in the universe `w` of the module values. -/
instance preservesMonomorphisms_tensor_obj_of_projective (G : ModCat.{w} Cᵒᵖ) [Projective G] :
    (tensor.obj G).PreservesMonomorphisms := by
  let e := (equivSmallModel.{w} C).symm
  let E := restrictSmallModel.{w, v, u, w} C
  let G' := e.op.restrictModCat.functor.obj G
  have : Projective G' := (e.op.restrictModCat.map_projective_iff G).2 inferInstance
  have := preservesMonomorphisms_tensor_obj_of_projective_small G'
  exact Functor.PreservesMonomorphisms.of_iso (F := E.functor ⋙ tensor.obj G')
    (e.tensorRestrictIso.app G)

/-- Tensoring with a projective left module preserves monomorphisms of right modules, over a
preadditive category that is essentially small in the universe `w` of the module values. -/
instance preservesMonomorphisms_tensor_flip_obj_of_projective (F : ModCat.{w} C) [Projective F] :
    (tensor.flip.obj F).PreservesMonomorphisms := by
  let e := (equivSmallModel.{w} C).symm
  let E := restrictSmallModel.{w, v, u, w} C
  let F' := E.functor.obj F
  have : Projective F' := (E.map_projective_iff F).2 inferInstance
  have := preservesMonomorphisms_tensor_flip_obj_of_projective_small F'
  exact Functor.PreservesMonomorphisms.of_iso
    (F := e.op.restrictModCat.functor ⋙ tensor.flip.obj F')
    (((flipFunctor _ _ _).mapIso e.tensorRestrictIso).app F)

/-- Tensoring with a projective right module preserves homology of left modules. -/
instance preservesHomology_tensor_obj_of_projective (G : ModCat.{w} Cᵒᵖ) [Projective G] :
    (tensor.obj G).PreservesHomology :=
  (tensor.obj G).preservesHomology_of_preservesMonos_and_cokernels

/-- Tensoring with a projective left module preserves homology of right modules. -/
instance preservesHomology_tensor_flip_obj_of_projective (F : ModCat.{w} C) [Projective F] :
    (tensor.flip.obj F).PreservesHomology :=
  (tensor.flip.obj F).preservesHomology_of_preservesMonos_and_cokernels

/-- Tensoring over an `R`-linear category with a projective right module preserves homology. -/
instance preservesHomology_linearTensor_obj_of_projective {R : Type*} [Ring R] [Linear R C]
    (G : ModCat.{w} Cᵒᵖ) [Projective G] :
    ((linearTensor (C := C) R).obj G).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  refine (ShortComplex.exact_iff_exact_map_forget₂ _).2 ?_
  have he : ((linearTensor (C := C) R).obj G) ⋙
      forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ≅ tensor.obj G :=
    (linearTensorForgetIso R).app G
  exact ShortComplex.exact_of_iso (S.mapNatIso he).symm (hS.map (tensor.obj G))

/-- Tensoring over an `R`-linear category with a projective left module preserves homology. -/
instance preservesHomology_linearTensor_flip_obj_of_projective {R : Type*} [Ring R] [Linear R C]
    (F : ModCat.{w} C) [Projective F] :
    ((linearTensor (C := C) R).flip.obj F).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  refine (ShortComplex.exact_iff_exact_map_forget₂ _).2 ?_
  have he : ((linearTensor (C := C) R).flip.obj F) ⋙
      forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ≅ tensor.flip.obj F :=
    NatIso.ofComponents (fun G ↦ ((linearTensorForgetIso R).app G).app F)
      (fun {G G'} g ↦ by
        have h := NatTrans.congr_app ((linearTensorForgetIso R).hom.naturality g) F
        simpa using h)
  exact ShortComplex.exact_of_iso (S.mapNatIso he).symm (hS.map (tensor.flip.obj F))

end TauCeti.ModCat
