/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.Algebra.Category.Grp.Coproducts

/-!
# The tensor product preserves coproducts

The coend tensor product over a preadditive category preserves coproducts in each variable.
Every pure tensor with a factor in a coproduct of modules lies in the image of the summands,
since coproducts of modules are computed pointwise, so the coproduct comparison is an
epimorphism. It is a monomorphism because the tensor product is additive and coproducts of
abelian groups have jointly injective projections
(`TauCeti.AddCommGrpCat.mono_sigmaComparison`).
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C] {ι : Type w}

private theorem epi_sigmaComparison_tensor_obj (G : ModCat.{w} Cᵒᵖ)
    (F : ι → ModCat.{w} C) : Epi (sigmaComparison (tensor.obj G) F) := by
  constructor
  intro A p q hpq
  apply tensorObj_hom_ext
  intro X x y
  let E := (additiveFunctor _ _).ι ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)
  let b := AddCommGrpCat.ofHom (tmulLinear (G := G) (F := ∐ F) X x).toAddMonoidHom
  have h : b ≫ p = b ≫ q := by
    apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit E F)
    intro i
    have hi := Sigma.ι (fun i ↦ tensorObj G (F i)) i ≫= hpq
    simp only [ι_comp_sigmaComparison_assoc] at hi
    ext t
    -- The cofan leg evaluates the coproduct injection at `X`.
    change p (tmul X x ((Sigma.ι F i).hom.app (op X) t)) =
      q (tmul X x ((Sigma.ι F i).hom.app (op X) t))
    simpa only [AddCommGrpCat.comp_apply, tensor_obj_map_tmul] using
      ConcreteCategory.congr_hom hi (tmul X x t)
  exact ConcreteCategory.congr_hom h y

private theorem epi_sigmaComparison_tensor_flip_obj (F : ModCat.{w} C)
    (G : ι → ModCat.{w} Cᵒᵖ) : Epi (sigmaComparison (tensor.flip.obj F) G) := by
  constructor
  intro A p q hpq
  apply tensorObj_hom_ext
  intro X x y
  let E := (additiveFunctor _ _).ι ⋙ (evaluation Cᵒᵖᵒᵖ AddCommGrpCat.{w}).obj (op (op X))
  let b := AddCommGrpCat.ofHom ((tmulLinear (G := ∐ G) (F := F) X).flip y).toAddMonoidHom
  have h : b ≫ p = b ≫ q := by
    apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit E G)
    intro i
    have hi := Sigma.ι (fun i ↦ (tensor.flip.obj F).obj (G i)) i ≫= hpq
    simp only [ι_comp_sigmaComparison_assoc] at hi
    ext t
    -- The cofan leg evaluates the coproduct injection at `op X`.
    change p (tmul X ((Sigma.ι G i).hom.app (op (op X)) t) y) =
      q (tmul X ((Sigma.ι G i).hom.app (op (op X)) t) y)
    have hi' : (tensor.map (Sigma.ι G i)).app F ≫ p =
        (tensor.map (Sigma.ι G i)).app F ≫ q := hi
    simpa only [AddCommGrpCat.comp_apply, tensor_map_app_tmul] using
      ConcreteCategory.congr_hom hi' (tmul X t y)
  exact ConcreteCategory.congr_hom h x

/-- Tensoring with a right module preserves coproducts of left modules. -/
instance preservesColimit_tensor_obj (G : ModCat.{w} Cᵒᵖ) (F : ι → ModCat.{w} C) :
    PreservesColimit (Discrete.functor F) (tensor.obj G) :=
  have := epi_sigmaComparison_tensor_obj G F
  have : IsIso (sigmaComparison (tensor.obj G) F) := isIso_of_mono_of_epi _
  PreservesCoproduct.of_iso_comparison _ _

/-- Tensoring with a left module preserves coproducts of right modules. -/
instance preservesColimit_tensor_flip_obj (F : ModCat.{w} C) (G : ι → ModCat.{w} Cᵒᵖ) :
    PreservesColimit (Discrete.functor G) (tensor.flip.obj F) :=
  have := epi_sigmaComparison_tensor_flip_obj F G
  have : IsIso (sigmaComparison (tensor.flip.obj F) G) := isIso_of_mono_of_epi _
  PreservesCoproduct.of_iso_comparison _ _

end TauCeti.ModCat
