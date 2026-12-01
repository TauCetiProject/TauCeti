/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.DirectSum
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Tensoring on either side preserves `Type`-indexed coproducts of DG `S`-bimodules

The two distributivity isomorphisms for direct sums identify the image of each coproduct
cofan with the direct sum of the balanced tensor products.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti.DGBimoduleCat

universe u v

variable {k : Type v} {S : Type u} [CommRing k] [Ring S] [Algebra k S]
  {𝒮 : ℤ → Submodule k S} [GradedAlgebra 𝒮] {d : S →ₗ[k] S} {hS : IsDGAlgebra 𝒮 d}

variable (P : DGBimoduleCat.{v, u, u, u} hS hS) {J : Type}
  (F : J → DGBimoduleCat.{v, u, u, u} hS hS)

instance : PreservesColimit (Discrete.functor F) (tensorLeft P) := by
  apply preservesColimit_of_preserves_colimit_cocone (directSumCofanIsColimit F)
  refine (Cofan.isColimitMapCoconeEquiv _ _ _).symm ?_
  apply IsColimit.ofIsoColimit (directSumCofanIsColimit fun i ↦ P ⊗ F i)
  refine Cofan.ext (tensorDirectSumRight P F).symm fun i ↦ ?_
  apply hom_ext
  intro z
  rw [comp_apply]
  exact tensorDirectSumRight_inv_ι P F i z

instance : PreservesColimit (Discrete.functor F) (tensorRight P) := by
  apply preservesColimit_of_preserves_colimit_cocone (directSumCofanIsColimit F)
  refine (Cofan.isColimitMapCoconeEquiv _ _ _).symm ?_
  apply IsColimit.ofIsoColimit (directSumCofanIsColimit fun i ↦ F i ⊗ P)
  refine Cofan.ext (tensorDirectSumLeft F P).symm fun i ↦ ?_
  apply hom_ext
  intro z
  rw [comp_apply]
  exact tensorDirectSumLeft_inv_ι F P i z

instance : PreservesColimitsOfShape (Discrete J) (tensorLeft P) :=
  preservesColimitsOfShape_of_discrete _

instance : PreservesColimitsOfShape (Discrete J) (tensorRight P) :=
  preservesColimitsOfShape_of_discrete _

end TauCeti.DGBimoduleCat
