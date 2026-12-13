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
# Tensoring on either side preserves universe-bounded coproducts of DG bimodules

The two distributivity isomorphisms for direct sums identify the image of each coproduct
cofan with the direct sum of the balanced tensor products.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti.DGBimoduleCat

universe uR uA uB uC uI uM uN

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing R] [Ring A] [Ring B] [Ring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}
  {J : Type uI}

section

variable (P : DGBimoduleCat.{uR, uA, uB, uM} hA hB)
  (F : J → DGBimoduleCat.{uR, uB, uC, max uI uN} hB hC)

instance : PreservesColimit (Discrete.functor F) ((tensorFunctor (hC := hC)).obj P) := by
  apply preservesColimit_of_preserves_colimit_cocone (directSumCofanIsColimit F)
  refine (Cofan.isColimitMapCoconeEquiv _ _ _).symm ?_
  apply IsColimit.ofIsoColimit (directSumCofanIsColimit.{uR, uA, uC, max uM uN, uI}
    fun i ↦ tensorObj P (F i))
  refine Cofan.ext (tensorDirectSumRight P F).symm fun i ↦ ?_
  apply hom_ext
  intro z
  rw [comp_apply]
  exact tensorDirectSumRight_inv_ι P F i z

instance preservesColimitsOfShape_tensorRight :
    PreservesColimitsOfShape (Discrete J) ((tensorFunctor (hC := hC)).obj P :
    DGBimoduleCat.{uR, uB, uC, max uI uN} hB hC ⥤ _) :=
  preservesColimitsOfShape_of_discrete _

-- Fix the extra universe to zero when the index and carrier universes coincide.
instance : PreservesColimitsOfShape (Discrete J) ((tensorFunctor (hC := hC)).obj P :
    DGBimoduleCat.{uR, uB, uC, uI} hB hC ⥤ _) :=
  preservesColimitsOfShape_tensorRight.{uR, uA, uB, uC, uI, uM, 0} P

end

section

variable (P : DGBimoduleCat.{uR, uB, uC, uN} hB hC)
  (F : J → DGBimoduleCat.{uR, uA, uB, max uI uM} hA hB)

instance : PreservesColimit (Discrete.functor F) ((tensorFunctor (hA := hA)).flip.obj P) := by
  apply preservesColimit_of_preserves_colimit_cocone (directSumCofanIsColimit F)
  refine (Cofan.isColimitMapCoconeEquiv _ _ _).symm ?_
  apply IsColimit.ofIsoColimit (directSumCofanIsColimit.{uR, uA, uC, max uM uN, uI}
    fun i ↦ tensorObj (F i) P)
  refine Cofan.ext (tensorDirectSumLeft F P).symm fun i ↦ ?_
  apply hom_ext
  intro z
  rw [comp_apply]
  exact tensorDirectSumLeft_inv_ι F P i z

instance preservesColimitsOfShape_tensorLeft :
    PreservesColimitsOfShape (Discrete J) ((tensorFunctor (hA := hA)).flip.obj P :
    DGBimoduleCat.{uR, uA, uB, max uI uM} hA hB ⥤ _) :=
  preservesColimitsOfShape_of_discrete _

-- Fix the extra universe to zero when the index and carrier universes coincide.
instance : PreservesColimitsOfShape (Discrete J) ((tensorFunctor (hA := hA)).flip.obj P :
    DGBimoduleCat.{uR, uA, uB, uI} hA hB ⥤ _) :=
  preservesColimitsOfShape_tensorLeft.{uR, uA, uB, uC, uI, 0, uN} P

end

-- The monoidal functors use the same tensor maps on endobimodules.
instance (P : DGBimoduleCat.{uR, uA, uA, uA} hA hA) {J : Type uI}
    [PreservesColimitsOfShape (Discrete J) ((tensorFunctor (hC := hA)).obj P :
      DGBimoduleCat.{uR, uA, uA, uA} hA hA ⥤ _)] :
    PreservesColimitsOfShape (Discrete J) (tensorLeft P) := by
  change PreservesColimitsOfShape _ ((tensorFunctor (hC := hA)).obj P)
  infer_instance

instance (P : DGBimoduleCat.{uR, uA, uA, uA} hA hA) {J : Type uI}
    [PreservesColimitsOfShape (Discrete J) ((tensorFunctor (hA := hA)).flip.obj P :
      DGBimoduleCat.{uR, uA, uA, uA} hA hA ⥤ _)] :
    PreservesColimitsOfShape (Discrete J) (tensorRight P) := by
  change PreservesColimitsOfShape _ ((tensorFunctor (hA := hA)).flip.obj P)
  infer_instance

end TauCeti.DGBimoduleCat
