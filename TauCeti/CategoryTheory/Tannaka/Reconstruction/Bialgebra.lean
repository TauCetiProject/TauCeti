/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Transported.Bialgebra
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Equivalence

/-!
# The bialgebra of a braided fibre functor

Let `K` be a field, `C` an essentially small abelian `K`-linear braided monoidal category and
`ω : C ⥤ ModuleCat K` a `K`-linear, exact and faithful braided monoidal functor with
finite-dimensional values. This file makes the coalgebra `B = ω.ReconstructionCoalgebra` of `ω` a
commutative bialgebra, keeping its coalgebra structure, and makes the reconstruction equivalence
`ω.reconstructionEquivalence : C ≌ FGComoduleCat K B` braided monoidal, with the comparison of
fibre functors monoidal. No rigidity is used, so `B` need not have an antipode, and no
compatibility of the tensor product of `C` with its additive or `K`-linear structure is needed.

The lift `ω.toReconstructionComodule : C ⥤ FGComoduleCat K B` is strong monoidal, with the
tensor and unit maps of `ω` and their inverses on underlying vector spaces
(`CategoryTheory.Functor.toReconstructionComodule_μ_hom_toLinearMap` and its companions for `δ`,
`ε` and `η`). The product of `B` is determined on matrix coefficients: the product of a
coefficient of `ω X` and a coefficient of `ω Y` is the corresponding coefficient of
`ω (X ⊗ Y)`, read through these tensor maps
(`CategoryTheory.Functor.reconstructionCoalgebra_matrixCoefficient_mul`), and the unit of `B` is
the coefficient of `ω (𝟙_ C)` at the unit vector
(`CategoryTheory.Functor.reconstructionCoalgebra_one`).

The construction applies `CategoryTheory.Equivalence.transportedBialgebra` to the reconstruction
equivalence and to the marking `CategoryTheory.Functor.reconstructionFiberIso` of its fibre
functor by `ω`, read in `SemimoduleCat K` through `ModuleCat.equivalenceSemimoduleCat`. The
monoidal structure of the lift is `CategoryTheory.Functor.markedMonoidal` for this marking, and
that of the inverse of the equivalence is `CategoryTheory.Equivalence.markedInverseMonoidal`, so
that instance search finds `ω.reconstructionEquivalence.IsMonoidal`.

## Main definitions

* The commutative ring and bialgebra structures on `ω.ReconstructionCoalgebra`.
* The braided monoidal structures on `ω.toReconstructionComodule` and on the inverse of
  `ω.reconstructionEquivalence`.

## Main results

* `CategoryTheory.Functor.reconstructionCoalgebra_matrixCoefficient_mul` and
  `CategoryTheory.Functor.reconstructionCoalgebra_one`: the product and the unit on coefficients.
* `CategoryTheory.Functor.reconstructionCoalgebra_mul'_unique`: the multiplication is the only
  linear map with this product formula.
* `CategoryTheory.Functor.toReconstructionComodule_μ_hom_toLinearMap`,
  `CategoryTheory.Functor.toReconstructionComodule_δ_hom_toLinearMap`,
  `CategoryTheory.Functor.toReconstructionComodule_ε_hom_toLinearMap` and
  `CategoryTheory.Functor.toReconstructionComodule_η_hom_toLinearMap`: the tensor and unit maps of
  the lift and their inverses are those of `ω`. Their simp normal forms are the `@[simp]` lemmas
  `CategoryTheory.Functor.markedTensorIso_reconstructionFiberIso_hom_hom`,
  `CategoryTheory.Functor.markedTensorIso_reconstructionFiberIso_inv_hom`,
  `CategoryTheory.Functor.markedUnitIso_reconstructionFiberIso_hom_hom` and
  `CategoryTheory.Functor.markedUnitIso_reconstructionFiberIso_inv_hom`.
* The instance `ω.reconstructionFiberIso.hom.IsMonoidal`: the comparison of fibre functors is
  monoidal.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.16 and the proof of
  Theorem 2.11.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe w v u

namespace CategoryTheory.Functor

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]

variable [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]
variable [MonoidalCategory C] [BraidedCategory C] [ω.Braided]

/-- The commutative ring structure on the coalgebra of a braided fibre functor: the product of
coefficients of `ω X` and `ω Y` is the corresponding coefficient of `ω (X ⊗ Y)`
(`reconstructionCoalgebra_matrixCoefficient_mul`), and the unit is the coefficient of
`ω (𝟙_ C)` at its unit vector (`reconstructionCoalgebra_one`). -/
noncomputable instance : CommRing ω.ReconstructionCoalgebra :=
  ω.reconstructionEquivalence.transportedCommRing (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
    ω.reconstructionFiberIso

/-- **The bialgebra of a braided fibre functor.** The commutative bialgebra structure on the
coalgebra of `ω`, whose coalgebra structure is the original one
(`reconstructionCoalgebra_toCoalgebra`). -/
noncomputable instance : Bialgebra K ω.ReconstructionCoalgebra :=
  ω.reconstructionEquivalence.transportedBialgebra (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
    ω.reconstructionFiberIso

/-- The bialgebra of `ω` has the coalgebra structure of `ω.ReconstructionCoalgebra`. -/
theorem reconstructionCoalgebra_toCoalgebra :
    (inferInstance : Bialgebra K ω.ReconstructionCoalgebra).toCoalgebra =
      (inferInstance : Coalgebra K ω.ReconstructionCoalgebra) :=
  (rfl)

omit [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful] in
/-- The tensor identification `ω X ⊗ ω Y ≃ ω (X ⊗ Y)` prescribed by the marking
`reconstructionFiberIso` is the tensorator of `ω`. -/
private theorem reconstruction_fiberTensorEquiv_tmul (X Y : C)
    (x : ω.toReconstructionComodule.obj X) (y : ω.toReconstructionComodule.obj Y) :
    ω.toReconstructionComodule.fiberTensorEquiv (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
        ω.reconstructionFiberIso X Y (x ⊗ₜ[K] y) = (μ ω X Y).hom (x ⊗ₜ[K] y) := by
  rw [fiberTensorEquiv_tmul]
  -- The marking is the identity on elements, and the tensorator of
  -- `ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor` is that of `ω`.
  exact (ω.reconstructionFiberIso_inv_app_hom_apply (X ⊗ Y) _).trans <|
    congrArg (μ (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) X Y).hom <|
      congrArg₂ (· ⊗ₜ[K] ·) (ω.reconstructionFiberIso_hom_app_hom_apply X x)
        (ω.reconstructionFiberIso_hom_app_hom_apply Y y)

/-- The tensor identifications of `ω` are colinear for the diagonal coactions of the bialgebra of
`ω`. -/
theorem markedTensorColinear_toReconstructionComodule :
    ω.toReconstructionComodule.MarkedTensorColinear
      (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) ω.reconstructionFiberIso :=
  ω.reconstructionEquivalence.markedTensorColinear_transportedBialgebra _ ω.reconstructionFiberIso

/-- The strong monoidal structure on the lift of `ω` to comodules over its bialgebra, whose
tensor and unit maps are those of `ω` (`toReconstructionComodule_μ_hom_toLinearMap`,
`toReconstructionComodule_ε_hom_toLinearMap`). -/
noncomputable instance : ω.toReconstructionComodule.Monoidal :=
  markedMonoidal _ _ _ ω.markedTensorColinear_toReconstructionComodule

/-- The lift of `ω` to comodules over its bialgebra is braided. -/
noncomputable instance : ω.toReconstructionComodule.Braided :=
  markedBraided _ _ _ ω.markedTensorColinear_toReconstructionComodule

private theorem μ_hom_toLinearMap (X Y : C) :
    (μ ω.toReconstructionComodule X Y).hom.toLinearMap =
      (ω.toReconstructionComodule.fiberTensorEquiv (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
        ω.reconstructionFiberIso X Y).toLinearMap :=
  (markedMonoidal_μ _ _ _ ω.markedTensorColinear_toReconstructionComodule X Y).trans
    (markedTensorIso_hom_hom _ _ _ X Y)

private theorem δ_hom_toLinearMap (X Y : C) :
    (δ ω.toReconstructionComodule X Y).hom.toLinearMap =
      (ω.toReconstructionComodule.fiberTensorEquiv (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
        ω.reconstructionFiberIso X Y).symm.toLinearMap :=
  (markedMonoidal_δ _ _ _ ω.markedTensorColinear_toReconstructionComodule X Y).trans
    (markedTensorIso_inv_hom _ _ _ X Y)

private theorem ε_hom_toLinearMap :
    (ε ω.toReconstructionComodule).hom.toLinearMap =
      (ω.toReconstructionComodule.fiberUnitEquiv (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
        ω.reconstructionFiberIso).symm.toLinearMap :=
  (markedMonoidal_ε _ _ _ ω.markedTensorColinear_toReconstructionComodule).trans
    (markedUnitIso_hom_hom _ _ _)

private theorem η_hom_toLinearMap :
    (η ω.toReconstructionComodule).hom.toLinearMap =
      (ω.toReconstructionComodule.fiberUnitEquiv (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
        ω.reconstructionFiberIso).toLinearMap :=
  (markedMonoidal_η _ _ _ ω.markedTensorColinear_toReconstructionComodule).trans
    (markedUnitIso_inv_hom _ _ _)

/-- For the marking `reconstructionFiberIso`, the marked tensor comparison is the tensorator of
`ω` on underlying vector spaces. This is the simp normal form of the tensor map of the lift of
`ω` (`toReconstructionComodule_μ_hom_toLinearMap`). -/
@[simp]
theorem markedTensorIso_reconstructionFiberIso_hom_hom (X Y : C) :
    (ω.toReconstructionComodule.markedTensorIso (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
      ω.reconstructionFiberIso X Y).hom.hom = (μ ω X Y).hom := by
  rw [markedTensorIso_hom_hom]
  exact TensorProduct.ext' (ω.reconstruction_fiberTensorEquiv_tmul X Y)

/-- For the marking `reconstructionFiberIso`, the inverse marked tensor comparison is the inverse
tensorator of `ω` on underlying vector spaces. -/
@[simp]
theorem markedTensorIso_reconstructionFiberIso_inv_hom (X Y : C) :
    (ω.toReconstructionComodule.markedTensorIso (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
      ω.reconstructionFiberIso X Y).inv.hom = (δ ω X Y).hom := by
  refine LinearMap.ext fun z => (ω.toReconstructionComodule.fiberTensorEquiv
    (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) ω.reconstructionFiberIso X Y).injective ?_
  rw [markedTensorIso_inv_hom, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    ← LinearEquiv.coe_toLinearMap, ← markedTensorIso_hom_hom,
    markedTensorIso_reconstructionFiberIso_hom_hom]
  exact (ModuleCat.hom_inv_apply (Monoidal.μIso ω X Y) z).symm

/-- For the marking `reconstructionFiberIso`, the marked unit comparison is the unit map of `ω`
on underlying vector spaces. -/
@[simp]
theorem markedUnitIso_reconstructionFiberIso_hom_hom :
    (ω.toReconstructionComodule.markedUnitIso (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
      ω.reconstructionFiberIso).hom.hom = (ε ω).hom := by
  rw [markedUnitIso_hom_hom]
  refine LinearMap.ext fun r => ?_
  rw [LinearEquiv.coe_toLinearMap, fiberUnitEquiv_symm_apply]
  -- The marking is the identity on elements, and the unit map of
  -- `ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor` is that of `ω`.
  exact ω.reconstructionFiberIso_inv_app_hom_apply (𝟙_ C) ((ε ω).hom r)

/-- For the marking `reconstructionFiberIso`, the inverse marked unit comparison is the inverse
unit map of `ω` on underlying vector spaces. -/
@[simp]
theorem markedUnitIso_reconstructionFiberIso_inv_hom :
    (ω.toReconstructionComodule.markedUnitIso (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
      ω.reconstructionFiberIso).inv.hom = (η ω).hom := by
  rw [markedUnitIso_inv_hom]
  refine LinearMap.ext fun u => ?_
  rw [LinearEquiv.coe_toLinearMap, fiberUnitEquiv_apply]
  -- The marking is the identity on elements, and the inverse unit map of
  -- `ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor` is that of `ω`.
  exact congrArg (η ω).hom (ω.reconstructionFiberIso_hom_app_hom_apply (𝟙_ C) u)

/-- On underlying vector spaces, the tensor map of the lift of `ω` is the tensorator of `ω`. -/
theorem toReconstructionComodule_μ_hom_toLinearMap (X Y : C) :
    (μ ω.toReconstructionComodule X Y).hom.toLinearMap = (μ ω X Y).hom :=
  (markedMonoidal_μ _ _ _ ω.markedTensorColinear_toReconstructionComodule X Y).trans
    (ω.markedTensorIso_reconstructionFiberIso_hom_hom X Y)

/-- On underlying vector spaces, the inverse tensor map of the lift of `ω` is that of `ω`. -/
theorem toReconstructionComodule_δ_hom_toLinearMap (X Y : C) :
    (δ ω.toReconstructionComodule X Y).hom.toLinearMap = (δ ω X Y).hom :=
  (markedMonoidal_δ _ _ _ ω.markedTensorColinear_toReconstructionComodule X Y).trans
    (ω.markedTensorIso_reconstructionFiberIso_inv_hom X Y)

/-- On underlying vector spaces, the unit map of the lift of `ω` is that of `ω`. -/
theorem toReconstructionComodule_ε_hom_toLinearMap :
    (ε ω.toReconstructionComodule).hom.toLinearMap = (ε ω).hom :=
  (markedMonoidal_ε _ _ _ ω.markedTensorColinear_toReconstructionComodule).trans
    ω.markedUnitIso_reconstructionFiberIso_hom_hom

/-- On underlying vector spaces, the inverse unit map of the lift of `ω` is that of `ω`. -/
theorem toReconstructionComodule_η_hom_toLinearMap :
    (η ω.toReconstructionComodule).hom.toLinearMap = (η ω).hom :=
  (markedMonoidal_η _ _ _ ω.markedTensorColinear_toReconstructionComodule).trans
    ω.markedUnitIso_reconstructionFiberIso_inv_hom

/-- **The comparison of fibre functors is monoidal.** -/
instance : ω.reconstructionFiberIso.hom.IsMonoidal :=
  markedMonoidal_isMonoidal _ _ _ ω.markedTensorColinear_toReconstructionComodule

/-- **The product on coefficients.** The product of the coefficient of `ω X` at `x` and `φ` and
the coefficient of `ω Y` at `y` and `ψ` is the coefficient of `ω (X ⊗ Y)` at the image of `x ⊗ y`
under the tensor map of the lift of `ω` and the product functional `φ ⊗ ψ` read through its
inverse. On underlying vector spaces the tensor map is the tensorator of `ω`
(`toReconstructionComodule_μ_hom_toLinearMap`). -/
theorem reconstructionCoalgebra_matrixCoefficient_mul (X Y : C)
    (φ : Module.Dual K (ω.toReconstructionComodule.obj X))
    (ψ : Module.Dual K (ω.toReconstructionComodule.obj Y))
    (x : ω.toReconstructionComodule.obj X) (y : ω.toReconstructionComodule.obj Y) :
    Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) φ x *
        Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) ψ y =
      Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra)
        ((TensorProduct.dualDistrib K _ _ (φ ⊗ₜ[K] ψ)).comp
          (δ ω.toReconstructionComodule X Y).hom.toLinearMap)
        ((μ ω.toReconstructionComodule X Y).hom.toLinearMap (x ⊗ₜ[K] y)) := by
  rw [μ_hom_toLinearMap, δ_hom_toLinearMap, LinearEquiv.coe_toLinearMap]
  exact ω.reconstructionEquivalence.matrixCoefficient_mul_matrixCoefficient _
    ω.reconstructionFiberIso X Y φ ψ x y

/-- **The unit on coefficients.** The unit of the bialgebra of `ω` is the coefficient of
`ω (𝟙_ C)` at the image of `1` under the unit map of the lift of `ω` and the inverse unit map
read as a functional. On underlying vector spaces the unit map is that of `ω`
(`toReconstructionComodule_ε_hom_toLinearMap`). -/
theorem reconstructionCoalgebra_one :
    (1 : ω.ReconstructionCoalgebra) =
      Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra)
        (η ω.toReconstructionComodule).hom.toLinearMap
        ((ε ω.toReconstructionComodule).hom.toLinearMap 1) := by
  rw [ε_hom_toLinearMap, η_hom_toLinearMap, LinearEquiv.coe_toLinearMap]
  exact ω.reconstructionEquivalence.transportedCommRing_one _ ω.reconstructionFiberIso

/-- The multiplication of the bialgebra of `ω` is the only linear map `B ⊗ B → B` sending the
coefficients of `ω X` and `ω Y` to the corresponding coefficient of `ω (X ⊗ Y)`. -/
theorem reconstructionCoalgebra_mul'_unique
    (F : ω.ReconstructionCoalgebra ⊗[K] ω.ReconstructionCoalgebra →ₗ[K] ω.ReconstructionCoalgebra)
    (hF : ∀ (X Y : C) (φ : Module.Dual K (ω.toReconstructionComodule.obj X))
      (ψ : Module.Dual K (ω.toReconstructionComodule.obj Y))
      (x : ω.toReconstructionComodule.obj X) (y : ω.toReconstructionComodule.obj Y),
      F (Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) φ x ⊗ₜ[K]
        Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra) ψ y) =
        Comodule.matrixCoefficient (C := ω.ReconstructionCoalgebra)
          ((TensorProduct.dualDistrib K _ _ (φ ⊗ₜ[K] ψ)).comp
            (δ ω.toReconstructionComodule X Y).hom.toLinearMap)
          ((μ ω.toReconstructionComodule X Y).hom.toLinearMap (x ⊗ₜ[K] y))) :
    F = LinearMap.mul' K ω.ReconstructionCoalgebra := by
  refine (ω.reconstructionEquivalence.transportedTensorCoaction_linearMap_unique _
    ω.reconstructionFiberIso F fun X Y φ ψ x y => ?_).trans
    (ω.reconstructionEquivalence.transportedTensorCoaction_linearMap_eq_mul' _
      ω.reconstructionFiberIso ω.markedTensorColinear_toReconstructionComodule)
  have h := hF X Y φ ψ x y
  rw [μ_hom_toLinearMap, δ_hom_toLinearMap, LinearEquiv.coe_toLinearMap] at h
  exact h

/-- The functor of the reconstruction equivalence is the lift of `ω`, with its braided monoidal
structure. -/
noncomputable instance : ω.reconstructionEquivalence.functor.Braided :=
  markedBraided _ _ _ ω.markedTensorColinear_toReconstructionComodule

/-- The strong monoidal structure on the inverse of the reconstruction equivalence: the one
induced by the monoidal structure of its functor (`Equivalence.markedInverseMonoidal`), for which
instance search finds `ω.reconstructionEquivalence.IsMonoidal`. -/
noncomputable instance : ω.reconstructionEquivalence.inverse.Monoidal :=
  ω.reconstructionEquivalence.markedInverseMonoidal _ ω.reconstructionFiberIso
    ω.markedTensorColinear_toReconstructionComodule

/-- The inverse of the reconstruction equivalence is braided (`Equivalence.markedInverseBraided`),
with the braiding that `Adjunction.rightAdjointLaxBraided` gives the right adjoint of the braided
functor of the equivalence. -/
noncomputable instance : ω.reconstructionEquivalence.inverse.Braided :=
  ω.reconstructionEquivalence.markedInverseBraided _ ω.reconstructionFiberIso
    ω.markedTensorColinear_toReconstructionComodule

/-- The reconstruction equivalence is monoidal: its unit and counit are monoidal natural
transformations. -/
example : ω.reconstructionEquivalence.IsMonoidal := inferInstance

end CategoryTheory.Functor
