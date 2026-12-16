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
tensor and unit maps of `ω` on underlying vector spaces
(`CategoryTheory.Functor.toReconstructionComodule_μ_hom_apply`,
`CategoryTheory.Functor.toReconstructionComodule_ε_hom_apply`). The product of `B` is determined
on matrix coefficients: the product of a coefficient of `ω X` and a coefficient of `ω Y` is the
corresponding coefficient of `ω (X ⊗ Y)`, read through these tensor maps
(`CategoryTheory.Functor.reconstructionCoalgebra_matrixCoefficient_mul`), and the unit of `B` is
the coefficient of `ω (𝟙_ C)` at the unit vector
(`CategoryTheory.Functor.reconstructionCoalgebra_one`).

The construction applies `CategoryTheory.Equivalence.transportedBialgebra` to the reconstruction
equivalence and to the marking `CategoryTheory.Functor.reconstructionFiberIso` of its fibre
functor by `ω`, read in `SemimoduleCat K` through `ModuleCat.equivalenceSemimoduleCat`. The
monoidal structure of the lift is `CategoryTheory.Functor.markedMonoidal` for this marking, and
that of the inverse of the equivalence is `CategoryTheory.Equivalence.inverseMonoidal`, so that
instance search finds `ω.reconstructionEquivalence.IsMonoidal`.

## Main definitions

* `CategoryTheory.Functor.reconstructionFiberIso`: the comparison of the fibre functor of the
  reconstruction with `ω`, with values in `SemimoduleCat K`.
* The commutative ring and bialgebra structures on `ω.ReconstructionCoalgebra`.
* The braided monoidal structures on `ω.toReconstructionComodule` and on the inverse of
  `ω.reconstructionEquivalence`.

## Main results

* `CategoryTheory.Functor.reconstructionCoalgebra_matrixCoefficient_mul` and
  `CategoryTheory.Functor.reconstructionCoalgebra_one`: the product and the unit on coefficients.
* `CategoryTheory.Functor.reconstructionCoalgebra_mul'_unique`: the multiplication is the only
  linear map with this product formula.
* `CategoryTheory.Functor.toReconstructionComodule_μ_hom_apply` and
  `CategoryTheory.Functor.toReconstructionComodule_ε_hom_apply`: the tensor and unit maps of the
  lift are those of `ω`.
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

/-- **The comparison of fibre functors**, with values in `SemimoduleCat K`: the vector space
underlying the comodule attached to `Y` is `ω Y`, and the components are the identity on
elements. This is `toReconstructionComoduleCompForget₂Iso` read through
`ModuleCat.equivalenceSemimoduleCat`, the target of the braided forgetful functor of finite
comodules. -/
noncomputable def reconstructionFiberIso :
    ω.toReconstructionComodule ⋙
        forget₂ (FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra) (SemimoduleCat.{u} K) ≅
      ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor :=
  NatIso.ofComponents (fun _ ↦
    { hom := SemimoduleCat.ofHom LinearMap.id
      inv := SemimoduleCat.ofHom LinearMap.id })
    -- The components are identities on elements, so naturality is the equation `ω g = ω g`.
    fun _ ↦ by
      ext
      rfl

/-- The components of `reconstructionFiberIso` are the identity on elements. -/
@[simp]
theorem reconstructionFiberIso_hom_app_hom_apply (Y : C) (y : ω.obj Y) :
    dsimp% (ω.reconstructionFiberIso.hom.app Y).hom y = y :=
  (rfl)

/-- The inverse components of `reconstructionFiberIso` are the identity on elements. -/
@[simp]
theorem reconstructionFiberIso_inv_app_hom_apply (Y : C) (y : ω.obj Y) :
    dsimp% (ω.reconstructionFiberIso.inv.app Y).hom y = y :=
  (rfl)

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
  rfl

/-- The tensor identifications of `ω` are colinear for the diagonal coactions of the bialgebra of
`ω`. -/
theorem markedTensorColinear_toReconstructionComodule :
    ω.toReconstructionComodule.MarkedTensorColinear
      (ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor) ω.reconstructionFiberIso :=
  ω.reconstructionEquivalence.markedTensorColinear_transportedBialgebra _ ω.reconstructionFiberIso

/-- The strong monoidal structure on the lift of `ω` to comodules over its bialgebra, whose
tensor and unit maps are those of `ω` (`toReconstructionComodule_μ_hom_apply`,
`toReconstructionComodule_ε_hom_apply`). -/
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

/-- The tensor map of the lift of `ω` is the tensorator of `ω` on underlying vector spaces. -/
theorem toReconstructionComodule_μ_hom_apply (X Y : C) (x : ω.toReconstructionComodule.obj X)
    (y : ω.toReconstructionComodule.obj Y) :
    (μ ω.toReconstructionComodule X Y).hom.toLinearMap (x ⊗ₜ[K] y) =
      (μ ω X Y).hom (x ⊗ₜ[K] y) := by
  rw [μ_hom_toLinearMap, LinearEquiv.coe_toLinearMap, reconstruction_fiberTensorEquiv_tmul]

/-- The unit map of the lift of `ω` is the unit map of `ω` on underlying vector spaces. -/
theorem toReconstructionComodule_ε_hom_apply (r : K) :
    (ε ω.toReconstructionComodule).hom.toLinearMap r = (ε ω).hom r := by
  rw [ε_hom_toLinearMap, LinearEquiv.coe_toLinearMap, fiberUnitEquiv_symm_apply]
  -- The marking is the identity on elements, and the unit map of
  -- `ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor` is that of `ω`.
  rfl

/-- **The comparison of fibre functors is monoidal.** -/
instance : ω.reconstructionFiberIso.hom.IsMonoidal :=
  markedMonoidal_isMonoidal _ _ _ ω.markedTensorColinear_toReconstructionComodule

/-- **The product on coefficients.** The product of the coefficient of `ω X` at `x` and `φ` and
the coefficient of `ω Y` at `y` and `ψ` is the coefficient of `ω (X ⊗ Y)` at the image of `x ⊗ y`
under the tensor map of the lift of `ω` and the product functional `φ ⊗ ψ` read through its
inverse. On underlying vector spaces the tensor map is the tensorator of `ω`
(`toReconstructionComodule_μ_hom_apply`). -/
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
(`toReconstructionComodule_ε_hom_apply`). -/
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
  have hmul := ω.reconstructionEquivalence.transportedTensorCoaction_linearMap_unique _
    ω.reconstructionFiberIso (LinearMap.mul' K ω.ReconstructionCoalgebra)
    fun X Y φ ψ x y => by
      rw [LinearMap.mul'_apply]
      exact ω.reconstructionEquivalence.matrixCoefficient_mul_matrixCoefficient _
        ω.reconstructionFiberIso X Y φ ψ x y
  refine (ω.reconstructionEquivalence.transportedTensorCoaction_linearMap_unique _
    ω.reconstructionFiberIso F fun X Y φ ψ x y => ?_).trans hmul.symm
  have h := hF X Y φ ψ x y
  rw [μ_hom_toLinearMap, δ_hom_toLinearMap, LinearEquiv.coe_toLinearMap] at h
  exact h

/-- The functor of the reconstruction equivalence is the lift of `ω`, with its braided monoidal
structure. -/
noncomputable instance : ω.reconstructionEquivalence.functor.Braided :=
  inferInstanceAs ω.toReconstructionComodule.Braided

/-- The strong monoidal structure on the inverse of the reconstruction equivalence: the one
induced by the monoidal structure of its functor, for which instance search finds
`ω.reconstructionEquivalence.IsMonoidal`. -/
noncomputable instance : ω.reconstructionEquivalence.inverse.Monoidal :=
  ω.reconstructionEquivalence.inverseMonoidal

/-- The inverse of the reconstruction equivalence is braided, with the braiding that
`Adjunction.rightAdjointLaxBraided` gives the right adjoint of the braided functor of the
equivalence. -/
noncomputable instance : ω.reconstructionEquivalence.inverse.Braided :=
  { (inferInstance : ω.reconstructionEquivalence.inverse.Monoidal) with
    braided := ω.reconstructionEquivalence.toAdjunction.rightAdjointLaxBraided.braided }

/-- The reconstruction equivalence is monoidal: its unit and counit are monoidal natural
transformations. -/
example : ω.reconstructionEquivalence.IsMonoidal := inferInstance

end CategoryTheory.Functor
