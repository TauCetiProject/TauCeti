/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.BialgebraCoherence
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Transported.Tensor
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trivial
public import TauCeti.Algebra.Coalgebra.GroupLike.CoalgHom

/-!
# The bialgebra transported from a braided monoidal category

Let `B` be a coalgebra over a field `k`, and let `C` be a braided monoidal category with an
equivalence `E : C ≌ FGComoduleCat k B` and a marking `θ` of the underlying space functor
`E.functor ⋙ forget₂` by a braided strong monoidal functor `ω`. No multiplication on `B` is
assumed. This file makes `B` a commutative bialgebra, keeping its coalgebra structure: the
multiplication is the coalgebra map recovered from the tensor product of `C`
(`CategoryTheory.Equivalence.transportedTensorCoaction`), and the unit is the matrix coefficient
of `E (𝟙_ C)` at its unit vector, which is group-like.

The associator, left unitor and braiding of `C`, carried across `E`, are comodule isomorphisms
whose underlying linear maps are the ordinary associator, left unitor and flip, because `ω` is
braided monoidal. This is the coherence asked for by
`TauCeti.FGComoduleCat.TensorPresentation.CoefficientCompatibility`, which then gives the algebra
and bialgebra laws. On coefficients, the product of a coefficient of `E X` and a coefficient of
`E Y` is the corresponding coefficient of `E (X ⊗ Y)`.

## Main definitions

* `CategoryTheory.Equivalence.transportedTensorPresentation`: the tensor objects and unit of
  finite `B`-comodules transported from `C`.
* `CategoryTheory.Equivalence.transportedUnit`: the coalgebra map `k → B` given by the unit
  coefficient.
* `CategoryTheory.Equivalence.transportedCommRing` and
  `CategoryTheory.Equivalence.transportedBialgebra`: the commutative bialgebra structure on `B`.

## Main results

* `CategoryTheory.Equivalence.coefficientCompatibility_transportedTensorPresentation`: the
  transported tensor objects are compatible with the recovered multiplication and unit.
* `CategoryTheory.Equivalence.matrixCoefficient_mul_matrixCoefficient`: the product of
  coefficients of `E X` and `E Y` is a coefficient of `E (X ⊗ Y)`.
* `CategoryTheory.Equivalence.transportedBialgebra_toCoalgebra`: the bialgebra retains the
  original coalgebra structure.
* `CategoryTheory.Equivalence.markedTensorColinear_transportedBialgebra`: for this bialgebra the
  marked tensor identifications are colinear, so `E.functor` lifts to a monoidal functor.

## References

* P. Deligne and J. S. Milne, *Tannakian Categories*, Proposition 2.16 and the proof of
  Theorem 2.11.
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti
open scoped TensorProduct

universe u w w'

namespace CategoryTheory.Equivalence

variable {k : Type u} [Field k] {B : Type u} [AddCommGroup B] [Module k B] [Coalgebra k B]
variable {C : Type w} [Category.{w'} C] [MonoidalCategory C]
variable (E : C ≌ FGComoduleCat.{u, u, u} k B)

section Monoidal

variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Monoidal]
variable (θ : E.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} k B) (SemimoduleCat.{u} k) ≅ ω)

/-- The tensor objects and unit of finite `B`-comodules transported from `C` across `E`: the
tensor object of `M` and `N` is `E (E⁻¹ M ⊗ E⁻¹ N)` and the unit is `E (𝟙_ C)`, identified with
`M ⊗[k] N` and with `k` through the marking `θ`. The body is exposed so that these objects are
definitionally the transported ones. -/
@[expose]
noncomputable def transportedTensorPresentation :
    FGComoduleCat.TensorPresentation (K := k) (B := B) where
  tensor M N := E.functor.obj (E.inverse.obj M ⊗ E.inverse.obj N)
  tensorEquiv M N := (E.transportedTensorEquiv ω θ M N).symm
  unit := E.functor.obj (𝟙_ C)
  unitEquiv := E.functor.fiberUnitEquiv ω θ

/-- The transported tensor object of `M` and `N` is `E (E⁻¹ M ⊗ E⁻¹ N)`. -/
@[simp]
theorem transportedTensorPresentation_tensor (M N : FGComoduleCat.{u, u, u} k B) :
    (E.transportedTensorPresentation ω θ).tensor M N =
      E.functor.obj (E.inverse.obj M ⊗ E.inverse.obj N) :=
  (rfl)

/-- The transported tensor identification is the inverse of `transportedTensorEquiv`. -/
@[simp]
theorem transportedTensorPresentation_tensorEquiv (M N : FGComoduleCat.{u, u, u} k B) :
    (E.transportedTensorPresentation ω θ).tensorEquiv M N =
      (E.transportedTensorEquiv ω θ M N).symm :=
  (rfl)

/-- The transported unit object is `E (𝟙_ C)`. -/
@[simp]
theorem transportedTensorPresentation_unit :
    (E.transportedTensorPresentation ω θ).unit = E.functor.obj (𝟙_ C) :=
  (rfl)

/-- The transported unit identification is `fiberUnitEquiv`. -/
@[simp]
theorem transportedTensorPresentation_unitEquiv :
    (E.transportedTensorPresentation ω θ).unitEquiv = E.functor.fiberUnitEquiv ω θ :=
  (rfl)

/-- A pure tensor in a transported tensor object is given by the transported identification. -/
@[simp]
theorem transportedTensorPresentation_tensorVector (M N : FGComoduleCat.{u, u, u} k B)
    (m : M) (n : N) :
    (E.transportedTensorPresentation ω θ).tensorVector m n =
      E.transportedTensorEquiv ω θ M N (m ⊗ₜ[k] n) :=
  ((E.transportedTensorEquiv ω θ M N).apply_symm_apply _).symm.trans
    (congrArg (E.transportedTensorEquiv ω θ M N)
      ((E.transportedTensorPresentation ω θ).tensorEquiv_tensorVector m n))

/-- A product functional on a transported tensor object is given by the transported
identification. -/
@[simp]
theorem transportedTensorPresentation_tensorFunctional {M N : FGComoduleCat.{u, u, u} k B}
    (φ : Module.Dual k M) (ψ : Module.Dual k N) :
    (E.transportedTensorPresentation ω θ).tensorFunctional φ ψ =
      (TensorProduct.dualDistrib k M N (φ ⊗ₜ[k] ψ)).comp
        (E.transportedTensorEquiv ω θ M N).symm.toLinearMap :=
  LinearMap.ext fun x => (E.transportedTensorPresentation ω θ).tensorFunctional_apply φ ψ x

private theorem tensorVector_eq_fiberTensorEquiv (M N : FGComoduleCat.{u, u, u} k B)
    (m : M) (n : N) :
    (E.transportedTensorPresentation ω θ).tensorVector m n =
      E.functor.fiberTensorEquiv ω θ (E.inverse.obj M) (E.inverse.obj N)
        ((E.counitInv.app M).hom.toLinearMap m ⊗ₜ[k] (E.counitInv.app N).hom.toLinearMap n) :=
  (E.transportedTensorPresentation_tensorVector ω θ M N m n).trans
    (LinearMap.congr_fun (E.transportedTensorEquiv_toLinearMap ω θ M N) (m ⊗ₜ[k] n))

omit [MonoidalCategory C] in
private theorem map_unitInv_counitInv_apply (X : C) (x : E.functor.obj X) :
    (E.functor.map (E.unitIso.app X).inv).hom.toLinearMap
      ((E.counitInv.app (E.functor.obj X)).hom.toLinearMap x) = x := by
  rw [counitInv_app_functor]
  exact LinearMap.congr_fun (congrArg (fun a => a.hom.toLinearMap)
    (E.functor.mapIso (E.unitIso.app X)).hom_inv_id) x

omit [MonoidalCategory C] in
private theorem map_unitIso_hom_apply (X : C) (x : E.functor.obj X) :
    (E.functor.map (E.unitIso.app X).hom).hom.toLinearMap x =
      (E.counitInv.app (E.functor.obj X)).hom.toLinearMap x := by
  rw [counitInv_app_functor, Iso.app_hom]

/-- The first step of the transported associator and left unitor: undoing the unit of `E` on the
left factor. -/
private theorem map_unitIso_inv_tensorHom_id_apply (X Y : C) (x : E.functor.obj X)
    (y : E.functor.obj Y) :
    (E.functor.map
      ((E.unitIso.app X).inv ⊗ₘ 𝟙 Y : E.inverse.obj (E.functor.obj X) ⊗ Y ⟶ X ⊗ Y)).hom.toLinearMap
      (E.functor.fiberTensorEquiv ω θ (E.inverse.obj (E.functor.obj X)) Y
        ((E.counitInv.app (E.functor.obj X)).hom.toLinearMap x ⊗ₜ[k] y)) =
      E.functor.fiberTensorEquiv ω θ X Y (x ⊗ₜ[k] y) := by
  rw [E.functor.map_fiberTensorEquiv_tmul, map_unitInv_counitInv_apply, Functor.map_id,
    FGComoduleCat.toLinearMap_id, LinearMap.id_apply]

private theorem exists_associator (X Y Z : C) :
    ∃ f : E.functor.obj (E.inverse.obj (E.functor.obj (X ⊗ Y)) ⊗ Z) ≅
      E.functor.obj (X ⊗ E.inverse.obj (E.functor.obj (Y ⊗ Z))),
    ∀ (x : E.functor.obj X) (y : E.functor.obj Y) (z : E.functor.obj Z),
      f.hom.hom.toLinearMap (E.functor.fiberTensorEquiv ω θ _ Z
        ((E.counitInv.app _).hom.toLinearMap
          (E.functor.fiberTensorEquiv ω θ X Y (x ⊗ₜ[k] y)) ⊗ₜ[k] z)) =
        E.functor.fiberTensorEquiv ω θ X _ (x ⊗ₜ[k] (E.counitInv.app _).hom.toLinearMap
          (E.functor.fiberTensorEquiv ω θ Y Z (y ⊗ₜ[k] z))) := by
  refine ⟨E.functor.mapIso (((E.unitIso.app _).symm ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _ ≪≫
    (Iso.refl _ ⊗ᵢ E.unitIso.app _)), fun x y z => ?_⟩
  simp only [Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, FGComoduleCat.toLinearMap_comp,
    LinearMap.comp_apply, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, Functor.id_obj]
  rw [map_unitIso_inv_tensorHom_id_apply, E.functor.map_associator_fiberTensorEquiv,
    E.functor.map_fiberTensorEquiv_tmul, map_unitIso_hom_apply]
  simp only [Functor.map_id, FGComoduleCat.toLinearMap_id, LinearMap.id_apply]

private theorem exists_leftUnitor (M : FGComoduleCat.{u, u, u} k B) :
    ∃ f : E.functor.obj (E.inverse.obj (E.functor.obj (𝟙_ C)) ⊗ E.inverse.obj M) ≅ M,
    ∀ (r : k) (m : M),
      f.hom.hom.toLinearMap (E.functor.fiberTensorEquiv ω θ _ _
        ((E.counitInv.app _).hom.toLinearMap ((E.functor.fiberUnitEquiv ω θ).symm r) ⊗ₜ[k]
          (E.counitInv.app M).hom.toLinearMap m)) = r • m := by
  refine ⟨E.functor.mapIso (((E.unitIso.app _).symm ⊗ᵢ Iso.refl _) ≪≫ λ_ _) ≪≫
    E.counitIso.app M, fun r m => ?_⟩
  simp only [Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, FGComoduleCat.toLinearMap_comp,
    LinearMap.comp_apply, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, Functor.id_obj]
  rw [map_unitIso_inv_tensorHom_id_apply, E.functor.map_leftUnitor_fiberTensorEquiv,
    LinearEquiv.apply_symm_apply, LinearMap.map_smul, FGComoduleCat.hom_toLinearMap_apply,
    FGComoduleCat.hom_toLinearMap_apply, ← Iso.app_inv, Iso.inv_hom_id_apply]

/-- The coalgebra map `k → B` sending `1` to the matrix coefficient of the transported unit
`E (𝟙_ C)` at its unit vector, which is group-like. -/
noncomputable def transportedUnit : k →ₗc[k] B :=
  (Comodule.isGroupLikeElem_matrixCoefficient_symm_one (C := B)
    (E.functor.fiberUnitEquiv ω θ)).toCoalgHom

/-- The transported unit sends `1` to the coefficient of `E (𝟙_ C)` at its unit vector. -/
@[simp]
theorem transportedUnit_one : E.transportedUnit ω θ 1 =
    Comodule.matrixCoefficient (C := B) (E.functor.fiberUnitEquiv ω θ).toLinearMap
      ((E.functor.fiberUnitEquiv ω θ).symm 1) := by
  rw [transportedUnit, IsGroupLikeElem.toCoalgHom_apply, one_smul]

end Monoidal

section Braided

variable [BraidedCategory C]
variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Braided]
variable (θ : E.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} k B) (SemimoduleCat.{u} k) ≅ ω)

/-- The tensor objects and unit transported from `C` are compatible with the multiplication
recovered from the transported tensor coaction and with the unit coefficient. -/
theorem coefficientCompatibility_transportedTensorPresentation :
    (E.transportedTensorPresentation ω θ).CoefficientCompatibility
      (E.transportedTensorCoaction ω θ).coalgHom.toLinearMap (E.transportedUnit ω θ 1) where
  tensor_coefficient M N φ ψ m n := by
    rw [CoalgHom.toLinearMap_eq_ofClass, TensorCoaction.coalgHom_toLinearMap,
      TensorCoaction.linearMap_matrixCoefficient, TensorCoaction.coefficient_eq_matrixCoefficient _
        (E.transportedTensorEquiv ω θ M N) (E.map_transportedTensorEquiv_coact ω θ M N),
      transportedTensorPresentation_tensorFunctional, transportedTensorPresentation_tensorVector]
    -- Both sides are coefficients of `E (E⁻¹ M ⊗ E⁻¹ N)`, once read as a transported tensor
    -- object and once as the target of the transported identification.
    rfl
  unit_coefficient := (E.transportedUnit_one ω θ).symm
  associator M N P := by
    obtain ⟨f, hf⟩ := exists_associator E ω θ (E.inverse.obj M) (E.inverse.obj N)
      (E.inverse.obj P)
    refine ⟨f, fun m n p => ?_⟩
    rw [tensorVector_eq_fiberTensorEquiv, tensorVector_eq_fiberTensorEquiv,
      tensorVector_eq_fiberTensorEquiv, tensorVector_eq_fiberTensorEquiv]
    exact hf _ _ _
  leftUnitor M := by
    obtain ⟨f, hf⟩ := exists_leftUnitor E ω θ M
    refine ⟨f, fun r m => ?_⟩
    rw [tensorVector_eq_fiberTensorEquiv]
    exact hf r m
  commutor M N := by
    refine ⟨E.functor.mapIso (β_ _ _), fun m n => ?_⟩
    rw [tensorVector_eq_fiberTensorEquiv, tensorVector_eq_fiberTensorEquiv, Functor.mapIso_hom]
    exact E.functor.map_braiding_fiberTensorEquiv ω θ _ _ _ _

/-- The commutative ring structure on `B` whose multiplication is recovered from the tensor
product of `C` (`transportedTensorCoaction`) and whose unit is the coefficient of `E (𝟙_ C)`.
Its additive group is the original one. The body is exposed so that the additive group and the
scalar action of `B` remain the original ones. -/
@[instance_reducible, expose]
noncomputable def transportedCommRing : CommRing B :=
  (E.coefficientCompatibility_transportedTensorPresentation ω θ).commRing

/-- The commutative bialgebra structure on `B` transported from the braided monoidal structure of
`C`, with the original coalgebra structure and scalar action. The body is exposed so that its
coalgebra and module structures remain the original ones. -/
@[instance_reducible, expose]
noncomputable def transportedBialgebra :
    letI := E.transportedCommRing ω θ
    Bialgebra k B :=
  (E.coefficientCompatibility_transportedTensorPresentation ω θ).bialgebra

/-- Multiplication in `transportedCommRing` is the coalgebra map recovered from the transported
tensor product. -/
theorem transportedCommRing_mul (a b : B) :
    letI := E.transportedCommRing ω θ
    a * b = (E.transportedTensorCoaction ω θ).coalgHom (a ⊗ₜ[k] b) :=
  (E.coefficientCompatibility_transportedTensorPresentation ω θ).commSemiring_mul a b

/-- The unit of `transportedCommRing` is the coefficient of `E (𝟙_ C)` at its unit vector. -/
theorem transportedCommRing_one :
    letI := E.transportedCommRing ω θ
    (1 : B) = Comodule.matrixCoefficient (C := B) (E.functor.fiberUnitEquiv ω θ).toLinearMap
      ((E.functor.fiberUnitEquiv ω θ).symm 1) :=
  (E.coefficientCompatibility_transportedTensorPresentation ω θ).commSemiring_one.trans
    (E.transportedUnit_one ω θ)

/-- The product of coefficients of `E X` and `E Y` is the corresponding coefficient of
`E (X ⊗ Y)`. -/
theorem matrixCoefficient_mul_matrixCoefficient (X Y : C)
    (φ : Module.Dual k (E.functor.obj X)) (ψ : Module.Dual k (E.functor.obj Y))
    (m : E.functor.obj X) (n : E.functor.obj Y) :
    letI := E.transportedCommRing ω θ
    Comodule.matrixCoefficient (C := B) φ m * Comodule.matrixCoefficient (C := B) ψ n =
      Comodule.matrixCoefficient (C := B)
        ((TensorProduct.dualDistrib k _ _ (φ ⊗ₜ[k] ψ)).comp
          (E.functor.fiberTensorEquiv ω θ X Y).symm.toLinearMap)
        (E.functor.fiberTensorEquiv ω θ X Y (m ⊗ₜ[k] n)) := by
  rw [transportedCommRing_mul, ← CoalgHom.coe_linearMapOfClass,
    TensorCoaction.coalgHom_toLinearMap, TensorCoaction.linearMap_matrixCoefficient,
    transportedTensorCoaction_coefficient]

/-- `transportedBialgebra` retains the original coalgebra structure of `B`. -/
theorem transportedBialgebra_toCoalgebra :
    letI := E.transportedCommRing ω θ
    (E.transportedBialgebra ω θ).toCoalgebra = ‹Coalgebra k B› :=
  (rfl)

/-- The algebra map of `transportedBialgebra` is `transportedUnit`. -/
theorem transportedBialgebra_algebraMap (r : k) :
    letI := E.transportedCommRing ω θ
    letI := E.transportedBialgebra ω θ
    algebraMap k B r = E.transportedUnit ω θ r :=
  (E.coefficientCompatibility_transportedTensorPresentation ω θ).bialgebra_algebraMap r

/-- For the transported bialgebra structure, the identifications `E X ⊗ E Y ≃ E (X ⊗ Y)`
prescribed by the marking are colinear for the diagonal coaction. So
`CategoryTheory.Functor.markedMonoidal` makes `E.functor` strong monoidal with these tensor
maps, and the marking `θ` monoidal. -/
theorem markedTensorColinear_transportedBialgebra :
    letI := E.transportedCommRing ω θ
    letI := E.transportedBialgebra ω θ
    E.functor.MarkedTensorColinear ω θ := by
  let := E.transportedCommRing ω θ
  let := E.transportedBialgebra ω θ
  refine (Functor.markedTensorColinear_iff_markedTensorCoefficientMul _ _ _).2 <|
    (Functor.markedTensorCoefficientMul_iff _ _ _).2 fun X Y m n φ ψ => ?_
  exact (E.matrixCoefficient_mul_matrixCoefficient ω θ X Y φ ψ m n).symm

end Braided

end CategoryTheory.Equivalence
