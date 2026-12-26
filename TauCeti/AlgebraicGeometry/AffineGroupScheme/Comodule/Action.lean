/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
import TauCeti.CategoryTheory.Monoidal.Mod.Faithful
import TauCeti.CategoryTheory.Monoidal.Mod.RightSMul

/-!
# Scheme actions from comodule algebras

A right comodule algebra represents a right action. Composing its group coordinate with
inversion gives a left action on the same affine scheme, with Mathlib's native `ModObj` structure.
Every action of an affine group scheme on an affine scheme arises in this way from exactly one
comodule algebra structure, because the spectrum functor is fully faithful and monoidal.

The group scheme `Spec H` is `(hopfSpec _).obj (op (.of R H))`. Its underlying scheme over `Spec R`
is by definition `(algSpec _).obj (op (.of R H))`, with the monoid structure that the monoidal
functor `algSpec` gives. The statements use the first form and the proofs the second one.

## Main declarations

* `TauCeti.ComoduleAlgebra.specModObj`: the action of `Spec H` on `Spec A` of a coaction.
* `TauCeti.ComoduleAlgebra.specModObj_smul_map`: this action on points with values in an algebra.
* `TauCeti.ComoduleAlgebra.specModObj_isModHom_iff`: a morphism of affine schemes is equivariant if
  and only if the algebra homomorphism is colinear.
* `TauCeti.ComoduleAlgebra.specModObjEquiv`: actions of `Spec H` on `Spec A` are comodule algebra
  structures on `A`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, §1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u

noncomputable section

section Bialgebra

variable (R H A : Type u) [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

omit [ComoduleAlgebra R H A] in
variable {R H A} in
/-- The morphism `Spec A × Spec H ⟶ Spec A` of an algebra homomorphism `A → A ⊗ H`, in the opposite
category of algebras. -/
private def ofCoordinateMap (c : A →ₐ[R] A ⊗[R] H) :
    op (CommAlgCat.of R A) ⊗ op (CommAlgCat.of R H) ⟶ op (CommAlgCat.of R A) :=
  (CommAlgCat.ofHom c).op

omit [ComoduleAlgebra R H A] in
variable {R H A} in
private theorem unop_hom_ofCoordinateMap (c : A →ₐ[R] A ⊗[R] H) :
    (ofCoordinateMap c).unop.hom = c :=
  rfl

/-- The represented right action before conversion to a left action. -/
private def rightAction :
    op (CommAlgCat.of R A) ⊗ op (CommAlgCat.of R H) ⟶ op (CommAlgCat.of R A) :=
  ofCoordinateMap (coactAlgHom R H A)

omit [ComoduleAlgebra R H A] in
variable {R H A} in
/-- The unit law of a right action is the counit law of its coordinate map. -/
private theorem rightAction_one_iff (c : A →ₐ[R] A ⊗[R] H) :
    (op (CommAlgCat.of R A)) ◁ MonObj.one ≫ ofCoordinateMap c =
        (ρ_ (op (CommAlgCat.of R A))).hom ↔
      Coalgebra.counit.lTensor A ∘ₗ c.toLinearMap = (TensorProduct.mk R A R).flip 1 := by
  -- Opposite morphisms and their tensor unitors reduce to the coordinate algebra maps.
  refine ⟨fun h ↦ LinearMap.ext fun a ↦ ?_, fun h ↦ Quiver.Hom.unop_inj <|
    CommAlgCat.hom_ext <| AlgHom.ext fun a ↦ ?_⟩
  · exact AlgHom.congr_fun (congrArg (fun f ↦ f.unop.hom) h) a
  · exact LinearMap.congr_fun h a

omit [ComoduleAlgebra R H A] in
variable {R H A} in
/-- The associativity law of a right action is the coassociativity law of its coordinate map. -/
private theorem rightAction_mul_iff (c : A →ₐ[R] A ⊗[R] H) :
    (ofCoordinateMap c ▷ op (CommAlgCat.of R H)) ≫ ofCoordinateMap c =
        (α_ (op (CommAlgCat.of R A)) (op (CommAlgCat.of R H)) (op (CommAlgCat.of R H))).hom ≫
          (op (CommAlgCat.of R A)) ◁ MonObj.mul ≫ ofCoordinateMap c ↔
      TensorProduct.assoc R A H H ∘ₗ c.toLinearMap.rTensor H ∘ₗ c.toLinearMap =
        Coalgebra.comul.lTensor A ∘ₗ c.toLinearMap := by
  -- The opposite associator becomes the inverse tensor associator on coordinates.
  refine ⟨fun h ↦ LinearMap.ext fun a ↦ ?_, fun h ↦ Quiver.Hom.unop_inj <|
    CommAlgCat.hom_ext <| AlgHom.ext fun a ↦ ?_⟩
  · exact (LinearEquiv.eq_symm_apply (TensorProduct.assoc R A H H)).mp
      (AlgHom.congr_fun (congrArg (fun f ↦ f.unop.hom) h) a)
  · exact (LinearEquiv.eq_symm_apply (TensorProduct.assoc R A H H)).mpr
      (LinearMap.congr_fun h a)

private theorem rightAction_one :
    (op (CommAlgCat.of R A)) ◁ MonObj.one ≫ rightAction R H A =
      (ρ_ (op (CommAlgCat.of R A))).hom :=
  (rightAction_one_iff _).mpr <| by
    rw [toLinearMap_coactAlgHom, Comodule.lTensor_counit_comp_coact]

private theorem rightAction_mul :
    (rightAction R H A ▷ op (CommAlgCat.of R H)) ≫ rightAction R H A =
      (α_ (op (CommAlgCat.of R A)) (op (CommAlgCat.of R H))
        (op (CommAlgCat.of R H))).hom ≫
      (op (CommAlgCat.of R A)) ◁ MonObj.mul ≫ rightAction R H A :=
  (rightAction_mul_iff _).mpr <| by
    rw [toLinearMap_coactAlgHom, Comodule.coassoc]

private theorem lift_rightAction_one {Z : (CommAlgCat.{u} R)ᵒᵖ}
    (x : Z ⟶ op (CommAlgCat.of R A)) (e : Z ⟶ 𝟙_ _) :
    lift x (e ≫ MonObj.one) ≫ rightAction R H A = x := by
  have h := lift x e ≫= rightAction_one R H A
  simpa using h

private theorem lift_rightAction_mul {Z : (CommAlgCat.{u} R)ᵒᵖ}
    (x : Z ⟶ op (CommAlgCat.of R A))
    (g h : Z ⟶ op (CommAlgCat.of R H)) :
    lift (lift x g ≫ rightAction R H A) h ≫ rightAction R H A =
      lift x (g * h) ≫ rightAction R H A := by
  have h := lift (lift x g) h ≫= rightAction_mul R H A
  simpa only [Category.assoc, lift_whiskerRight_assoc,
    lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc, Hom.mul_def] using h

end Bialgebra

/-- Reuse Mathlib's braided spectrum functor with its bundled base fixed to `CommRingCat.of R`,
so instance search does not need to recover that bundled base from its carrier. -/
local instance algSpecBraided (R : Type u) [CommRing R] :
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).Braided :=
  AlgebraicGeometry.braidedAlgSpec

section Coordinate

variable (R H A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A]

section CoordinateModObj

variable [ComoduleAlgebra R H A]

/-- The left action on the opposite coordinate algebra, obtained from the right action by
inverting the group coordinate. -/
@[instance_reducible]
private def coordinateModObj :
    ModObj (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) where
  smul := lift (snd _ _) (fst _ _)⁻¹ ≫ rightAction R H A
  one_smul := by
    -- The self-action of the monoidal category is its tensor product.
    change (MonObj.one ▷ op (CommAlgCat.of R A)) ≫ _ = (λ_ _).hom
    simp only [comp_lift_assoc, GrpObj.comp_inv, whiskerRight_snd, whiskerRight_fst]
    rw [Hom.inv_def, Category.assoc, GrpObj.one_inv]
    simpa only [leftUnitor_hom] using
      lift_rightAction_one R H A (snd (𝟙_ _) _) (fst (𝟙_ _) _)
  mul_smul := by
    -- Expose the self-action associator before using cartesian projection laws.
    change (MonObj.mul ▷ op (CommAlgCat.of R A)) ≫ _ =
      (α_ _ _ _).hom ≫ (op (CommAlgCat.of R H)) ◁ _ ≫ _
    simp only [comp_lift_assoc, whiskerRight_snd, whiskerRight_fst,
      GrpObj.comp_inv, whiskerLeft_fst, whiskerLeft_snd,
      associator_hom_fst, associator_hom_snd_fst, associator_hom_snd_snd]
    have hmul : fst (op (CommAlgCat.of R H) ⊗ op (CommAlgCat.of R H))
        (op (CommAlgCat.of R A)) ≫ MonObj.mul =
        (fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _) := by
      rw [← MonObj.comp_mul, MonObj.mul_eq_mul]
    rw [hmul]
    rw [mul_inv_rev]
    exact (lift_rightAction_mul R H A (snd _ _)
      (fst _ _ ≫ snd _ _)⁻¹ (fst _ _ ≫ fst _ _)⁻¹).symm

/-- The right action is recovered from the left action by inverting the group coordinate again. -/
private theorem rightSMul_coordinateModObj :
    letI := coordinateModObj R H A
    ModObj.rightSMul (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) =
      rightAction R H A := by
  let := coordinateModObj R H A
  rw [ModObj.rightSMul_def, Hom.smul_def]
  -- Unfold the action morphism of `coordinateModObj`.
  change lift _ _ ≫ lift (snd _ _) (fst _ _)⁻¹ ≫ rightAction R H A = _
  simp only [comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst, inv_inv, lift_fst_snd,
    Category.id_comp]

end CoordinateModObj

section OfModObj

variable {R H A}
variable [ModObj (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))]

variable (R H A) in
/-- The coordinate map of the right action of a left action on the opposite coordinate algebra. -/
private def coactOfModObj : A →ₐ[R] A ⊗[R] H :=
  (ModObj.rightSMul (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))).unop.hom

variable (R H A) in
private theorem ofCoordinateMap_coactOfModObj :
    ofCoordinateMap (coactOfModObj R H A) =
      ModObj.rightSMul (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) :=
  rfl

variable (R H A) in
/-- The comodule algebra of a left action on the opposite coordinate algebra. -/
@[instance_reducible]
private def ofModObj : ComoduleAlgebra R H A where
  coact := (coactOfModObj R H A).toLinearMap
  coassoc := (rightAction_mul_iff (coactOfModObj R H A)).mp <| by
    rw [ofCoordinateMap_coactOfModObj]
    exact ModObj.rightSMul_whiskerRight_comp_rightSMul _ _
  lTensor_counit_comp_coact :=
    (rightAction_one_iff (coactOfModObj R H A)).mp <| by
      rw [ofCoordinateMap_coactOfModObj]
      exact ModObj.whiskerLeft_one_comp_rightSMul _ _
  coact_one := map_one (coactOfModObj R H A)
  coact_mul := map_mul (coactOfModObj R H A)

variable (R H A) in
private theorem rightAction_ofModObj :
    letI := ofModObj R H A
    rightAction R H A =
      ModObj.rightSMul (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) := by
  let := ofModObj R H A
  have h : coactAlgHom R H A = coactOfModObj R H A := AlgHom.ext fun a ↦ coactAlgHom_apply a
  exact (congrArg ofCoordinateMap h).trans (ofCoordinateMap_coactOfModObj R H A)

end OfModObj

/-- Coactions are left actions on the opposite coordinate algebra. -/
private def coordinateModObjEquiv :
    ComoduleAlgebra R H A ≃ ModObj (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) where
  toFun _ := coordinateModObj R H A
  invFun _ := ofModObj R H A
  left_inv _ := by
    let := coordinateModObj R H A
    have h : coactOfModObj R H A = coactAlgHom R H A :=
      (congrArg (fun f ↦ f.unop.hom) (rightSMul_coordinateModObj R H A)).trans
        (unop_hom_ofCoordinateMap _)
    exact ComoduleAlgebra.ext <| Comodule.ext <| LinearMap.ext fun a ↦
      (AlgHom.congr_fun h a).trans (coactAlgHom_apply a)
  right_inv _ := by
    refine ModObj.ext _ _ ?_
    let := ofModObj R H A
    -- Unfold the action morphism of `coordinateModObj`.
    change lift (snd _ _) (fst _ _)⁻¹ ≫ rightAction R H A = _
    rw [rightAction_ofModObj, ModObj.comp_rightSMul, lift_snd, lift_fst, inv_inv,
      Hom.smul_def, lift_fst_snd, Category.id_comp]

end Coordinate

section Spec

variable (R H A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The native action on the relative spectrum of a commutative Hopf comodule algebra. -/
@[instance_reducible]
def specModObj :
    ModObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R H))).X
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) := by
  let := coordinateModObj R H A
  exact (AlgebraicGeometry.algSpec (CommRingCat.of R)).modObjObj
    (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))

/-- The action is the spectrum of the coaction after flipping and inverting its group leg. -/
theorem specModObj_smul :
    letI : ModObj
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
        specModObj R H A
    ModObj.smul
      (M := (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      (X := (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) =
      Functor.LaxMonoidal.μ (AlgebraicGeometry.algSpec (CommRingCat.of R))
        (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) ≫
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (lift (snd _ _) (fst _ _)⁻¹ ≫ (CommAlgCat.ofHom (coactAlgHom R H A)).op) := by
  let := coordinateModObj R H A
  exact (AlgebraicGeometry.algSpec (CommRingCat.of R)).modObjObj_smul
    (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))

/-- The action on algebra-valued points evaluates the original coaction against the inverse
group point. -/
theorem specModObj_smul_map (T : Type u) [CommRing T] [Algebra R T]
    (g : H →ₐ[R] T) (x : A →ₐ[R] T) :
    letI : ModObj
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
        specModObj R H A
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom g).op •
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom x).op =
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom ((Algebra.TensorProduct.lift x
        (g.comp (HopfAlgebra.antipodeAlgHom R H)) (fun _ _ ↦ Commute.all _ _)).comp
          (coactAlgHom R H A))).op := by
  let : ModObj
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
        specModObj R H A
  rw [Hom.smul_def, specModObj_smul, ← Category.assoc, Functor.Monoidal.lift_μ,
    ← Functor.map_comp]
  congr 1
  simp only [comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst]
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  simp only [unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp, CommAlgCat.lift_unop_hom,
    Hom.inv_def, CommAlgCat.inv_op_of_unop_hom, CommAlgCat.hom_ofHom]

variable {R H A} {B : Type u} [CommRing B] [Algebra R B] [ComoduleAlgebra R H B]

private theorem coordinateModObj_isModHom_iff (f : A →ₐ[R] B) :
    letI := coordinateModObj R H A
    letI := coordinateModObj R H B
    IsModHom (op (CommAlgCat.of R H)) (CommAlgCat.ofHom f).op ↔
      (coactAlgHom R H B).comp f =
        (Algebra.TensorProduct.map f (AlgHom.id R H)).comp (coactAlgHom R H A) := by
  let := coordinateModObj R H A
  let := coordinateModObj R H B
  trans rightAction R H B ≫ (CommAlgCat.ofHom f).op =
      ((CommAlgCat.ofHom f).op ▷ op (CommAlgCat.of R H)) ≫ rightAction R H A
  · refine ⟨fun h ↦ ?_, fun hright ↦ ⟨?_⟩⟩
    · rw [← rightSMul_coordinateModObj R H A,
        ← rightSMul_coordinateModObj R H B, ModObj.comp_rightSMul,
        whiskerRight_snd, whiskerRight_fst, ModObj.rightSMul_def, IsModHom.map_smul]
    · -- Express the two self-action maps using their cartesian product projections.
      change (lift (snd _ _) (fst _ _)⁻¹ ≫ rightAction R H B) ≫ _ =
        (op (CommAlgCat.of R H)) ◁ _ ≫ lift (snd _ _) (fst _ _)⁻¹ ≫ rightAction R H A
      simp only [Category.assoc, hright, lift_whiskerRight_assoc, comp_lift_assoc,
        GrpObj.comp_inv, whiskerLeft_snd, whiskerLeft_fst]
  · -- In the opposite category of algebras, the two composites are the two composites of algebra
    -- homomorphisms in the reverse order, and `f ▷ _` is `f ⊗ id`.
    exact ⟨fun h ↦ congrArg (fun g ↦ g.unop.hom) h,
      fun h ↦ Quiver.Hom.unop_inj (CommAlgCat.hom_ext h)⟩

/-- **Equivariant morphisms of affine schemes are colinear algebra homomorphisms.** -/
theorem specModObj_isModHom_iff (f : A →ₐ[R] B) :
    letI := specModObj R H A
    letI := specModObj R H B
    IsModHom ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (op (CommHopfAlgCat.of R H))).X
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op) ↔
      (coactAlgHom R H B).comp f =
        (Algebra.TensorProduct.map f (AlgHom.id R H)).comp (coactAlgHom R H A) := by
  let := coordinateModObj R H A
  let := coordinateModObj R H B
  let _ := (AlgebraicGeometry.algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  exact ((AlgebraicGeometry.algSpec (CommRingCat.of R)).isModHom_map_iff
    (op (CommAlgCat.of R H)) (CommAlgCat.ofHom f).op).trans (coordinateModObj_isModHom_iff f)

end Spec

variable (R H A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

/-- **Actions of an affine group scheme on an affine scheme are coactions.** The left actions of
`Spec H` on `Spec A` over `Spec R` are the right `H`-comodule algebra structures on `A`. -/
def specModObjEquiv :
    ComoduleAlgebra R H A ≃
      ModObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
  (coordinateModObjEquiv R H A).trans <|
    (AlgebraicGeometry.algSpec.fullyFaithful (R := CommRingCat.of R)).modObjEquiv
      (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))

/-- The action attached to a coaction by `specModObjEquiv` is `specModObj`. -/
theorem specModObjEquiv_apply (c : ComoduleAlgebra R H A) :
    specModObjEquiv R H A c = letI := c; specModObj R H A :=
  (AlgebraicGeometry.algSpec.fullyFaithful (R := CommRingCat.of R)).modObjEquiv_apply _ _
    (coordinateModObjEquiv R H A c)

/-- The coaction attached to the action `specModObj` is the original one. -/
theorem specModObjEquiv_symm_specModObj [c : ComoduleAlgebra R H A] :
    (specModObjEquiv R H A).symm (specModObj R H A) = c :=
  (Equiv.symm_apply_eq _).mpr (specModObjEquiv_apply R H A c).symm

end

end TauCeti.ComoduleAlgebra
