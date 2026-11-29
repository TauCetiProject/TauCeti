/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.Combinatorics.PlanarMatching.Duality
public import TauCeti.Combinatorics.PlanarMatching.Rigid
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Pivotal structure of the Temperley–Lieb diagram category

The rigid monoidal category `TauCeti.TLDiagCat` carries a trivial pivotal structure in which
every object equals its own dual (`Xᘁ = X`, `ᘁX = X`) and the pivotal isomorphism at every object
is the identity (`TauCeti.TLDiagCat.pivotalIsoApp_eq_refl`).

Both the right and left adjoint mates of a morphism `f : X ⟶ Y` coincide with its 180-degree
rotation `TLDiagram.verticalReflect X.as Y.as (TLDiagram.reflect X.as Y.as f.diagram)`
(`TauCeti.TLDiagCat.diagram_rightAdjointMate`,
`TauCeti.TLDiagCat.leftAdjointMate_eq_rightAdjointMate`),
so taking the right adjoint mate twice is the identity
(`TauCeti.TLDiagCat.rightAdjointMate_rightAdjointMate`). The dual tensor comparison
`rightDualTensorIso X Y` is the equality-induced isomorphism from `Nat.add_comm X.as Y.as`
(`TauCeti.TLDiagCat.rightDualTensorIso_eq`), and the dual unit comparison
`rightDualUnitIso TLDiagCat` is the identity isomorphism
(`TauCeti.TLDiagCat.rightDualUnitIso_eq`), so the double dual tensor and unit comparisons are
identities.

## Main definitions

* `PivotalCategory TauCeti.TLDiagCat`: the trivial pivotal structure on `TLDiagCat`.

## Main results

* `TauCeti.TLDiagCat.diagram_rightAdjointMate`,
  `TauCeti.TLDiagCat.leftAdjointMate_eq_rightAdjointMate`,
  `TauCeti.TLDiagCat.diagram_leftAdjointMate`: both adjoint mates equal 180-degree rotation.
* `TauCeti.TLDiagCat.rightAdjointMate_rightAdjointMate`: taking the right adjoint mate twice is the
  identity on morphisms.
* `TauCeti.TLDiagCat.rightDualTensorIso_eq`, `TauCeti.TLDiagCat.rightDualUnitIso_eq`: the dual
  monoidal comparisons are equality-induced.
* `TauCeti.TLDiagCat.pivotalIsoApp_eq_refl`: the pivotal isomorphism at every object is `Iso.refl`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

namespace TauCeti

namespace TLDiagCat

/-! ### Adjoint mates and dual comparisons -/

/-- The right adjoint mate `fᘁ` of `f : X ⟶ Y` has underlying diagram the 180-degree rotation
`TLDiagram.verticalReflect X.as Y.as (TLDiagram.reflect X.as Y.as f.diagram)`. -/
theorem diagram_rightAdjointMate {X Y : TLDiagCat} (f : X ⟶ Y) :
    (fᘁ).diagram = TLDiagram.verticalReflect X.as Y.as (TLDiagram.reflect X.as Y.as f.diagram) := by
  have h : fᘁ = (ρ_ Y).inv ≫
      (Y ◁ (η_ X X ≫ f ▷ X) ≫ (α_ Y Y X).inv ≫ ε_ Y Y ▷ X) ≫ (λ_ X).hom := by
    simp only [rightAdjointMate, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl
  rw [h, rightUnitor_inv, associator_inv, leftUnitor_hom, diagram_eqToHom_comp,
    diagram_comp_eqToHom, TLDiagram.cast_cast, diagram_comp, diagram_eqToHom_comp,
    diagram_whiskerLeft, diagram_comp, diagram_whiskerRight, diagram_whiskerRight,
    diagram_coevaluation, diagram_evaluation]
  exact TLDiagram.rightMate_eq f.diagram

/-- Isolates the definitional identifications `Xᘁ = X` and `Yᘁ = Y` in the diagram of `(fᘁ)ᘁ` so
that `TLDiagram.verticalReflect_verticalReflect` and `TLDiagram.reflect_reflect` can rewrite
without type mismatches in the dependent `TLDiagram` indices. -/
private theorem diagram_rightAdjointMate_rightAdjointMate {X Y : TLDiagCat} (f : X ⟶ Y) :
    ((fᘁ)ᘁ).diagram = TLDiagram.verticalReflect Y.as X.as (TLDiagram.reflect Y.as X.as
      (TLDiagram.verticalReflect X.as Y.as (TLDiagram.reflect X.as Y.as f.diagram))) := by
  rw [diagram_rightAdjointMate, diagram_rightAdjointMate]
  rfl

/-- Taking the right adjoint mate twice is the identity on morphisms of `TLDiagCat`. -/
@[simp]
theorem rightAdjointMate_rightAdjointMate {X Y : TLDiagCat} (f : X ⟶ Y) : (fᘁ)ᘁ = f := by
  refine hom_ext ?_
  rw [diagram_rightAdjointMate_rightAdjointMate, ← TLDiagram.reflect_verticalReflect,
    TLDiagram.verticalReflect_verticalReflect, TLDiagram.reflect_reflect]

/-- In `TLDiagCat`, the left and right adjoint mates of every morphism coincide. -/
@[simp]
theorem leftAdjointMate_eq_rightAdjointMate {X Y : TLDiagCat} (f : X ⟶ Y) : (ᘁf) = fᘁ := by
  calc (ᘁf) = (ᘁ((fᘁ)ᘁ)) := by rw [rightAdjointMate_rightAdjointMate]
    _ = fᘁ := leftAdjointMate_rightAdjointMate (fᘁ)

/-- The left adjoint mate `ᘁf` of `f : X ⟶ Y` is also the 180-degree rotation of `f`. -/
theorem diagram_leftAdjointMate {X Y : TLDiagCat} (f : X ⟶ Y) :
    (ᘁf).diagram = TLDiagram.verticalReflect X.as Y.as (TLDiagram.reflect X.as Y.as f.diagram) := by
  rw [leftAdjointMate_eq_rightAdjointMate, diagram_rightAdjointMate]

/-- Isolates the definitional identifications `Xᘁ = X` and `Yᘁ = Y` in the tensor pairing
evaluation `ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)` so `ExactPairing.tensor_evaluation` applies directly. -/
private theorem tensor_evaluation_rightDual (X Y : TLDiagCat) :
    @ExactPairing.evaluation TLDiagCat _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
      @ExactPairing.evaluation TLDiagCat _ _ (X ⊗ Y) (Y ⊗ X) ExactPairing.tensor := rfl

/-- Isolates the definitional identification `Zᘁ = Z` in the evaluation `ε_ Z Zᘁ`. -/
private theorem evaluation_rightDual (Z : TLDiagCat) :
    @ExactPairing.evaluation TLDiagCat _ _ Z Zᘁ (RightRigidCategory.rightDual Z).exact =
      ε_ Z Z := rfl

/-- The dual tensor comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` is the equality-induced isomorphism from
`Nat.add_comm X.as Y.as`. -/
theorem rightDualTensorIso_eq (X Y : TLDiagCat) :
    rightDualTensorIso X Y = eqToIso (congrArg of (Nat.add_comm X.as Y.as)) := by
  refine Iso.ext (rightHom_ext (X := X ⊗ Y) ?_)
  rw [rightDualTensorIso_hom_whiskerRight_evaluation]
  refine hom_ext ?_
  symm
  rw [eqToIso.hom, tensor_evaluation_rightDual, evaluation_rightDual]
  have hev : @ExactPairing.evaluation TLDiagCat _ _ (X ⊗ Y) (Y ⊗ X) ExactPairing.tensor =
      eqToHom (congrArg of (by omega : Y.as + X.as + (X.as + Y.as) =
        Y.as + (X.as + X.as + Y.as))) ≫
        Y ◁ (ε_ X X ▷ Y) ≫
        eqToHom (congrArg of (by omega : Y.as + (0 + Y.as) = Y.as + Y.as)) ≫
        ε_ Y Y := by
    simp [ExactPairing.tensor_evaluation, monoidalComp, associator_hom, associator_inv,
      leftUnitor_hom, whiskerLeft_eqToHom, eqToHom_trans]
  rw [hev, ← Category.assoc (eqToHom _ ▷ _), eqToHom_whiskerRight,
    eqToHom_trans, diagram_eqToHom_comp, diagram_comp, diagram_eqToHom_comp, diagram_whiskerLeft,
    diagram_whiskerRight, diagram_evaluation, diagram_evaluation,
    TLDiagram.id_tensor_nestedCap_comp_nestedCap, TLDiagram.cast_cast, diagram_evaluation]
  have hcap : ∀ {a b : ℕ} (h : a = b),
      TLDiagram.cast (by omega : a + a = b + b) rfl (TLDiagram.nestedCap a) =
        TLDiagram.nestedCap b := fun h => by subst h; simp
  exact hcap (Nat.add_comm Y.as X.as)

/-- Isolates the definitional identification `(𝟙_ TLDiagCat)ᘁ = of 0` in the ambient unit
evaluation morphism so `evaluation_zero` applies without a dependent `Hom` index mismatch. -/
private theorem evaluation_unit_rightDual :
    @ExactPairing.evaluation TLDiagCat _ _ (𝟙_ TLDiagCat) _
        (RightRigidCategory.rightDual (𝟙_ TLDiagCat)).exact =
      ε_ (of 0) (of 0) := rfl

/-- The canonical identification `(𝟙_ TLDiagCat)ᘁ ≅ 𝟙_ TLDiagCat` is the identity isomorphism. -/
theorem rightDualUnitIso_eq :
    rightDualUnitIso TLDiagCat = Iso.refl (𝟙_ TLDiagCat) := by
  refine Iso.ext
    (@rightHom_ext TLDiagCat _ _ (𝟙_ TLDiagCat) (𝟙_ TLDiagCat) (𝟙_ TLDiagCat) exactPairingUnit _ _
      ?_)
  rw [rightDualUnitIso_hom]
  refine (rightDualIso_hom_whiskerRight_evaluation
    (RightRigidCategory.rightDual (𝟙_ TLDiagCat)).exact exactPairingUnit).trans ?_
  rw [evaluation_unit_rightDual, evaluation_zero, Iso.refl_hom, id_whiskerRight, Category.id_comp,
    ExactPairing.unit_evaluation, rightUnitor_hom]
  simp

/-! ### Pivotal structure -/

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- Isolates the definitional identifications `Xᘁᘁ = X` and `Yᘁᘁ = Y` in the naturality square of
the trivial pivotal isomorphism, where `eqToIso rfl : X ≅ (doubleRightDualFunctor TLDiagCat).obj X`
reduces to the identity morphism. -/
private theorem pivotalIso_naturality {X Y : TLDiagCat} (f : X ⟶ Y) :
    (𝟭 TLDiagCat).map f ≫ (eqToIso (rfl : (𝟭 TLDiagCat).obj Y =
        (doubleRightDualFunctor TLDiagCat).obj Y)).hom =
      (eqToIso (rfl : (𝟭 TLDiagCat).obj X = (doubleRightDualFunctor TLDiagCat).obj X)).hom ≫
        (doubleRightDualFunctor TLDiagCat).map f := by
  rw [doubleRightDualFunctor_map, rightAdjointMate_rightAdjointMate, Functor.id_map,
    eqToIso.hom, eqToIso.hom, eqToHom_refl, eqToHom_refl]
  exact (Category.comp_id f).trans (Category.id_comp f).symm

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- Isolates the definitional identification `(𝟙_ TLDiagCat)ᘁᘁ = 𝟙_ TLDiagCat` and the ambient
right-dual pairing on `𝟙_ TLDiagCat` in the unit axiom of `pivotalIso_isMonoidal`. -/
private theorem unit_pivotalIso_isMonoidal :
    ε (𝟭 TLDiagCat) ≫ (eqToIso (rfl : (𝟭 TLDiagCat).obj (𝟙_ TLDiagCat) =
        (doubleRightDualFunctor TLDiagCat).obj (𝟙_ TLDiagCat))).hom =
      ε (doubleRightDualFunctor TLDiagCat) := by
  rw [doubleRightDualFunctor_ε_eq_rightAdjointMate, ← rightDualUnitIso_inv,
    ← rightDualUnitIso_hom, rightDualUnitIso_eq, Functor.LaxMonoidal.id_ε, eqToIso.hom,
    eqToHom_refl, Iso.refl_hom, Iso.refl_inv]
  have hunit : 𝟙 (𝟙_ TLDiagCat) =
      @rightAdjointMate TLDiagCat _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual (𝟙_ TLDiagCat)) (𝟙 (𝟙_ TLDiagCat)) :=
    (@rightAdjointMate_id TLDiagCat _ _ (𝟙_ TLDiagCat)
      (RightRigidCategory.rightDual (𝟙_ TLDiagCat))).symm
  exact (Category.id_comp _).trans
    ((Category.id_comp _).symm.trans (congrArg (𝟙 (𝟙_ TLDiagCat) ≫ ·) hunit))

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- Isolates the definitional identifications `(X ⊗ Y)ᘁᘁ = X ⊗ Y`, `Xᘁᘁ = X`, and `Yᘁᘁ = Y` in
the tensor axiom of `pivotalIso_isMonoidal`. -/
private theorem tensor_pivotalIso_isMonoidal (X Y : TLDiagCat) :
    μ (𝟭 TLDiagCat) X Y ≫ (eqToIso (rfl : (𝟭 TLDiagCat).obj (X ⊗ Y) =
        (doubleRightDualFunctor TLDiagCat).obj (X ⊗ Y))).hom =
      ((eqToIso (rfl : (𝟭 TLDiagCat).obj X = (doubleRightDualFunctor TLDiagCat).obj X)).hom ⊗ₘ
          (eqToIso (rfl : (𝟭 TLDiagCat).obj Y =
            (doubleRightDualFunctor TLDiagCat).obj Y)).hom) ≫
        μ (doubleRightDualFunctor TLDiagCat) X Y := by
  rw [doubleRightDualFunctor_μ, Functor.LaxMonoidal.id_μ, eqToIso.hom, eqToIso.hom, eqToIso.hom,
    eqToHom_refl, eqToHom_refl, eqToHom_refl, id_tensorHom_id]
  have hrhs : (rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ =
      𝟙 (X ⊗ Y) := by
    rw [rightDualTensorIso_eq, rightDualTensorIso_eq, eqToIso.inv, eqToIso.hom,
      CategoryTheory.rightAdjointMate_eqToHom, eqToHom_trans, eqToHom_refl]
    rfl
  rw [Category.id_comp]
  exact (Category.comp_id _).symm.trans (congrArg (𝟙 (X ⊗ Y) ≫ ·) hrhs.symm)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- `TLDiagCat` is a **pivotal category**, with trivial pivotal isomorphism `φ_X = 𝟙 X`. -/
noncomputable instance : PivotalCategory TLDiagCat where
  pivotalIso :=
    NatIso.ofComponents
      (fun X => eqToIso (rfl : (𝟭 TLDiagCat).obj X = (doubleRightDualFunctor TLDiagCat).obj X))
      fun f => by exact pivotalIso_naturality f
  pivotalIso_isMonoidal :=
    { unit := by
        simp only [NatIso.ofComponents_hom_app]
        exact unit_pivotalIso_isMonoidal
      tensor := fun X Y => by
        simp only [NatIso.ofComponents_hom_app]
        exact tensor_pivotalIso_isMonoidal X Y }

/-- Every component of the pivotal isomorphism on `TLDiagCat` is the identity isomorphism. -/
@[simp]
theorem pivotalIsoApp_eq_refl (X : TLDiagCat) : pivotalIsoApp X = Iso.refl X := by
  refine Iso.ext ?_
  have h : (PivotalCategory.pivotalIso (C := TLDiagCat)).hom.app X =
      (eqToIso (rfl : (𝟭 TLDiagCat).obj X = (doubleRightDualFunctor TLDiagCat).obj X)).hom :=
    NatIso.ofComponents_hom_app (F := 𝟭 TLDiagCat) (G := doubleRightDualFunctor TLDiagCat)
      (fun X => eqToIso (rfl : (𝟭 TLDiagCat).obj X = (doubleRightDualFunctor TLDiagCat).obj X))
      (fun f => pivotalIso_naturality f) X
  rw [← pivotalIso_hom_app, h, eqToIso.hom, eqToHom_refl]
  dsimp only [Functor.id_obj]
  exact (Iso.refl_hom X).symm

end TLDiagCat

end TauCeti
