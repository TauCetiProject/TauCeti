/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction.Basic

/-!
# Lax monoidal functors that are lax linear for tensor actions

Let a monoidal category `S` act on monoidal categories `C` and `D` by monoidal functors. Let
`F : C ⥤ D` be lax monoidal and lax linear, with lineators `s ⊙ₗ F X ⟶ F (s ⊙ₗ X)`. We call `F`
tensor linear if the lineator of each `s : S` is a monoidal transformation. This condition
expresses compatibility with the tensor comparisons
`s ⊙ₗ (X ⊗ Y) ≅ (s ⊙ₗ X) ⊗ (s ⊙ₗ Y)` and the unit comparisons `s ⊙ₗ 𝟙_ ≅ 𝟙_` of the two actions.
If `F` is monoidal and its lineators are invertible (`F.LeftLinear S`), tensor linearity says
that `F` commutes with the actions as a monoidal functor.

## Main definitions

* `CategoryTheory.Functor.IsTensorLinear`: the lineators of `F` are monoidal transformations.

## Main results

* `CategoryTheory.Functor.IsTensorLinear.actionHomRight_μ_comp_μₗ` and `actionHomRight_ε_comp_μₗ`:
  the compatibility of the lineators with the tensor and the unit comparisons.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Definition 2.7.1 and §4.15.
-/

public section

namespace CategoryTheory.Functor

open TauCeti TauCeti.TensorAction MonoidalCategory MonoidalLeftAction

variable {S C D : Type*} [Category* S] [MonoidalCategory S] [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D] [MonoidalLeftAction S C] [MonoidalLeftAction S D]
  [TensorAction S C] [TensorAction S D]

variable (S) in
/-- A lax monoidal functor that is lax linear for actions of `S` by monoidal functors is *tensor
linear* if its lineators are monoidal transformations. If `F` is monoidal and `S = Discrete G` for a
group `G`, this says that `F` commutes with the actions of `G` as a monoidal functor. -/
class IsTensorLinear (F : C ⥤ D) [F.LaxMonoidal] [F.LaxLeftLinear S] : Prop where
  /-- The lineators at each `s : S` are a monoidal transformation. -/
  isMonoidal_lineator (F) (s : S) : NatTrans.IsMonoidal (LaxLeftLinear.lineator F s)

attribute [instance] IsTensorLinear.isMonoidal_lineator

namespace IsTensorLinear

variable (F : C ⥤ D) [F.LaxMonoidal] [F.LaxLeftLinear S] (s : S)

/-- The tensor axiom for the lineator expressed using the action isomorphisms. -/
private theorem tensor_iff (X Y : C) :
    (LaxMonoidal.μ (F ⋙ actionLeft D s) X Y ≫
      (LaxLeftLinear.lineator F s).app (X ⊗ Y) =
        ((LaxLeftLinear.lineator F s).app X ⊗ₘ (LaxLeftLinear.lineator F s).app Y) ≫
          LaxMonoidal.μ (actionLeft C s ⋙ F) X Y) ↔
    s ⊴ₗ LaxMonoidal.μ F X Y ≫ LaxLeftLinear.μₗ F s (X ⊗ Y) ≫
        F.map (actionTensorObjIso s X Y).hom =
      (actionTensorObjIso s (F.obj X) (F.obj Y)).hom ≫
        (LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫ LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y) := by
  -- The object and map of actionLeft are the action on objects and morphisms.
  rw [LaxMonoidal.comp_μ, LaxMonoidal.comp_μ]
  simp only [LaxLeftLinear.lineator_app, ← actionTensorObjIso_inv]
  let a := actionTensorObjIso s (F.obj X) (F.obj Y)
  let b := F.mapIso (actionTensorObjIso s X Y)
  let p := s ⊴ₗ LaxMonoidal.μ F X Y
  let q := LaxLeftLinear.μₗ F s (X ⊗ Y)
  let r := LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y
  let t := LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y)
  change ((a.inv ≫ p) ≫ q = r ≫ t ≫ b.inv) ↔ p ≫ q ≫ b.hom = a.hom ≫ r ≫ t
  rw [Category.assoc a.inv p q, ← Category.assoc r t b.inv, a.inv_comp_eq]
  rw [← Category.assoc a.hom (r ≫ t) b.inv, b.eq_comp_inv, Category.assoc p q b.hom]

/-- The unit axiom for the lineator expressed using the action isomorphisms. -/
private theorem unit_iff :
    (LaxMonoidal.ε (F ⋙ actionLeft D s) ≫ (LaxLeftLinear.lineator F s).app (𝟙_ C) =
      LaxMonoidal.ε (actionLeft C s ⋙ F)) ↔
    s ⊴ₗ LaxMonoidal.ε F ≫ LaxLeftLinear.μₗ F s (𝟙_ C) ≫ F.map (actionTensorUnitIso C s).hom =
      (actionTensorUnitIso D s).hom ≫ LaxMonoidal.ε F := by
  -- The object and map of actionLeft are the action on objects and morphisms.
  rw [LaxMonoidal.comp_ε, LaxMonoidal.comp_ε, LaxLeftLinear.lineator_app, ← actionTensorUnitIso_inv,
    ← actionTensorUnitIso_inv]
  let a := actionTensorUnitIso D s
  let b := F.mapIso (actionTensorUnitIso C s)
  let p := s ⊴ₗ LaxMonoidal.ε F
  let q := LaxLeftLinear.μₗ F s (𝟙_ C)
  let r := LaxMonoidal.ε F
  change ((a.inv ≫ p) ≫ q = r ≫ b.inv) ↔ p ≫ q ≫ b.hom = a.hom ≫ r
  rw [Category.assoc a.inv p q, a.inv_comp_eq, ← Category.assoc a.hom r b.inv]
  rw [b.eq_comp_inv, Category.assoc p q b.hom]

variable [IsTensorLinear S F]

/-- The lineators are compatible with the tensor comparisons of the actions. -/
@[reassoc]
theorem actionHomRight_μ_comp_μₗ (X Y : C) :
    s ⊴ₗ LaxMonoidal.μ F X Y ≫ LaxLeftLinear.μₗ F s (X ⊗ Y) ≫
        F.map (actionTensorObjIso s X Y).hom =
      (actionTensorObjIso s (F.obj X) (F.obj Y)).hom ≫
        (LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫ LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y) :=
  (tensor_iff F s X Y).mp (NatTrans.IsMonoidal.tensor (τ := LaxLeftLinear.lineator F s) X Y)

/-- The lineators are compatible with the unit comparisons of the actions. -/
@[reassoc]
theorem actionHomRight_ε_comp_μₗ :
    s ⊴ₗ LaxMonoidal.ε F ≫ LaxLeftLinear.μₗ F s (𝟙_ C) ≫ F.map (actionTensorUnitIso C s).hom =
      (actionTensorUnitIso D s).hom ≫ LaxMonoidal.ε F :=
  (unit_iff F s).mp (NatTrans.IsMonoidal.unit (τ := LaxLeftLinear.lineator F s))

end IsTensorLinear

/-- The constructor of `IsTensorLinear` from the compatibility of the lineators with the comparisons
of the two actions. -/
theorem IsTensorLinear.of_comp_μₗ (F : C ⥤ D) [F.LaxMonoidal] [F.LaxLeftLinear S]
    (tensor : ∀ (s : S) (X Y : C),
      s ⊴ₗ LaxMonoidal.μ F X Y ≫ LaxLeftLinear.μₗ F s (X ⊗ Y) ≫
          F.map (actionTensorObjIso s X Y).hom =
        (actionTensorObjIso s (F.obj X) (F.obj Y)).hom ≫
          (LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫ LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y))
    (unit : ∀ s : S,
      s ⊴ₗ LaxMonoidal.ε F ≫ LaxLeftLinear.μₗ F s (𝟙_ C) ≫ F.map (actionTensorUnitIso C s).hom =
        (actionTensorUnitIso D s).hom ≫ LaxMonoidal.ε F) :
    IsTensorLinear S F where
  isMonoidal_lineator s :=
    { unit := (IsTensorLinear.unit_iff F s).mpr (unit s)
      tensor X Y := (IsTensorLinear.tensor_iff F s X Y).mpr (tensor s X Y) }

end CategoryTheory.Functor
