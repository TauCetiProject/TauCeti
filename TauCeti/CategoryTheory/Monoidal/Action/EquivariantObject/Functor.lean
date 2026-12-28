/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction.Functor

/-!
# Lax monoidal functors between categories of equivariant objects

Let a monoid `H` act on monoidal categories `C` and `D` by monoidal functors. Suppose that
`F : C ⥤ D` is lax monoidal and linear for these actions, and its lineators are monoidal
transformations. Then `F.mapEquivariantObject H` is lax monoidal for the tensor product of
equivariant objects. Its unit and tensor comparisons are those of `F`. If `F` is monoidal,
the induced functor is also monoidal.

## Main definitions

* `CategoryTheory.Functor.instLaxMonoidalMapEquivariantObject` gives the lax monoidal structure
  under `F.LaxMonoidal`.
* `CategoryTheory.Functor.instMonoidalMapEquivariantObject` extends it under `F.Monoidal`.

## Main results

* Under `F.LaxMonoidal`, `CategoryTheory.Functor.mapEquivariantObject_ε_hom` and
  `mapEquivariantObject_μ_hom` identify the underlying unit and tensor comparisons.
* Under `F.Monoidal`, `CategoryTheory.Functor.mapEquivariantObject_η_hom` and
  `mapEquivariantObject_δ_hom` identify the underlying inverse comparisons.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Definitions 2.7.1 and 2.7.2, and §4.15.
-/

public section

namespace CategoryTheory.Functor

open TauCeti TauCeti.TensorAction MonoidalCategory MonoidalLeftAction

variable {H C D : Type*} [Monoid H] [Category* C] [MonoidalCategory C] [Category* D]
  [MonoidalCategory D] [MonoidalLeftAction (Discrete H) C] [MonoidalLeftAction (Discrete H) D]
  [TensorAction (Discrete H) C] [TensorAction (Discrete H) D]
  (F : C ⥤ D)

section

variable [F.LaxMonoidal] [F.LeftLinear (Discrete H)] [IsTensorLinear (Discrete H) F]

/-- The tensor comparison of `F` commutes with the equivariant structures. -/
private theorem μ_comm (X Y : EquivariantObject H C) (c : Discrete H) :
    c ⊴ₗ LaxMonoidal.μ F X.obj Y.obj ≫ LaxLeftLinear.μₗ F c (X.obj ⊗ Y.obj) ≫
        F.map ((actionTensorObjIso c X.obj Y.obj).hom ≫ ((X.iso c).hom ⊗ₘ (Y.iso c).hom)) =
      ((actionTensorObjIso c (F.obj X.obj) (F.obj Y.obj)).hom ≫
        ((LaxLeftLinear.μₗ F c X.obj ≫ F.map (X.iso c).hom) ⊗ₘ
          (LaxLeftLinear.μₗ F c Y.obj ≫ F.map (Y.iso c).hom))) ≫
        LaxMonoidal.μ F X.obj Y.obj := by
  rw [F.map_comp, IsTensorLinear.actionHomRight_μ_comp_μₗ_assoc, Category.assoc,
    ← tensorHom_comp_tensorHom, Category.assoc, LaxMonoidal.μ_natural]

/-- The lax comparisons of a tensor linear functor descend to equivariant objects. -/
instance instLaxMonoidalMapEquivariantObject : (F.mapEquivariantObject H).LaxMonoidal where
  -- The equivariant structures of the mapped objects and their tensor unfold to
  -- the composites in μ_comm. The expected type in the tactic block fixes those objects.
  -- The unit structure is the action unit comparison.
  ε := ⟨LaxMonoidal.ε F, fun c ↦ IsTensorLinear.actionHomRight_ε_comp_μₗ F c⟩
  μ X Y := ⟨LaxMonoidal.μ F X.obj Y.obj, fun c ↦ by exact μ_comm F X Y c⟩
  -- The underlying maps of compositions, whiskerings, associators and unitors
  -- are the corresponding maps in D, so the laws follow from those of F.
  μ_natural_left f X' :=
    EquivariantObject.hom_ext (LaxMonoidal.μ_natural_left F f.hom X'.obj)
  μ_natural_right X' f :=
    EquivariantObject.hom_ext (LaxMonoidal.μ_natural_right F X'.obj f.hom)
  associativity X Y Z :=
    EquivariantObject.hom_ext (LaxMonoidal.associativity F X.obj Y.obj Z.obj)
  left_unitality X := EquivariantObject.hom_ext (LaxMonoidal.left_unitality F X.obj)
  right_unitality X := EquivariantObject.hom_ext (LaxMonoidal.right_unitality F X.obj)

variable (H) in
/-- The unit comparison of `F.mapEquivariantObject H` is that of `F`. -/
@[simp]
theorem mapEquivariantObject_ε_hom :
    (LaxMonoidal.ε (F.mapEquivariantObject H)).hom = LaxMonoidal.ε F :=
  (rfl)

/-- The tensor comparison of `F.mapEquivariantObject H` is that of `F`. -/
@[simp]
theorem mapEquivariantObject_μ_hom (X Y : EquivariantObject H C) :
    (LaxMonoidal.μ (F.mapEquivariantObject H) X Y).hom = LaxMonoidal.μ F X.obj Y.obj :=
  (rfl)

end

section

variable [F.Monoidal] [F.LeftLinear (Discrete H)] [IsTensorLinear (Discrete H) F]

/-- A tensor functor that commutes with the actions induces a tensor functor on equivariant
objects. The lax comparisons are the ones defined above. -/
noncomputable instance instMonoidalMapEquivariantObject : (F.mapEquivariantObject H).Monoidal := by
  -- The forgetful functor maps each comparison to its underlying morphism.
  let _ : IsIso (LaxMonoidal.ε (F.mapEquivariantObject H)) := by
    let _ : IsIso ((EquivariantObject.forget H D).map
        (LaxMonoidal.ε (F.mapEquivariantObject H))) :=
      (Monoidal.εIso F).isIso_hom
    exact isIso_of_reflects_iso _ (EquivariantObject.forget H D)
  let _ : ∀ X Y, IsIso (LaxMonoidal.μ (F.mapEquivariantObject H) X Y) := fun X Y ↦ by
    let _ : IsIso ((EquivariantObject.forget H D).map
        (LaxMonoidal.μ (F.mapEquivariantObject H) X Y)) :=
      (Monoidal.μIso F X.obj Y.obj).isIso_hom
    exact isIso_of_reflects_iso _ (EquivariantObject.forget H D)
  exact Monoidal.ofLaxMonoidal _

variable (H) in
/-- The inverse unit comparison of `F.mapEquivariantObject H` is that of `F`. -/
@[simp]
theorem mapEquivariantObject_η_hom :
    (OplaxMonoidal.η (F.mapEquivariantObject H)).hom = OplaxMonoidal.η F := by
  apply (cancel_mono (LaxMonoidal.ε F)).mp
  refine Eq.trans ?_ (Monoidal.η_ε F).symm
  have h := Monoidal.η_ε (F.mapEquivariantObject H)
  have underlying := congrArg EquivariantObject.Hom.hom h
  rw [EquivariantObject.comp_hom, EquivariantObject.id_hom,
    mapEquivariantObject_ε_hom] at underlying
  -- The underlying object of the mapped unit is its image under `F`.
  exact underlying

/-- The inverse tensor comparison of `F.mapEquivariantObject H` is that of `F`. -/
@[simp]
theorem mapEquivariantObject_δ_hom (X Y : EquivariantObject H C) :
    (OplaxMonoidal.δ (F.mapEquivariantObject H) X Y).hom = OplaxMonoidal.δ F X.obj Y.obj := by
  apply (cancel_mono (LaxMonoidal.μ F X.obj Y.obj)).mp
  refine Eq.trans ?_ (Monoidal.δ_μ F X.obj Y.obj).symm
  have h := Monoidal.δ_μ (F.mapEquivariantObject H) X Y
  have underlying := congrArg EquivariantObject.Hom.hom h
  rw [EquivariantObject.comp_hom, EquivariantObject.id_hom,
    mapEquivariantObject_μ_hom] at underlying
  -- The underlying object of the mapped tensor product is its image under `F`.
  exact underlying

end

end CategoryTheory.Functor
