/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Map.Functoriality

/-!
# Transport of categories of module objects by a tensor action

Let a monoidal category `S` act on a monoidal category `C` by monoidal functors, and let `A` be a
monoid object of `C`. Each `s : S` sends `A`-modules to modules over the monoid object `s ⊙ₗ A`.
This file records that these functors are compatible with the tensor product of `S`, and that they
are equivalences if `S` is the discrete monoidal category of a group.

## Main declarations

* `TauCeti.actionModTensorIso`: transport by `s ⊗ t` is transport by `t`, then transport by `s`,
  then restriction of scalars along the associator of the action.
* `TauCeti.actionModUnitNatIso`: transport by the unit of `S` is restriction of scalars along the
  unitor of the action.
* `TauCeti.actionModBaseEquivalence`: the action equivalence with both action functors explicit.
* `TauCeti.actionModEquivalence`: for a group `G`, the equivalence `Mod C A ≌ Mod C (g ⊙ₗ A)`.
-/

public section

universe v₁ v₂ u₁ u₂

namespace TauCeti

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction _root_.CategoryTheory.MonObj
  _root_.CategoryTheory.Functor
open scoped _root_.CategoryTheory.Obj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

section

variable {S : Type u₂} [Category.{v₂} S] [MonoidalCategory S] [MonoidalLeftAction S C]
  [TensorAction S C]

/-- Transport of modules by `s ⊗ t` is transport by `t`, then transport by `s`, then restriction
of scalars along the associator of the action. -/
def actionModTensorIso (s t : S) (A : C) [MonObj A] :
    haveI := (actionLeftTensorIso C s t).hom.isMonHom_app_comp A
    (actionLeft C (s ⊗ t)).mapMod A ≅
      ((actionLeft C t).mapMod A ⋙ (actionLeft C s).mapMod ((actionLeft C t).obj A)) ⋙
        Mod.comap (D := C) ((actionLeftTensorIso C s t).hom.app A :
          (actionLeft C (s ⊗ t)).obj A ⟶ (actionLeft C s).obj ((actionLeft C t).obj A)) :=
  mapModCompIso (actionLeftTensorIso C s t) A

/-- The underlying morphism of a component of `actionModTensorIso`. -/
@[simp]
theorem actionModTensorIso_hom_app_hom (s t : S) (A : C) [MonObj A]
    (M : Mod C A) : ((actionModTensorIso s t A).hom.app M).hom = (αₗ s t M.X).hom :=
  (mapModCompIso_hom_app_hom _ _ _).trans (actionLeftTensorIso_hom_app _ _ _ _)

/-- The underlying inverse morphism of a component of `actionModTensorIso`. -/
@[simp]
theorem actionModTensorIso_inv_app_hom (s t : S) (A : C) [MonObj A]
    (M : Mod C A) : ((actionModTensorIso s t A).inv.app M).hom = (αₗ s t M.X).inv :=
  (mapModCompIso_inv_app_hom _ _ _).trans (actionLeftTensorIso_inv_app _ _ _ _)

/-- Transport of modules by the unit of `S` is restriction of scalars along the unitor of the
action. -/
def actionModUnitNatIso (A : C) [MonObj A] :
    haveI := (actionUnitNatIso S C).hom.isMonHom_app_id A
    (actionLeft C (𝟙_ S)).mapMod A ≅
      Mod.comap (D := C)
        ((actionUnitNatIso S C).hom.app A : (actionLeft C (𝟙_ S)).obj A ⟶ A) :=
  mapModIsoComap (actionUnitNatIso S C) A

/-- The underlying morphism of a component of `actionModUnitNatIso`. -/
@[simp]
theorem actionModUnitNatIso_hom_app_hom (A : C) [MonObj A]
    (M : Mod C A) : ((actionModUnitNatIso (S := S) A).hom.app M).hom = (λₗ M.X).hom :=
  mapModIsoComap_hom_app_hom _ _ _

/-- The underlying inverse morphism of a component of `actionModUnitNatIso`. -/
@[simp]
theorem actionModUnitNatIso_inv_app_hom (A : C) [MonObj A]
    (M : Mod C A) : ((actionModUnitNatIso (S := S) A).inv.app M).hom = (λₗ M.X).inv :=
  mapModIsoComap_inv_app_hom _ _ _

end

section Group

variable {G : Type u₂} [Group G] [MonoidalLeftAction (Discrete G) C] [TensorAction (Discrete G) C]

variable (C) in
/-- The action equivalence with both functors given explicitly by the action of `g` and `g⁻¹`.
These projections must reduce in the types of modules over transported monoid objects. -/
-- Expose the projections for the dependent types of the unit and counit below.
@[expose, simps! functor inverse]
def actionModBaseEquivalence (g : G) : C ≌ C :=
  ((actionLeftEquivalence C g).changeFunctor
    (eqToIso (actionLeftEquivalence_functor C g))).changeInverse
      (eqToIso (actionLeftEquivalence_inverse C g))

/-- An element of a group acting on `C` by monoidal functors induces an equivalence from the
`A`-modules to the modules over its transport of `A`. -/
-- Expose the underlying functors in the types of the unit and counit components.
@[expose]
noncomputable def actionModEquivalence (g : G) (A : C) [MonObj A] :
    Mod C A ≌ Mod C ((actionLeft C (Discrete.mk g)).obj A) :=
  letI : (actionModBaseEquivalence C g).functor.Monoidal :=
    inferInstanceAs (actionLeft C (Discrete.mk g)).Monoidal
  letI := (actionModBaseEquivalence C g).inverseMonoidal
  (actionModBaseEquivalence C g).mapMod A

/-- The functor of `actionModEquivalence` is the functor on module objects induced by the action
functor. -/
@[simp]
theorem actionModEquivalence_functor (g : G) (A : C) [MonObj A] :
    (actionModEquivalence g A).functor = (actionLeft C (Discrete.mk g)).mapMod A :=
  (rfl)

/-- The inverse transports by `g⁻¹` and restricts scalars along the unit. -/
@[simp]
theorem actionModEquivalence_inverse (g : G) (A : C) [MonObj A] :
    letI : (actionModBaseEquivalence C g).functor.Monoidal :=
      inferInstanceAs (actionLeft C (Discrete.mk g)).Monoidal
    letI := (actionModBaseEquivalence C g).inverseMonoidal
    letI : (actionModBaseEquivalence C g).IsMonoidal := inferInstance
    (actionModEquivalence g A).inverse =
      (actionModBaseEquivalence C g).inverse.mapMod ((actionLeft C (Discrete.mk g)).obj A) ⋙
        Mod.comap (A := A) (B := (actionModBaseEquivalence C g).inverse.obj
          ((actionModBaseEquivalence C g).functor.obj A))
          ((actionModBaseEquivalence C g).toAdjunction.unit.app A) := by
  let : (actionModBaseEquivalence C g).functor.Monoidal :=
    inferInstanceAs (actionLeft C (Discrete.mk g)).Monoidal
  let := (actionModBaseEquivalence C g).inverseMonoidal
  exact Equivalence.mapMod_inverse (actionModBaseEquivalence C g) A

/-- The underlying hom of the unit at `M`. -/
@[simp]
theorem actionModEquivalence_unitIso_hom_app_hom (g : G) (A : C) [MonObj A]
    (M : Mod C A) :
    ((actionModEquivalence g A).unitIso.hom.app M).hom =
      (actionModBaseEquivalence C g).unitIso.hom.app M.X := by
  let : (actionModBaseEquivalence C g).functor.Monoidal :=
    inferInstanceAs (actionLeft C (Discrete.mk g)).Monoidal
  let := (actionModBaseEquivalence C g).inverseMonoidal
  exact Equivalence.mapMod_unitIso_hom_app_hom (actionModBaseEquivalence C g) A M

/-- The underlying inv of the unit at `M`. -/
@[simp]
theorem actionModEquivalence_unitIso_inv_app_hom (g : G) (A : C) [MonObj A]
    (M : Mod C A) :
    ((actionModEquivalence g A).unitIso.inv.app M).hom =
      (actionModBaseEquivalence C g).unitIso.inv.app M.X := by
  let : (actionModBaseEquivalence C g).functor.Monoidal :=
    inferInstanceAs (actionLeft C (Discrete.mk g)).Monoidal
  let := (actionModBaseEquivalence C g).inverseMonoidal
  exact Equivalence.mapMod_unitIso_inv_app_hom (actionModBaseEquivalence C g) A M

/-- The underlying hom of the counit at `M`. -/
@[simp]
theorem actionModEquivalence_counitIso_hom_app_hom (g : G) (A : C) [MonObj A]
    (M : Mod C ((actionLeft C (Discrete.mk g)).obj A)) :
    ((actionModEquivalence g A).counitIso.hom.app M).hom =
      (actionModBaseEquivalence C g).counitIso.hom.app M.X := by
  let : (actionModBaseEquivalence C g).functor.Monoidal :=
    inferInstanceAs (actionLeft C (Discrete.mk g)).Monoidal
  let := (actionModBaseEquivalence C g).inverseMonoidal
  exact Equivalence.mapMod_counitIso_hom_app_hom (actionModBaseEquivalence C g) A M

/-- The underlying inv of the counit at `M`. -/
@[simp]
theorem actionModEquivalence_counitIso_inv_app_hom (g : G) (A : C) [MonObj A]
    (M : Mod C ((actionLeft C (Discrete.mk g)).obj A)) :
    ((actionModEquivalence g A).counitIso.inv.app M).hom =
      (actionModBaseEquivalence C g).counitIso.inv.app M.X := by
  let : (actionModBaseEquivalence C g).functor.Monoidal :=
    inferInstanceAs (actionLeft C (Discrete.mk g)).Monoidal
  let := (actionModBaseEquivalence C g).inverseMonoidal
  exact Equivalence.mapMod_counitIso_inv_app_hom (actionModBaseEquivalence C g) A M

end Group

end TauCeti
