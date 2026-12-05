/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Invertible.Defs
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Pivotalization.Abelian
public import TauCeti.CategoryTheory.Semisimple.Finite
public import TauCeti.CategoryTheory.Semisimple.Split

/-!
# The pivotalization of a finite semisimple category is finite semisimple

Let `C` be a right rigid monoidal preadditive category with binary biproducts, and `e` a monoidal
natural isomorphism from the identity to the fourth right dual functor. Write `D` for the double
right dual functor. Every object `X` of `C` gives an object of the pivotalization
`TauCeti.Pivotalization e`: the biproduct `X ⊞ Xᘁᘁ`, with the isomorphism to its double right
dual `Xᘁᘁ ⊞ Xᘁᘁᘁᘁ` which exchanges the summands, by `e_X` on the first and by the identity on the
second. Its square is `e` because `e_{Xᘁᘁ} = (e_X)ᘁᘁ`, the Freyd–Yetter identity for the fourth
dual (`CategoryTheory.Iso.hom_app_doubleRightDualFunctor_obj`). This is the induction functor
`TauCeti.Pivotalization.induction e`, right adjoint to the forgetful functor: a morphism from
`(Y, a)` to the induced object of `X` is determined by its first component `Y ⟶ X`, its second
component being forced by the structure isomorphisms. The unit of the adjunction is
`(𝟙, a) : Y ⟶ Y ⊞ Yᘁᘁ`.

When `2` is invertible in a ring of scalars of `C`, the unit is a split monomorphism, with
retraction `½ (π₁ + π₂ ≫ a⁻¹)`. If moreover `C` is abelian and finite semisimple and its double
right dual functor is exact, the Maschke-type criterion
`TauCeti.IsFiniteSemisimpleCategory.of_natTrans` shows that the abelian category
`TauCeti.Pivotalization e` is finite semisimple, and the forgetful functor, a faithful left
adjoint, shows that it has finitely many simple classes when `C` does. Its unit is simple when that
of `C` is. Together with the finite-dimensionality of its morphism spaces
(`TauCeti.Pivotalization.instFiniteDimensionalHom`), this makes the pivotalization of a fusion
category over a field of characteristic different from two again a fusion category, with its
tautological pivotal structure, provided the double right dual functor is exact. Mathematically
this exactness holds for every rigid `C`, but this library does not yet derive it, so the results
here take `PreservesFiniteLimits` and `PreservesFiniteColimits` instances for the double right
dual functor as hypotheses, which must be supplied explicitly. No property of `e` beyond
monoidality is used, so this holds in particular for the pivotalization along the Radford
isomorphism.

## Main declarations

* `TauCeti.Pivotalization.induction` and `TauCeti.Pivotalization.forgetInductionAdjunction`: the
  induction functor `X ↦ X ⊞ Xᘁᘁ`, right adjoint to the forgetful functor;
* `TauCeti.Pivotalization.isSplitMono_forgetInductionAdjunction_unit_app`: the unit is a split
  monomorphism when `2` is invertible;
* `TauCeti.Pivotalization.isFiniteSemisimpleCategory` and
  `TauCeti.Pivotalization.finite_simpleClasses`: the pivotalization of a finite semisimple
  category in which `2` is invertible is finite semisimple, with finitely many simple classes when
  `C` has them;
* `TauCeti.Pivotalization.instSimpleUnit`: its unit is simple when that of `C` is.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 7.21.9
  and Corollary 7.21.10
* P. Etingof, D. Nikshych, V. Ostrik, *An analogue of Radford's S⁴ formula for finite tensor
  categories*, Int. Math. Res. Not. 2004, no. 54,
  [arXiv:math/0404504](https://arxiv.org/abs/math/0404504), Corollary 7.6
-/

public section

universe w v u

namespace TauCeti.Pivotalization

open CategoryTheory Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {e : 𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C}

section Induction

variable [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C]

variable (e) in
/-- The isomorphism of `X ⊞ Xᘁᘁ` with its double right dual `Xᘁᘁ ⊞ Xᘁᘁᘁᘁ` exchanging the two
summands: it is `e_X` on the first summand and the identity of `Xᘁᘁ` on the second. -/
@[expose, simps]
noncomputable def inductionIso (X : C) :
    X ⊞ (doubleRightDualFunctor C).obj X ≅
      (doubleRightDualFunctor C).obj (X ⊞ (doubleRightDualFunctor C).obj X) where
  hom := biprod.desc (e.hom.app X ≫ (doubleRightDualFunctor C).map biprod.inr)
    ((doubleRightDualFunctor C).map biprod.inl)
  inv := biprod.lift ((doubleRightDualFunctor C).map biprod.snd ≫ e.inv.app X)
    ((doubleRightDualFunctor C).map biprod.fst)
  hom_inv_id := by
    ext <;> simp [← Functor.map_comp_assoc, ← Functor.map_comp, -doubleRightDualFunctor_map]
  inv_hom_id := by
    rw [biprod.lift_desc, Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_add, add_comm, biprod.total, CategoryTheory.Functor.map_id]

/-- The isomorphisms exchanging the summands are natural: `f ⊞ fᘁᘁ` intertwines them. -/
@[reassoc]
theorem biprod_map_comp_inductionIso_hom {X Y : C} (f : X ⟶ Y) :
    biprod.map f ((doubleRightDualFunctor C).map f) ≫ (inductionIso e Y).hom =
      (inductionIso e X).hom ≫
        (doubleRightDualFunctor C).map (biprod.map f ((doubleRightDualFunctor C).map f)) := by
  ext
  · simp only [inductionIso_hom, biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
      Category.assoc, ← Functor.map_comp, biprod.inr_map]
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (e.hom.naturality f)
  · simp only [inductionIso_hom, biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
      ← Functor.map_comp, biprod.inl_map]

/-- The isomorphism exchanging the summands, followed by the double right dual of the first
projection, is the second projection. -/
@[reassoc]
theorem inductionIso_hom_comp_map_fst (X : C) :
    (inductionIso e X).hom ≫ (doubleRightDualFunctor C).map biprod.fst = biprod.snd := by
  ext
  · simp [← Functor.map_comp, -doubleRightDualFunctor_map]
  · simp [← Functor.map_comp, -doubleRightDualFunctor_map]

/-- For an object `(Y, a)` of the pivotalization, the morphism `(𝟙, a) : Y ⟶ Y ⊞ Yᘁᘁ`
intertwines `a` with the isomorphism exchanging the summands, because the square of `a` is the
component of `e`. -/
@[reassoc]
theorem lift_comp_inductionIso_hom (Y : Pivotalization e) :
    biprod.lift (𝟙 Y.obj) Y.iso.hom ≫ (inductionIso e Y.obj).hom =
      Y.iso.hom ≫ (doubleRightDualFunctor C).map (biprod.lift (𝟙 Y.obj) Y.iso.hom) := by
  rw [biprod.lift_eq, Category.id_comp, Preadditive.add_comp, Functor.map_add,
    Preadditive.comp_add, Category.assoc, inductionIso_hom, biprod.inl_desc, biprod.inr_desc,
    Functor.map_comp, Y.iso_hom_comp_map_iso_hom_assoc, add_comm]

section Retraction

variable {R : Type w} [Semiring R] [Linear R C] [MonoidalLinear R C] [Invertible (2 : R)]

/-- The morphism `½ (π₁ + π₂ ≫ a⁻¹) : Y ⊞ Yᘁᘁ ⟶ Y` intertwines the isomorphism exchanging the
summands with the structure isomorphism `a` of `Y`. -/
private theorem smul_add_comp_iso_hom (Y : Pivotalization e) :
    ((⅟2 : R) • (biprod.fst + biprod.snd ≫ Y.iso.inv)) ≫ Y.iso.hom =
      (inductionIso e Y.obj).hom ≫
        (doubleRightDualFunctor C).map ((⅟2 : R) • (biprod.fst + biprod.snd ≫ Y.iso.inv)) := by
  ext
  · simp only [inductionIso_hom, biprod.inl_desc_assoc, Category.assoc, ← Functor.map_comp,
      Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp,
      biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst, biprod.inr_snd_assoc,
      Limits.zero_comp, zero_add, add_zero, Functor.map_smul]
    rw [← Y.iso_hom_comp_map_iso_hom_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  · simp only [inductionIso_hom, biprod.inr_desc_assoc, Category.assoc, ← Functor.map_comp,
      Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp,
      biprod.inl_fst, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
      Limits.zero_comp, zero_add, add_zero, Iso.inv_hom_id, Functor.map_smul,
      CategoryTheory.Functor.map_id]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- `½ (π₁ + π₂ ≫ a⁻¹)` is a retraction of `(𝟙, a) : Y ⟶ Y ⊞ Yᘁᘁ`. -/
private theorem lift_comp_smul_add (Y : Pivotalization e) :
    biprod.lift (𝟙 Y.obj) Y.iso.hom ≫ ((⅟2 : R) • (biprod.fst + biprod.snd ≫ Y.iso.inv)) =
      𝟙 Y.obj := by
  rw [Linear.comp_smul, Preadditive.comp_add, biprod.lift_fst, biprod.lift_snd_assoc,
    Iso.hom_inv_id, ← two_smul R (𝟙 Y.obj), smul_smul, invOf_mul_self, one_smul]

end Retraction

variable [NatTrans.IsMonoidal e.hom]

variable (e) in
/-- The object of the pivotalization induced by `X`: the biproduct `X ⊞ Xᘁᘁ` with the
isomorphism `inductionIso e X` exchanging the summands. Its square is `e` on the first summand by
naturality of `e`, and on the second by `e_{Xᘁᘁ} = (e_X)ᘁᘁ`. -/
@[expose, simps]
noncomputable def inductionObj (X : C) : Pivotalization e where
  obj := X ⊞ (doubleRightDualFunctor C).obj X
  iso := inductionIso e X
  iso_hom_comp_map_iso_hom := by
    ext
    · simp only [inductionIso_hom, biprod.inl_desc_assoc, Category.assoc, ← Functor.map_comp,
        biprod.inr_desc]
      exact (e.hom.naturality biprod.inl).symm
    · rw [inductionIso_hom, biprod.inr_desc_assoc, ← Functor.map_comp, biprod.inl_desc,
        Functor.map_comp, ← Iso.hom_app_doubleRightDualFunctor_obj]
      exact (e.hom.naturality biprod.inr).symm

variable (e) in
/-- The induction functor from `C` to its pivotalization, sending `X` to `X ⊞ Xᘁᘁ` with the
isomorphism exchanging the summands, and `f` to `f ⊞ fᘁᘁ`. -/
@[expose, simps]
noncomputable def induction : C ⥤ Pivotalization e where
  obj := inductionObj e
  map f := ⟨biprod.map f ((doubleRightDualFunctor C).map f), biprod_map_comp_inductionIso_hom f⟩
  -- The underlying object of `inductionObj e X` is `X ⊞ Xᘁᘁ` only up to unfolding, so the goals
  -- are restated in `C` with `change` before the extensionality lemmas of biproducts apply.
  map_id X := hom_ext (by
    change biprod.map _ _ = 𝟙 (X ⊞ _)
    ext <;> simp [-doubleRightDualFunctor_map])
  map_comp f g := hom_ext (by
    change biprod.map _ _ = biprod.map _ _ ≫ biprod.map _ _
    ext <;> simp [-doubleRightDualFunctor_map])

variable (e) in
/-- **The induction functor is right adjoint to the forgetful functor.** The unit at `(Y, a)` is
`(𝟙, a) : Y ⟶ Y ⊞ Yᘁᘁ` and the counit at `X` is the first projection `X ⊞ Xᘁᘁ ⟶ X`. -/
@[expose, simps! unit_app_hom counit_app]
noncomputable def forgetInductionAdjunction : forget e ⊣ induction e where
  -- As in `induction`, the underlying objects of induced objects are biproducts only up to
  -- unfolding, so the goals are restated in `C` with `change`.
  unit :=
    { app Y := ⟨biprod.lift (𝟙 Y.obj) Y.iso.hom, lift_comp_inductionIso_hom Y⟩
      naturality _ _ f := hom_ext (by
        change f.hom ≫ biprod.lift _ _ = biprod.lift _ _ ≫ biprod.map _ _
        ext <;> simp [f.comm, -doubleRightDualFunctor_map]) }
  counit :=
    { app _ := biprod.fst
      naturality _ _ _ := biprod.map_fst _ _ }
  left_triangle_components _ := biprod.lift_fst _ _
  right_triangle_components X := hom_ext (by
    change biprod.lift (𝟙 (X ⊞ (doubleRightDualFunctor C).obj X)) (inductionIso e X).hom ≫
      biprod.map biprod.fst ((doubleRightDualFunctor C).map biprod.fst) = 𝟙 _
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, Category.id_comp]
    · rw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, Category.id_comp]
      exact inductionIso_hom_comp_map_fst X)

/-- When `2` is invertible, the unit `(𝟙, a) : Y ⟶ Y ⊞ Yᘁᘁ` of the adjunction between the
forgetful and induction functors is a split monomorphism, with retraction `½ (π₁ + π₂ ≫ a⁻¹)`. -/
theorem isSplitMono_forgetInductionAdjunction_unit_app (R : Type w) [Semiring R] [Linear R C]
    [MonoidalLinear R C] [Invertible (2 : R)] (Y : Pivotalization e) :
    IsSplitMono ((forgetInductionAdjunction e).unit.app Y) :=
  IsSplitMono.mk' ⟨⟨(⅟2 : R) • (biprod.fst + biprod.snd ≫ Y.iso.inv), smul_add_comp_iso_hom Y⟩,
    hom_ext (lift_comp_smul_add Y)⟩

end Induction

section Semisimple

variable [Abelian C] [MonoidalPreadditive C] [PreservesFiniteLimits (doubleRightDualFunctor C)]
  [PreservesFiniteColimits (doubleRightDualFunctor C)] [NatTrans.IsMonoidal e.hom]
  [IsFiniteSemisimpleCategory C]

/-- **The pivotalization of a finite semisimple category is finite semisimple** when `2` is
invertible in a ring of scalars, by the Maschke-type criterion
`TauCeti.IsFiniteSemisimpleCategory.of_natTrans` applied to the split unit of the adjunction
between the forgetful and induction functors. -/
theorem isFiniteSemisimpleCategory (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C]
    [Invertible (2 : R)] : IsFiniteSemisimpleCategory (Pivotalization e) :=
  have (Y : Pivotalization e) := isSplitMono_forgetInductionAdjunction_unit_app R Y
  IsFiniteSemisimpleCategory.of_natTrans (forget e) (induction e) (forgetInductionAdjunction e).unit

/-- The pivotalization of a finite semisimple category with finitely many simple classes has
finitely many simple classes when `2` is invertible, since the forgetful functor is a faithful
left adjoint. -/
theorem finite_simpleClasses (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C]
    [Invertible (2 : R)] [Finite (SimpleClasses C)] :
    Finite (SimpleClasses (Pivotalization e)) :=
  have := isFiniteSemisimpleCategory (e := e) R
  (forget e).finite_simpleClasses_of_faithful_leftAdjoint (forgetInductionAdjunction e)

end Semisimple

/-- The unit of the pivotalization is simple when the unit of `C` is, since the forgetful functor
is faithful, reflects isomorphisms, preserves monomorphisms and is strict monoidal. -/
instance instSimpleUnit [Abelian C] [MonoidalPreadditive C]
    [PreservesFiniteLimits (doubleRightDualFunctor C)] [NatTrans.IsMonoidal e.hom]
    [Simple (𝟙_ C)] : Simple (𝟙_ (Pivotalization e)) :=
  have : Simple (𝟙_ (Pivotalization e)).obj := (tensorUnit_obj (e := e)).symm ▸ ‹Simple (𝟙_ C)›
  -- The abbreviation `forget e` sends an object `Y` to `Y.obj`, so this instance applies.
  (forget e).simple_of_simple_obj _

end TauCeti.Pivotalization
