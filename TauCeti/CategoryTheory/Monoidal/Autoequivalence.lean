/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The group of monoidal autoequivalence classes

The strong monoidal endofunctors of a monoidal category `C`, up to monoidal natural isomorphism,
form a monoid under composition. Its group of units is the group of monoidal autoequivalences of
`C` up to monoidal natural isomorphism: a strong monoidal endofunctor represents a unit if and only
if it is an equivalence. The product of the classes of `F` and `G` is the class of `G ⋙ F`, that
is, of `F` after `G`.

If `C` is preadditive and linear over a semiring `R`, the classes of the functors that are additive
and `R`-linear are a subgroup. Both conditions are needed, since `CategoryTheory.Functor.Linear`
only says that a functor commutes with scalar multiplication. If `C` has binary products, then every
equivalence `C ⥤ C` is additive.

This is the monoidal version of `TauCeti.AutoequivalenceClass`, the group of autoequivalences of a
category up to natural isomorphism.

## Main definitions

* `TauCeti.MonoidalEndofunctorClass`: the monoid of classes of strong monoidal endofunctors.
* `TauCeti.MonoidalAutoequivalenceClass`: its group of units.
* `TauCeti.MonoidalAutoequivalenceClass.mk`: the class of a strong monoidal endofunctor that is an
  equivalence.
* `TauCeti.MonoidalAutoequivalenceClass.linearSubgroup`: the subgroup of the classes of
  additive linear functors.

## Main results

* `TauCeti.MonoidalAutoequivalenceClass.mk_eq_mk_iff`: two functors have the same class exactly
  when there is a monoidal natural isomorphism between them.
* `TauCeti.MonoidalAutoequivalenceClass.exists_mk_eq`: every element is the class of a functor.
* `TauCeti.MonoidalEndofunctorClass.isUnit_mk_iff`: the class of a functor is a unit exactly when
  the functor is an equivalence.
* `TauCeti.MonoidalAutoequivalenceClass.inv_mk`: the inverse of a class is given by an inverse
  functor.
* `TauCeti.MonoidalAutoequivalenceClass.mk_mem_linearSubgroup_iff`: the class of a functor is in the
  linear subgroup exactly when the functor is additive and linear.
* `TauCeti.MonoidalAutoequivalenceClass.mk_mem_linearSubgroup_iff_linear`: if `C` has binary
  products, linearity is enough.
-/

public section

noncomputable section

open CategoryTheory

universe v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Strong monoidal endofunctors of `C` up to monoidal natural isomorphism. -/
def MonoidalEndofunctorClass : Type (max u v) :=
  Quotient (isIsomorphicSetoid (MonoidalFunctor C C))

namespace MonoidalEndofunctorClass

variable {C}

/-- The class of a strong monoidal endofunctor. -/
def mk (F : C ⥤ C) [F.Monoidal] : MonoidalEndofunctorClass C :=
  Quotient.mk (isIsomorphicSetoid _) (MonoidalFunctor.of F)

/-- Every class is the class of a strong monoidal endofunctor. -/
theorem exists_mk_eq (x : MonoidalEndofunctorClass C) :
    ∃ (F : C ⥤ C) (_ : F.Monoidal), mk F = x := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep x
  exact ⟨F.toFunctor, F.monoidal, rfl⟩

/-- Two strong monoidal endofunctors have the same class exactly when there is a monoidal natural
isomorphism between them. -/
theorem mk_eq_mk_iff {F G : C ⥤ C} [F.Monoidal] [G.Monoidal] :
    mk F = mk G ↔ ∃ τ : F ≅ G, NatTrans.IsMonoidal τ.hom := by
  refine Quotient.eq.trans ⟨fun ⟨e⟩ ↦ ⟨MonoidalFunctor.toFunctorIso e, ?_⟩, fun ⟨τ, h⟩ ↦
    ⟨@MonoidalFunctor.isoMk _ _ _ _ _ _ (.of F) (.of G) τ h⟩⟩
  exact inferInstanceAs (NatTrans.IsMonoidal (MonoidalFunctor.toFunctorIso e).hom)

/-- A monoidal natural isomorphism gives an equality of classes. -/
theorem mk_eq_mk {F G : C ⥤ C} [F.Monoidal] [G.Monoidal] (τ : F ≅ G) [NatTrans.IsMonoidal τ.hom] :
    mk F = mk G :=
  mk_eq_mk_iff.2 ⟨τ, inferInstance⟩

/-- The product of two classes, as the class of the composite in functional order. -/
protected def mul (x y : MonoidalEndofunctorClass C) : MonoidalEndofunctorClass C :=
  Quotient.liftOn₂ x y (fun F G ↦ mk (G.toFunctor ⋙ F.toFunctor)) fun _ _ _ _ ⟨e⟩ ⟨f⟩ ↦
    mk_eq_mk_iff.2 ⟨NatIso.hcomp (MonoidalFunctor.toFunctorIso f) (MonoidalFunctor.toFunctorIso e),
      inferInstanceAs (NatTrans.IsMonoidal
        ((MonoidalFunctor.toFunctorIso f).hom ◫ (MonoidalFunctor.toFunctorIso e).hom))⟩

/-- The product of the classes of `F` and `G` is the class of `G ⋙ F`. -/
instance : Mul (MonoidalEndofunctorClass C) where
  mul := MonoidalEndofunctorClass.mul

instance : One (MonoidalEndofunctorClass C) where
  one := mk (𝟭 C)

/-- The class of the identity functor is `1`. -/
@[simp]
theorem mk_id : mk (𝟭 C) = 1 := (rfl)

/-- The class of `F ⋙ G`, that is, of `G` after `F`, is the product of the classes of `G` and
`F`. -/
@[simp]
theorem mk_comp (F G : C ⥤ C) [F.Monoidal] [G.Monoidal] : mk (F ⋙ G) = mk G * mk F := (rfl)

instance : Monoid (MonoidalEndofunctorClass C) where
  mul_assoc x y z := by
    obtain ⟨F, _, rfl⟩ := exists_mk_eq x
    obtain ⟨G, _, rfl⟩ := exists_mk_eq y
    obtain ⟨H, _, rfl⟩ := exists_mk_eq z
    simp only [← mk_comp]
    exact (mk_eq_mk (H.associator G F)).symm
  one_mul x := by
    obtain ⟨F, _, rfl⟩ := exists_mk_eq x
    rw [← mk_id, ← mk_comp]
    exact mk_eq_mk F.rightUnitor
  mul_one x := by
    obtain ⟨F, _, rfl⟩ := exists_mk_eq x
    rw [← mk_id, ← mk_comp]
    exact mk_eq_mk F.leftUnitor

end MonoidalEndofunctorClass

/-- **The group of monoidal autoequivalences of `C` up to monoidal natural isomorphism**, with
multiplication in functional order: the units of the monoid of classes of strong monoidal
endofunctors. -/
abbrev MonoidalAutoequivalenceClass := (MonoidalEndofunctorClass C)ˣ

namespace MonoidalAutoequivalenceClass

variable {C}

/-- The class of a strong monoidal endofunctor that is an equivalence. Its inverse is the class of
an inverse functor, with the induced monoidal structure. -/
def mk (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] : MonoidalAutoequivalenceClass C :=
  letI : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  letI := F.asEquivalence.inverseMonoidal
  { val := .mk F
    inv := .mk F.asEquivalence.inverse
    val_inv := by
      have : NatTrans.IsMonoidal F.asEquivalence.counitIso.hom :=
        inferInstanceAs (NatTrans.IsMonoidal F.asEquivalence.counit)
      rw [← MonoidalEndofunctorClass.mk_comp]
      exact MonoidalEndofunctorClass.mk_eq_mk F.asEquivalence.counitIso
    inv_val := by
      have : NatTrans.IsMonoidal F.asEquivalence.unitIso.hom :=
        inferInstanceAs (NatTrans.IsMonoidal F.asEquivalence.unit)
      rw [← MonoidalEndofunctorClass.mk_comp]
      exact (MonoidalEndofunctorClass.mk_eq_mk F.asEquivalence.unitIso).symm }

section

variable (F G : C ⥤ C) [F.Monoidal] [G.Monoidal] [F.IsEquivalence] [G.IsEquivalence]

/-- The element of the monoid of classes that underlies the class of an equivalence. -/
@[simp]
theorem val_mk : (mk F).val = .mk F := (rfl)

/-- Two monoidal autoequivalences have the same class exactly when there is a monoidal natural
isomorphism between them. -/
theorem mk_eq_mk_iff : mk F = mk G ↔ ∃ τ : F ≅ G, NatTrans.IsMonoidal τ.hom := by
  rw [Units.ext_iff, val_mk, val_mk, MonoidalEndofunctorClass.mk_eq_mk_iff]

/-- The class of the identity functor is `1`. -/
@[simp]
theorem mk_id : mk (𝟭 C) = 1 := Units.ext MonoidalEndofunctorClass.mk_id

/-- The class of `F ⋙ G`, that is, of `G` after `F`, is the product of the classes of `G` and
`F`. -/
@[simp]
theorem mk_comp : mk (F ⋙ G) = mk G * mk F := Units.ext (MonoidalEndofunctorClass.mk_comp F G)

end

/-- The inverse of the class of the functor of a monoidal equivalence is the class of its inverse
functor. -/
theorem inv_mk (e : C ≌ C) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] :
    (mk e.functor)⁻¹ = mk e.inverse := by
  have : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← mk_comp, ← mk_id, mk_eq_mk_iff]
  exact ⟨e.counitIso, this⟩

/-- Every element of the group is the class of a strong monoidal functor that is an
equivalence. -/
theorem exists_mk_eq (x : MonoidalAutoequivalenceClass C) :
    ∃ (F : C ⥤ C) (_ : F.Monoidal) (_ : F.IsEquivalence), mk F = x := by
  obtain ⟨F, _, hF⟩ := MonoidalEndofunctorClass.exists_mk_eq x.val
  obtain ⟨G, _, hG⟩ := MonoidalEndofunctorClass.exists_mk_eq x⁻¹.val
  have h₁ := x.mul_inv
  have h₂ := x.inv_mul
  rw [← hF, ← hG, ← MonoidalEndofunctorClass.mk_comp,
    ← MonoidalEndofunctorClass.mk_id, MonoidalEndofunctorClass.mk_eq_mk_iff] at h₁ h₂
  obtain ⟨ε, -⟩ := h₁
  obtain ⟨η, -⟩ := h₂
  have : F.IsEquivalence := (CategoryTheory.Equivalence.mk F G η.symm ε).isEquivalence_functor
  exact ⟨F, inferInstance, this, Units.ext hF⟩

/-- The class of a strong monoidal endofunctor is a unit exactly when the functor is an
equivalence. -/
@[simp]
theorem _root_.TauCeti.MonoidalEndofunctorClass.isUnit_mk_iff (F : C ⥤ C) [F.Monoidal] :
    IsUnit (MonoidalEndofunctorClass.mk F) ↔ F.IsEquivalence := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun _ ↦ ⟨mk F, val_mk F⟩⟩
  obtain ⟨G, _, _, rfl⟩ := exists_mk_eq x
  obtain ⟨τ, -⟩ := MonoidalEndofunctorClass.mk_eq_mk_iff.1 ((val_mk G).symm.trans hx)
  exact Functor.isEquivalence_of_iso τ

section Linear

variable (C) (R : Type*) [Semiring R] [Preadditive C] [Linear R C]

/-- The classes of the additive `R`-linear functors, as a subgroup of the group of monoidal
autoequivalences up to monoidal natural isomorphism. Additivity is a separate condition, because
`CategoryTheory.Functor.Linear` only says that a functor commutes with scalar multiplication. -/
def linearSubgroup : Subgroup (MonoidalAutoequivalenceClass C) where
  carrier := {x | ∃ (F : C ⥤ C) (_ : F.Monoidal) (_ : F.IsEquivalence),
    (F.Additive ∧ F.Linear R) ∧ mk F = x}
  one_mem' := ⟨𝟭 C, inferInstance, inferInstance, ⟨inferInstance, inferInstance⟩, mk_id⟩
  mul_mem' := by
    rintro _ _ ⟨F, _, _, ⟨_, _⟩, rfl⟩ ⟨G, _, _, ⟨_, _⟩, rfl⟩
    exact ⟨G ⋙ F, inferInstance, inferInstance, ⟨inferInstance, inferInstance⟩, mk_comp G F⟩
  inv_mem' := by
    rintro _ ⟨F, _, _, ⟨hF', hF⟩, rfl⟩
    have : F.asEquivalence.functor.Additive := hF'
    have : F.asEquivalence.functor.Linear R := hF
    let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
    let := F.asEquivalence.inverseMonoidal
    exact ⟨F.asEquivalence.inverse, inferInstance, inferInstance,
      ⟨inferInstance, inferInstance⟩, (inv_mk F.asEquivalence).symm⟩

variable {C R}

/-- The elements of the linear subgroup are the classes of additive linear functors. -/
theorem mem_linearSubgroup_iff {x : MonoidalAutoequivalenceClass C} : x ∈ linearSubgroup C R ↔
    ∃ (F : C ⥤ C) (_ : F.Monoidal) (_ : F.IsEquivalence),
      (F.Additive ∧ F.Linear R) ∧ mk F = x :=
  Iff.rfl

/-- The class of a functor is in the linear subgroup exactly when the functor is additive and
linear. -/
@[simp]
theorem mk_mem_linearSubgroup_iff (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] :
    mk F ∈ linearSubgroup C R ↔ F.Additive ∧ F.Linear R := by
  refine ⟨fun ⟨G, _, _, ⟨_, _⟩, h⟩ ↦ ?_, fun h ↦ ⟨F, inferInstance, inferInstance, h, rfl⟩⟩
  obtain ⟨τ, -⟩ := (mk_eq_mk_iff G F).1 h
  exact ⟨Functor.additive_of_iso τ, Functor.linear_of_iso R τ⟩

/-- If `C` has binary products, the class of a functor is in the linear subgroup exactly when the
functor is linear, because an equivalence preserves products and is therefore additive. -/
theorem mk_mem_linearSubgroup_iff_linear [Limits.HasBinaryProducts C] (F : C ⥤ C) [F.Monoidal]
    [F.IsEquivalence] : mk F ∈ linearSubgroup C R ↔ F.Linear R :=
  (mk_mem_linearSubgroup_iff F).trans
    (and_iff_right (Functor.additive_of_preserves_binary_products F))

end Linear

end MonoidalAutoequivalenceClass

end TauCeti
