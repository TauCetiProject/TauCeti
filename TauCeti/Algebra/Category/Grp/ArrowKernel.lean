/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# The kernel and the cokernel of a homomorphism of abelian groups as functors

A homomorphism `d` of abelian groups is an object of `Arrow AddCommGrpCat`. Its kernel `ker d` and
its cokernel, the quotient of the target by `range d`, are functorial in `d`
(`AddCommGrpCat.kerFunctor`, `AddCommGrpCat.cokerFunctor`). The values of these functors are the
subgroup and the quotient group themselves, so that sections of presheaves built from them are
elements of kernels and cosets.

Mathlib's functors `CategoryTheory.Limits.ker` and `CategoryTheory.Limits.coker` on `Arrow C` are
defined in every category with kernels and cokernels, by a choice of limits and colimits. Their
values on a homomorphism of abelian groups are only isomorphic to `ker d` and to the quotient by
`range d`. For a single homomorphism `d`, Mathlib's `AddCommGrpCat.kernelCone` and
`AddCommGrpCat.cokernelCocone` have the same subgroup and quotient group as their points, and
`AddCommGrpCat.kernelIsLimit` and `AddCommGrpCat.cokernelIsColimit` give their universal
properties; the functors of this file add the action of morphisms of arrows.
-/

public section

universe w

open CategoryTheory

namespace AddCommGrpCat

/-- The square of a morphism of arrows, as an equation of group homomorphisms. -/
lemma right_hom_comp_hom {d d' : Arrow AddCommGrpCat.{w}} (φ : d ⟶ d') :
    φ.right.hom.comp d.hom.hom = d'.hom.hom.comp φ.left.hom :=
  (congrArg AddCommGrpCat.Hom.hom φ.w).symm

/-- The kernel of a homomorphism of abelian groups, as a functor. -/
-- The bodies of `kerFunctor` and `cokerFunctor` are exposed so that their values are subgroups and
-- quotient groups in the statements about elements.
@[expose, simps obj]
def kerFunctor : Arrow AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj d := .of d.hom.hom.ker
  map {d d'} φ := AddCommGrpCat.ofHom ((φ.left.hom.comp d.hom.hom.ker.subtype).codRestrict
    d'.hom.hom.ker fun a ↦
      AddMonoidHom.ker_le_comap_ker_of_comp_eq (right_hom_comp_hom φ) a.property)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism of arrows acts on kernels by its component on the sources. -/
@[simp]
lemma coe_kerFunctor_map_apply {d d' : Arrow AddCommGrpCat.{w}} (φ : d ⟶ d')
    (a : d.hom.hom.ker) :
    ((show d'.hom.hom.ker from (kerFunctor.map φ).hom a) : d'.left) = φ.left.hom a :=
  rfl

/-- The cokernel of a homomorphism `d` of abelian groups, the quotient of its target by `range d`,
as a functor. -/
@[expose, simps obj]
def cokerFunctor : Arrow AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj d := .of (d.right ⧸ d.hom.hom.range)
  map φ := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ φ.right.hom
    (AddMonoidHom.range_le_comap_range_of_comp_eq (right_hom_comp_hom φ)))
  map_id _ := AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ rfl)

/-- A morphism of arrows acts on cokernels by its component on the targets. -/
@[simp]
lemma cokerFunctor_map_mk {d d' : Arrow AddCommGrpCat.{w}} (φ : d ⟶ d') (x : d.right) :
    (cokerFunctor.map φ).hom (x : d.right ⧸ d.hom.hom.range) =
      ((φ.right.hom x : d'.right) : d'.right ⧸ d'.hom.hom.range) :=
  rfl

end AddCommGrpCat
