/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Nondegenerate
public import TauCeti.CategoryTheory.Semisimple.Basic
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.HomExt

/-!
# Spherical semisimple categories are ribbon

Let `C` be a braided pivotal category in which the morphisms `𝟙_ C ⟶ Z` are determined by their
composites with the morphisms `Z ⟶ 𝟙_ C`. Then sphericity forces the associated twist to commute
with duality, so `C` is spherical if and only if it is ribbon. The key identity compares the two
traces after inserting the twist on the object or on its dual. Nondegeneracy of the trace pairing
(`TauCeti.hom_ext_of_rightTrace`) then turns this scalar identity into equality of morphisms.

The hypothesis holds if `C` is finite semisimple, and if `C` is linear over a commutative semiring
and has a split simple family (`TauCeti.IsSplitSimpleFamily`). It is essential: without it a
spherical pivotal structure need not induce a ribbon twist. No simple unit, finiteness of the set of
simple classes or characteristic assumption is needed. In the finite semisimple case the simple
objects need not have scalar endomorphisms; for a split simple family this is part of the
definition.

## Main results

* `TauCeti.sphericalCategory_iff_ribbonCategory_of_unit_hom_ext`: the general statement.
* `TauCeti.sphericalCategory_iff_ribbonCategory`: the finite semisimple case.
* `TauCeti.IsSplitSimpleFamily.sphericalCategory_iff_ribbonCategory`: the case of a split simple
  family.

## References

* A. Henriques, D. Penneys, J. Tener, *Categorified trace for module tensor categories over
  braided tensor categories*, [arXiv:1509.02937](https://arxiv.org/abs/1509.02937),
  Appendix A.2, Proposition A.4
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.10
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti

section Balanced

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [BalancedCategory C]

-- These traces refer to the pivotal structure associated to the specified twist.
attribute [local instance] pivotalOfBalanced

/-- Suppose that the morphisms out of the tensor unit are determined by their composites with the
morphisms into it. Then a twist is ribbon if and only if its associated pivotal structure is
spherical. -/
theorem sphericalCategory_pivotalOfBalanced_iff_ribbonCategory_of_unit_hom_ext
    (hunit : ∀ ⦃Z : C⦄ ⦃a b : 𝟙_ C ⟶ Z⦄, (∀ m : Z ⟶ 𝟙_ C, a ≫ m = b ≫ m) → a = b) :
    SphericalCategory C ↔ RibbonCategory C := by
  refine ⟨fun hs => ?_, fun _ => sphericalCategory_pivotalOfBalanced⟩
  let := hs
  constructor
  intro X
  have h : BalancedCategory.twist.hom.app X =
      ExactPairing.leftMate (inferInstance : ExactPairing X Xᘁ)
        (inferInstance : ExactPairing X Xᘁ) (BalancedCategory.twist.hom.app (Xᘁ : C)) :=
    hom_ext_of_rightTrace (fun _ _ h => hunit h) fun f => by
      rw [← leftTrace_twist_comp (X := X), SphericalCategory.leftTrace_eq_rightTrace]
  apply ExactPairing.rightHom_ext (X := X) (Y := Xᘁ)
  rw [rightAdjointMate_comp_evaluation (X := X) (Y := X)
    (BalancedCategory.twist.hom.app X), h, ExactPairing.leftMate_comp_evaluation]

/-- A twist on a finite semisimple category is ribbon if and only if its associated pivotal
structure is spherical. -/
theorem sphericalCategory_pivotalOfBalanced_iff_ribbonCategory [Abelian C]
    [IsFiniteSemisimpleCategory C] : SphericalCategory C ↔ RibbonCategory C :=
  sphericalCategory_pivotalOfBalanced_iff_ribbonCategory_of_unit_hom_ext
    fun _ _ _ ↦ (IsFiniteSemisimpleCategory.isSemisimpleObject _).hom_ext_of_forall_comp_eq
      (IsFiniteSemisimpleCategory.isSemisimpleObject _)

end Balanced

section Spherical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [PivotalCategory C]

/-- Suppose that the morphisms out of the tensor unit are determined by their composites with the
morphisms into it. Then the twist associated to the pivotal structure is ribbon exactly when that
structure is spherical. -/
theorem sphericalCategory_iff_ribbonCategory_of_unit_hom_ext
    (hunit : ∀ ⦃Z : C⦄ ⦃a b : 𝟙_ C ⟶ Z⦄, (∀ m : Z ⟶ 𝟙_ C, a ≫ m = b ≫ m) → a = b) :
    SphericalCategory C ↔ (letI := balancedOfBraidedPivotal C; RibbonCategory C) := by
  let := balancedOfBraidedPivotal C
  have h := sphericalCategory_pivotalOfBalanced_iff_ribbonCategory_of_unit_hom_ext hunit
  rwa [pivotalOfBalanced_balancedOfBraidedPivotal] at h

/-- In a braided pivotal category with a split simple family, the twist associated to the pivotal
structure is ribbon exactly when that structure is spherical. -/
theorem IsSplitSimpleFamily.sphericalCategory_iff_ribbonCategory {R : Type*} [CommSemiring R]
    [Preadditive C] [Linear R C] [Limits.HasFiniteBiproducts C] {ι : Type*} {S : ι → C}
    (hS : IsSplitSimpleFamily R S) :
    SphericalCategory C ↔ (letI := balancedOfBraidedPivotal C; RibbonCategory C) :=
  sphericalCategory_iff_ribbonCategory_of_unit_hom_ext fun _ _ _ ↦ hS.hom_ext_of_forall_comp_eq

variable [Abelian C] [IsFiniteSemisimpleCategory C]

/-- In a finite semisimple braided pivotal category, the twist associated to the pivotal structure
is ribbon exactly when that structure is spherical. -/
theorem sphericalCategory_iff_ribbonCategory :
    SphericalCategory C ↔ (letI := balancedOfBraidedPivotal C; RibbonCategory C) :=
  sphericalCategory_iff_ribbonCategory_of_unit_hom_ext fun _ _ _ ↦
    (IsFiniteSemisimpleCategory.isSemisimpleObject _).hom_ext_of_forall_comp_eq
      (IsFiniteSemisimpleCategory.isSemisimpleObject _)

/-- **Spherical implies ribbon.** The twist induced by a spherical structure on a finite
semisimple braided category is ribbon. The balanced structure here is the induced one, not an
arbitrary choice of twist. -/
theorem ribbonCategory_of_sphericalCategory [SphericalCategory C] :
    letI := balancedOfBraidedPivotal C
    RibbonCategory C :=
  sphericalCategory_iff_ribbonCategory.mp inferInstance

end Spherical

end TauCeti
