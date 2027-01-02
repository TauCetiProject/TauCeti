/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.SquaredNorm
public import TauCeti.CategoryTheory.Semisimple.DualBasis
import TauCeti.CategoryTheory.Linear.NatIsoSplitSimple

/-!
# Natural normalized double-dual comparison

Normalized double-dual isomorphisms on simple classes extend uniquely to a natural isomorphism.
This module gives its components at simple objects and uniqueness under trace normalization.
Monoidality is not asserted. Additivity and simple endomorphism finiteness come from the
rigid and simple-class APIs.

The generic trace induced by a natural transformation from the identity to the double right dual
is in `TauCeti.CategoryTheory.Monoidal.Pivotal.SquaredNorm`. The generic component formulas for
natural transformations to and from the identity are in
`TauCeti.CategoryTheory.Simple.Classes`. Consumers apply those APIs directly to the components of
the normalized comparison; this module does not duplicate specialized wrappers.

The right-dual inverse-mate formula, squared-norm identity and unit component are in
`TauCeti.CategoryTheory.Monoidal.Pivotal.SquaredNorm`: see
`TauCeti.normalizedDoubleDualIso_rightDual_hom_of_trace`,
`TauCeti.squaredNorm_normalizedDoubleDualIso_rightDual`, and
`TauCeti.normalizedDoubleDualIso_unit`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.21, Theorem 7.21.7
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open CategoryTheory.Limits

namespace TauCeti

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The normalized isomorphisms on simple classes extend to the whole category. -/
noncomputable def normalizedDoubleDualNatIso : 𝟭 C ≅ doubleRightDualFunctor C :=
  (isSplitSimpleFamily_simpleClasses k).natIsoOfIso
    (fun S ↦ normalizedDoubleDualIso k S.repr)

/-- On each chosen representative the inverse is the normalized inverse. -/
private theorem normalizedDoubleDualNatIso_inv_app (S : SimpleClasses C) :
    (normalizedDoubleDualNatIso k (C := C)).inv.app S.repr =
      (normalizedDoubleDualIso k S.repr).inv := by
  exact (isSplitSimpleFamily_simpleClasses k).natIsoOfIso_inv_app
    (F := 𝟭 C) (G := doubleRightDualFunctor C)
    (fun T ↦ normalizedDoubleDualIso k T.repr) S

/-- Closing the mate of an inverse component at any simple object gives the identity. -/
private theorem doubleDualTrace_rightAdjointMate_normalizedDoubleDualNatIso_inv_app
    (X : C) [Simple X] :
    doubleDualTrace (((normalizedDoubleDualNatIso k (C := C)).inv.app X)ᘁ) =
      𝟙 (𝟙_ C) := by
  let S := SimpleClasses.classOf X
  let e := SimpleClasses.classOfReprIso X
  have hn := (normalizedDoubleDualNatIso k (C := C)).inv.naturality e.hom
  -- Naturality uses dual-functor maps; identify them with the iterated mates.
  change e.homᘁᘁ ≫ (normalizedDoubleDualNatIso k).inv.app X =
    (normalizedDoubleDualNatIso k).inv.app S.repr ≫ e.hom at hn
  rw [← Iso.doubleDualTrace_rightAdjointMate_eq_of_iso e
    ((normalizedDoubleDualNatIso k).inv.app S.repr)
    ((normalizedDoubleDualNatIso k).inv.app X) hn]
  rw [normalizedDoubleDualNatIso_inv_app]
  exact doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv k S.repr

/-- The comparison at every simple object is its existing normalized double-dual isomorphism. -/
@[simp] theorem normalizedDoubleDualNatIso_app_simple (X : C) [Simple X] :
    (normalizedDoubleDualNatIso k (C := C)).app X = normalizedDoubleDualIso k X := by
  apply eq_normalizedDoubleDualIso k (X := X)
  rw [Iso.app_inv]
  exact doubleDualTrace_rightAdjointMate_normalizedDoubleDualNatIso_inv_app k X

/-- The forward component at every simple object is the normalized comparison. -/
@[simp] theorem normalizedDoubleDualNatIso_hom_app_simple (X : C) [Simple X] :
    (normalizedDoubleDualNatIso k (C := C)).hom.app X =
      (normalizedDoubleDualIso k X).hom := by
  rw [← Iso.app_hom]
  exact congrArg Iso.hom (normalizedDoubleDualNatIso_app_simple k X)

/-- The inverse component at every simple object is the normalized inverse. -/
@[simp] theorem normalizedDoubleDualNatIso_inv_app_simple (X : C) [Simple X] :
    (normalizedDoubleDualNatIso k (C := C)).inv.app X =
      (normalizedDoubleDualIso k X).inv := by
  rw [← Iso.app_inv]
  exact congrArg Iso.inv (normalizedDoubleDualNatIso_app_simple k X)

/-- The normalized traces on simple classes determine the whole natural comparison. -/
theorem eq_normalizedDoubleDualNatIso (a : 𝟭 C ≅ doubleRightDualFunctor C)
    (ha : ∀ S : SimpleClasses C, doubleDualTrace ((a.inv.app S.repr)ᘁ) = 𝟙 (𝟙_ C)) :
    a = normalizedDoubleDualNatIso k := by
  apply Iso.ext
  apply (isSplitSimpleFamily_simpleClasses k).natTrans_ext
  intro S
  rw [normalizedDoubleDualNatIso_hom_app_simple k S.repr, ← Iso.app_hom]
  exact congrArg Iso.hom (eq_normalizedDoubleDualIso k (X := S.repr)
    (a.app S.repr) (by rw [Iso.app_inv]; exact ha S))


end TauCeti
