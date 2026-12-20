/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Pi.NatTransSplitSimple
public import TauCeti.CategoryTheory.Semisimple.DualBasis
public import TauCeti.CategoryTheory.Monoidal.Pivotal.SquaredNorm
public import TauCeti.CategoryTheory.Monoidal.Rigid.Linear

/-!
# Natural normalized double-dual comparison

Normalized double-dual isomorphisms on simple classes extend uniquely to a natural isomorphism.
This module gives its components at simple objects and uniqueness under trace normalization.
Monoidality is not asserted. Additivity and simple endomorphism finiteness come from the
rigid and simple-class APIs.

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

namespace TauCeti

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

private noncomputable def normalizedDoubleDualPiHom :
    Pi.eval (fun _ : Unit ↦ C) () ⟶
      Pi.eval (fun _ : Unit ↦ C) () ⋙ doubleRightDualFunctor C :=
  (IsSplitSimpleFamily.natTransEquiv _ _
    (fun _ : Unit ↦ isSplitSimpleFamily_simpleClasses k)).symm
      (fun s ↦ (normalizedDoubleDualIso k (s ()).repr).hom)

private noncomputable def normalizedDoubleDualPiInv :
    Pi.eval (fun _ : Unit ↦ C) () ⋙ doubleRightDualFunctor C ⟶
      Pi.eval (fun _ : Unit ↦ C) () :=
  (IsSplitSimpleFamily.natTransEquiv _ _
    (fun _ : Unit ↦ isSplitSimpleFamily_simpleClasses k)).symm
      (fun s ↦ (normalizedDoubleDualIso k (s ()).repr).inv)

private theorem normalizedDoubleDualPiHom_app (s : Unit → SimpleClasses C) :
    (normalizedDoubleDualPiHom k).app (fun t ↦ (s t).repr) =
      (normalizedDoubleDualIso k (s ()).repr).hom :=
  IsSplitSimpleFamily.natTransEquiv_symm_apply_app_self
    (Φ := (Pi.eval (fun _ : Unit ↦ C) ()))
    (Ψ := (Pi.eval (fun _ : Unit ↦ C) () ⋙ doubleRightDualFunctor C))
    (fun _ : Unit ↦ isSplitSimpleFamily_simpleClasses k)
    (fun s ↦ (normalizedDoubleDualIso k (s ()).repr).hom) s

private theorem normalizedDoubleDualPiInv_app (s : Unit → SimpleClasses C) :
    (normalizedDoubleDualPiInv k).app (fun t ↦ (s t).repr) =
      (normalizedDoubleDualIso k (s ()).repr).inv :=
  IsSplitSimpleFamily.natTransEquiv_symm_apply_app_self
    (Φ := (Pi.eval (fun _ : Unit ↦ C) () ⋙ doubleRightDualFunctor C))
    (Ψ := (Pi.eval (fun _ : Unit ↦ C) ()))
    (fun _ : Unit ↦ isSplitSimpleFamily_simpleClasses k)
    (fun s ↦ (normalizedDoubleDualIso k (s ()).repr).inv) s

private noncomputable def normalizedDoubleDualPiIso :
    Pi.eval (fun _ : Unit ↦ C) () ≅
      Pi.eval (fun _ : Unit ↦ C) () ⋙ doubleRightDualFunctor C where
  hom := normalizedDoubleDualPiHom k
  inv := normalizedDoubleDualPiInv k
  hom_inv_id := by
    apply (IsSplitSimpleFamily.natTransEquiv _ _
      (fun _ : Unit ↦ isSplitSimpleFamily_simpleClasses k)).injective
    funext s
    simp only [IsSplitSimpleFamily.natTransEquiv_apply, NatTrans.comp_app, NatTrans.id_app]
    -- The evaluated Pi functor endpoints are semireducible aliases.
    erw [normalizedDoubleDualPiHom_app, normalizedDoubleDualPiInv_app]
    exact (normalizedDoubleDualIso k (s ()).repr).hom_inv_id
  inv_hom_id := by
    apply (IsSplitSimpleFamily.natTransEquiv _ _
      (fun _ : Unit ↦ isSplitSimpleFamily_simpleClasses k)).injective
    funext s
    simp only [IsSplitSimpleFamily.natTransEquiv_apply, NatTrans.comp_app, NatTrans.id_app]
    -- The evaluated Pi functor endpoints are semireducible aliases.
    erw [normalizedDoubleDualPiInv_app, normalizedDoubleDualPiHom_app]
    exact (normalizedDoubleDualIso k (s ()).repr).inv_hom_id

/-- The normalized isomorphisms on simple classes extend to the whole category. -/
noncomputable def normalizedDoubleDualNatIso : 𝟭 C ≅ doubleRightDualFunctor C :=
  NatIso.ofComponents (fun X ↦ (normalizedDoubleDualPiIso k).app (fun _ : Unit ↦ X))
    (fun f ↦ (normalizedDoubleDualPiIso k).hom.naturality (fun _ : Unit ↦ f))

/-- On each chosen representative the inverse is the normalized inverse. -/
private theorem normalizedDoubleDualNatIso_inv_app (S : SimpleClasses C) :
    (normalizedDoubleDualNatIso k (C := C)).inv.app S.repr =
      (normalizedDoubleDualIso k S.repr).inv := by
  simp only [normalizedDoubleDualNatIso, NatIso.ofComponents_inv_app, Iso.app_inv,
    normalizedDoubleDualPiIso]
  exact normalizedDoubleDualPiInv_app k (fun _ ↦ S)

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
  rw [← doubleDualTrace_rightAdjointMate_eq_of_iso e
    ((normalizedDoubleDualNatIso k).inv.app S.repr)
    ((normalizedDoubleDualNatIso k).inv.app X) hn]
  rw [normalizedDoubleDualNatIso_inv_app]
  exact doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv k S.repr

/-- The comparison at every simple object is its existing normalized double-dual isomorphism. -/
theorem normalizedDoubleDualNatIso_app_simple (X : C) [Simple X] :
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
  apply TauCeti.natTrans_ext_of_simpleClasses
  intro S
  rw [normalizedDoubleDualNatIso_hom_app_simple k S.repr, ← Iso.app_hom]
  exact congrArg Iso.hom (eq_normalizedDoubleDualIso k (X := S.repr)
    (a.app S.repr) (by rw [Iso.app_inv]; exact ha S))


end TauCeti
