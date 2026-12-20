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
The comparison on a simple right dual is the inverse right-adjoint mate scaled by the trace
scalar; its squared norm and forward trace agree with those on the original simple object.
The unit component is the double-dual unit comparison. Monoidality is not asserted.
Additivity and simple endomorphism finiteness come from the generic
rigid and simple-class APIs.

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
theorem doubleDualTrace_rightAdjointMate_normalizedDoubleDualNatIso_inv_app
    (X : C) [Simple X] :
    doubleDualTrace (((normalizedDoubleDualNatIso k (C := C)).inv.app X)ᘁ) =
      𝟙 (𝟙_ C) := by
  let S := SimpleClasses.classOf X
  let e := SimpleClasses.classOfReprIso X
  have hn := (normalizedDoubleDualNatIso k (C := C)).inv.naturality e.hom
  -- Naturality uses dual-functor maps; identify them with the iterated mates.
  change e.homᘁᘁ ≫ (normalizedDoubleDualNatIso k).inv.app X =
    (normalizedDoubleDualNatIso k).inv.app S.repr ≫ e.hom at hn
  rw [← doubleDualTrace_rightAdjointMate_iso e
    ((normalizedDoubleDualNatIso k).inv.app S.repr)
    ((normalizedDoubleDualNatIso k).inv.app X) hn]
  rw [normalizedDoubleDualNatIso_inv_app]
  exact doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv k S.repr

/-- The comparison at every simple object is its existing normalized double-dual isomorphism. -/
theorem normalizedDoubleDualNatIso_app_simple (X : C) [Simple X] :
    (normalizedDoubleDualNatIso k (C := C)).app X = normalizedDoubleDualIso k X :=
  eq_normalizedDoubleDualIso k (X := X) _
    (doubleDualTrace_rightAdjointMate_normalizedDoubleDualNatIso_inv_app k X)

/-- The forward component at every simple object is the normalized comparison. -/
@[simp] theorem normalizedDoubleDualNatIso_hom_app_simple (X : C) [Simple X] :
    (normalizedDoubleDualNatIso k (C := C)).hom.app X =
      (normalizedDoubleDualIso k X).hom :=
  congrArg Iso.hom (normalizedDoubleDualNatIso_app_simple k X)

/-- The inverse component at every simple object is the normalized inverse. -/
@[simp] theorem normalizedDoubleDualNatIso_inv_app_simple (X : C) [Simple X] :
    (normalizedDoubleDualNatIso k (C := C)).inv.app X =
      (normalizedDoubleDualIso k X).inv :=
  congrArg Iso.inv (normalizedDoubleDualNatIso_app_simple k X)

/-- The normalized traces on simple classes determine the whole natural comparison. -/
theorem eq_normalizedDoubleDualNatIso (a : 𝟭 C ≅ doubleRightDualFunctor C)
    (ha : ∀ S : SimpleClasses C, doubleDualTrace ((a.inv.app S.repr)ᘁ) = 𝟙 (𝟙_ C)) :
    a = normalizedDoubleDualNatIso k := by
  apply Iso.ext
  apply TauCeti.natTrans_ext_of_simple
  intro X hX
  let S := SimpleClasses.classOf X
  let e := SimpleClasses.classOfReprIso X
  have hS : a.hom.app S.repr = (normalizedDoubleDualNatIso k).hom.app S.repr := by
    rw [normalizedDoubleDualNatIso_hom_app_simple k S.repr]
    exact congrArg Iso.hom (eq_normalizedDoubleDualIso k (X := S.repr)
      (a.app S.repr) (ha S))
  apply (cancel_epi ((𝟭 C).map e.hom)).1
  rw [a.hom.naturality, hS, ← (normalizedDoubleDualNatIso k).hom.naturality]


end TauCeti

namespace TauCeti

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

/-- The natural normalized comparison has the same squared norm on simple right duals. -/
@[simp] theorem squaredNorm_normalizedDoubleDualNatIso_rightDual (X : C) [Simple X] :
    squaredNorm ((normalizedDoubleDualNatIso k (C := C)).app (Xᘁ : C)) =
      squaredNorm ((normalizedDoubleDualNatIso k (C := C)).app X) :=
  squaredNorm_rightDual_comparison k X _ _

/-- The natural normalized comparison has the same explicit formula on a simple right dual. -/
theorem normalizedDoubleDualNatIso_hom_app_rightDual_of_trace (X : C) [Simple X]
    (a : X ≅ (Xᘁ : C)ᘁ) (γ : k) (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C)) :
    (normalizedDoubleDualNatIso k (C := C)).hom.app (Xᘁ : C) = γ • a.invᘁ := by
  rw [normalizedDoubleDualNatIso_hom_app_simple]
  exact normalizedDoubleDualIso_rightDual_hom_of_trace k X a γ hγ

/-- A unique nonzero trace scalar describes dual compatibility of the natural normalized
comparison on every simple object. -/
theorem existsUnique_smul_normalizedDoubleDualNatIso_hom_app_rightDual (X : C) [Simple X] :
    ∃! γ : k, γ ≠ 0 ∧
      doubleDualTrace ((normalizedDoubleDualNatIso k (C := C)).hom.app X) =
        γ • 𝟙 (𝟙_ C) ∧
      (normalizedDoubleDualNatIso k (C := C)).hom.app (Xᘁ : C) =
        γ • ((normalizedDoubleDualNatIso k (C := C)).inv.app X)ᘁ := by
  let a := (normalizedDoubleDualNatIso k (C := C)).app X
  obtain ⟨γ, hγ⟩ := endomorphism_simple_eq_smul_id k (doubleDualTrace a.hom)
  refine ⟨γ, ⟨doubleDualTrace_scalar_ne_zero k X a γ hγ.symm, hγ.symm,
    normalizedDoubleDualNatIso_hom_app_rightDual_of_trace k X a γ hγ.symm⟩, ?_⟩
  intro δ hδ
  exact smul_left_injective k (id_ne_zero (𝟙_ C)) (hδ.2.1.symm.trans hγ.symm)

/-- The normalized natural comparison satisfies unit compatibility. -/
theorem normalizedDoubleDualNatIso_hom_app_unit :
    (normalizedDoubleDualNatIso k (C := C)).hom.app (𝟙_ C) =
      ε (doubleRightDualFunctor C) := by
  rw [normalizedDoubleDualNatIso_hom_app_simple, normalizedDoubleDualIso_unit,
    Functor.Monoidal.εIso_hom]

end TauCeti
