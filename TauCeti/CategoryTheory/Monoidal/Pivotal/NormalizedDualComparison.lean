/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.DualBasis
public import TauCeti.CategoryTheory.Monoidal.Pivotal.SquaredNorm
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily

/-!
# Natural normalized double-dual comparison

Normalized double-dual isomorphisms on simple classes extend uniquely to a natural isomorphism.
This module gives its components at simple objects and uniqueness under trace normalization.
Monoidality is not asserted. Additivity and simple endomorphism finiteness come from the
rigid and simple-class APIs.

An explicitly supplied natural isomorphism from the double-right-dual functor to the identity
induces an endomorphism trace (`CategoryTheory.Iso.doubleDualTraceOfNatIso`). It is cyclic and
invariant under conjugation without assuming that the isomorphism is monoidal. The generic
component formulas `CategoryTheory.Iso.inv_app_eq_sum_decomp` and
`CategoryTheory.Iso.hom_app_eq_sum_decomp` reconstruct either component from any finite simple
decomposition. Their specializations below apply to the normalized comparison.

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

namespace CategoryTheory.Iso

open TauCeti
open CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- The inverse component of `a : T ≅ 𝟭 C` is the sum of its components on any finite
decomposition into simple objects. This naturality formula does not require `T` to be additive. -/
theorem inv_app_eq_sum_decomp {T : C ⥤ C} [Preadditive C] (a : T ≅ 𝟭 C)
    {X : C} {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, CategoryTheory.Simple (S i)] [HasBiproduct S]
    (e : X ≅ ⨁ S) :
    a.inv.app X = ∑ i, SimpleClasses.decompProj S e i ≫
      a.inv.app (SimpleClasses.classOf (S i)).repr ≫
      T.map (SimpleClasses.decompIncl S e i) := by
  rw [SimpleClasses.hom_eq_sum_decompProj_comp_decompIncl_comp S e (a.inv.app X)]
  apply Finset.sum_congr rfl
  intro i _
  have h := a.inv.naturality (SimpleClasses.decompIncl S e i)
  change SimpleClasses.decompIncl S e i ≫ a.inv.app X =
    a.inv.app (SimpleClasses.classOf (S i)).repr ≫
      T.map (SimpleClasses.decompIncl S e i) at h
  simpa only [Category.assoc] using congrArg
    (fun q ↦ SimpleClasses.decompProj S e i ≫ q) h

/-- The forward component of `a : T ≅ 𝟭 C` is the sum of its components on any finite
decomposition into simple objects. This is the forward form of `Iso.inv_app_eq_sum_decomp`. -/
theorem hom_app_eq_sum_decomp {T : C ⥤ C} [Preadditive C] (a : T ≅ 𝟭 C)
    {X : C} {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, CategoryTheory.Simple (S i)] [HasBiproduct S]
    (e : X ≅ ⨁ S) :
    a.hom.app X = ∑ i, T.map (SimpleClasses.decompProj S e i) ≫
      a.hom.app (SimpleClasses.classOf (S i)).repr ≫
      SimpleClasses.decompIncl S e i := by
  rw [SimpleClasses.hom_eq_sum_comp_decompProj_comp_decompIncl S e (a.hom.app X)]
  apply Finset.sum_congr rfl
  intro i _
  have h := a.hom.naturality (SimpleClasses.decompProj S e i)
  change T.map (SimpleClasses.decompProj S e i) ≫
      a.hom.app (SimpleClasses.classOf (S i)).repr =
    a.hom.app X ≫ SimpleClasses.decompProj S e i at h
  simpa only [Category.assoc] using congrArg
    (fun q ↦ q ≫ SimpleClasses.decompIncl S e i) h.symm

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The trace on endomorphisms induced by an explicitly supplied natural isomorphism from the
double-right-dual functor to the identity. No pivotal or monoidal compatibility of `a` is assumed. -/
noncomputable def doubleDualTraceOfNatIso
    (a : doubleRightDualFunctor C ≅ 𝟭 C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  TauCeti.doubleDualTrace (f ≫ (a.inv.app X : X ⟶ (Xᘁ : C)ᘁ))

/-- The trace induced by a natural double-dual comparison is cyclic. -/
theorem doubleDualTraceOfNatIso_comm (a : doubleRightDualFunctor C ≅ 𝟭 C)
    {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    a.doubleDualTraceOfNatIso (f ≫ g) = a.doubleDualTraceOfNatIso (g ≫ f) := by
  unfold doubleDualTraceOfNatIso
  let aX : X ⟶ (Xᘁ : C)ᘁ := a.inv.app X
  let aY : Y ⟶ (Yᘁ : C)ᘁ := a.inv.app Y
  change TauCeti.doubleDualTrace ((f ≫ g) ≫ aX) =
    TauCeti.doubleDualTrace ((g ≫ f) ≫ aY)
  rw [Category.assoc, TauCeti.doubleDualTrace_comm]
  have h := a.inv.naturality f
  change f ≫ aY = aX ≫ (fᘁ)ᘁ at h
  rw [Category.assoc, ← h, ← Category.assoc]

/-- The trace induced by a natural double-dual comparison is invariant under conjugation. -/
theorem doubleDualTraceOfNatIso_conj (a : doubleRightDualFunctor C ≅ 𝟭 C)
    {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    a.doubleDualTraceOfNatIso (e.hom ≫ f ≫ e.inv) =
      a.doubleDualTraceOfNatIso f := by
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    a.doubleDualTraceOfNatIso_comm e.hom (f ≫ e.inv)

end CategoryTheory.Iso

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
  natIsoOfSimpleClasses (F := 𝟭 C) (G := doubleRightDualFunctor C)
    (isSplitSimpleFamily_simpleClasses k)
    (fun S ↦ normalizedDoubleDualIso k S.repr)

/-- The endomorphism trace induced by the normalized double-dual comparison. It uses the
explicitly constructed natural isomorphism and does not install a pivotal structure on `C`. -/
noncomputable def normalizedDoubleDualTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  (normalizedDoubleDualNatIso k (C := C)).symm.doubleDualTraceOfNatIso f

/-- The normalized double-dual trace is cyclic. -/
theorem normalizedDoubleDualTrace_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    normalizedDoubleDualTrace k (f ≫ g) = normalizedDoubleDualTrace k (g ≫ f) :=
  (normalizedDoubleDualNatIso k (C := C)).symm.doubleDualTraceOfNatIso_comm f g

/-- The normalized double-dual trace is invariant under an isomorphic change of basis. -/
theorem normalizedDoubleDualTrace_conj {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    normalizedDoubleDualTrace k (e.hom ≫ f ≫ e.inv) = normalizedDoubleDualTrace k f :=
  (normalizedDoubleDualNatIso k (C := C)).symm.doubleDualTraceOfNatIso_conj e f

/-- The forward normalized component is reconstructed naturally from its components on any
finite decomposition into simple objects. -/
theorem normalizedDoubleDualNatIso_hom_app_eq_sum_decomp
    {X : C} {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)] [HasBiproduct S]
    (e : X ≅ ⨁ S) :
    (normalizedDoubleDualNatIso k).hom.app X =
      ∑ i, SimpleClasses.decompProj S e i ≫
        (normalizedDoubleDualNatIso k).hom.app (SimpleClasses.classOf (S i)).repr ≫
          (doubleRightDualFunctor C).map (SimpleClasses.decompIncl S e i) :=
  (normalizedDoubleDualNatIso k (C := C)).symm.inv_app_eq_sum_decomp S e

/-- The inverse normalized component is reconstructed naturally from its components on any
finite decomposition into simple objects. -/
theorem normalizedDoubleDualNatIso_inv_app_eq_sum_decomp
    {X : C} {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)] [HasBiproduct S]
    (e : X ≅ ⨁ S) :
    (normalizedDoubleDualNatIso k).inv.app X =
      ∑ i, (doubleRightDualFunctor C).map (SimpleClasses.decompProj S e i) ≫
        (normalizedDoubleDualNatIso k).inv.app (SimpleClasses.classOf (S i)).repr ≫
          SimpleClasses.decompIncl S e i :=
  (normalizedDoubleDualNatIso k (C := C)).symm.hom_app_eq_sum_decomp S e

/-- On each chosen representative the inverse is the normalized inverse. -/
private theorem normalizedDoubleDualNatIso_inv_app (S : SimpleClasses C) :
    (normalizedDoubleDualNatIso k (C := C)).inv.app S.repr =
      (normalizedDoubleDualIso k S.repr).inv := by
  exact natIsoOfSimpleClasses_inv_app_repr (F := 𝟭 C) (G := doubleRightDualFunctor C)
    (isSplitSimpleFamily_simpleClasses k)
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
