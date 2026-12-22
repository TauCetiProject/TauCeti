/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.InternalHom
public import TauCeti.CategoryTheory.Monoidal.Mod.Tensor
import TauCeti.CategoryTheory.Monoidal.Mod.Basic

/-!
# The free module functor is strong monoidal

Let `A` be a commutative monoid object in a braided monoidal category `C` with coequalizers, such
that tensoring on either side with any object preserves all (universe-`0` small) colimits, not only
coequalizers. These are the hypotheses of `Mod.monoidalCategory`, which gives left `A`-modules the
balanced tensor product `M ⊗_A N`. Tensoring over `A` with the free module `A ⊗ V` is tensoring
with `V` in `C`, so the free module functor `X ↦ A ⊗ X` is strong monoidal:
`(A ⊗ X) ⊗_A (A ⊗ Y) ≅ A ⊗ (X ⊗ Y)`. The braiding of `C` need not be symmetric, and `C` need not be
closed. Only `Mod.tensorLeftFreeIso`, which does not involve the balanced tensor product, needs no
braiding, commutativity or colimit hypotheses.

The coherence conditions come from the adjunction. The quotient maps `M ⊗ N ⟶ M ⊗_A N` and the
unit of `A` make the forgetful functor lax monoidal, so its left adjoint is oplax monoidal, and it
remains to check that the oplax comparison maps are invertible.

## Main definitions

* `Mod.tensorLeftFreeIso V`: tensoring the free module on `V` with an object is free on the tensor
  product of generators.
* `Mod.tensorFreeIso M` and `Mod.tensorRightFreeIso V`: the comparison `M ⊗_A (A ⊗ V) ≅ M ⊗ V`,
  natural in `V` and in `M`.
* `Mod.forgetLaxMonoidal`: the forgetful functor is lax monoidal.
* `Mod.freeModMonoidal`: the free module functor is strong monoidal.

## Main statements

* `Mod.tensorπ_tensorFreeIso_hom`: on representatives, `M ⊗_A (A ⊗ V) ⟶ M ⊗ V` is the right action
  of `A` on `M`.
* `Mod.freeModAdjunction_isMonoidal`: the free-forgetful adjunction is monoidal.
* `Mod.freeModι_tensorπ_μ_hom`: the tensorator of the free module functor on generators.

## References

* A. Kirillov Jr. and V. Ostrik, *On a q-analog of the McKay correspondence and the ADE
  classification of `sl₂` conformal field theories*, Adv. Math. 171 (2002), Theorem 1.6.
-/

public section

universe v u

namespace CategoryTheory.Mod

open MonoidalCategory BraidedCategory MonObj Limits
open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Tensoring a free module with an object is free on the tensor of generators. -/
def tensorLeftFreeIso (V : C) :
    Mod.tensorLeft ((freeMod A).obj V) ≅
      MonoidalCategory.tensorLeft V ⋙ freeMod A :=
  NatIso.ofComponents (fun K ↦
    { hom := Hom.mk' (M := (Mod.tensorLeft ((freeMod A).obj V)).obj K)
        (N := (freeMod A).obj (V ⊗ K)) (α_ A V K).hom (by
        rw [tensorLeft_smul, freeMod_smul A (V ⊗ K), freeMod_smul A V]
        simp only [selfLeftAction_actionHomRight, Category.assoc, comp_whiskerRight]
        rw [associator_naturality_left]
        monoidal)
      inv := Hom.mk' (M := (freeMod A).obj (V ⊗ K))
        (N := (Mod.tensorLeft ((freeMod A).obj V)).obj K) (α_ A V K).inv (by
        rw [tensorLeft_smul, freeMod_smul A (V ⊗ K), freeMod_smul A V]
        simp only [selfLeftAction_actionHomRight, Category.assoc, comp_whiskerRight]
        rw [associator_inv_naturality_left]
        monoidal) })
    (by intro K L f; ext; simp)

/-- The free tensor comparison is the ambient associator. -/
@[simp]
lemma tensorLeftFreeIso_hom_app_hom (V K : C) :
    ((tensorLeftFreeIso (A := A) V).hom.app K).hom = (α_ A V K).hom := by rfl

/-- The inverse free tensor comparison is the inverse ambient associator. -/
@[simp]
lemma tensorLeftFreeIso_inv_app_hom (V K : C) :
    ((tensorLeftFreeIso (A := A) V).inv.app K).hom = (α_ A V K).inv := by rfl

variable [BraidedCategory C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

section TensorFree

variable (M : Mod C A) (V : C)

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)] in
/-- The right action of `A` on `M`, tensored with `V`, is balanced between `M` and the free module
on `V`. -/
private lemma tensorFree_condition :
    ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ (A ⊗ V) ≫
        (α_ M.X A V).inv ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ V =
      (α_ M.X A (A ⊗ V)).hom ≫ M.X ◁ ((freeMod A).obj V).mod.smul ≫
        (α_ M.X A V).inv ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ V := by
  have h : M.X ◁ μ[A] ≫ (β_ A M.X).inv ≫ γ[A, M.X] = (α_ M.X A A).inv ≫
      ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ A ≫ (β_ A M.X).inv ≫ γ[A, M.X] :=
    (toBimod.obj M).right_assoc
  rw [freeMod_smul, whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, h, associator_inv_naturality_left_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- The map `M ⊗_A (A ⊗ V) ⟶ M ⊗ V` induced by the right action of `A` on `M`. -/
private noncomputable def tensorFreeHom : (M ⊗ (freeMod A).obj V).X ⟶ M.X ⊗ V :=
  tensorDesc (M := M) (N := (freeMod A).obj V)
    ((α_ M.X A V).inv ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ V) (tensorFree_condition M V)

private lemma tensorπ_tensorFreeHom : tensorπ M ((freeMod A).obj V) ≫ tensorFreeHom M V =
    (α_ M.X A V).inv ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ V :=
  tensorπ_tensorDesc _ _

private lemma freeModι_tensorπ_tensorFreeHom :
    M.X ◁ freeModι A V ≫ tensorπ M ((freeMod A).obj V) ≫ tensorFreeHom M V = 𝟙 (M.X ⊗ V) := by
  have h : M.X ◁ η[A] ≫ (β_ A M.X).inv ≫ γ[A, M.X] = (ρ_ M.X).hom :=
    (toBimod.obj M).actRight_one
  rw [tensorπ_tensorFreeHom, freeModι_def, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, h]
  monoidal

private lemma tensorFreeHom_freeModι_tensorπ :
    tensorFreeHom M V ≫ M.X ◁ freeModι A V ≫ tensorπ M ((freeMod A).obj V) = 𝟙 _ := by
  apply tensor_hom_ext
  have h : A ◁ freeModι A V ≫ ((freeMod A).obj V).mod.smul = 𝟙 (A ⊗ V) := by
    simpa using congrArg Hom.hom (freeModDesc_ι A ((freeMod A).obj V) (𝟙 _))
  rw [reassoc_of% tensorπ_tensorFreeHom, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc, tensorπ_condition M ((freeMod A).obj V),
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, h, whiskerLeft_id, Category.id_comp,
    Category.comp_id]

/-- The inclusion of the generators of the second factor into `M ⊗_A (A ⊗ V)` is `A`-linear. -/
private lemma smul_freeModι_tensorπ :
    ((Mod.tensorLeft M).obj V).mod.smul ≫ M.X ◁ freeModι A V ≫ tensorπ M ((freeMod A).obj V) =
      A ◁ (M.X ◁ freeModι A V ≫ tensorπ M ((freeMod A).obj V)) ≫
        (M ⊗ (freeMod A).obj V).mod.smul := by
  rw [tensorLeft_smul, whiskerLeft_comp, Category.assoc, Category.assoc,
    whiskerLeft_tensorπ_smul, associator_inv_naturality_right_assoc, whisker_exchange_assoc]

/-- The map `M ⊗_A (A ⊗ V) ⟶ M ⊗ V` is `A`-linear, as the inverse of a linear map. -/
private lemma smul_tensorFreeHom :
    (M ⊗ (freeMod A).obj V).mod.smul ≫ tensorFreeHom M V =
      A ◁ tensorFreeHom M V ≫ ((Mod.tensorLeft M).obj V).mod.smul := by
  have h : A ◁ tensorFreeHom M V ≫ A ◁ (M.X ◁ freeModι A V ≫ tensorπ M ((freeMod A).obj V)) =
      𝟙 _ := by
    rw [← whiskerLeft_comp, tensorFreeHom_freeModι_tensorπ, whiskerLeft_id]
  refine (Category.id_comp _).symm.trans ((h.symm =≫ _).trans ?_)
  rw [Category.assoc, ← reassoc_of% smul_freeModι_tensorπ M V, freeModι_tensorπ_tensorFreeHom,
    Category.comp_id]

end TensorFree

/-- Balanced tensoring with a free module is tensoring with its generating object,
naturally in that object. As for the balanced tensor product itself, `C` has coequalizers and
tensoring on either side preserves universe-`0` small colimits. -/
noncomputable def tensorFreeIso (M : Mod C A) :
    freeMod A ⋙ MonoidalCategory.tensorLeft M ≅ Mod.tensorLeft M :=
  (NatIso.ofComponents (fun V ↦
    { hom := Hom.mk' (M := (Mod.tensorLeft M).obj V) (N := M ⊗ (freeMod A).obj V)
        (M.X ◁ freeModι A V ≫ tensorπ M ((freeMod A).obj V)) (smul_freeModι_tensorπ M V)
      inv := Hom.mk' (M := M ⊗ (freeMod A).obj V) (N := (Mod.tensorLeft M).obj V)
        (tensorFreeHom M V) (smul_tensorFreeHom M V)
      hom_inv_id := Mod.hom_ext _ _ (by
        simpa using freeModι_tensorπ_tensorFreeHom M V)
      inv_hom_id := by
        apply Mod.hom_ext
        exact tensorFreeHom_freeModι_tensorπ M V })
    (fun {V W} f ↦ by
      apply Mod.hom_ext
      simp only [comp_hom', Hom.mk'_hom, Functor.comp_map, curriedTensor_obj_map, Category.assoc,
        tensorπ_whiskerLeft_hom]
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, freeModι_naturality]
      rfl)).symm

/-- The inverse balanced comparison inserts the free generators and takes their balanced class. -/
@[simp]
lemma tensorFreeIso_inv_app_hom (M : Mod C A) (V : C) :
    ((tensorFreeIso M).inv.app V).hom =
      M.X ◁ freeModι A V ≫ tensorπ M ((freeMod A).obj V) := (rfl)

/-- The balanced comparison sends the class of `m ⊗ (a ⊗ v)` to `m a ⊗ v`, for the right action of
`A` on `M` given by the inverse braiding. -/
@[reassoc]
lemma tensorπ_tensorFreeIso_hom (M : Mod C A) (V : C) :
    tensorπ M ((freeMod A).obj V) ≫ ((tensorFreeIso M).hom.app V).hom =
      (α_ M.X A V).inv ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ V :=
  tensorπ_tensorFreeHom M V

/-- On generators, the free balanced tensor comparison is the identity on `M.X ⊗ V`. -/
@[simp↓, reassoc (attr := simp↓)]
lemma freeModι_tensorπ_tensorFreeIso_hom (M : Mod C A) (V : C) :
    M.X ◁ freeModι A V ≫ tensorπ M ((freeMod A).obj V) ≫
      ((tensorFreeIso M).hom.app V).hom = 𝟙 (M.X ⊗ V) :=
  freeModι_tensorπ_tensorFreeHom M V

/-- The balanced free comparison is natural in the other module as well. -/
noncomputable def tensorRightFreeIso (V : C) :
    MonoidalCategory.tensorRight ((freeMod A).obj V) ≅ Mod.tensorRight (A := A) V :=
  NatIso.ofComponents (fun M ↦ (tensorFreeIso M).app V) (by
    intro M N f
    rw [← cancel_epi ((tensorFreeIso M).inv.app V)]
    apply Hom.ext
    simp only [comp_hom', tensorFreeIso_inv_app_hom, Functor.flip_obj_map,
      curriedTensor_map_app, Category.assoc, tensorπ_whiskerRight_hom_assoc,
      Hom.mk'_hom, Iso.app_hom]
    rw [whisker_exchange_assoc, freeModι_tensorπ_tensorFreeIso_hom,
      freeModι_tensorπ_tensorFreeIso_hom_assoc]
    simp)

/-- The forward free comparison in the module variable is the forward comparison
constructed by fixing the module. -/
@[simp]
lemma tensorRightFreeIso_hom_app (V : C) (M : Mod C A) :
    (tensorRightFreeIso (A := A) V).hom.app M = (tensorFreeIso M).hom.app V := by rfl

/-- The inverse free comparison in the module variable is the inverse comparison
constructed by fixing the module. -/
@[simp]
lemma tensorRightFreeIso_inv_app (V : C) (M : Mod C A) :
    (tensorRightFreeIso (A := A) V).inv.app M = (tensorFreeIso M).inv.app V := by rfl

section Monoidal

/-- The forgetful functor from modules over a commutative monoid object to the ambient category is
lax monoidal: its tensorator is the quotient map onto the balanced tensor product, and its unit
comparison is the unit of the monoid. The ambient category has coequalizers, and tensoring on either
side preserves universe-`0` small colimits. -/
noncomputable instance forgetLaxMonoidal : (Mod.forget (D := C) A).LaxMonoidal where
  «ε» := η[A]
  «μ» M N := tensorπ M N
  μ_natural_left f N := (tensorπ_whiskerRight_hom f N).symm
  μ_natural_right M g := (tensorπ_whiskerLeft_hom M g).symm
  associativity M N P := tensorπ_associator_hom_hom M N P
  left_unitality M :=
    (ModObj.one_smul_self A M.X).symm.trans (_ ≫= (tensorπ_leftUnitor_hom_hom M).symm)
  right_unitality M :=
    (toBimod.obj M).actRight_one.symm.trans (_ ≫= (tensorπ_rightUnitor_hom_hom M).symm)

/-- The unit comparison of the forgetful functor is the unit of `A`. -/
@[simp]
lemma forget_ε : Functor.LaxMonoidal.ε (Mod.forget (D := C) A) = η[A] := (rfl)

/-- The tensorator of the forgetful functor is the quotient map onto the balanced tensor
product. -/
@[simp]
lemma forget_μ (M N : Mod C A) :
    Functor.LaxMonoidal.μ (Mod.forget (D := C) A) M N = tensorπ M N := (rfl)

/-- The map `A ⊗ (X ⊗ Y) ⟶ (A ⊗ X) ⊗_A (A ⊗ Y)` extending the inclusion of the generators is the
inverse of the comparison given by `tensorFreeIso` and `tensorLeftFreeIso`. -/
private lemma freeModDesc_tensor (X Y : C) :
    freeModDesc A ((freeMod A).obj X ⊗ (freeMod A).obj Y)
        ((freeModι A X ⊗ₘ freeModι A Y) ≫ tensorπ ((freeMod A).obj X) ((freeMod A).obj Y)) =
      ((tensorFreeIso ((freeMod A).obj X)).app Y ≪≫ (tensorLeftFreeIso X).app Y).inv := by
  apply freeMod_hom_ext
  rw [freeModι_desc]
  simp only [Iso.trans_inv, Iso.app_inv, Mod.comp_hom',
    tensorLeftFreeIso_inv_app_hom, tensorFreeIso_inv_app_hom, freeModι_tensor_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc]

private lemma freeModDesc_one_hom : (freeModDesc A (𝟙_ (Mod C A)) η[A]).hom = (ρ_ A).hom :=
  (freeModDesc_hom A (𝟙_ (Mod C A)) η[A]).trans (MonObj.mul_one A)

private lemma leftAdjointOplaxMonoidal_δ_freeMod (X Y : C) :
    letI := (freeModAdjunction A).leftAdjointOplaxMonoidal
    Functor.OplaxMonoidal.δ (freeMod A) X Y =
      freeModDesc A ((freeMod A).obj X ⊗ (freeMod A).obj Y)
        ((freeModι A X ⊗ₘ freeModι A Y) ≫ tensorπ ((freeMod A).obj X) ((freeMod A).obj Y)) := by
  rw [Adjunction.leftAdjointOplaxMonoidal_δ, freeModAdjunction_homEquiv, freeModAdjunction_unit_app,
    freeModAdjunction_unit_app]
  exact freeModHomEquiv_symm_apply A _ _ _

private lemma leftAdjointOplaxMonoidal_η_freeMod :
    letI := (freeModAdjunction A).leftAdjointOplaxMonoidal
    Functor.OplaxMonoidal.η (freeMod A) = freeModDesc A (𝟙_ (Mod C A)) η[A] := by
  rw [Adjunction.leftAdjointOplaxMonoidal_η, freeModAdjunction_homEquiv]
  exact freeModHomEquiv_symm_apply A _ _ _

private lemma isIso_freeModDesc_one : IsIso (freeModDesc A (𝟙_ (Mod C A)) η[A]) := by
  have : IsIso ((Mod.forget (D := C) A).map (freeModDesc A (𝟙_ (Mod C A)) η[A])) :=
    (congrArg (fun f ↦ IsIso f) freeModDesc_one_hom).mpr (inferInstanceAs (IsIso (ρ_ A).hom))
  exact isIso_of_reflects_iso _ (Mod.forget (D := C) A)

/-- The free module functor over a commutative monoid object is strong monoidal for the balanced
tensor product: `(A ⊗ X) ⊗_A (A ⊗ Y) ≅ A ⊗ (X ⊗ Y)`. The underlying oplax monoidal structure is the
one induced by the free-forgetful adjunction from the lax monoidal structure on `Mod.forget`. The
ambient category has coequalizers, and tensoring on either side preserves universe-`0` small
colimits. -/
noncomputable instance freeModMonoidal : (freeMod A).Monoidal :=
  letI := (freeModAdjunction A).leftAdjointOplaxMonoidal
  haveI : IsIso (Functor.OplaxMonoidal.η (freeMod A)) := by
    rw [leftAdjointOplaxMonoidal_η_freeMod]
    exact isIso_freeModDesc_one
  haveI (X Y : C) : IsIso (Functor.OplaxMonoidal.δ (freeMod A) X Y) := by
    rw [leftAdjointOplaxMonoidal_δ_freeMod, freeModDesc_tensor]
    infer_instance
  Functor.Monoidal.ofOplaxMonoidal (freeMod A)

/-- The free-forgetful adjunction is monoidal. -/
instance freeModAdjunction_isMonoidal : (freeModAdjunction A).IsMonoidal :=
  letI := (freeModAdjunction A).leftAdjointOplaxMonoidal
  inferInstanceAs (freeModAdjunction A).IsMonoidal

/-- The inverse tensorator of the free module functor extends the map sending generators `x ⊗ y` to
the class of `x ⊗ y`. -/
lemma freeMod_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (freeMod A) X Y =
      freeModDesc A ((freeMod A).obj X ⊗ (freeMod A).obj Y)
        ((freeModι A X ⊗ₘ freeModι A Y) ≫ tensorπ ((freeMod A).obj X) ((freeMod A).obj Y)) :=
  leftAdjointOplaxMonoidal_δ_freeMod X Y

/-- The tensorator of the free module functor is the composite of the comparisons `tensorFreeIso`
and `tensorLeftFreeIso`. -/
lemma freeMod_μ (X Y : C) :
    Functor.LaxMonoidal.μ (freeMod A) X Y =
      (tensorFreeIso ((freeMod A).obj X)).hom.app Y ≫ (tensorLeftFreeIso X).hom.app Y := by
  rw [← cancel_epi (Functor.OplaxMonoidal.δ (freeMod A) X Y), Functor.Monoidal.δ_μ, freeMod_δ,
    freeModDesc_tensor]
  exact (Iso.inv_hom_id _).symm

/-- The tensorator of the free module functor sends the class of the generators `x ⊗ y` to the
generator `x ⊗ y`. -/
@[reassoc (attr := simp)]
lemma freeModι_tensorπ_μ_hom (X Y : C) :
    (freeModι A X ⊗ₘ freeModι A Y) ≫ tensorπ ((freeMod A).obj X) ((freeMod A).obj Y) ≫
      (Functor.LaxMonoidal.μ (freeMod A) X Y).hom = freeModι A (X ⊗ Y) := by
  have h := freeModι A (X ⊗ Y) ≫= congrArg Hom.hom (Functor.Monoidal.δ_μ (freeMod A) X Y)
  rw [comp_hom', freeMod_δ, freeModι_desc_assoc, Category.assoc, id_hom'] at h
  exact h.trans (Category.comp_id _)

/-- The counit comparison of the free module functor extends the unit of `A`. -/
lemma freeMod_η :
    Functor.OplaxMonoidal.η (freeMod A) = freeModDesc A (𝟙_ (Mod C A)) η[A] :=
  leftAdjointOplaxMonoidal_η_freeMod

/-- On underlying objects, the counit comparison `A ⊗ 𝟙_ C ⟶ A` is the right unitor. -/
@[simp]
lemma freeMod_η_hom :
    (Functor.OplaxMonoidal.η (freeMod A)).hom = (ρ_ A).hom := by
  rw [freeMod_η]
  exact freeModDesc_one_hom

/-- On underlying objects, the unit comparison `A ⟶ A ⊗ 𝟙_ C` is the inverse right unitor. -/
@[simp]
lemma freeMod_ε_hom :
    (Functor.LaxMonoidal.ε (freeMod A)).hom = (ρ_ A).inv := by
  have h := congrArg Hom.hom (Functor.Monoidal.ε_η (freeMod A))
  rw [comp_hom', freeMod_η_hom] at h
  exact (Iso.eq_comp_inv (ρ_ A)).2 h |>.trans (Category.id_comp _)

end Monoidal

end CategoryTheory.Mod
