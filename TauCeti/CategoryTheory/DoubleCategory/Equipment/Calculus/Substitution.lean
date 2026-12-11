/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate
public import TauCeti.CategoryTheory.Bicategory.Adjunction.TwoSided
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Substitution and quantification functors in an equipment

In an equipment `D`, restriction and extension along tight arrows `f : a ⟶ c` and `g : b ⟶ d`
assemble into functors between the globular hom-categories:

* `IsEquipment.restrictFunctor f g : LooseHom c d ⥤ LooseHom a b` (substitution along `(f, g)`),
* `IsEquipment.extendFunctor f g : LooseHom a b ⥤ LooseHom c d` (quantification along `(f, g)`).

They form an adjunction `IsEquipment.extendRestrictAdjunction f g : extendFunctor f g ⊣
restrictFunctor f g`, constructed as the composite of the companion–conjoint precomposition and
postcomposition adjunctions (`Bicategory.Adjunction.twoSided`), and compute cells across tight
frames via `IsEquipment.cellEquivRestrictHom` and `IsEquipment.cellEquivExtendHom`.

With the canonical identity and composition natural isomorphisms (`IsEquipment.restrictIdIso`,
`IsEquipment.restrictCompNatIso`, `IsEquipment.extendIdIso`, `IsEquipment.extendCompNatIso`),
restriction and extension assemble into pseudofunctors
`IsEquipment.restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat` and
`IsEquipment.extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat`. For the comparison
with the pseudofunctor of fibers of `PseudoDoubleCategory.srcTgt D`, see
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fibers`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 4.1 and §5.
* M. Lambert, *Quantification in double-categorical database schemas*,
  [arXiv:2608.00913](https://arxiv.org/abs/2608.00913), Discussion 5.4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory
  CategoryTheory.Pseudofunctor.StrongTrans

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

/-! ### Restriction and extension functors and their adjunction -/

section Functors

/-- Restriction along `(f, g)` as a functor `LooseHom c d ⥤ LooseHom a b`. Exposed so its object
and morphism actions reduce definitionally to `restrict` and `restrictMap`. -/
@[expose]
noncomputable def restrictFunctor {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    LooseHom c d ⥤ LooseHom a b :=
  Bicategory.precomp (⟨d⟩ : LooseBicat D) (Companion.choose f).loose ⋙
    Bicategory.postcomp (⟨a⟩ : LooseBicat D) (Conjoint.choose g).loose

@[simp]
theorem restrictFunctor_obj {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (n : LooseHom c d) :
    (restrictFunctor f g).obj n = restrict f n g :=
  (rfl)

@[simp]
theorem restrictFunctor_map {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {n n' : LooseHom c d} (α : n ⟶ n') :
    (restrictFunctor f g).map α = restrictMap f g α := by
  dsimp only [restrictFunctor, Functor.comp_map, Bicategory.precomp, Bicategory.postcomp]
  erw [LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def]
  rw [Globular.whiskerLeft_def, Globular.whiskerRight_def, restrictMap_def]

/-- Extension along `(f, g)` as a functor `LooseHom a b ⥤ LooseHom c d`. Exposed so its object
and morphism actions reduce definitionally to `extend` and `extendMap`. -/
@[expose]
noncomputable def extendFunctor {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    LooseHom a b ⥤ LooseHom c d :=
  Bicategory.precomp (⟨b⟩ : LooseBicat D) (Conjoint.choose f).loose ⋙
    Bicategory.postcomp (⟨c⟩ : LooseBicat D) (Companion.choose g).loose

@[simp]
theorem extendFunctor_obj {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (m : LooseHom a b) :
    (extendFunctor f g).obj m = extend f m g :=
  (rfl)

@[simp]
theorem extendFunctor_map {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {m m' : LooseHom a b} (α : m ⟶ m') :
    (extendFunctor f g).map α = extendMap f g α := by
  dsimp only [extendFunctor, Functor.comp_map, Bicategory.precomp, Bicategory.postcomp]
  erw [LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def]
  rw [Globular.whiskerLeft_def, Globular.whiskerRight_def, extendMap_def]

/-- Cells across `(f, g)` correspond bijectively to globular cells into `restrict f n g`. -/
noncomputable def cellEquivRestrictHom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (m : LooseHom a b) (n : LooseHom c d) :
    Cell m n f g ≃ (m ⟶ (restrictFunctor f g).obj n) :=
  slideRestrictionEquiv (Companion.choose f) (Conjoint.choose g)

@[simp]
theorem cellEquivRestrictHom_symm_apply {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (m : LooseHom a b) (n : LooseHom c d) (φ : m ⟶ (restrictFunctor f g).obj n) :
    (cellEquivRestrictHom f g m n).symm φ =
      vcomp φ (restrictCell f n g) (Category.id_comp f) (Category.id_comp g) := by
  dsimp only [cellEquivRestrictHom]
  exact (slideRestrictionEquiv_symm_apply (Companion.choose f) (Conjoint.choose g) φ).trans
    (by rw [restrictCell_eq_ofCompanionConjoint]; rfl)

@[simp]
theorem cellEquivRestrictHom_vcomp_restrictCell {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (m : LooseHom a b) (n : LooseHom c d) (α : Cell m n f g) :
    vcomp (cellEquivRestrictHom f g m n α) (restrictCell f n g)
        (Category.id_comp f) (Category.id_comp g) = α := by
  rw [← cellEquivRestrictHom_symm_apply, Equiv.symm_apply_apply]

/-- Cells across `(f, g)` correspond bijectively to globular cells out of `extend f m g`. -/
noncomputable def cellEquivExtendHom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (m : LooseHom a b) (n : LooseHom c d) :
    Cell m n f g ≃ ((extendFunctor f g).obj m ⟶ n) :=
  slideExtensionEquiv (Conjoint.choose f) (Companion.choose g)

@[simp]
theorem cellEquivExtendHom_symm_apply {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (m : LooseHom a b) (n : LooseHom c d) (ψ : (extendFunctor f g).obj m ⟶ n) :
    (cellEquivExtendHom f g m n).symm ψ =
      vcomp (extendCell f m g) ψ (Category.comp_id f) (Category.comp_id g) := by
  dsimp only [cellEquivExtendHom]
  exact (slideExtensionEquiv_symm_apply (Conjoint.choose f) (Companion.choose g) ψ).trans
    (by rw [extendCell_eq_ofConjointCompanion]; rfl)

@[simp]
theorem extendCell_vcomp_cellEquivExtendHom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (m : LooseHom a b) (n : LooseHom c d) (α : Cell m n f g) :
    vcomp (extendCell f m g) (cellEquivExtendHom f g m n α)
        (Category.comp_id f) (Category.comp_id g) = α := by
  rw [← cellEquivExtendHom_symm_apply, Equiv.symm_apply_apply]

/-- Extension along `(f, g)` is left adjoint to restriction along `(f, g)`, obtained by composing
the precomposition and postcomposition adjunctions of the companion–conjoint adjunctions for `f`
and `g`. -/
noncomputable def extendRestrictAdjunction {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    extendFunctor f g ⊣ restrictFunctor f g :=
  ((Companion.choose f).adjunction (Conjoint.choose f)).twoSided
    ((Companion.choose g).adjunction (Conjoint.choose g))

/-- The hom-set bijection of `extendRestrictAdjunction f g` agrees with sliding via
`cellEquivExtendHom` and `cellEquivRestrictHom`. -/
@[simp]
theorem extendRestrictAdjunction_homEquiv {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (m : LooseHom a b) (n : LooseHom c d) :
    (extendRestrictAdjunction f g).homEquiv m n =
      (cellEquivExtendHom f g m n).symm.trans (cellEquivRestrictHom f g m n) := by
  ext ψ
  rw [Equiv.trans_apply]
  let α : Cell m n f g := (cellEquivExtendHom f g m n).symm ψ
  let m₀ : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := m
  let n₀ : (⟨c⟩ : LooseBicat D) ⟶ ⟨d⟩ := n
  let ψ₀ : ((Conjoint.choose f).loose ≫ m₀) ≫ (Companion.choose g).loose ⟶ n₀ := by exact ψ
  have hψ : ψ₀ = slideExtensionEquiv (Conjoint.choose f) (Companion.choose g) α :=
    ((slideExtensionEquiv (Conjoint.choose f) (Companion.choose g)).apply_symm_apply ψ).symm
  have hts : (((Companion.choose f).adjunction (Conjoint.choose f)).twoSided
      ((Companion.choose g).adjunction (Conjoint.choose g))).homEquiv m₀ n₀ ψ₀ =
      (slideRestrictionEquiv (Companion.choose f) (Conjoint.choose g) α :
        Globular (m : Loose a b) _) := by
    rw [Bicategory.Adjunction.twoSided_homEquiv]
    dsimp +instances only [Functor.comp_obj, Bicategory.precomp, Bicategory.postcomp,
      Bicategory.precomposing, Bicategory.postcomposing]
    rw [Equiv.trans_apply, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Iso.symm_hom]
    rw [hψ, ← slideConjointEquiv_eq_homEquiv₂_slideExtensionEquiv
        (Conjoint.choose f) (Companion.choose g) (Conjoint.choose g) α,
      slideConjointEquiv_eq_homEquiv₁_slideRestrictionEquiv_comp_associator
        (Companion.choose f) (Conjoint.choose f) (Conjoint.choose g) α]
    simp only [Equiv.symm_apply_apply, LooseBicat.hom_comp_def, LooseBicat.associator_inv,
      Globular.comp_def]
    dsimp only [n₀]
    rw [PseudoDoubleCategory.vcomp_assoc _ (associator (Companion.choose f).loose n _)
        (associatorInv (Companion.choose f).loose n (Conjoint.choose g).loose)
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
      PseudoDoubleCategory.associator_vcomp_inv, PseudoDoubleCategory.vcomp_id]
  exact hts

@[simp]
theorem extendRestrictAdjunction_unit_app_vcomp_restrictCell {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (m : LooseHom a b) :
    vcomp ((extendRestrictAdjunction f g).unit.app m) (restrictCell f (extend f m g) g)
        (Category.id_comp f) (Category.id_comp g) =
      extendCell f m g := by
  have hu : (extendRestrictAdjunction f g).unit.app m =
      (extendRestrictAdjunction f g).homEquiv m ((extendFunctor f g).obj m) (𝟙 _) := by
    rw [CategoryTheory.Adjunction.homEquiv_id]
  rw [hu, extendRestrictAdjunction_homEquiv, Equiv.trans_apply, cellEquivExtendHom_symm_apply,
    LooseHom.id_def]
  exact (congrArg (fun z ↦ vcomp (cellEquivRestrictHom f g m ((extendFunctor f g).obj m) z)
    (restrictCell f (extend f m g) g) (Category.id_comp f) (Category.id_comp g))
    (PseudoDoubleCategory.vcomp_id (extendCell f m g))).trans
    (cellEquivRestrictHom_vcomp_restrictCell f g m (extend f m g) (extendCell f m g))

@[simp]
theorem extendCell_vcomp_extendRestrictAdjunction_counit_app {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (n : LooseHom c d) :
    vcomp (extendCell f (restrict f n g) g) ((extendRestrictAdjunction f g).counit.app n)
        (Category.comp_id f) (Category.comp_id g) =
      restrictCell f n g := by
  have hc : (extendRestrictAdjunction f g).counit.app n =
      ((extendRestrictAdjunction f g).homEquiv ((restrictFunctor f g).obj n) n).symm (𝟙 _) := by
    rw [CategoryTheory.Adjunction.homEquiv_symm_id]
  rw [hc, extendRestrictAdjunction_homEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    cellEquivRestrictHom_symm_apply, LooseHom.id_def]
  exact (congrArg (fun z ↦ vcomp (extendCell f (restrict f n g) g)
    (cellEquivExtendHom f g ((restrictFunctor f g).obj n) n z)
    (Category.comp_id f) (Category.comp_id g))
    (PseudoDoubleCategory.id_vcomp (restrictCell f n g))).trans
    (extendCell_vcomp_cellEquivExtendHom f g (restrict f n g) n (restrictCell f n g))

end Functors

/-! ### Identity and composition natural isomorphisms -/

section IdAndComp

private noncomputable def restrictIdObjIso {a b : D} (n : LooseHom a b) :
    (restrictFunctor (𝟙 a) (𝟙 b)).obj n ≅ n :=
  (Restriction.ofIsCartesianCell (restrictCell (𝟙 a) (n : Loose a b) (𝟙 b))).toGlobularIso.toIso

private theorem restrictIdObjIso_hom {a b : D} (n : LooseHom a b) :
    (restrictIdObjIso n).hom = restrictCell (𝟙 a) n (𝟙 b) := by
  dsimp only [restrictIdObjIso]
  rw [GlobularIso.toIso_hom, Restriction.toGlobularIso_hom, Restriction.ofIsCartesianCell_cell]

/-- Restriction along `(𝟙 a, 𝟙 b)` is naturally isomorphic to the identity functor. -/
noncomputable def restrictIdIso (a b : D) : restrictFunctor (𝟙 a) (𝟙 b) ≅ 𝟭 (LooseHom a b) :=
  NatIso.ofComponents restrictIdObjIso fun {n n'} α ↦ by
    rw [Functor.id_map, LooseHom.comp_def, LooseHom.comp_def,
      restrictFunctor_map, restrictIdObjIso_hom, restrictIdObjIso_hom]
    exact restrictMap_vcomp_restrictCell (𝟙 a) (𝟙 b) α

@[simp]
theorem restrictIdIso_hom_app (a b : D) (n : LooseHom a b) :
    (restrictIdIso a b).hom.app n = restrictCell (𝟙 a) n (𝟙 b) :=
  restrictIdObjIso_hom n

@[simp]
theorem restrictIdIso_inv_app_vcomp_restrictCell (a b : D) (n : LooseHom a b) :
    vcomp ((restrictIdIso a b).inv.app n) (restrictCell (𝟙 a) n (𝟙 b))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) =
      cellId n := by
  rw [← restrictIdIso_hom_app a b n]
  have h := (restrictIdIso a b).inv_hom_id_app n
  dsimp only [restrictFunctor_obj, Functor.id_obj, NatTrans.id_app] at h
  rw [LooseHom.comp_def, LooseHom.id_def] at h
  exact h

private noncomputable def extendIdObjIso {a b : D} (m : LooseHom a b) :
    m ≅ (extendFunctor (𝟙 a) (𝟙 b)).obj m :=
  (Extension.ofIsOpcartesianCell (extendCell (𝟙 a) (m : Loose a b) (𝟙 b))).toGlobularIso.toIso

private theorem extendIdObjIso_hom {a b : D} (m : LooseHom a b) :
    (extendIdObjIso m).hom = extendCell (𝟙 a) m (𝟙 b) := by
  dsimp only [extendIdObjIso]
  rw [GlobularIso.toIso_hom, Extension.toGlobularIso_hom, Extension.ofIsOpcartesianCell_cell]

/-- Extension along `(𝟙 a, 𝟙 b)` is naturally isomorphic to the identity functor. -/
noncomputable def extendIdIso (a b : D) : extendFunctor (𝟙 a) (𝟙 b) ≅ 𝟭 (LooseHom a b) :=
  NatIso.ofComponents (fun m ↦ (extendIdObjIso m).symm) fun {m m'} α ↦ by
    dsimp only [Iso.symm_hom]
    rw [Functor.id_map, Iso.comp_inv_eq, Category.assoc]
    symm
    rw [Iso.inv_comp_eq, LooseHom.comp_def, LooseHom.comp_def,
      extendFunctor_map, extendIdObjIso_hom, extendIdObjIso_hom]
    exact (extendCell_vcomp_extendMap (𝟙 a) (𝟙 b) α).symm

@[simp]
theorem extendIdIso_inv_app (a b : D) (m : LooseHom a b) :
    (extendIdIso a b).inv.app m = extendCell (𝟙 a) m (𝟙 b) :=
  extendIdObjIso_hom m

@[simp]
theorem extendCell_vcomp_extendIdIso_hom_app (a b : D) (m : LooseHom a b) :
    vcomp (extendCell (𝟙 a) m (𝟙 b)) ((extendIdIso a b).hom.app m)
        (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b)) =
      cellId m := by
  rw [← extendIdIso_inv_app a b m]
  have h := (extendIdIso a b).inv_hom_id_app m
  dsimp only [extendFunctor_obj, Functor.id_obj, NatTrans.id_app] at h
  rw [LooseHom.comp_def, LooseHom.id_def] at h
  exact h

private noncomputable def restrictCompGlobIso' {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (n : Loose c d) :
    GlobularIso (restrict hf' n kg') (restrict h (restrict f n g) k) :=
  let R₂ := Restriction.ofIsCartesianCell (restrictCell f n g)
  let R₁ : Restriction h (restrict f n g) k :=
    Restriction.ofIsCartesianCell (restrictCell h (restrict f n g) k)
  let R := Restriction.ofIsCartesianCell (restrictCell hf' n kg')
  Restriction.compIso R₂ R₁ R hf kg

private noncomputable def globIsoToIso {a b : D} {m n : Loose a b} (e : GlobularIso m n) :
    @Iso (LooseHom a b) _ m n where
  hom := e.hom
  inv := e.inv
  hom_inv_id := by
    simpa only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] using e.toIso.hom_inv_id
  inv_hom_id := by
    simpa only [GlobularIso.toIso_hom, GlobularIso.toIso_inv] using e.toIso.inv_hom_id

private noncomputable def restrictCompObjIso' {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (n : LooseHom c d) :
    (restrictFunctor hf' kg').obj n ≅ (restrictFunctor f g ⋙ restrictFunctor h k).obj n :=
  globIsoToIso (restrictCompGlobIso' h f hf' hf k g kg' kg n)

private theorem restrictCompGlobIso'_hom_vcomp {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (n : Loose c d) :
    vcomp (restrictCompGlobIso' h f hf' hf k g kg' kg n).hom
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf kg)
        (Category.id_comp hf') (Category.id_comp kg') =
      restrictCell hf' n kg' := by
  dsimp only [restrictCompGlobIso']
  exact Restriction.compIso_hom_vcomp_cell _ _ _ hf kg

private theorem restrictCompObjIso'_hom_vcomp {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (n : LooseHom c d) :
    vcomp (restrictCompObjIso' h f hf' hf k g kg' kg n).hom
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf kg)
        (Category.id_comp hf') (Category.id_comp kg') =
      restrictCell hf' n kg' :=
  restrictCompGlobIso'_hom_vcomp h f hf' hf k g kg' kg n

private theorem restrictCompObjIso'_inv_vcomp {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (n : LooseHom c d) :
    vcomp (restrictCompObjIso' h f hf' hf k g kg' kg n).inv (restrictCell hf' n kg')
        (Category.id_comp hf') (Category.id_comp kg') =
      vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf kg := by
  dsimp only [restrictCompObjIso', globIsoToIso, restrictCompGlobIso']
  exact Restriction.compIso_inv_vcomp_cell _ _ _ hf kg

private theorem restrictCompGlobIso'_naturality_mid {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg')
    {n n' : Loose c d} (α : Globular n n') :
    vcomp (restrictCompGlobIso' h f hf' hf k g kg' kg n).hom
        (vcomp (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf kg) α
          (Category.comp_id hf') (Category.comp_id kg'))
        (Category.id_comp hf') (Category.id_comp kg') =
      vcomp (restrictCompGlobIso' h f hf' hf k g kg' kg n).hom
        (vcomp (restrictMap h k (restrictMap f g α))
          (vcomp (restrictCell h (restrict f n' g) k) (restrictCell f n' g) hf kg)
          (Category.id_comp hf') (Category.id_comp kg'))
        (Category.id_comp hf') (Category.id_comp kg') := by
  let c₁ := restrictCell h (restrict f n g) k
  let c₂ := restrictCell f n g
  let c₁' := restrictCell h (restrict f n' g) k
  let c₂' := restrictCell f n' g
  rw [PseudoDoubleCategory.vcomp_assoc c₁ c₂ α (hf₁₂ := hf) (hg₁₂ := kg)
      (hf₂₃ := Category.comp_id f) (hg₂₃ := Category.comp_id g)
      (hf := Category.comp_id hf') (hg := Category.comp_id kg') (hf' := hf) (hg' := kg)]
  dsimp only [c₁, c₂, c₁', c₂']
  rw [← restrictMap_vcomp_restrictCell f g α,
    ← PseudoDoubleCategory.vcomp_assoc (restrictCell h (restrict f n g) k)
      (restrictMap f g α) (restrictCell f n' g)
      (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id k)
      (hf₂₃ := Category.id_comp f) (hg₂₃ := Category.id_comp g)
      (hf := hf) (hg := kg) (hf' := hf) (hg' := kg),
    ← restrictMap_vcomp_restrictCell h k (restrictMap f g α),
    PseudoDoubleCategory.vcomp_assoc (restrictMap h k (restrictMap f g α))
      (restrictCell h (restrict f n' g) k) (restrictCell f n' g)
      (hf₁₂ := Category.id_comp h) (hg₁₂ := Category.id_comp k)
      (hf₂₃ := hf) (hg₂₃ := kg)
      (hf := hf) (hg := kg) (hf' := Category.id_comp hf') (hg' := Category.id_comp kg')]

private theorem restrictCompGlobIso'_naturality {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg')
    {n n' : Loose c d} (α : Globular n n') :
    vcomp (vcomp (restrictMap hf' kg' α)
          (restrictCompGlobIso' h f hf' hf k g kg' kg n').hom
          (Category.id_comp (𝟙 a')) (Category.id_comp (𝟙 b')))
        (vcomp (restrictCell h (restrict f n' g) k) (restrictCell f n' g) hf kg)
        (Category.id_comp hf') (Category.id_comp kg') =
      vcomp (vcomp (restrictCompGlobIso' h f hf' hf k g kg' kg n).hom
          (restrictMap h k (restrictMap f g α))
          (Category.id_comp (𝟙 a')) (Category.id_comp (𝟙 b')))
        (vcomp (restrictCell h (restrict f n' g) k) (restrictCell f n' g) hf kg)
        (Category.id_comp hf') (Category.id_comp kg') := by
  let c₁ := restrictCell h (restrict f n g) k
  let c₂ := restrictCell f n g
  let c₁' := restrictCell h (restrict f n' g) k
  let c₂' := restrictCell f n' g
  rw [PseudoDoubleCategory.vcomp_assoc (restrictMap hf' kg' α)
      (restrictCompGlobIso' h f hf' hf k g kg' kg n').hom (vcomp c₁' c₂' hf kg)
      (hf₁₂ := Category.id_comp (𝟙 a')) (hg₁₂ := Category.id_comp (𝟙 b'))
      (hf₂₃ := Category.id_comp hf') (hg₂₃ := Category.id_comp kg')
      (hf := Category.id_comp hf') (hg := Category.id_comp kg')
      (hf' := Category.id_comp hf') (hg' := Category.id_comp kg'),
    restrictCompGlobIso'_hom_vcomp h f hf' hf k g kg' kg n',
    restrictMap_vcomp_restrictCell hf' kg' α,
    ← restrictCompGlobIso'_hom_vcomp h f hf' hf k g kg' kg n,
    PseudoDoubleCategory.vcomp_assoc (restrictCompGlobIso' h f hf' hf k g kg' kg n).hom
      (vcomp c₁ c₂ hf kg) α
      (hf₁₂ := Category.id_comp hf') (hg₁₂ := Category.id_comp kg')
      (hf₂₃ := Category.comp_id hf') (hg₂₃ := Category.comp_id kg')
      (hf := Category.comp_id hf') (hg := Category.comp_id kg')
      (hf' := Category.id_comp hf') (hg' := Category.id_comp kg')]
  refine (restrictCompGlobIso'_naturality_mid h f hf' hf k g kg' kg α).trans ?_
  rw [← PseudoDoubleCategory.vcomp_assoc (restrictCompGlobIso' h f hf' hf k g kg' kg n).hom
      (restrictMap h k (restrictMap f g α))
      (vcomp (restrictCell h (restrict f n' g) k) (restrictCell f n' g) hf kg)
      (hf₁₂ := Category.id_comp (𝟙 a')) (hg₁₂ := Category.id_comp (𝟙 b'))
      (hf₂₃ := Category.id_comp hf') (hg₂₃ := Category.id_comp kg')
      (hf := Category.id_comp hf') (hg := Category.id_comp kg')
      (hf' := Category.id_comp hf') (hg' := Category.id_comp kg')]

/-- Canonical natural isomorphism comparing `restrictFunctor hf' kg'` with the iterated
restriction `restrictFunctor f g ⋙ restrictFunctor h k`, for arbitrary factorizations `h ≫ f = hf'`
and `k ≫ g = kg'`. -/
noncomputable def restrictCompNatIso' {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') :
    restrictFunctor hf' kg' ≅ restrictFunctor f g ⋙ restrictFunctor h k :=
  NatIso.ofComponents (restrictCompObjIso' h f hf' hf k g kg' kg) fun {n n'} α ↦ by
    let c' := vcomp (restrictCell h (restrict f (n' : Loose c d) g) k)
      (restrictCell f (n' : Loose c d) g) hf kg
    have : IsCartesianCell c' := by subst hf kg; exact isCartesianCell_vcomp _ _
    rw [LooseHom.comp_def, LooseHom.comp_def, Functor.comp_map,
      restrictFunctor_map, restrictFunctor_map, restrictFunctor_map]
    refine IsCartesianCell.vcomp_ext c' (Category.id_comp hf') (Category.id_comp kg') ?_
    exact restrictCompGlobIso'_naturality h f hf' hf k g kg' kg α

@[simp]
theorem restrictCompNatIso'_hom_app_vcomp {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (n : LooseHom c d) :
    vcomp ((restrictCompNatIso' h f hf' hf k g kg' kg).hom.app n)
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf kg)
        (Category.id_comp hf') (Category.id_comp kg') =
      restrictCell hf' n kg' :=
  restrictCompObjIso'_hom_vcomp h f hf' hf k g kg' kg n

@[simp]
theorem restrictCompNatIso'_inv_app_vcomp {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf' : a' ⟶ c) (hf : h ≫ f = hf')
    (k : b' ⟶ b) (g : b ⟶ d) (kg' : b' ⟶ d) (kg : k ≫ g = kg') (n : LooseHom c d) :
    vcomp ((restrictCompNatIso' h f hf' hf k g kg' kg).inv.app n) (restrictCell hf' n kg')
        (Category.id_comp hf') (Category.id_comp kg') =
      vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf kg :=
  restrictCompObjIso'_inv_vcomp h f hf' hf k g kg' kg n

/-- Canonical natural isomorphism comparing `restrictFunctor (h ≫ f) (k ≫ g)` with
`restrictFunctor f g ⋙ restrictFunctor h k`. -/
noncomputable def restrictCompNatIso {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) :
    restrictFunctor (h ≫ f) (k ≫ g) ≅ restrictFunctor f g ⋙ restrictFunctor h k :=
  restrictCompNatIso' h f (h ≫ f) rfl k g (k ≫ g) rfl

/-- `restrictCompNatIso` is definitionally `restrictCompNatIso'` with reflexivity proofs. -/
theorem restrictCompNatIso_eq {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) :
    restrictCompNatIso h f k g = restrictCompNatIso' h f (h ≫ f) rfl k g (k ≫ g) rfl := by
  delta restrictCompNatIso
  rfl

@[simp]
theorem restrictCompNatIso_hom_app {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (n : LooseHom c d) :
    (restrictCompNatIso h f k g).hom.app n = (restrictCompIso h f n k g).hom := by
  have : IsCartesianCell
      (vcomp (restrictCell h (restrict f (n : Loose c d) g) k)
        (restrictCell f (n : Loose c d) g) rfl rfl) :=
    isCartesianCell_vcomp _ _
  refine IsCartesianCell.vcomp_ext
    (vcomp (restrictCell h (restrict f (n : Loose c d) g) k)
      (restrictCell f (n : Loose c d) g) rfl rfl)
    (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) ?_
  change vcomp ((restrictCompNatIso' h f (h ≫ f) rfl k g (k ≫ g) rfl).hom.app n)
      (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl)
      (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
    vcomp (restrictCompIso h f n k g).hom
      (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl)
      (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g))
  rw [restrictCompNatIso'_hom_app_vcomp, restrictCompIso_hom_vcomp]

@[simp]
theorem restrictCompNatIso_inv_app {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (n : LooseHom c d) :
    (restrictCompNatIso h f k g).inv.app n = (restrictCompIso h f n k g).inv := by
  refine IsCartesianCell.vcomp_ext (restrictCell (h ≫ f) (n : Loose c d) (k ≫ g))
    (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) ?_
  change vcomp ((restrictCompNatIso' h f (h ≫ f) rfl k g (k ≫ g) rfl).inv.app n)
      (restrictCell (h ≫ f) n (k ≫ g)) (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g)) =
    vcomp (restrictCompIso h f n k g).inv (restrictCell (h ≫ f) n (k ≫ g))
      (Category.id_comp (h ≫ f)) (Category.id_comp (k ≫ g))
  rw [restrictCompNatIso'_inv_app_vcomp, restrictCompIso_inv_vcomp]

private noncomputable def extendCompGlobIso' {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk') (m : Loose a b) :
    GlobularIso (extend fh' m gk') (extend h (extend f m g) k) :=
  let E₁ := Extension.ofIsOpcartesianCell (extendCell f m g)
  let E₂ : Extension h (extend f m g) k :=
    Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k)
  let E := Extension.ofIsOpcartesianCell (extendCell fh' m gk')
  Extension.compIso E₁ E₂ E fh gk

private noncomputable def extendCompObjIso' {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk') (m : LooseHom a b) :
    (extendFunctor fh' gk').obj m ≅ (extendFunctor f g ⋙ extendFunctor h k).obj m :=
  globIsoToIso (extendCompGlobIso' f h fh' fh g k gk' gk m)

private theorem extendCell_vcomp_extendCompGlobIso'_hom {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk') (m : Loose a b) :
    vcomp (extendCell fh' m gk') (extendCompGlobIso' f h fh' fh g k gk' gk m).hom
        (Category.comp_id fh') (Category.comp_id gk') =
      vcomp (extendCell f m g) (extendCell h (extend f m g) k) fh gk := by
  dsimp only [extendCompGlobIso']
  let E₁ := Extension.ofIsOpcartesianCell (extendCell f m g)
  let E₂ : Extension h (extend f m g) k :=
    Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k)
  let E := Extension.ofIsOpcartesianCell (extendCell fh' m gk')
  exact Extension.cell_vcomp_compIso_hom E₁ E₂ E fh gk

private theorem extendCell_vcomp_extendCompObjIso'_hom {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk') (m : LooseHom a b) :
    vcomp (extendCell fh' m gk') (extendCompObjIso' f h fh' fh g k gk' gk m).hom
        (Category.comp_id fh') (Category.comp_id gk') =
      vcomp (extendCell f m g) (extendCell h (extend f m g) k) fh gk :=
  extendCell_vcomp_extendCompGlobIso'_hom f h fh' fh g k gk' gk m

private theorem extendCompObjIso'_inv_vcomp {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk') (m : LooseHom a b) :
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) fh gk)
        (extendCompObjIso' f h fh' fh g k gk' gk m).inv
        (Category.comp_id fh') (Category.comp_id gk') =
      extendCell fh' m gk' := by
  dsimp only [extendCompObjIso', globIsoToIso, extendCompGlobIso']
  let E₁ := Extension.ofIsOpcartesianCell (extendCell f (m : Loose a b) g)
  let E₂ : Extension h (extend f (m : Loose a b) g) k :=
    Extension.ofIsOpcartesianCell (extendCell h (extend f (m : Loose a b) g) k)
  let E := Extension.ofIsOpcartesianCell (extendCell fh' (m : Loose a b) gk')
  exact Extension.cell_vcomp_compIso_inv E₁ E₂ E fh gk

private theorem extendCompGlobIso'_naturality_mid {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk')
    {m m' : Loose a b} (α : Globular m m') :
    vcomp (vcomp α (extendCell f m' g) (Category.id_comp f) (Category.id_comp g))
        (extendCell h (extend f m' g) k) fh gk =
      vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) fh gk)
        (extendMap h k (extendMap f g α)) (Category.comp_id fh') (Category.comp_id gk') := by
  rw [← extendCell_vcomp_extendMap f g α,
    PseudoDoubleCategory.vcomp_assoc (extendCell f m g) (extendMap f g α)
      (extendCell h (extend f m' g) k)
      (hf₁₂ := Category.comp_id f) (hg₁₂ := Category.comp_id g)
      (hf₂₃ := Category.id_comp h) (hg₂₃ := Category.id_comp k)
      (hf := fh) (hg := gk) (hf' := fh) (hg' := gk),
    ← extendCell_vcomp_extendMap h k (extendMap f g α),
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f m g) (extendCell h (extend f m g) k)
      (extendMap h k (extendMap f g α))
      (hf₁₂ := fh) (hg₁₂ := gk)
      (hf₂₃ := Category.comp_id h) (hg₂₃ := Category.comp_id k)
      (hf := Category.comp_id fh') (hg := Category.comp_id gk') (hf' := fh) (hg' := gk)]

private theorem extendCompGlobIso'_naturality {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk')
    {m m' : Loose a b} (α : Globular m m') :
    vcomp (extendCell fh' m gk')
        (vcomp (extendMap fh' gk' α) (extendCompGlobIso' f h fh' fh g k gk' gk m').hom
          (Category.id_comp (𝟙 e)) (Category.id_comp (𝟙 e')))
        (Category.comp_id fh') (Category.comp_id gk') =
      vcomp (extendCell fh' m gk')
        (vcomp (extendCompGlobIso' f h fh' fh g k gk' gk m).hom
          (extendMap h k (extendMap f g α))
          (Category.id_comp (𝟙 e)) (Category.id_comp (𝟙 e')))
        (Category.comp_id fh') (Category.comp_id gk') := by
  let c₁' := extendCell f m' g
  let c₂' := extendCell h (extend f m' g) k
  rw [← PseudoDoubleCategory.vcomp_assoc (extendCell fh' m gk') (extendMap fh' gk' α)
      (extendCompGlobIso' f h fh' fh g k gk' gk m').hom
      (hf₁₂ := Category.comp_id fh') (hg₁₂ := Category.comp_id gk')
      (hf₂₃ := Category.id_comp (𝟙 e)) (hg₂₃ := Category.id_comp (𝟙 e'))
      (hf := Category.comp_id fh') (hg := Category.comp_id gk')
      (hf' := Category.comp_id fh') (hg' := Category.comp_id gk'),
    extendCell_vcomp_extendMap fh' gk' α,
    PseudoDoubleCategory.vcomp_assoc α (extendCell fh' m' gk')
      (extendCompGlobIso' f h fh' fh g k gk' gk m').hom
      (hf₁₂ := Category.id_comp fh') (hg₁₂ := Category.id_comp gk')
      (hf₂₃ := Category.comp_id fh') (hg₂₃ := Category.comp_id gk')
      (hf := Category.comp_id fh') (hg := Category.comp_id gk')
      (hf' := Category.id_comp fh') (hg' := Category.id_comp gk'),
    extendCell_vcomp_extendCompGlobIso'_hom f h fh' fh g k gk' gk m',
    ← PseudoDoubleCategory.vcomp_assoc α c₁' c₂'
      (hf₁₂ := Category.id_comp f) (hg₁₂ := Category.id_comp g)
      (hf₂₃ := fh) (hg₂₃ := gk)
      (hf := fh) (hg := gk) (hf' := Category.id_comp fh') (hg' := Category.id_comp gk')]
  dsimp only [c₁', c₂']
  rw [extendCompGlobIso'_naturality_mid f h fh' fh g k gk' gk α,
    ← extendCell_vcomp_extendCompGlobIso'_hom f h fh' fh g k gk' gk m,
    PseudoDoubleCategory.vcomp_assoc (extendCell fh' m gk')
      (extendCompGlobIso' f h fh' fh g k gk' gk m).hom (extendMap h k (extendMap f g α))
      (hf₁₂ := Category.comp_id fh') (hg₁₂ := Category.comp_id gk')
      (hf₂₃ := Category.id_comp (𝟙 e)) (hg₂₃ := Category.id_comp (𝟙 e'))
      (hf := Category.comp_id fh') (hg := Category.comp_id gk')
      (hf' := Category.comp_id fh') (hg' := Category.comp_id gk')]

/-- Canonical natural isomorphism comparing `extendFunctor fh' gk'` with the iterated extension
`extendFunctor f g ⋙ extendFunctor h k`, for arbitrary factorizations `f ≫ h = fh'` and
`g ≫ k = gk'`. -/
noncomputable def extendCompNatIso' {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk') :
    extendFunctor fh' gk' ≅ extendFunctor f g ⋙ extendFunctor h k :=
  NatIso.ofComponents (extendCompObjIso' f h fh' fh g k gk' gk) fun {m m'} α ↦ by
    rw [LooseHom.comp_def, LooseHom.comp_def, Functor.comp_map,
      extendFunctor_map, extendFunctor_map, extendFunctor_map]
    refine IsOpcartesianCell.vcomp_ext (extendCell fh' (m : Loose a b) gk')
      (Category.comp_id fh') (Category.comp_id gk') ?_
    exact extendCompGlobIso'_naturality f h fh' fh g k gk' gk α

@[simp]
theorem extendCell_vcomp_extendCompNatIso'_hom_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk') (m : LooseHom a b) :
    vcomp (extendCell fh' m gk') ((extendCompNatIso' f h fh' fh g k gk' gk).hom.app m)
        (Category.comp_id fh') (Category.comp_id gk') =
      vcomp (extendCell f m g) (extendCell h (extend f m g) k) fh gk :=
  extendCell_vcomp_extendCompObjIso'_hom f h fh' fh g k gk' gk m

@[simp]
theorem extendCompNatIso'_inv_app_vcomp {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh' : a ⟶ e) (fh : f ≫ h = fh')
    (g : b ⟶ d) (k : d ⟶ e') (gk' : b ⟶ e') (gk : g ≫ k = gk') (m : LooseHom a b) :
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) fh gk)
        ((extendCompNatIso' f h fh' fh g k gk' gk).inv.app m)
        (Category.comp_id fh') (Category.comp_id gk') =
      extendCell fh' m gk' :=
  extendCompObjIso'_inv_vcomp f h fh' fh g k gk' gk m

/-- Canonical natural isomorphism comparing `extendFunctor (f ≫ h) (g ≫ k)` with
`extendFunctor f g ⋙ extendFunctor h k`. -/
noncomputable def extendCompNatIso {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') :
    extendFunctor (f ≫ h) (g ≫ k) ≅ extendFunctor f g ⋙ extendFunctor h k :=
  extendCompNatIso' f h (f ≫ h) rfl g k (g ≫ k) rfl

/-- `extendCompNatIso` is definitionally `extendCompNatIso'` with reflexivity proofs. -/
theorem extendCompNatIso_eq {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') :
    extendCompNatIso f h g k = extendCompNatIso' f h (f ≫ h) rfl g k (g ≫ k) rfl := by
  delta extendCompNatIso
  rfl

@[simp]
theorem extendCompNatIso_hom_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') (m : LooseHom a b) :
    (extendCompNatIso f h g k).hom.app m = (extendCompIso f h m g k).hom := by
  refine IsOpcartesianCell.vcomp_ext (extendCell (f ≫ h) (m : Loose a b) (g ≫ k))
    (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) ?_
  change vcomp (extendCell (f ≫ h) m (g ≫ k))
      ((extendCompNatIso' f h (f ≫ h) rfl g k (g ≫ k) rfl).hom.app m)
      (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) =
    vcomp (extendCell (f ≫ h) m (g ≫ k)) (extendCompIso f h m g k).hom
      (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k))
  rw [extendCell_vcomp_extendCompNatIso'_hom_app, extendCell_vcomp_extendCompIso_hom]

@[simp]
theorem extendCompNatIso_inv_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') (m : LooseHom a b) :
    (extendCompNatIso f h g k).inv.app m = (extendCompIso f h m g k).inv := by
  have : IsOpcartesianCell
      (vcomp (extendCell f (m : Loose a b) g) (extendCell h (extend f m g) k) rfl rfl) :=
    isOpcartesianCell_vcomp _ _
  refine IsOpcartesianCell.vcomp_ext
    (vcomp (extendCell f (m : Loose a b) g) (extendCell h (extend f m g) k) rfl rfl)
    (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) ?_
  change vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) rfl rfl)
      ((extendCompNatIso' f h (f ≫ h) rfl g k (g ≫ k) rfl).inv.app m)
      (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k)) =
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) rfl rfl)
      (extendCompIso f h m g k).inv (Category.comp_id (f ≫ h)) (Category.comp_id (g ≫ k))
  rw [extendCompNatIso'_inv_app_vcomp, extendCell_vcomp_extendCompIso_inv]

end IdAndComp

/-! ### Restriction and extension pseudofunctors -/

section Pseudofunctors

private theorem restrictCompNatIso'_assoc_lhs {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₁ ⟶ a₀) (f₂ : a₂ ⟶ a₁) (f₃ : a₃ ⟶ a₂)
    (f₁₂ : a₂ ⟶ a₀) (f₁₂₃ : a₃ ⟶ a₀) (hf₁₂ : f₂ ≫ f₁ = f₁₂) (hf : f₃ ≫ f₁₂ = f₁₂₃)
    (g₁ : b₁ ⟶ b₀) (g₂ : b₂ ⟶ b₁) (g₃ : b₃ ⟶ b₂)
    (g₁₂ : b₂ ⟶ b₀) (g₁₂₃ : b₃ ⟶ b₀) (hg₁₂ : g₂ ≫ g₁ = g₁₂) (hg : g₃ ≫ g₁₂ = g₁₂₃)
    (n : Loose a₀ b₀) :
    vcomp (vcomp (restrictCompGlobIso' f₃ f₁₂ f₁₂₃ hf g₃ g₁₂ g₁₂₃ hg n).hom
          (restrictMap f₃ g₃ (restrictCompGlobIso' f₂ f₁ f₁₂ hf₁₂ g₂ g₁ g₁₂ hg₁₂ n).hom)
          (Category.id_comp (𝟙 a₃)) (Category.id_comp (𝟙 b₃)))
        (vcomp (restrictCell f₃ (restrict f₂ (restrict f₁ n g₁) g₂) g₃)
          (vcomp (restrictCell f₂ (restrict f₁ n g₁) g₂)
            (restrictCell f₁ n g₁) hf₁₂ hg₁₂) hf hg)
        (Category.id_comp f₁₂₃) (Category.id_comp g₁₂₃) =
      restrictCell f₁₂₃ n g₁₂₃ := by
  let φ₃ := (restrictCompGlobIso' f₃ f₁₂ f₁₂₃ hf g₃ g₁₂ g₁₂₃ hg n).hom
  let φ₂ := (restrictCompGlobIso' f₂ f₁ f₁₂ hf₁₂ g₂ g₁ g₁₂ hg₁₂ n).hom
  let c₃ := restrictCell f₃ (restrict f₂ (restrict f₁ n g₁) g₂) g₃
  let c₂ := restrictCell f₂ (restrict f₁ n g₁) g₂
  let c₁ := restrictCell f₁ n g₁
  rw [PseudoDoubleCategory.vcomp_assoc φ₃ (restrictMap f₃ g₃ φ₂)
      (vcomp c₃ (vcomp c₂ c₁ hf₁₂ hg₁₂) hf hg)
      (hf₁₂ := Category.id_comp (𝟙 a₃)) (hg₁₂ := Category.id_comp (𝟙 b₃))
      (hf₂₃ := Category.id_comp f₁₂₃) (hg₂₃ := Category.id_comp g₁₂₃)
      (hf := Category.id_comp f₁₂₃) (hg := Category.id_comp g₁₂₃)
      (hf' := Category.id_comp f₁₂₃) (hg' := Category.id_comp g₁₂₃),
    ← PseudoDoubleCategory.vcomp_assoc (restrictMap f₃ g₃ φ₂) c₃ (vcomp c₂ c₁ hf₁₂ hg₁₂)
      (hf₁₂ := Category.id_comp f₃) (hg₁₂ := Category.id_comp g₃)
      (hf₂₃ := hf) (hg₂₃ := hg)
      (hf := hf) (hg := hg) (hf' := Category.id_comp f₁₂₃) (hg' := Category.id_comp g₁₂₃),
    restrictMap_vcomp_restrictCell f₃ g₃ φ₂,
    PseudoDoubleCategory.vcomp_assoc (restrictCell f₃ (restrict f₁₂ n g₁₂) g₃) φ₂
      (vcomp c₂ c₁ hf₁₂ hg₁₂)
      (hf₁₂ := Category.comp_id f₃) (hg₁₂ := Category.comp_id g₃)
      (hf₂₃ := Category.id_comp f₁₂) (hg₂₃ := Category.id_comp g₁₂)
      (hf := hf) (hg := hg) (hf' := hf) (hg' := hg),
    restrictCompGlobIso'_hom_vcomp f₂ f₁ f₁₂ hf₁₂ g₂ g₁ g₁₂ hg₁₂ n,
    restrictCompGlobIso'_hom_vcomp f₃ f₁₂ f₁₂₃ hf g₃ g₁₂ g₁₂₃ hg n]

private theorem restrictCompNatIso'_assoc_rhs {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₁ ⟶ a₀) (f₂ : a₂ ⟶ a₁) (f₃ : a₃ ⟶ a₂)
    (f₁₂ : a₂ ⟶ a₀) (f₂₃ : a₃ ⟶ a₁) (f₁₂₃ : a₃ ⟶ a₀)
    (hf₁₂ : f₂ ≫ f₁ = f₁₂) (hf₂₃ : f₃ ≫ f₂ = f₂₃)
    (hf : f₃ ≫ f₁₂ = f₁₂₃) (hf' : f₂₃ ≫ f₁ = f₁₂₃)
    (g₁ : b₁ ⟶ b₀) (g₂ : b₂ ⟶ b₁) (g₃ : b₃ ⟶ b₂)
    (g₁₂ : b₂ ⟶ b₀) (g₂₃ : b₃ ⟶ b₁) (g₁₂₃ : b₃ ⟶ b₀)
    (hg₁₂ : g₂ ≫ g₁ = g₁₂) (hg₂₃ : g₃ ≫ g₂ = g₂₃)
    (hg : g₃ ≫ g₁₂ = g₁₂₃) (hg' : g₂₃ ≫ g₁ = g₁₂₃) (n : Loose a₀ b₀) :
    vcomp (vcomp (restrictCompGlobIso' f₂₃ f₁ f₁₂₃ hf' g₂₃ g₁ g₁₂₃ hg' n).hom
          (restrictCompGlobIso' f₃ f₂ f₂₃ hf₂₃ g₃ g₂ g₂₃ hg₂₃ (restrict f₁ n g₁)).hom
          (Category.id_comp (𝟙 a₃)) (Category.id_comp (𝟙 b₃)))
        (vcomp (restrictCell f₃ (restrict f₂ (restrict f₁ n g₁) g₂) g₃)
          (vcomp (restrictCell f₂ (restrict f₁ n g₁) g₂)
            (restrictCell f₁ n g₁) hf₁₂ hg₁₂) hf hg)
        (Category.id_comp f₁₂₃) (Category.id_comp g₁₂₃) =
      restrictCell f₁₂₃ n g₁₂₃ := by
  let ψ₁ := (restrictCompGlobIso' f₂₃ f₁ f₁₂₃ hf' g₂₃ g₁ g₁₂₃ hg' n).hom
  let ψ₂ := (restrictCompGlobIso' f₃ f₂ f₂₃ hf₂₃ g₃ g₂ g₂₃ hg₂₃ (restrict f₁ n g₁)).hom
  let c₃ := restrictCell f₃ (restrict f₂ (restrict f₁ n g₁) g₂) g₃
  let c₂ := restrictCell f₂ (restrict f₁ n g₁) g₂
  let c₁ := restrictCell f₁ n g₁
  rw [← PseudoDoubleCategory.vcomp_assoc c₃ c₂ c₁
      (hf₁₂ := hf₂₃) (hg₁₂ := hg₂₃) (hf₂₃ := hf₁₂) (hg₂₃ := hg₁₂)
      (hf := hf') (hg := hg') (hf' := hf) (hg' := hg),
    PseudoDoubleCategory.vcomp_assoc ψ₁ ψ₂ (vcomp (vcomp c₃ c₂ hf₂₃ hg₂₃) c₁ hf' hg')
      (hf₁₂ := Category.id_comp (𝟙 a₃)) (hg₁₂ := Category.id_comp (𝟙 b₃))
      (hf₂₃ := Category.id_comp f₁₂₃) (hg₂₃ := Category.id_comp g₁₂₃)
      (hf := Category.id_comp f₁₂₃) (hg := Category.id_comp g₁₂₃)
      (hf' := Category.id_comp f₁₂₃) (hg' := Category.id_comp g₁₂₃),
    ← PseudoDoubleCategory.vcomp_assoc ψ₂ (vcomp c₃ c₂ hf₂₃ hg₂₃) c₁
      (hf₁₂ := Category.id_comp f₂₃) (hg₁₂ := Category.id_comp g₂₃)
      (hf₂₃ := hf') (hg₂₃ := hg')
      (hf := hf') (hg := hg') (hf' := Category.id_comp f₁₂₃) (hg' := Category.id_comp g₁₂₃),
    restrictCompGlobIso'_hom_vcomp f₃ f₂ f₂₃ hf₂₃ g₃ g₂ g₂₃ hg₂₃ (restrict f₁ n g₁),
    restrictCompGlobIso'_hom_vcomp f₂₃ f₁ f₁₂₃ hf' g₂₃ g₁ g₁₂₃ hg' n]

/-- Associativity coherence for `restrictCompNatIso'`. -/
theorem restrictCompNatIso'_assoc {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₁ ⟶ a₀) (f₂ : a₂ ⟶ a₁) (f₃ : a₃ ⟶ a₂)
    (f₁₂ : a₂ ⟶ a₀) (f₂₃ : a₃ ⟶ a₁) (f₁₂₃ : a₃ ⟶ a₀)
    (hf₁₂ : f₂ ≫ f₁ = f₁₂) (hf₂₃ : f₃ ≫ f₂ = f₂₃)
    (hf : f₃ ≫ f₁₂ = f₁₂₃) (hf' : f₂₃ ≫ f₁ = f₁₂₃)
    (g₁ : b₁ ⟶ b₀) (g₂ : b₂ ⟶ b₁) (g₃ : b₃ ⟶ b₂)
    (g₁₂ : b₂ ⟶ b₀) (g₂₃ : b₃ ⟶ b₁) (g₁₂₃ : b₃ ⟶ b₀)
    (hg₁₂ : g₂ ≫ g₁ = g₁₂) (hg₂₃ : g₃ ≫ g₂ = g₂₃)
    (hg : g₃ ≫ g₁₂ = g₁₂₃) (hg' : g₂₃ ≫ g₁ = g₁₂₃)
    (n : LooseHom a₀ b₀) :
    (restrictCompNatIso' f₃ f₁₂ f₁₂₃ hf g₃ g₁₂ g₁₂₃ hg).hom.app n ≫
      (restrictFunctor f₃ g₃).map
        ((restrictCompNatIso' f₂ f₁ f₁₂ hf₁₂ g₂ g₁ g₁₂ hg₁₂).hom.app n) =
      (restrictCompNatIso' f₂₃ f₁ f₁₂₃ hf' g₂₃ g₁ g₁₂₃ hg').hom.app n ≫
        (restrictCompNatIso' f₃ f₂ f₂₃ hf₂₃ g₃ g₂ g₂₃ hg₂₃).hom.app
          ((restrictFunctor f₁ g₁).obj n) := by
  let c := vcomp (restrictCell f₃ (restrict f₂ (restrict f₁ (n : Loose a₀ b₀) g₁) g₂) g₃)
    (vcomp (restrictCell f₂ (restrict f₁ (n : Loose a₀ b₀) g₁) g₂)
      (restrictCell f₁ (n : Loose a₀ b₀) g₁) hf₁₂ hg₁₂)
    hf hg
  have : IsCartesianCell c := by
    subst hf₁₂ hf hg₁₂ hg
    exact isCartesianCell_vcomp _ _
  rw [LooseHom.comp_def, LooseHom.comp_def, restrictFunctor_map]
  refine IsCartesianCell.vcomp_ext c (Category.id_comp f₁₂₃) (Category.id_comp g₁₂₃) ?_
  exact (restrictCompNatIso'_assoc_lhs f₁ f₂ f₃ f₁₂ f₁₂₃ hf₁₂ hf g₁ g₂ g₃ g₁₂ g₁₂₃ hg₁₂ hg n).trans
    (restrictCompNatIso'_assoc_rhs f₁ f₂ f₃ f₁₂ f₂₃ f₁₂₃ hf₁₂ hf₂₃ hf hf'
      g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ hg₁₂ hg₂₃ hg hg' n).symm

private theorem restrictCompGlobIso'_left_unitality {a b c d : D}
    (f : c ⟶ a) (hf : f ≫ 𝟙 a = f) (g : d ⟶ b) (hg : g ≫ 𝟙 b = g) (n : Loose a b) :
    vcomp (vcomp (restrictCompGlobIso' f (𝟙 a) f hf g (𝟙 b) g hg n).hom
          (restrictMap f g (restrictCell (𝟙 a) n (𝟙 b)))
          (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d)))
        (restrictCell f n g) (Category.id_comp f) (Category.id_comp g) =
      vcomp (cellId (restrict f n g)) (restrictCell f n g)
        (Category.id_comp f) (Category.id_comp g) := by
  let φ := (restrictCompGlobIso' f (𝟙 a) f hf g (𝟙 b) g hg n).hom
  let ψ := restrictCell (𝟙 a) n (𝟙 b)
  rw [PseudoDoubleCategory.vcomp_assoc φ (restrictMap f g ψ) (restrictCell f n g)
      (hf₁₂ := Category.id_comp (𝟙 c)) (hg₁₂ := Category.id_comp (𝟙 d))
      (hf₂₃ := Category.id_comp f) (hg₂₃ := Category.id_comp g)
      (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hf' := Category.id_comp f) (hg' := Category.id_comp g),
    restrictMap_vcomp_restrictCell f g ψ,
    restrictCompGlobIso'_hom_vcomp f (𝟙 a) f hf g (𝟙 b) g hg n,
    PseudoDoubleCategory.id_vcomp]

/-- Left unitality coherence for `restrictCompNatIso'` and `restrictIdIso`. -/
theorem restrictCompNatIso'_left_unitality {a b c d : D}
    (f : c ⟶ a) (hf : f ≫ 𝟙 a = f) (g : d ⟶ b) (hg : g ≫ 𝟙 b = g) (n : LooseHom a b) :
    (restrictCompNatIso' f (𝟙 a) f hf g (𝟙 b) g hg).hom.app n ≫
      (restrictFunctor f g).map ((restrictIdIso a b).hom.app n) =
      𝟙 ((restrictFunctor f g).obj n) := by
  rw [LooseHom.comp_def, LooseHom.id_def, restrictFunctor_map, restrictIdIso_hom_app]
  refine IsCartesianCell.vcomp_ext (restrictCell f (n : Loose a b) g)
    (Category.id_comp f) (Category.id_comp g) ?_
  exact restrictCompGlobIso'_left_unitality f hf g hg n

private theorem restrictCompGlobIso'_right_unitality {a b c d : D}
    (f : c ⟶ a) (hf : 𝟙 c ≫ f = f) (g : d ⟶ b) (hg : 𝟙 d ≫ g = g) (n : Loose a b) :
    vcomp (vcomp (restrictCompGlobIso' (𝟙 c) f f hf (𝟙 d) g g hg n).hom
          (restrictCell (𝟙 c) (restrict f n g) (𝟙 d))
          (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d)))
        (restrictCell f n g) (Category.id_comp f) (Category.id_comp g) =
      vcomp (cellId (restrict f n g)) (restrictCell f n g)
        (Category.id_comp f) (Category.id_comp g) := by
  let φ := (restrictCompGlobIso' (𝟙 c) f f hf (𝟙 d) g g hg n).hom
  let ψ := restrictCell (𝟙 c) (restrict f n g) (𝟙 d)
  rw [PseudoDoubleCategory.vcomp_assoc φ ψ (restrictCell f n g)
      (hf₁₂ := Category.id_comp (𝟙 c)) (hg₁₂ := Category.id_comp (𝟙 d))
      (hf₂₃ := Category.id_comp f) (hg₂₃ := Category.id_comp g)
      (hf := Category.id_comp f) (hg := Category.id_comp g)
      (hf' := Category.id_comp f) (hg' := Category.id_comp g),
    restrictCompGlobIso'_hom_vcomp (𝟙 c) f f hf (𝟙 d) g g hg n,
    PseudoDoubleCategory.id_vcomp]

/-- Right unitality coherence for `restrictCompNatIso'` and `restrictIdIso`. -/
theorem restrictCompNatIso'_right_unitality {a b c d : D}
    (f : c ⟶ a) (hf : 𝟙 c ≫ f = f) (g : d ⟶ b) (hg : 𝟙 d ≫ g = g) (n : LooseHom a b) :
    (restrictCompNatIso' (𝟙 c) f f hf (𝟙 d) g g hg).hom.app n ≫
      (restrictIdIso c d).hom.app ((restrictFunctor f g).obj n) =
      𝟙 ((restrictFunctor f g).obj n) := by
  rw [LooseHom.comp_def, LooseHom.id_def, restrictIdIso_hom_app]
  refine IsCartesianCell.vcomp_ext (restrictCell f (n : Loose a b) g)
    (Category.id_comp f) (Category.id_comp g) ?_
  exact restrictCompGlobIso'_right_unitality f hf g hg n

variable (D) in
/-- Restriction along pairs of tight arrows as a pseudofunctor
`LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w}`. -/
-- Exposed so dependent object, functor, and comparison endpoints reduce to `LooseHom` and
-- `restrictFunctor`.
@[expose]
noncomputable def restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun p ↦ Cat.of (LooseHom p.unop.1 p.unop.2))
    (fun fg ↦ restrictFunctor fg.unop.1 fg.unop.2)
    (fun p ↦ restrictIdIso p.unop.1 p.unop.2)
    (fun u v uv huv ↦ restrictCompNatIso' v.unop.1 u.unop.1 uv.unop.1
      (congrArg (fun k ↦ k.unop.1) huv) v.unop.2 u.unop.2 uv.unop.2
      (congrArg (fun k ↦ k.unop.2) huv))
    (fun _ _ _ _ _ _ hfg hgh hfgh hfgh' n ↦
      restrictCompNatIso'_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (congrArg (fun k ↦ k.unop.2) hfg) (congrArg (fun k ↦ k.unop.2) hgh)
        (congrArg (fun k ↦ k.unop.2) hfgh) (congrArg (fun k ↦ k.unop.2) hfgh') n)
    (fun _ hf n ↦ restrictCompNatIso'_left_unitality _ (congrArg (fun k ↦ k.unop.1) hf)
      _ (congrArg (fun k ↦ k.unop.2) hf) n)
    (fun _ hf n ↦ restrictCompNatIso'_right_unitality _ (congrArg (fun k ↦ k.unop.1) hf)
      _ (congrArg (fun k ↦ k.unop.2) hf) n)

@[simp]
theorem restrictPseudofunctor_obj (p : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctor D).obj p = Cat.of (LooseHom p.as.unop.1 p.as.unop.2) :=
  (rfl)

@[simp]
theorem restrictPseudofunctor_map_toFunctor {p q : LocallyDiscrete (D × D)ᵒᵖ} (fg : p ⟶ q) :
    ((restrictPseudofunctor D).map fg).toFunctor =
      restrictFunctor fg.as.unop.1 fg.as.unop.2 :=
  (rfl)

@[simp]
theorem restrictPseudofunctor_mapId_hom_toNatTrans_app (p : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom p.as.unop.1 p.as.unop.2) :
    ((restrictPseudofunctor D).mapId p).hom.toNatTrans.app n =
      (restrictIdIso p.as.unop.1 p.as.unop.2).hom.app n :=
  (rfl)

@[simp]
theorem restrictPseudofunctor_mapComp'_hom_toNatTrans_app {p q r : LocallyDiscrete (D × D)ᵒᵖ}
    (u : p ⟶ q) (v : q ⟶ r) (uv : p ⟶ r) (h : u ≫ v = uv)
    (n : LooseHom p.as.unop.1 p.as.unop.2) :
    ((restrictPseudofunctor D).mapComp' u v uv h).hom.toNatTrans.app n =
      (restrictCompNatIso' v.as.unop.1 u.as.unop.1 uv.as.unop.1
          (congrArg (fun k ↦ k.as.unop.1) h)
        v.as.unop.2 u.as.unop.2 uv.as.unop.2
          (congrArg (fun k ↦ k.as.unop.2) h)).hom.app n := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

@[simp]
theorem restrictPseudofunctor_mapComp'_inv_toNatTrans_app {p q r : LocallyDiscrete (D × D)ᵒᵖ}
    (u : p ⟶ q) (v : q ⟶ r) (uv : p ⟶ r) (h : u ≫ v = uv)
    (n : LooseHom p.as.unop.1 p.as.unop.2) :
    ((restrictPseudofunctor D).mapComp' u v uv h).inv.toNatTrans.app n =
      (restrictCompNatIso' v.as.unop.1 u.as.unop.1 uv.as.unop.1
          (congrArg (fun k ↦ k.as.unop.1) h)
        v.as.unop.2 u.as.unop.2 uv.as.unop.2
          (congrArg (fun k ↦ k.as.unop.2) h)).inv.app n := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

private theorem extendCompNatIso'_assoc_lhs {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (f₁₂ : a₀ ⟶ a₂) (f₁₂₃ : a₀ ⟶ a₃) (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hf : f₁₂ ≫ f₃ = f₁₂₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃)
    (g₁₂ : b₀ ⟶ b₂) (g₁₂₃ : b₀ ⟶ b₃) (hg₁₂ : g₁ ≫ g₂ = g₁₂) (hg : g₁₂ ≫ g₃ = g₁₂₃)
    (m : Loose a₀ b₀) :
    vcomp (extendCell f₁₂₃ m g₁₂₃)
        (vcomp (extendCompGlobIso' f₁₂ f₃ f₁₂₃ hf g₁₂ g₃ g₁₂₃ hg m).hom
          (extendMap f₃ g₃ (extendCompGlobIso' f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂ m).hom)
          (Category.id_comp (𝟙 a₃)) (Category.id_comp (𝟙 b₃)))
        (Category.comp_id f₁₂₃) (Category.comp_id g₁₂₃) =
      vcomp (vcomp (extendCell f₁ m g₁) (extendCell f₂ (extend f₁ m g₁) g₂) hf₁₂ hg₁₂)
        (extendCell f₃ (extend f₂ (extend f₁ m g₁) g₂) g₃) hf hg := by
  let φ₂ := (extendCompGlobIso' f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂ m).hom
  let φ₃ := (extendCompGlobIso' f₁₂ f₃ f₁₂₃ hf g₁₂ g₃ g₁₂₃ hg m).hom
  let c₃ := extendCell f₃ (extend f₂ (extend f₁ m g₁) g₂) g₃
  rw [← PseudoDoubleCategory.vcomp_assoc (extendCell f₁₂₃ m g₁₂₃) φ₃ (extendMap f₃ g₃ φ₂)
      (hf₁₂ := Category.comp_id f₁₂₃) (hg₁₂ := Category.comp_id g₁₂₃)
      (hf₂₃ := Category.id_comp (𝟙 a₃)) (hg₂₃ := Category.id_comp (𝟙 b₃))
      (hf := Category.comp_id f₁₂₃) (hg := Category.comp_id g₁₂₃)
      (hf' := Category.comp_id f₁₂₃) (hg' := Category.comp_id g₁₂₃),
    extendCell_vcomp_extendCompGlobIso'_hom f₁₂ f₃ f₁₂₃ hf g₁₂ g₃ g₁₂₃ hg m,
    PseudoDoubleCategory.vcomp_assoc (extendCell f₁₂ m g₁₂)
      (extendCell f₃ (extend f₁₂ m g₁₂) g₃) (extendMap f₃ g₃ φ₂)
      (hf₁₂ := hf) (hg₁₂ := hg)
      (hf₂₃ := Category.comp_id f₃) (hg₂₃ := Category.comp_id g₃)
      (hf := Category.comp_id f₁₂₃) (hg := Category.comp_id g₁₂₃)
      (hf' := hf) (hg' := hg),
    extendCell_vcomp_extendMap f₃ g₃ φ₂,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f₁₂ m g₁₂) φ₂ c₃
      (hf₁₂ := Category.comp_id f₁₂) (hg₁₂ := Category.comp_id g₁₂)
      (hf₂₃ := Category.id_comp f₃) (hg₂₃ := Category.id_comp g₃)
      (hf := hf) (hg := hg) (hf' := hf) (hg' := hg),
    extendCell_vcomp_extendCompGlobIso'_hom f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂ m]

private theorem extendCompNatIso'_assoc_rhs {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (f₂₃ : a₁ ⟶ a₃) (f₁₂₃ : a₀ ⟶ a₃) (hf₂₃ : f₂ ≫ f₃ = f₂₃) (hf' : f₁ ≫ f₂₃ = f₁₂₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃)
    (g₂₃ : b₁ ⟶ b₃) (g₁₂₃ : b₀ ⟶ b₃) (hg₂₃ : g₂ ≫ g₃ = g₂₃) (hg' : g₁ ≫ g₂₃ = g₁₂₃)
    (m : Loose a₀ b₀) :
    vcomp (extendCell f₁₂₃ m g₁₂₃)
        (vcomp (extendCompGlobIso' f₁ f₂₃ f₁₂₃ hf' g₁ g₂₃ g₁₂₃ hg' m).hom
          (extendCompGlobIso' f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃ (extend f₁ m g₁)).hom
          (Category.id_comp (𝟙 a₃)) (Category.id_comp (𝟙 b₃)))
        (Category.comp_id f₁₂₃) (Category.comp_id g₁₂₃) =
      vcomp (extendCell f₁ m g₁)
        (vcomp (extendCell f₂ (extend f₁ m g₁) g₂)
          (extendCell f₃ (extend f₂ (extend f₁ m g₁) g₂) g₃) hf₂₃ hg₂₃) hf' hg' := by
  let ψ₁ := (extendCompGlobIso' f₁ f₂₃ f₁₂₃ hf' g₁ g₂₃ g₁₂₃ hg' m).hom
  let ψ₂ := (extendCompGlobIso' f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃ (extend f₁ m g₁)).hom
  let c₁ := extendCell f₁ m g₁
  rw [← PseudoDoubleCategory.vcomp_assoc (extendCell f₁₂₃ m g₁₂₃) ψ₁ ψ₂
      (hf₁₂ := Category.comp_id f₁₂₃) (hg₁₂ := Category.comp_id g₁₂₃)
      (hf₂₃ := Category.id_comp (𝟙 a₃)) (hg₂₃ := Category.id_comp (𝟙 b₃))
      (hf := Category.comp_id f₁₂₃) (hg := Category.comp_id g₁₂₃)
      (hf' := Category.comp_id f₁₂₃) (hg' := Category.comp_id g₁₂₃),
    extendCell_vcomp_extendCompGlobIso'_hom f₁ f₂₃ f₁₂₃ hf' g₁ g₂₃ g₁₂₃ hg' m,
    PseudoDoubleCategory.vcomp_assoc c₁ (extendCell f₂₃ (extend f₁ m g₁) g₂₃) ψ₂
      (hf₁₂ := hf') (hg₁₂ := hg')
      (hf₂₃ := Category.comp_id f₂₃) (hg₂₃ := Category.comp_id g₂₃)
      (hf := Category.comp_id f₁₂₃) (hg := Category.comp_id g₁₂₃)
      (hf' := hf') (hg' := hg'),
    extendCell_vcomp_extendCompGlobIso'_hom f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃ (extend f₁ m g₁)]

/-- Associativity coherence for `extendCompNatIso'`. -/
theorem extendCompNatIso'_assoc {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
    (f₁₂ : a₀ ⟶ a₂) (f₂₃ : a₁ ⟶ a₃) (f₁₂₃ : a₀ ⟶ a₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hf₂₃ : f₂ ≫ f₃ = f₂₃)
    (hf : f₁₂ ≫ f₃ = f₁₂₃) (hf' : f₁ ≫ f₂₃ = f₁₂₃)
    (g₁ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (g₃ : b₂ ⟶ b₃)
    (g₁₂ : b₀ ⟶ b₂) (g₂₃ : b₁ ⟶ b₃) (g₁₂₃ : b₀ ⟶ b₃)
    (hg₁₂ : g₁ ≫ g₂ = g₁₂) (hg₂₃ : g₂ ≫ g₃ = g₂₃)
    (hg : g₁₂ ≫ g₃ = g₁₂₃) (hg' : g₁ ≫ g₂₃ = g₁₂₃)
    (m : LooseHom a₀ b₀) :
    (extendCompNatIso' f₁₂ f₃ f₁₂₃ hf g₁₂ g₃ g₁₂₃ hg).hom.app m ≫
      (extendFunctor f₃ g₃).map
        ((extendCompNatIso' f₁ f₂ f₁₂ hf₁₂ g₁ g₂ g₁₂ hg₁₂).hom.app m) =
      (extendCompNatIso' f₁ f₂₃ f₁₂₃ hf' g₁ g₂₃ g₁₂₃ hg').hom.app m ≫
        (extendCompNatIso' f₂ f₃ f₂₃ hf₂₃ g₂ g₃ g₂₃ hg₂₃).hom.app
          ((extendFunctor f₁ g₁).obj m) := by
  rw [LooseHom.comp_def, LooseHom.comp_def, extendFunctor_map]
  refine IsOpcartesianCell.vcomp_ext (extendCell f₁₂₃ (m : Loose a₀ b₀) g₁₂₃)
    (Category.comp_id f₁₂₃) (Category.comp_id g₁₂₃) ?_
  exact (extendCompNatIso'_assoc_lhs f₁ f₂ f₃ f₁₂ f₁₂₃ hf₁₂ hf g₁ g₂ g₃ g₁₂ g₁₂₃ hg₁₂ hg m).trans
    ((PseudoDoubleCategory.vcomp_assoc _ _ _ hf₁₂ hg₁₂ hf₂₃ hg₂₃ hf hg hf' hg').trans
      (extendCompNatIso'_assoc_rhs f₁ f₂ f₃ f₂₃ f₁₂₃ hf₂₃ hf' g₁ g₂ g₃ g₂₃ g₁₂₃ hg₂₃ hg' m).symm)

private theorem extendCompGlobIso'_left_unitality {a b c d : D}
    (f : a ⟶ c) (hf : 𝟙 a ≫ f = f) (g : b ⟶ d) (hg : 𝟙 b ≫ g = g) (m : Loose a b) :
    vcomp (extendCell f m g)
        (vcomp (extendCompGlobIso' (𝟙 a) f f hf (𝟙 b) g g hg m).hom
          (extendMap f g ((extendIdIso a b).hom.app m))
          (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d)))
        (Category.comp_id f) (Category.comp_id g) =
      vcomp (extendCell f m g) (cellId (extend f m g))
        (Category.comp_id f) (Category.comp_id g) := by
  let φ := (extendCompGlobIso' (𝟙 a) f f hf (𝟙 b) g g hg m).hom
  let ψ : Globular (extend (𝟙 a) m (𝟙 b)) m := (extendIdIso a b).hom.app m
  rw [← PseudoDoubleCategory.vcomp_assoc (extendCell f m g) φ (extendMap f g ψ)
      (hf₁₂ := Category.comp_id f) (hg₁₂ := Category.comp_id g)
      (hf₂₃ := Category.id_comp (𝟙 c)) (hg₂₃ := Category.id_comp (𝟙 d))
      (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hf' := Category.comp_id f) (hg' := Category.comp_id g),
    extendCell_vcomp_extendCompGlobIso'_hom (𝟙 a) f f hf (𝟙 b) g g hg m,
    PseudoDoubleCategory.vcomp_assoc (extendCell (𝟙 a) m (𝟙 b))
      (extendCell f (extend (𝟙 a) m (𝟙 b)) g) (extendMap f g ψ)
      (hf₁₂ := hf) (hg₁₂ := hg)
      (hf₂₃ := Category.comp_id f) (hg₂₃ := Category.comp_id g)
      (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hf' := hf) (hg' := hg),
    extendCell_vcomp_extendMap f g ψ,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell (𝟙 a) m (𝟙 b)) ψ (extendCell f m g)
      (hf₁₂ := Category.comp_id (𝟙 a)) (hg₁₂ := Category.comp_id (𝟙 b))
      (hf₂₃ := Category.id_comp f) (hg₂₃ := Category.id_comp g)
      (hf := hf) (hg := hg) (hf' := hf) (hg' := hg),
    extendCell_vcomp_extendIdIso_hom_app a b m,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

/-- Left unitality coherence for `extendCompNatIso'` and `extendIdIso`. -/
theorem extendCompNatIso'_left_unitality {a b c d : D}
    (f : a ⟶ c) (hf : 𝟙 a ≫ f = f) (g : b ⟶ d) (hg : 𝟙 b ≫ g = g) (m : LooseHom a b) :
    (extendCompNatIso' (𝟙 a) f f hf (𝟙 b) g g hg).hom.app m ≫
      (extendFunctor f g).map ((extendIdIso a b).hom.app m) =
      𝟙 ((extendFunctor f g).obj m) := by
  rw [LooseHom.comp_def, LooseHom.id_def, extendFunctor_map]
  refine IsOpcartesianCell.vcomp_ext (extendCell f (m : Loose a b) g)
    (Category.comp_id f) (Category.comp_id g) ?_
  exact extendCompGlobIso'_left_unitality f hf g hg m

private theorem extendCompGlobIso'_right_unitality {a b c d : D}
    (f : a ⟶ c) (hf : f ≫ 𝟙 c = f) (g : b ⟶ d) (hg : g ≫ 𝟙 d = g) (m : Loose a b) :
    vcomp (extendCell f m g)
        (vcomp (extendCompGlobIso' f (𝟙 c) f hf g (𝟙 d) g hg m).hom
          ((extendIdIso c d).hom.app (extend f m g))
          (Category.id_comp (𝟙 c)) (Category.id_comp (𝟙 d)))
        (Category.comp_id f) (Category.comp_id g) =
      vcomp (extendCell f m g) (cellId (extend f m g))
        (Category.comp_id f) (Category.comp_id g) := by
  let φ := (extendCompGlobIso' f (𝟙 c) f hf g (𝟙 d) g hg m).hom
  let ψ : Globular (extend (𝟙 c) (extend f m g) (𝟙 d)) (extend f m g) :=
    (extendIdIso c d).hom.app (extend f m g)
  rw [← PseudoDoubleCategory.vcomp_assoc (extendCell f m g) φ ψ
      (hf₁₂ := Category.comp_id f) (hg₁₂ := Category.comp_id g)
      (hf₂₃ := Category.id_comp (𝟙 c)) (hg₂₃ := Category.id_comp (𝟙 d))
      (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hf' := Category.comp_id f) (hg' := Category.comp_id g),
    extendCell_vcomp_extendCompGlobIso'_hom f (𝟙 c) f hf g (𝟙 d) g hg m,
    PseudoDoubleCategory.vcomp_assoc (extendCell f m g)
      (extendCell (𝟙 c) (extend f m g) (𝟙 d)) ψ
      (hf₁₂ := hf) (hg₁₂ := hg)
      (hf₂₃ := Category.comp_id (𝟙 c)) (hg₂₃ := Category.comp_id (𝟙 d))
      (hf := Category.comp_id f) (hg := Category.comp_id g)
      (hf' := Category.comp_id f) (hg' := Category.comp_id g),
    extendCell_vcomp_extendIdIso_hom_app c d (extend f m g),
    PseudoDoubleCategory.vcomp_id]

/-- Right unitality coherence for `extendCompNatIso'` and `extendIdIso`. -/
theorem extendCompNatIso'_right_unitality {a b c d : D}
    (f : a ⟶ c) (hf : f ≫ 𝟙 c = f) (g : b ⟶ d) (hg : g ≫ 𝟙 d = g) (m : LooseHom a b) :
    (extendCompNatIso' f (𝟙 c) f hf g (𝟙 d) g hg).hom.app m ≫
      (extendIdIso c d).hom.app ((extendFunctor f g).obj m) =
      𝟙 ((extendFunctor f g).obj m) := by
  rw [LooseHom.comp_def, LooseHom.id_def]
  refine IsOpcartesianCell.vcomp_ext (extendCell f (m : Loose a b) g)
    (Category.comp_id f) (Category.comp_id g) ?_
  exact extendCompGlobIso'_right_unitality f hf g hg m

variable (D) in
/-- Extension along pairs of tight arrows as a pseudofunctor
`LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w}`. -/
-- Exposed so dependent object, functor, and comparison endpoints reduce to `LooseHom` and
-- `extendFunctor`.
@[expose]
noncomputable def extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun p ↦ Cat.of (LooseHom p.1 p.2))
    (fun fg ↦ extendFunctor fg.1 fg.2)
    (fun p ↦ extendIdIso p.1 p.2)
    (fun u v uv huv ↦ extendCompNatIso' u.1 v.1 uv.1 (congrArg Prod.fst huv)
      u.2 v.2 uv.2 (congrArg Prod.snd huv))
    (fun _ _ _ _ _ _ hfg hgh hfgh hfgh' m ↦
      extendCompNatIso'_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (congrArg Prod.snd hfg) (congrArg Prod.snd hgh)
        (congrArg Prod.snd hfgh) (congrArg Prod.snd hfgh') m)
    (fun _ hf m ↦ extendCompNatIso'_left_unitality _ (congrArg Prod.fst hf)
      _ (congrArg Prod.snd hf) m)
    (fun _ hf m ↦ extendCompNatIso'_right_unitality _ (congrArg Prod.fst hf)
      _ (congrArg Prod.snd hf) m)

@[simp]
theorem extendPseudofunctor_obj (p : LocallyDiscrete (D × D)) :
    (extendPseudofunctor D).obj p = Cat.of (LooseHom p.as.1 p.as.2) :=
  (rfl)

@[simp]
theorem extendPseudofunctor_map_toFunctor {p q : LocallyDiscrete (D × D)} (fg : p ⟶ q) :
    ((extendPseudofunctor D).map fg).toFunctor = extendFunctor fg.as.1 fg.as.2 :=
  (rfl)

@[simp]
theorem extendPseudofunctor_mapId_hom_toNatTrans_app (p : LocallyDiscrete (D × D))
    (m : LooseHom p.as.1 p.as.2) :
    ((extendPseudofunctor D).mapId p).hom.toNatTrans.app m =
      (extendIdIso p.as.1 p.as.2).hom.app m :=
  (rfl)

@[simp]
theorem extendPseudofunctor_mapComp'_hom_toNatTrans_app {p q r : LocallyDiscrete (D × D)}
    (u : p ⟶ q) (v : q ⟶ r) (uv : p ⟶ r) (h : u ≫ v = uv) (m : LooseHom p.as.1 p.as.2) :
    ((extendPseudofunctor D).mapComp' u v uv h).hom.toNatTrans.app m =
      (extendCompNatIso' u.as.1 v.as.1 uv.as.1 (congrArg (fun k ↦ k.as.1) h)
        u.as.2 v.as.2 uv.as.2 (congrArg (fun k ↦ k.as.2) h)).hom.app m := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

@[simp]
theorem extendPseudofunctor_mapComp'_inv_toNatTrans_app {p q r : LocallyDiscrete (D × D)}
    (u : p ⟶ q) (v : q ⟶ r) (uv : p ⟶ r) (h : u ≫ v = uv) (m : LooseHom p.as.1 p.as.2) :
    ((extendPseudofunctor D).mapComp' u v uv h).inv.toNatTrans.app m =
      (extendCompNatIso' u.as.1 v.as.1 uv.as.1 (congrArg (fun k ↦ k.as.1) h)
        u.as.2 v.as.2 uv.as.2 (congrArg (fun k ↦ k.as.2) h)).inv.app m := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

end Pseudofunctors

end IsEquipment

end TauCeti
