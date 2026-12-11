/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Extension is left adjoint to restriction

In an equipment, restriction and extension along a pair of tight arrows act functorially
on the categories of loose arrows with fixed endpoints. Extension is left adjoint to
restriction: both sides of its hom-set bijection classify cells with the given tight frames.
The adjunction is characterized by pasting with the extension and restriction cells, so its
unit and counit can be used without unfolding the chosen companions or conjoints.
`extensionRestrictionHomEquiv` composes `slideExtensionEquiv` and `slideRestrictionEquiv`,
and `extensionRestrictionAdjunction` assembles it using `Adjunction.mkOfHomEquiv`.
Restriction and extension along identity frames are naturally isomorphic to the identity functor.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]
variable {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)

/-- Restriction along a pair of tight arrows, as a functor on globular hom-categories.
Exposed so morphisms retain their concrete globular-cell types. -/
@[expose]
noncomputable def restrictFunctor : LooseHom c d ⥤ LooseHom a b where
  obj n := restrict f n g
  map α := restrictMap f g α
  map_id n := by simpa only [LooseHom.id_def] using restrictMap_id f g n
  map_comp α β := restrictMap_comp f g α β

@[simp]
theorem restrictFunctor_obj (n : LooseHom c d) :
    (restrictFunctor f g).obj n = restrict f n g := (rfl)

@[simp]
theorem restrictFunctor_map {n n' : LooseHom c d} (α : n ⟶ n') :
    (restrictFunctor f g).map α = restrictMap f g α := (rfl)

/-- Extension along a pair of tight arrows, as a functor on globular hom-categories.
Exposed so morphisms retain their concrete globular-cell types. -/
@[expose]
noncomputable def extendFunctor : LooseHom a b ⥤ LooseHom c d where
  obj m := extend f m g
  map α := extendMap f g α
  map_id m := by simpa only [LooseHom.id_def] using extendMap_id f g m
  map_comp α β := extendMap_comp f g α β

@[simp]
theorem extendFunctor_obj (m : LooseHom a b) :
    (extendFunctor f g).obj m = extend f m g := (rfl)

@[simp]
theorem extendFunctor_map {m m' : LooseHom a b} (α : m ⟶ m') :
    (extendFunctor f g).map α = extendMap f g α := (rfl)

/-- The hom-set bijection for extension and restriction, obtained by expressing both
hom-sets as cells with tight frames `(f, g)`. -/
noncomputable def extensionRestrictionHomEquiv (m : LooseHom a b) (n : LooseHom c d) :
    Globular (extend f m g) n ≃ Globular m (restrict f n g) :=
  (slideExtensionEquiv (Conjoint.choose f) (Companion.choose g)).symm.trans
    (slideRestrictionEquiv (Companion.choose f) (Conjoint.choose g))

/-- Extension–restriction transposition is extension unsliding followed by restriction sliding. -/
theorem extensionRestrictionHomEquiv_apply {m : LooseHom a b} {n : LooseHom c d}
    (α : Globular (extend f m g) n) :
    extensionRestrictionHomEquiv f g m n α =
      slideRestrictionEquiv (Companion.choose f) (Conjoint.choose g)
        ((slideExtensionEquiv (Conjoint.choose f) (Companion.choose g)).symm α) := (rfl)

/-- The transpose is the unique globular cell whose pasting with the restriction cell
equals the original cell pasted after the extension cell. -/
theorem extensionRestrictionHomEquiv_eq_iff {m : LooseHom a b} {n : LooseHom c d}
    (α : Globular (extend f m g) n) (β : Globular m (restrict f n g)) :
    extensionRestrictionHomEquiv f g m n α = β ↔
      vcomp β (restrictCell f n g) (Category.id_comp f) (Category.id_comp g) =
        vcomp (extendCell f m g) α (Category.comp_id f) (Category.comp_id g) := by
  rw [extensionRestrictionHomEquiv_apply, restrictCell_eq_ofCompanionConjoint,
    extendCell_eq_ofConjointCompanion,
    slideExtensionEquiv_symm_apply (Conjoint.choose f) (Companion.choose g) α]
  have h := slideRestrictionEquiv_eq_iff (Companion.choose f) (Conjoint.choose g)
    ((slideExtensionEquiv (Conjoint.choose f) (Companion.choose g)).symm α) β
  rw [slideExtensionEquiv_symm_apply (Conjoint.choose f) (Companion.choose g) α] at h
  exact h

@[simp]
theorem extensionRestrictionHomEquiv_vcomp {m : LooseHom a b} {n : LooseHom c d}
    (α : Globular (extend f m g) n) :
    vcomp (extensionRestrictionHomEquiv f g m n α) (restrictCell f n g)
        (Category.id_comp f) (Category.id_comp g) =
      vcomp (extendCell f m g) α (Category.comp_id f) (Category.comp_id g) :=
  (extensionRestrictionHomEquiv_eq_iff f g α _).mp rfl

@[simp]
theorem extendCell_vcomp_extensionRestrictionHomEquiv_symm {m : LooseHom a b}
    {n : LooseHom c d} (β : Globular m (restrict f n g)) :
    vcomp (extendCell f m g) ((extensionRestrictionHomEquiv f g m n).symm β)
        (Category.comp_id f) (Category.comp_id g) =
      vcomp β (restrictCell f n g) (Category.id_comp f) (Category.id_comp g) := by
  simpa only [Equiv.apply_symm_apply] using
    (extensionRestrictionHomEquiv_vcomp f g
      ((extensionRestrictionHomEquiv f g m n).symm β)).symm

/-- Naturality of extension–restriction transposition in the source loose arrow. -/
theorem extensionRestrictionHomEquiv_naturality_left {m m' : LooseHom a b}
    {n : LooseHom c d} (φ : m' ⟶ m) (α : Globular (extend f m g) n) :
    extensionRestrictionHomEquiv f g m' n (Globular.comp (extendMap f g φ) α) =
      Globular.comp φ (extensionRestrictionHomEquiv f g m n α) := by
  apply (extensionRestrictionHomEquiv_eq_iff f g _ _).mpr
  rw [Globular.comp_vcomp, extensionRestrictionHomEquiv_vcomp, Globular.vcomp_comp,
    extendCell_vcomp_extendMap, Globular.vcomp_assoc]

/-- Naturality of extension–restriction transposition in the target loose arrow. -/
@[simp]
theorem extensionRestrictionHomEquiv_naturality_right {m : LooseHom a b}
    {n n' : LooseHom c d} (α : Globular (extend f m g) n) (ψ : n ⟶ n') :
    extensionRestrictionHomEquiv f g m n' (Globular.comp α ψ) =
      Globular.comp (extensionRestrictionHomEquiv f g m n α) (restrictMap f g ψ) := by
  apply (extensionRestrictionHomEquiv_eq_iff f g _ _).mpr
  rw [Globular.comp_vcomp, restrictMap_vcomp_restrictCell,
    ← Globular.vcomp_assoc, extensionRestrictionHomEquiv_vcomp, Globular.vcomp_comp]

/-- Extension along tight frames is left adjoint to restriction along the same frames. -/
noncomputable def extensionRestrictionAdjunction : extendFunctor f g ⊣ restrictFunctor f g :=
  Adjunction.mkOfHomEquiv
    { homEquiv := extensionRestrictionHomEquiv f g
      homEquiv_naturality_left_symm := by
        intro m' m n φ β
        dsimp only [extendFunctor, restrictFunctor] at β ⊢
        apply (extensionRestrictionHomEquiv f g m' n).injective
        exact ((extensionRestrictionHomEquiv f g m' n).apply_symm_apply
          (Globular.comp φ β)).trans
          (((extensionRestrictionHomEquiv_naturality_left f g φ _).trans
            (congrArg (Globular.comp φ)
              ((extensionRestrictionHomEquiv f g m n).apply_symm_apply β))).symm)
      homEquiv_naturality_right := extensionRestrictionHomEquiv_naturality_right f g }

@[simp]
theorem extensionRestrictionAdjunction_homEquiv (m : LooseHom a b) (n : LooseHom c d) :
    (extensionRestrictionAdjunction f g).homEquiv m n =
      extensionRestrictionHomEquiv f g m n := by
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) m) n

/-- The unit is the transpose of the identity on the extension. -/
theorem extensionRestrictionAdjunction_unit_app (m : LooseHom a b) :
    (extensionRestrictionAdjunction f g).unit.app m =
      extensionRestrictionHomEquiv f g m (extend f m g) (cellId (extend f m g)) := by
  have h := (extensionRestrictionAdjunction f g).homEquiv_id m
  rw [extensionRestrictionAdjunction_homEquiv] at h
  dsimp only [extendFunctor, restrictFunctor] at h
  rw [LooseHom.id_def] at h
  exact h.symm

/-- The counit is the inverse transpose of the identity on the restriction. -/
theorem extensionRestrictionAdjunction_counit_app (n : LooseHom c d) :
    (extensionRestrictionAdjunction f g).counit.app n =
      (extensionRestrictionHomEquiv f g (restrict f n g) n).symm (cellId (restrict f n g)) := by
  have h := (extensionRestrictionAdjunction f g).homEquiv_symm_id n
  rw [extensionRestrictionAdjunction_homEquiv] at h
  dsimp only [extendFunctor, restrictFunctor] at h
  rw [LooseHom.id_def] at h
  exact h.symm

/-- Pasting the adjunction unit before the restriction cell recovers the extension cell. -/
@[simp]
theorem extensionRestrictionAdjunction_unit_app_vcomp (m : LooseHom a b) :
    vcomp ((extensionRestrictionAdjunction f g).unit.app m)
        (restrictCell f (extend f m g) g) (Category.id_comp f) (Category.id_comp g) =
      extendCell f m g := by
  have h := extensionRestrictionHomEquiv_vcomp f g (cellId (extend f m g))
  rw [← extensionRestrictionAdjunction_unit_app] at h
  exact h.trans (PseudoDoubleCategory.vcomp_id _)

/-- Pasting the extension cell before the adjunction counit recovers the restriction cell. -/
@[simp]
theorem extendCell_vcomp_extensionRestrictionAdjunction_counit_app (n : LooseHom c d) :
    vcomp (extendCell f (restrict f n g) g)
        ((extensionRestrictionAdjunction f g).counit.app n)
        (Category.comp_id f) (Category.comp_id g) = restrictCell f n g := by
  have h := extendCell_vcomp_extensionRestrictionHomEquiv_symm f g (cellId (restrict f n g))
  rw [← extensionRestrictionAdjunction_counit_app] at h
  exact h.trans (PseudoDoubleCategory.id_vcomp _)

variable (a b)

/-- Restriction along identity tight frames is naturally isomorphic to the identity. -/
noncomputable def restrictFunctorIdIso : restrictFunctor (𝟙 a) (𝟙 b) ≅ 𝟭 (LooseHom a b) :=
  NatIso.ofComponents
    (fun n ↦ (Restriction.ofIsCartesianCell (restrictCell (𝟙 a) n (𝟙 b))).toGlobularIso.toIso)
    (by
      intro n n' α
      simp only [restrictFunctor_map, Functor.id_map, GlobularIso.toIso_hom,
        Restriction.toGlobularIso_hom, Restriction.ofIsCartesianCell_cell]
      exact (LooseHom.comp_def _ _).trans
        ((restrictMap_vcomp_restrictCell (𝟙 a) (𝟙 b) α).trans (LooseHom.comp_def _ _).symm))

@[simp]
theorem restrictFunctorIdIso_hom_app (n : LooseHom a b) :
    (restrictFunctorIdIso a b).hom.app n = restrictCell (𝟙 a) n (𝟙 b) := by
  have h := GlobularIso.toIso_hom
    (Restriction.ofIsCartesianCell (restrictCell (𝟙 a) n (𝟙 b))).toGlobularIso
  rw [Restriction.toGlobularIso_hom, Restriction.ofIsCartesianCell_cell] at h
  exact (NatIso.ofComponents_hom_app _ _ n).trans h

@[simp]
theorem restrictFunctorIdIso_inv_app (n : LooseHom a b) :
    (restrictFunctorIdIso a b).inv.app n =
      IsCartesianCell.lift (restrictCell (𝟙 a) n (𝟙 b)) (cellId n)
        (Category.id_comp _) (Category.id_comp _) := by
  have h := GlobularIso.toIso_inv
    (Restriction.ofIsCartesianCell (restrictCell (𝟙 a) n (𝟙 b))).toGlobularIso
  rw [Restriction.toGlobularIso_inv, Restriction.ofIsCartesianCell_lift] at h
  exact (NatIso.ofComponents_inv_app _ _ n).trans h

/-- Extension along identity tight frames is naturally isomorphic to the identity. -/
noncomputable def extendFunctorIdIso : 𝟭 (LooseHom a b) ≅ extendFunctor (𝟙 a) (𝟙 b) :=
  NatIso.ofComponents
    (fun m ↦ (Extension.ofIsOpcartesianCell (extendCell (𝟙 a) m (𝟙 b))).toGlobularIso.toIso)
    (by
      intro m m' α
      simp only [extendFunctor_map, Functor.id_map, GlobularIso.toIso_hom,
        Extension.toGlobularIso_hom, Extension.ofIsOpcartesianCell_cell]
      exact (LooseHom.comp_def _ _).trans
        ((extendCell_vcomp_extendMap (𝟙 a) (𝟙 b) α).symm.trans (LooseHom.comp_def _ _).symm))

@[simp]
theorem extendFunctorIdIso_hom_app (m : LooseHom a b) :
    (extendFunctorIdIso a b).hom.app m = extendCell (𝟙 a) m (𝟙 b) := by
  have h := GlobularIso.toIso_hom
    (Extension.ofIsOpcartesianCell (extendCell (𝟙 a) m (𝟙 b))).toGlobularIso
  rw [Extension.toGlobularIso_hom, Extension.ofIsOpcartesianCell_cell] at h
  exact (NatIso.ofComponents_hom_app _ _ m).trans h

@[simp]
theorem extendFunctorIdIso_inv_app (m : LooseHom a b) :
    (extendFunctorIdIso a b).inv.app m =
      IsOpcartesianCell.desc (extendCell (𝟙 a) m (𝟙 b)) (cellId m)
        (Category.id_comp _) (Category.id_comp _) := by
  have h := GlobularIso.toIso_inv
    (Extension.ofIsOpcartesianCell (extendCell (𝟙 a) m (𝟙 b))).toGlobularIso
  rw [Extension.toGlobularIso_inv, Extension.ofIsOpcartesianCell_desc] at h
  exact (NatIso.ofComponents_inv_app _ _ m).trans h

end TauCeti.IsEquipment
