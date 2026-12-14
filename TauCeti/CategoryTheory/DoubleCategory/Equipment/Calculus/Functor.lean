/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
public import Mathlib.CategoryTheory.Adjunction.Basic
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Adjunction

/-!
# Extension is left adjoint to restriction

In an equipment, restriction and extension along a pair of tight arrows act functorially
on the categories of loose arrows with fixed endpoints. Extension is left adjoint to
restriction: both sides of its hom-set bijection classify cells with the given tight frames.
The adjunction is characterized by pasting with the extension and restriction cells, so its
unit and counit can be used without unfolding the chosen companions or conjoints.
`extensionRestrictionHomEquiv` composes `slideExtensionEquiv` and `slideRestrictionEquiv`,
and `extensionRestrictionAdjunction` assembles it using `Adjunction.mkOfHomEquiv`; it agrees
with the composite of the precomposition and postcomposition adjunctions induced by the
companion–conjoint adjunctions (`extensionRestrictionAdjunction_eq_precomp_comp_postcomp`).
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
    extendCell_eq_ofConjointCompanion]
  -- Unsliding has the same source after reducing the chosen extension's loose arrow.
  erw [← slideExtensionEquiv_symm_apply (Conjoint.choose f) (Companion.choose g) α]
  exact slideRestrictionEquiv_eq_iff (Companion.choose f) (Conjoint.choose g)
    ((slideExtensionEquiv (Conjoint.choose f) (Companion.choose g)).symm α) β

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
        -- Reduce the functors in β and the goal together to preserve the dependent cell types.
        dsimp only [extendFunctor, restrictFunctor] at β ⊢
        apply (extensionRestrictionHomEquiv f g m' n).injective
        -- Rewriting must also reduce the functor-object types in the equivalence coercions.
        erw [Equiv.apply_symm_apply, extensionRestrictionHomEquiv_naturality_left,
          Equiv.apply_symm_apply]
        rfl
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
  rw [← (extensionRestrictionAdjunction f g).homEquiv_id m,
    extensionRestrictionAdjunction_homEquiv]
  -- Reduce the functor object inside both the identity cell and the hom-equivalence argument.
  dsimp only [extendFunctor]
  rw [LooseHom.id_def]
  rfl

/-- The counit is the inverse transpose of the identity on the restriction. -/
theorem extensionRestrictionAdjunction_counit_app (n : LooseHom c d) :
    (extensionRestrictionAdjunction f g).counit.app n =
      (extensionRestrictionHomEquiv f g (restrict f n g) n).symm (cellId (restrict f n g)) := by
  rw [← (extensionRestrictionAdjunction f g).homEquiv_symm_id n,
    extensionRestrictionAdjunction_homEquiv]
  -- Reduce the functor object inside both the identity cell and the hom-equivalence argument.
  dsimp only [restrictFunctor]
  rw [LooseHom.id_def]
  rfl

/-- Pasting the adjunction unit before the restriction cell recovers the extension cell. -/
@[simp]
theorem extensionRestrictionAdjunction_unit_app_vcomp (m : LooseHom a b) :
    vcomp ((extensionRestrictionAdjunction f g).unit.app m)
        (restrictCell f (extend f m g) g) (Category.id_comp f) (Category.id_comp g) =
      extendCell f m g := by
  -- The unit's functor-object endpoints must reduce to the concrete cell endpoints.
  erw [extensionRestrictionAdjunction_unit_app, extensionRestrictionHomEquiv_vcomp,
    PseudoDoubleCategory.vcomp_id]
  rfl

/-- Pasting the extension cell before the adjunction counit recovers the restriction cell. -/
@[simp]
theorem extendCell_vcomp_extensionRestrictionAdjunction_counit_app (n : LooseHom c d) :
    vcomp (extendCell f (restrict f n g) g)
        ((extensionRestrictionAdjunction f g).counit.app n)
        (Category.comp_id f) (Category.comp_id g) = restrictCell f n g := by
  -- The counit's functor-object endpoints must reduce to the concrete cell endpoints.
  erw [extensionRestrictionAdjunction_counit_app,
    extendCell_vcomp_extensionRestrictionHomEquiv_symm, PseudoDoubleCategory.id_vcomp]
  rfl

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
  -- Match the component through the dependent functor-object types.
  erw [restrictFunctorIdIso, NatIso.ofComponents_hom_app _ _ n, GlobularIso.toIso_hom,
    Restriction.toGlobularIso_hom, Restriction.ofIsCartesianCell_cell]

@[simp]
theorem restrictFunctorIdIso_inv_app (n : LooseHom a b) :
    (restrictFunctorIdIso a b).inv.app n =
      IsCartesianCell.lift (restrictCell (𝟙 a) n (𝟙 b)) (cellId n)
        (Category.id_comp _) (Category.id_comp _) := by
  -- Match the component through the dependent functor-object types.
  erw [restrictFunctorIdIso, NatIso.ofComponents_inv_app _ _ n, GlobularIso.toIso_inv,
    Restriction.toGlobularIso_inv, Restriction.ofIsCartesianCell_lift]
  rfl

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
  -- Match the component through the dependent functor-object types.
  erw [extendFunctorIdIso, NatIso.ofComponents_hom_app _ _ m, GlobularIso.toIso_hom,
    Extension.toGlobularIso_hom, Extension.ofIsOpcartesianCell_cell]

@[simp]
theorem extendFunctorIdIso_inv_app (m : LooseHom a b) :
    (extendFunctorIdIso a b).inv.app m =
      IsOpcartesianCell.desc (extendCell (𝟙 a) m (𝟙 b)) (cellId m)
        (Category.id_comp _) (Category.id_comp _) := by
  -- Match the component through the dependent functor-object types.
  erw [extendFunctorIdIso, NatIso.ofComponents_inv_app _ _ m, GlobularIso.toIso_inv,
    Extension.toGlobularIso_inv, Extension.ofIsOpcartesianCell_desc]
  rfl

section CompositeAdjunction

variable {a b}
open PseudoDoubleCategory
open scoped CategoryTheory.Bicategory

/-- The composite of precomposition with `f^*` and postcomposition with `g_!` is naturally
isomorphic to `extendFunctor f g`. -/
noncomputable def extendFunctorIsoPrecompPostcomp :
    Bicategory.precomp (⟨b⟩ : LooseBicat D) (Conjoint.choose f).loose ⋙
        Bicategory.postcomp (⟨c⟩ : LooseBicat D) (Companion.choose g).loose ≅
      extendFunctor f g :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {m m'} α ↦ by
    -- The composite `(precomp ⋙ postcomp).obj` and `extendFunctor.obj` agree definitionally
    -- up to `LooseBicat` composition unfolding.
    erw [Iso.refl_hom, Category.comp_id, Category.id_comp]
    dsimp only [Functor.comp_obj, Functor.comp_map, Bicategory.precomp, Bicategory.postcomp,
      extendFunctor]
    simp only [LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def, extendMap_def]
    rfl)

@[simp]
theorem extendFunctorIsoPrecompPostcomp_hom_app (m : LooseHom a b) :
    (extendFunctorIsoPrecompPostcomp f g).hom.app m = 𝟙 _ := (rfl)

@[simp]
theorem extendFunctorIsoPrecompPostcomp_inv_app (m : LooseHom a b) :
    (extendFunctorIsoPrecompPostcomp f g).inv.app m = 𝟙 _ := (rfl)

/-- The composite of postcomposition with `g^*` and precomposition with `f_!` is naturally
isomorphic to `restrictFunctor f g` via the inverse associator. -/
noncomputable def restrictFunctorIsoPostcompPrecomp :
    Bicategory.postcomp (⟨c⟩ : LooseBicat D) (Conjoint.choose g).loose ⋙
        Bicategory.precomp (⟨b⟩ : LooseBicat D) (Companion.choose f).loose ≅
      restrictFunctor f g :=
  NatIso.ofComponents
    (fun n ↦ ((associatorIso (Companion.choose f).loose n (Conjoint.choose g).loose).toIso).symm)
    (fun {n n'} α ↦ by
      -- Reduce `(postcomp ⋙ precomp)` and `restrictFunctor` endpoints to loose composites.
      dsimp only [Functor.comp_obj, Functor.comp_map, Bicategory.postcomp, Bicategory.precomp,
        restrictFunctor]
      erw [Iso.symm_hom, GlobularIso.toIso_inv, Iso.symm_hom, GlobularIso.toIso_inv,
        LooseHom.comp_def, LooseHom.comp_def]
      simp only [restrictMap_def, LooseBicat.whiskerLeft_def,
        LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
        associatorIso_inv]
      exact PseudoDoubleCategory.associatorInv_naturality
        (cellId (Companion.choose f).loose) α (cellId (Conjoint.choose g).loose))

@[simp]
theorem restrictFunctorIsoPostcompPrecomp_hom_app (n : LooseHom c d) :
    (restrictFunctorIsoPostcompPrecomp f g).hom.app n =
      associatorInv (Companion.choose f).loose n (Conjoint.choose g).loose := by
  -- Match the component through the dependent functor-object types.
  erw [restrictFunctorIsoPostcompPrecomp, NatIso.ofComponents_hom_app _ _ n, Iso.symm_hom,
    GlobularIso.toIso_inv, associatorIso_inv]

@[simp]
theorem restrictFunctorIsoPostcompPrecomp_inv_app (n : LooseHom c d) :
    (restrictFunctorIsoPostcompPrecomp f g).inv.app n =
      associator (Companion.choose f).loose n (Conjoint.choose g).loose := by
  -- Match the component through the dependent functor-object types.
  erw [restrictFunctorIsoPostcompPrecomp, NatIso.ofComponents_inv_app _ _ n, Iso.symm_inv,
    GlobularIso.toIso_hom, associatorIso_hom]

omit [IsEquipment D] in
private theorem associatorInv_vcomp_ofCompanionConjoint_cell {a' b' c' d' : D}
    {f' : a' ⟶ c'} {g' : b' ⟶ d'} (F : Companion f') (n : Loose c' d') (G' : Conjoint g') :
    vcomp (associatorInv F.loose n G'.loose)
        (Restriction.ofCompanionConjoint F n G').cell (Category.id_comp f') (Category.id_comp g') =
      vcomp (Restriction.ofCompanionLeft F (n ⊙ G'.loose)).cell
        (Restriction.ofConjointRight n G').cell (Category.comp_id f') (Category.id_comp g') := by
  rw [← associatorIso_inv]
  refine ((associatorIso F.loose n G'.loose).inv_vcomp_eq_iff _ _
    (hf := Category.id_comp f') (hg := Category.id_comp g')
    (hf' := Category.id_comp f') (hg' := Category.id_comp g')).mpr ?_
  rw [associatorIso_hom]
  exact (Restriction.associator_vcomp_ofCompanionLeft_cell_vcomp_ofConjointRight_cell F n G').symm

private theorem extensionRestrictionAdjunction_precomp_postcomp_unit_app (m : LooseHom a b) :
    vcomp
        (((((((Companion.choose f).adjunction (Conjoint.choose f)).precomp ⟨b⟩).comp
            (((Companion.choose g).adjunction (Conjoint.choose g)).postcomp ⟨c⟩)).ofNatIsoLeft
              (extendFunctorIsoPrecompPostcomp f g)).ofNatIsoRight
                (restrictFunctorIsoPostcompPrecomp f g)).unit.app m)
        (restrictCell f (extend f m g) g) (Category.id_comp f) (Category.id_comp g) =
      vcomp
        (vcomp
          (((Companion.choose f).adjunction (Conjoint.choose f)).homEquiv₁.symm
            (((Companion.choose g).adjunction (Conjoint.choose g)).homEquiv₂
              (cellId (extend f m g))))
          (associatorInv (Companion.choose f).loose (extend f m g) (Conjoint.choose g).loose)
          (Category.id_comp _) (Category.id_comp _))
        (restrictCell f (extend f m g) g) (Category.id_comp f) (Category.id_comp g) := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv, Equiv.trans_apply,
    Bicategory.Adjunction.precomp_homEquiv, Bicategory.Adjunction.postcomp_homEquiv]
  dsimp only [extendFunctor_obj]
  rw [Category.comp_id, extendFunctorIsoPrecompPostcomp_hom_app,
    restrictFunctorIsoPostcompPrecomp_hom_app]
  -- Expand LooseHom composition/identity and reduce the precomp/postcomp endpoints.
  erw [LooseHom.comp_def, LooseHom.id_def]
  rfl

private theorem extensionRestrictionAdjunction_precomp_postcomp_unit_vcomp (m : LooseHom a b) :
    vcomp
        (vcomp
          (((Companion.choose f).adjunction (Conjoint.choose f)).homEquiv₁.symm
            (((Companion.choose g).adjunction (Conjoint.choose g)).homEquiv₂
              (cellId (extend f m g))))
          (associatorInv (Companion.choose f).loose (extend f m g) (Conjoint.choose g).loose)
          (Category.id_comp _) (Category.id_comp _))
        (restrictCell f (extend f m g) g) (Category.id_comp f) (Category.id_comp g) =
      extendCell f m g := by
  let α₁ : Globular ((Conjoint.choose f).loose ⊙ m)
      (extend f m g ⊙ (Conjoint.choose g).loose) :=
    ((Companion.choose g).adjunction (Conjoint.choose g)).homEquiv₂ (cellId (extend f m g))
  let α₂ : Globular m
      ((Companion.choose f).loose ⊙ (extend f m g ⊙ (Conjoint.choose g).loose)) :=
    ((Companion.choose f).adjunction (Conjoint.choose f)).homEquiv₁.symm α₁
  have h1 : vcomp α₂ (Restriction.ofCompanionLeft (Companion.choose f)
        (extend f m g ⊙ (Conjoint.choose g).loose)).cell
        (Category.id_comp f) (Category.comp_id (𝟙 b)) =
      vcomp (Extension.ofConjointLeft (Conjoint.choose f) m).cell α₁
        (Category.comp_id f) (Category.id_comp (𝟙 b)) := by
    have h := Extension.ofConjointLeft_cell_vcomp_homEquiv₁
      (Companion.choose f) (Conjoint.choose f) α₂
    dsimp only [α₂] at h
    erw [Equiv.apply_symm_apply] at h
    exact h.symm
  -- Unfold `Restriction.ofCompanionConjoint` and one-sided `.loose` before reassociating.
  erw [restrictCell_eq_ofCompanionConjoint,
    PseudoDoubleCategory.vcomp_assoc α₂ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp f) (Category.id_comp g),
    associatorInv_vcomp_ofCompanionConjoint_cell,
    PseudoDoubleCategory.vcomp_assoc_globular_left α₂
      (Restriction.ofCompanionLeft (Companion.choose f)
        (extend f m g ⊙ (Conjoint.choose g).loose)).cell
      (Restriction.ofConjointRight (extend f m g) (Conjoint.choose g)).cell
      (Category.comp_id f) (Category.id_comp g) (Category.id_comp f) (Category.id_comp g)]
  rw [h1]
  erw [PseudoDoubleCategory.vcomp_assoc_right_globular_middle
      (Extension.ofConjointLeft (Conjoint.choose f) m).cell α₁
      (Restriction.ofConjointRight (extend f m g) (Conjoint.choose g)).cell
      (Category.comp_id f) (Category.id_comp (𝟙 b)) (Category.comp_id f) (Category.id_comp g),
    Restriction.homEquiv₂_vcomp_ofConjointRight_cell (Companion.choose g) (Conjoint.choose g)
      (cellId (extend f m g)),
    PseudoDoubleCategory.vcomp_id, Extension.ofConjointLeft_cell_vcomp_ofCompanionRight_cell,
    extendCell_eq_ofConjointCompanion]

/-- The extension–restriction adjunction is the composite of the precomposition and
postcomposition adjunctions induced by the companion–conjoint adjunctions. -/
theorem extensionRestrictionAdjunction_eq_precomp_comp_postcomp :
    extensionRestrictionAdjunction f g =
      ((((((Companion.choose f).adjunction (Conjoint.choose f)).precomp ⟨b⟩).comp
        (((Companion.choose g).adjunction (Conjoint.choose g)).postcomp ⟨c⟩)).ofNatIsoLeft
          (extendFunctorIsoPrecompPostcomp f g)).ofNatIsoRight
            (restrictFunctorIsoPostcompPrecomp f g)) := by
  apply Adjunction.ext
  ext m
  refine IsCartesianCell.vcomp_ext (restrictCell f (extend f m g) g)
    (Category.id_comp f) (Category.id_comp g) ?_
  have hR : vcomp
      (((((((Companion.choose f).adjunction (Conjoint.choose f)).precomp ⟨b⟩).comp
          (((Companion.choose g).adjunction (Conjoint.choose g)).postcomp ⟨c⟩)).ofNatIsoLeft
            (extendFunctorIsoPrecompPostcomp f g)).ofNatIsoRight
              (restrictFunctorIsoPostcompPrecomp f g)).unit.app m)
      (restrictCell f (extend f m g) g) (Category.id_comp f) (Category.id_comp g) =
      extendCell f m g :=
    (extensionRestrictionAdjunction_precomp_postcomp_unit_app (f := f) (g := g) m).trans
      (extensionRestrictionAdjunction_precomp_postcomp_unit_vcomp (f := f) (g := g) m)
  exact (extensionRestrictionAdjunction_unit_app_vcomp f g m).trans hR.symm

end CompositeAdjunction

end TauCeti.IsEquipment
