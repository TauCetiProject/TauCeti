/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate

/-!
# Extension is left adjoint to restriction

In an equipment, restriction and extension along a pair of tight arrows act functorially
on the categories of loose arrows with fixed endpoints. Extension is left adjoint to
restriction: both sides of its hom-set bijection classify cells with the given tight frames.
The adjunction is characterized by pasting with the extension and restriction cells, so its
unit and counit can be used without unfolding the chosen companions or conjoints.
`extensionRestrictionHomEquiv` composes `slideExtensionEquiv` and `slideRestrictionEquiv`,
`extensionRestrictionAdjunction` assembles it using `Adjunction.mkOfHomEquiv`, and
`extensionRestrictionAdjunction_eq_comp` factors it as the composite of precomposition and
postcomposition adjunctions of `Companion.adjunction` up to `Bicategory.associator` in
`LooseBicat D`.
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

section AdjunctionFactorization

open CategoryTheory.Bicategory

/-- The extension functor `m ↦ (f^* ⊙ m) ⊙ g_!` is naturally isomorphic to the composite of
precomposition with `f^*` and postcomposition with `g_!` in `LooseBicat D`. -/
noncomputable def extendFunctorIsoPrecompPostcomp :
    extendFunctor f g ≅
      Bicategory.precomp (B := LooseBicat D) ⟨b⟩ (Conjoint.choose f).loose ⋙
        Bicategory.postcomp (B := LooseBicat D) ⟨c⟩ (Companion.choose g).loose :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {m m'} α => by
    dsimp [extendFunctor, extend, Bicategory.precomp, Bicategory.postcomp]
    rw [extendMap_def]
    simp [LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def])

@[simp]
theorem extendFunctorIsoPrecompPostcomp_hom_app (m : LooseHom a b) :
    (extendFunctorIsoPrecompPostcomp f g).hom.app m = 𝟙 ((extendFunctor f g).obj m) := (rfl)

@[simp]
theorem extendFunctorIsoPrecompPostcomp_inv_app (m : LooseHom a b) :
    (extendFunctorIsoPrecompPostcomp f g).inv.app m = 𝟙 ((extendFunctor f g).obj m) := (rfl)

/-- The restriction functor `n ↦ (f_! ⊙ n) ⊙ g^*` is naturally isomorphic, via the associator of
`LooseBicat D`, to postcomposition with `g^*` followed by precomposition with `f_!`. -/
noncomputable def restrictFunctorIsoPostcompPrecomp :
    restrictFunctor f g ≅
      Bicategory.postcomp (B := LooseBicat D) ⟨c⟩ (Conjoint.choose g).loose ⋙
        Bicategory.precomp (B := LooseBicat D) ⟨b⟩ (Companion.choose f).loose :=
  NatIso.ofComponents
    (fun n => Bicategory.associator (B := LooseBicat D)
      (Companion.choose f).loose n (Conjoint.choose g).loose)
    (fun {n n'} α => by
      dsimp [restrictFunctor, restrict, Bicategory.precomp, Bicategory.postcomp]
      rw [restrictMap_def]
      simpa only [LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
        Globular.whiskerLeft_def, Globular.whiskerRight_def] using
        Bicategory.associator_naturality_middle (B := LooseBicat D)
          (Companion.choose f).loose α (Conjoint.choose g).loose)

@[simp]
theorem restrictFunctorIsoPostcompPrecomp_hom_app (n : LooseHom c d) :
    (restrictFunctorIsoPostcompPrecomp f g).hom.app n =
      (Bicategory.associator (B := LooseBicat D)
        (Companion.choose f).loose n (Conjoint.choose g).loose).hom := (rfl)

@[simp]
theorem restrictFunctorIsoPostcompPrecomp_inv_app (n : LooseHom c d) :
    (restrictFunctorIsoPostcompPrecomp f g).inv.app n =
      (Bicategory.associator (B := LooseBicat D)
        (Companion.choose f).loose n (Conjoint.choose g).loose).inv := (rfl)

private theorem extensionRestrictionHomEquiv_eq_comp {m : LooseHom a b} {n : LooseHom c d}
    (β : Globular (extend f m g) n) :
    extensionRestrictionHomEquiv f g m n β =
      ((Companion.choose f).adjunction (Conjoint.choose f)).homEquiv₁.symm
          (((Companion.choose g).adjunction (Conjoint.choose g)).homEquiv₂ β) ≫
        (restrictFunctorIsoPostcompPrecomp f g).inv.app n := by
  let α₀ := (slideExtensionEquiv (Conjoint.choose f) (Companion.choose g)).symm β
  have h₁ := slideConjointEquiv_eq_homEquiv₂_slideExtensionEquiv
    (Conjoint.choose f) (Companion.choose g) (Conjoint.choose g) α₀
  have h₂ := slideConjointEquiv_eq_homEquiv₁_slideRestrictionEquiv_comp_associator
    (Companion.choose f) (Conjoint.choose f) (Conjoint.choose g) α₀
  -- `α₀` has `β : Globular (extend f m g) n`, which reduces definitionally to
  -- `Globular ((Conjoint.choose f).loose ⊙ m ⊙ (Companion.choose g).loose) n`.
  erw [Equiv.apply_symm_apply] at h₁
  have h₃ := h₂.symm.trans h₁
  have h₄ := congrArg (((Companion.choose f).adjunction (Conjoint.choose f)).homEquiv₁.symm) h₃
  rw [Equiv.symm_apply_apply] at h₄
  rw [extensionRestrictionHomEquiv_apply]
  symm
  refine (LooseHom.comp_def _ _).trans ?_
  -- `h₄`, `LooseBicat.associator_inv`, and `vcomp_assoc_globular_left` cross the
  -- `LooseBicat D` 1-morphism / `restrictFunctor` defeqs (`restrictFunctor f g` vs
  -- `(f_! ⊙ n) ⊙ g^*`).
  erw [← h₄, restrictFunctorIsoPostcompPrecomp_inv_app, Globular.comp_def,
    LooseBicat.associator_inv,
    ← PseudoDoubleCategory.vcomp_assoc_globular_left _ _ _
      (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 b))
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.associator_vcomp_inv, PseudoDoubleCategory.vcomp_id]

/-- The extension–restriction adjunction `∐_{f,g} ⊣ (f, g)^*` equals the composite of the
precomposition adjunction for `f` and the postcomposition adjunction for `g`, transported along
`extendFunctorIsoPrecompPostcomp` and `restrictFunctorIsoPostcompPrecomp`. -/
theorem extensionRestrictionAdjunction_eq_comp :
    extensionRestrictionAdjunction f g =
      ((((Companion.choose f).adjunction (Conjoint.choose f)).precomp
          (B := LooseBicat D) ⟨b⟩).comp
        (((Companion.choose g).adjunction (Conjoint.choose g)).postcomp
          (B := LooseBicat D) ⟨c⟩)
        |>.ofNatIsoLeft (extendFunctorIsoPrecompPostcomp f g).symm
        |>.ofNatIsoRight (restrictFunctorIsoPostcompPrecomp f g).symm) := by
  apply CategoryTheory.Adjunction.ext
  ext m
  rw [← CategoryTheory.Adjunction.homEquiv_id, ← CategoryTheory.Adjunction.homEquiv_id,
    extensionRestrictionAdjunction_homEquiv]
  -- `((extendFunctor f g).obj m)` and `extend f m g` are definitionally equal, as are the
  -- `LooseBicat D` 1-morphism endpoints of `precomp`/`postcomp`.
  erw [extensionRestrictionHomEquiv_eq_comp]
  rw [CategoryTheory.Adjunction.homEquiv_ofNatIsoRight_apply,
    CategoryTheory.Adjunction.homEquiv_ofNatIsoLeft_apply,
    CategoryTheory.Adjunction.comp_homEquiv, Equiv.trans_apply, Iso.symm_hom,
    extendFunctorIsoPrecompPostcomp_inv_app]
  -- `LooseHom.comp_def` / `Bicategory.Adjunction.postcomp_homEquiv` / `precomp_homEquiv`
  -- match across `LooseBicat D` 1-morphism / hom-category defeqs, and `rfl` identifies
  -- `Bicategory.Adjunction.homEquiv₁` / `homEquiv₂` with `(Companion.choose _).adjunction _`.
  erw [Category.id_comp, Bicategory.Adjunction.postcomp_homEquiv,
    Bicategory.Adjunction.precomp_homEquiv]
  rfl

end AdjunctionFactorization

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

end TauCeti.IsEquipment
