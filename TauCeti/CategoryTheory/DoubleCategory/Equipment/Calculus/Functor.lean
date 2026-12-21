/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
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
Restriction and extension along identity frames are naturally isomorphic to the identity functor,
and along composites of tight arrows are naturally isomorphic to iterated restriction and extension.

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

section TightComp

/-- Restriction along a composite pair of tight arrows is naturally isomorphic to iterated
restriction. -/
noncomputable def restrictFunctorCompIso {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) :
    restrictFunctor (h ≫ f) (k ≫ g) ≅ restrictFunctor f g ⋙ restrictFunctor h k :=
  NatIso.ofComponents
    (fun n ↦ (restrictCompIso h f n k g).toIso)
    (fun α ↦ by
      simp only [Functor.comp_map, restrictFunctor_map, GlobularIso.toIso_hom]
      exact (LooseHom.comp_def _ _).trans <|
        ((Globular.comp_def _ _).symm.trans (restrictCompIso_naturality h f k g α)).trans <|
          (Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm)

@[simp]
theorem restrictFunctorCompIso_hom_app {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (n : LooseHom c d) :
    (restrictFunctorCompIso h f k g).hom.app n = (restrictCompIso h f n k g).hom := by
  -- Match the component through the dependent functor-object types.
  erw [restrictFunctorCompIso, NatIso.ofComponents_hom_app _ _ n, GlobularIso.toIso_hom]

@[simp]
theorem restrictFunctorCompIso_inv_app {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (n : LooseHom c d) :
    (restrictFunctorCompIso h f k g).inv.app n = (restrictCompIso h f n k g).inv := by
  -- Match the component through the dependent functor-object types.
  erw [restrictFunctorCompIso, NatIso.ofComponents_inv_app _ _ n, GlobularIso.toIso_inv]

/-- Restriction along arbitrary supplied composite frames `h ≫ f = hf` and `k ≫ g = kg` is
naturally isomorphic to iterated restriction. -/
noncomputable def restrictFunctorCompIso' {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf : a' ⟶ c) (hhf : h ≫ f = hf)
    (k : b' ⟶ b) (g : b ⟶ d) (kg : b' ⟶ d) (hkg : k ≫ g = kg) :
    restrictFunctor hf kg ≅ restrictFunctor f g ⋙ restrictFunctor h k := by
  subst hhf hkg
  exact restrictFunctorCompIso h f k g

@[simp]
theorem restrictFunctorCompIso'_rfl {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) :
    restrictFunctorCompIso' h f (h ≫ f) rfl k g (k ≫ g) rfl =
      restrictFunctorCompIso h f k g := (rfl)

@[simp]
theorem restrictFunctorCompIso'_hom_app_vcomp {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf : a' ⟶ c) (hhf : h ≫ f = hf)
    (k : b' ⟶ b) (g : b ⟶ d) (kg : b' ⟶ d) (hkg : k ≫ g = kg) (n : LooseHom c d) :
    vcomp ((restrictFunctorCompIso' h f hf hhf k g kg hkg).hom.app n)
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hhf hkg)
        (Category.id_comp hf) (Category.id_comp kg) =
      restrictCell hf n kg := by
  subst hhf hkg
  rw [restrictFunctorCompIso'_rfl, restrictFunctorCompIso_hom_app]
  exact restrictCompIso_hom_vcomp h f n k g

@[simp]
theorem restrictFunctorCompIso'_inv_app_vcomp {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (hf : a' ⟶ c) (hhf : h ≫ f = hf)
    (k : b' ⟶ b) (g : b ⟶ d) (kg : b' ⟶ d) (hkg : k ≫ g = kg) (n : LooseHom c d) :
    vcomp ((restrictFunctorCompIso' h f hf hhf k g kg hkg).inv.app n)
        (restrictCell hf n kg) (Category.id_comp hf) (Category.id_comp kg) =
      vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hhf hkg := by
  subst hhf hkg
  rw [restrictFunctorCompIso'_rfl, restrictFunctorCompIso_inv_app]
  exact restrictCompIso_inv_vcomp h f n k g

/-- Extension along a composite pair of tight arrows is naturally isomorphic to iterated
extension. -/
noncomputable def extendFunctorCompIso {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') :
    extendFunctor (f ≫ h) (g ≫ k) ≅ extendFunctor f g ⋙ extendFunctor h k :=
  NatIso.ofComponents
    (fun m ↦ (extendCompIso f h m g k).toIso)
    (fun α ↦ by
      simp only [Functor.comp_map, extendFunctor_map, GlobularIso.toIso_hom]
      exact (LooseHom.comp_def _ _).trans <|
        ((Globular.comp_def _ _).symm.trans (extendCompIso_naturality f h g k α)).trans <|
          (Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm)

@[simp]
theorem extendFunctorCompIso_hom_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') (m : LooseHom a b) :
    (extendFunctorCompIso f h g k).hom.app m = (extendCompIso f h m g k).hom := by
  -- Match the component through the dependent functor-object types.
  erw [extendFunctorCompIso, NatIso.ofComponents_hom_app _ _ m, GlobularIso.toIso_hom]

@[simp]
theorem extendFunctorCompIso_inv_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') (m : LooseHom a b) :
    (extendFunctorCompIso f h g k).inv.app m = (extendCompIso f h m g k).inv := by
  -- Match the component through the dependent functor-object types.
  erw [extendFunctorCompIso, NatIso.ofComponents_inv_app _ _ m, GlobularIso.toIso_inv]

/-- Extension along arbitrary supplied composite frames `f ≫ h = fh` and `g ≫ k = gk` is
naturally isomorphic to iterated extension. -/
noncomputable def extendFunctorCompIso' {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh : a ⟶ e) (hfh : f ≫ h = fh)
    (g : b ⟶ d) (k : d ⟶ e') (gk : b ⟶ e') (hgk : g ≫ k = gk) :
    extendFunctor fh gk ≅ extendFunctor f g ⋙ extendFunctor h k := by
  subst hfh hgk
  exact extendFunctorCompIso f h g k

@[simp]
theorem extendFunctorCompIso'_rfl {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') :
    extendFunctorCompIso' f h (f ≫ h) rfl g k (g ≫ k) rfl =
      extendFunctorCompIso f h g k := (rfl)

@[simp]
theorem extendCell_vcomp_extendFunctorCompIso'_hom_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh : a ⟶ e) (hfh : f ≫ h = fh)
    (g : b ⟶ d) (k : d ⟶ e') (gk : b ⟶ e') (hgk : g ≫ k = gk) (m : LooseHom a b) :
    vcomp (extendCell fh m gk)
        ((extendFunctorCompIso' f h fh hfh g k gk hgk).hom.app m)
        (Category.comp_id fh) (Category.comp_id gk) =
      vcomp (extendCell f m g) (extendCell h (extend f m g) k) hfh hgk := by
  subst hfh hgk
  rw [extendFunctorCompIso'_rfl, extendFunctorCompIso_hom_app]
  exact extendCell_vcomp_extendCompIso_hom f h m g k

@[simp]
theorem extendCell_vcomp_extendFunctorCompIso'_inv_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (fh : a ⟶ e) (hfh : f ≫ h = fh)
    (g : b ⟶ d) (k : d ⟶ e') (gk : b ⟶ e') (hgk : g ≫ k = gk) (m : LooseHom a b) :
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) hfh hgk)
        ((extendFunctorCompIso' f h fh hfh g k gk hgk).inv.app m)
        (Category.comp_id fh) (Category.comp_id gk) =
      extendCell fh m gk := by
  subst hfh hgk
  rw [extendFunctorCompIso'_rfl, extendFunctorCompIso_inv_app]
  exact extendCell_vcomp_extendCompIso_inv f h m g k

end TightComp

end TauCeti.IsEquipment
