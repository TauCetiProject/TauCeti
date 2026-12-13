/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Functor.ULift
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor
import TauCeti.CategoryTheory.Category.Cat
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate

/-!
# Restriction and extension pseudofunctors

We organize restriction and extension functors in an equipment `D` into pseudofunctors:
- `IsEquipment.extensionRestrictionAdjunction` factors as the composite of precomposition and
  postcomposition adjunctions of `Companion.adjunction` up to `Bicategory.associator` in
  `LooseBicat D`.
- `IsEquipment.restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w}` and
  `IsEquipment.extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w}` package the family of
  restriction and extension functors, yielding canonical comparison isomorphisms
  `IsEquipment.restrictCommSqIso` and `IsEquipment.extendCommSqIso` for commutative squares.
- Lifting target universes via `Cat.uliftPseudofunctor` identifies these pseudofunctors, up to
  equivalence (a pseudonatural equivalence) in the bicategories
  `LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat` and `LocallyDiscrete (D × D) ⥤ᵖ Cat`, with the pullback and
  pushforward pseudofunctors of any cleavage or cocleavage of `srcTgt D`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

open CategoryTheory CategoryTheory.Bicategory

namespace TauCeti

open PseudoDoubleCategory PseudoDoubleCategoryStruct

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

section AdjunctionFactorization

variable {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)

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

section RestrictionPseudofunctor

/-- Natural isomorphism identifying restriction along a composite `(h ≫ f, k ≫ g)` with the
composite of the restriction functors. -/
noncomputable def restrictFunctorCompIso {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) :
    restrictFunctor (h ≫ f) (k ≫ g) ≅ restrictFunctor f g ⋙ restrictFunctor h k :=
  NatIso.ofComponents (fun n => (restrictCompIso h f n k g).toIso)
    (fun {n n'} α => by
      simp only [restrictFunctor_map, Functor.comp_map, GlobularIso.toIso_hom]
      exact (LooseHom.comp_def _ _).trans ((Globular.comp_def _ _).symm.trans
        ((restrictCompIso_naturality h f k g α).trans
          ((Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm))))

@[simp]
theorem restrictFunctorCompIso_hom_app {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (n : LooseHom c d) :
    (restrictFunctorCompIso h f k g).hom.app n = (restrictCompIso h f n k g).toIso.hom :=
  NatIso.ofComponents_hom_app _ _ n

@[simp]
theorem restrictFunctorCompIso_inv_app {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (n : LooseHom c d) :
    (restrictFunctorCompIso h f k g).inv.app n = (restrictCompIso h f n k g).toIso.inv :=
  NatIso.ofComponents_inv_app _ _ n

/-- Flexible natural isomorphism identifying restriction along a composite morphism in `D × D`. -/
noncomputable def restrictFunctorCompIso' {R S T : D × D}
    (h : T ⟶ S) (f : S ⟶ R) (hf : T ⟶ R) (eq : h ≫ f = hf) :
    restrictFunctor hf.1 hf.2 ≅ restrictFunctor f.1 f.2 ⋙ restrictFunctor h.1 h.2 :=
  eqToIso (by rw [← eq]; rfl) ≪≫ restrictFunctorCompIso h.1 f.1 h.2 f.2

theorem restrictFunctorCompIso'_eq {R S T : D × D} (h : T ⟶ S) (f : S ⟶ R) :
    restrictFunctorCompIso' h f (h ≫ f) rfl = restrictFunctorCompIso h.1 f.1 h.2 f.2 := by
  simp only [restrictFunctorCompIso', eqToIso_refl, Iso.refl_trans]

/-- Pasting the component of `restrictFunctorCompIso'` on top of the two-step restriction cells
recovers the composite restriction cell. -/
theorem restrictFunctorCompIso'_hom_app_vcomp {R S T : D × D}
    (h : T ⟶ S) (f : S ⟶ R) (hf : T ⟶ R) (eq : h ≫ f = hf) (n : LooseHom R.1 R.2) :
    vcomp ((restrictFunctorCompIso' h f hf eq).hom.app n)
        (vcomp (restrictCell h.1 (restrict f.1 n f.2) h.2) (restrictCell f.1 n f.2) rfl rfl)
        (by rw [← eq, Category.id_comp]; rfl) (by rw [← eq, Category.id_comp]; rfl) =
      restrictCell hf.1 n hf.2 := by
  subst eq
  rw [restrictFunctorCompIso'_eq, restrictFunctorCompIso_hom_app, GlobularIso.toIso_hom]
  exact restrictCompIso_hom_vcomp h.1 f.1 n h.2 f.2

private theorem restrictFunctorCompIso'_hom_app_vcomp_eq {R S T : D × D}
    (h : T ⟶ S) (f : S ⟶ R) (hf : T ⟶ R) (eq : h ≫ f = hf) (n : LooseHom R.1 R.2) :
    vcomp ((restrictFunctorCompIso' h f hf eq).hom.app n)
        (vcomp (restrictCell h.1 (restrict f.1 n f.2) h.2) (restrictCell f.1 n f.2)
          (congrArg Prod.fst eq) (congrArg Prod.snd eq))
        (Category.id_comp _) (Category.id_comp _) =
      restrictCell hf.1 n hf.2 := by
  subst eq
  exact restrictFunctorCompIso'_hom_app_vcomp h f (h ≫ f) rfl n

private theorem restrictPseudofunctor_assoc_lhs {R S T U : (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U)
    (n : LooseHom R.unop.1 R.unop.2) :
    vcomp (vcomp (vcomp (vcomp ((restrictFunctorCompIso' h.unop (f ≫ g).unop
        ((f ≫ g) ≫ h).unop rfl).hom.app n)
      (restrictMap h.unop.1 h.unop.2
        ((restrictFunctorCompIso' g.unop f.unop (f ≫ g).unop rfl).hom.app n))
      (Category.id_comp _) (Category.id_comp _))
      (restrictCell h.unop.1 (restrict g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2)
        h.unop.2) (Category.id_comp _) (Category.id_comp _))
      (restrictCell g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2) rfl rfl)
      (restrictCell f.unop.1 n f.unop.2) rfl rfl =
    (restrictCell ((f ≫ g) ≫ h).unop.1 n ((f ≫ g) ≫ h).unop.2).cast
      (by simp [Category.assoc]) (by simp [Category.assoc]) := by
  have hR₁ := restrictFunctorCompIso'_hom_app_vcomp h.unop (f ≫ g).unop
    ((f ≫ g) ≫ h).unop rfl n
  have hR₂ := restrictFunctorCompIso'_hom_app_vcomp g.unop f.unop (f ≫ g).unop rfl n
  -- `vcomp_assoc_*`, `restrictMap_vcomp_restrictCell`, and `hR₂` cross the definitional
  -- equality between `(restrictFunctor _ _ ⋙ restrictFunctor _ _).obj _` and
  -- `restrict _ (restrict _ _ _) _`.
  erw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_globular_left _ _ (restrictCell f.unop.1 n f.unop.2),
    PseudoDoubleCategory.vcomp_assoc_globular_left _ _
      (restrictCell g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2),
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle,
    PseudoDoubleCategory.vcomp_assoc _ _ (restrictCell f.unop.1 n f.unop.2)
      rfl rfl rfl rfl rfl rfl (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left]
  have hR₁' := congrArg (Cell.cast (f' := (h.unop.1 ≫ g.unop.1) ≫ f.unop.1)
    (g' := (h.unop.2 ≫ g.unop.2) ≫ f.unop.2) ·
    (by simp [Category.assoc]) (by simp [Category.assoc])) hR₁
  rw [PseudoDoubleCategory.cast_vcomp] at hR₁'
  have hR₁'' :
      vcomp ((restrictFunctorCompIso' h.unop (f ≫ g).unop ((f ≫ g) ≫ h).unop rfl).hom.app n)
        (vcomp (restrictCell h.unop.1 (restrict (f ≫ g).unop.1 n (f ≫ g).unop.2) h.unop.2)
          (restrictCell (f ≫ g).unop.1 n (f ≫ g).unop.2)
          (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
        (Category.id_comp _) (Category.id_comp _) =
      (restrictCell ((f ≫ g) ≫ h).unop.1 n ((f ≫ g) ≫ h).unop.2).cast
        (by simp [Category.assoc]) (by simp [Category.assoc]) :=
    (congrArg (fun x => vcomp ((restrictFunctorCompIso' h.unop (f ≫ g).unop
        ((f ≫ g) ≫ h).unop rfl).hom.app n) x (Category.id_comp _) (Category.id_comp _))
      (PseudoDoubleCategory.cast_vcomp
        (restrictCell h.unop.1 (restrict (f ≫ g).unop.1 n (f ≫ g).unop.2) h.unop.2)
        (restrictCell (f ≫ g).unop.1 n (f ≫ g).unop.2) rfl rfl
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm).symm).trans
      ((PseudoDoubleCategory.vcomp_cast_right _ _
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
        (Category.id_comp _) (Category.id_comp _)).trans hR₁')
  -- `hR₂` equates `restrictCell _ (restrict _ _ _) _` across `restrictFunctor` /
  -- `Functor.comp_obj`.
  erw [hR₂]
  dsimp only [restrictFunctor, Functor.comp_obj] at hR₁'' ⊢
  exact hR₁''

private theorem restrictPseudofunctor_assoc_rhs {R S T U : (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) (hfgh' : f ≫ g ≫ h = (f ≫ g) ≫ h)
    (n : LooseHom R.unop.1 R.unop.2) :
    vcomp (vcomp (vcomp (vcomp ((restrictFunctorCompIso' (g ≫ h).unop f.unop
        ((f ≫ g) ≫ h).unop (by rw [← hfgh']; rfl)).hom.app n)
      ((restrictFunctorCompIso' h.unop g.unop (g ≫ h).unop rfl).hom.app
        ((restrictFunctor f.unop.1 f.unop.2).obj n))
      (Category.id_comp _) (Category.id_comp _))
      (restrictCell h.unop.1 (restrict g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2)
        h.unop.2) (Category.id_comp _) (Category.id_comp _))
      (restrictCell g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2) rfl rfl)
      (restrictCell f.unop.1 n f.unop.2) rfl rfl =
    (restrictCell ((f ≫ g) ≫ h).unop.1 n ((f ≫ g) ≫ h).unop.2).cast
      (by simp [Category.assoc]) (by simp [Category.assoc]) := by
  have hL₁ := restrictFunctorCompIso'_hom_app_vcomp (g ≫ h).unop f.unop
    ((f ≫ g) ≫ h).unop (by rw [← hfgh']; rfl) n
  have hL₂ := restrictFunctorCompIso'_hom_app_vcomp h.unop g.unop (g ≫ h).unop rfl
    (restrict f.unop.1 n f.unop.2)
  have hL₁' := congrArg (Cell.cast (f' := (h.unop.1 ≫ g.unop.1) ≫ f.unop.1)
    (g' := (h.unop.2 ≫ g.unop.2) ≫ f.unop.2) ·
    (by simp [Category.assoc]) (by simp [Category.assoc])) hL₁
  rw [PseudoDoubleCategory.cast_vcomp] at hL₁'
  -- Reassociate and cancel via `hL₂`, crossing the `restrictFunctor` / `Functor.comp_obj` defeq.
  erw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_globular_left _ _ (restrictCell f.unop.1 n f.unop.2), hL₂]
  dsimp only [restrictFunctor]
  exact hL₁'

private theorem restrictPseudofunctor_leftUnitality {R S : (D × D)ᵒᵖ} (f : R ⟶ S)
    (hf : 𝟙 R ≫ f = f) (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' f.unop (𝟙 R).unop f.unop (congrArg Quiver.Hom.unop hf)).hom.app n ≫
      (restrictFunctor f.unop.1 f.unop.2).map ((restrictFunctorIdIso R.unop.1 R.unop.2).hom.app n) =
    𝟙 ((restrictFunctor f.unop.1 f.unop.2).obj n) := by
  rcases R with ⟨⟨a, b⟩⟩
  rcases S with ⟨⟨c, d⟩⟩
  have h : ∀ (x₁ : a ⟶ a) (x₂ : b ⟶ b) (hx₁ : x₁ = 𝟙 a) (hx₂ : x₂ = 𝟙 b)
      (hf' : f.unop ≫ ((x₁, x₂) : (a, b) ⟶ (a, b)) = f.unop),
      (restrictFunctorCompIso' f.unop ((x₁, x₂) : (a, b) ⟶ (a, b)) f.unop hf').hom.app n ≫
        eqToHom (by rw [hx₁, hx₂]; rfl) ≫
        (restrictFunctor f.unop.1 f.unop.2).map ((restrictFunctorIdIso a b).hom.app n) =
      𝟙 ((restrictFunctor f.unop.1 f.unop.2).obj n) := by
    rintro x₁ x₂ rfl rfl hf'
    rw [eqToHom_refl, Category.id_comp, restrictFunctor_map, restrictFunctorIdIso_hom_app]
    refine (LooseHom.comp_def _ _).trans (Eq.trans ?_ (LooseHom.id_def _).symm)
    apply IsCartesianCell.vcomp_ext (restrictCell f.unop.1 n f.unop.2)
      (Category.id_comp _) (Category.id_comp _)
    -- `id_vcomp`, `vcomp_assoc_right_globular_left`, and `restrictMap_vcomp_restrictCell` cross
    -- `LooseHom.id_def` and the `restrictFunctor` / `Functor.comp_obj` defeq.
    erw [PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_assoc_right_globular_left,
      restrictMap_vcomp_restrictCell]
    dsimp only [restrictFunctor, Functor.comp_obj]
    exact restrictFunctorCompIso'_hom_app_vcomp_eq f.unop ((𝟙 a, 𝟙 b) : (a, b) ⟶ (a, b))
      f.unop hf' n
  have h' := h (𝟙 (Opposite.op (a, b))).unop.1 (𝟙 (Opposite.op (a, b))).unop.2
    (by simp) (by simp) (congrArg Quiver.Hom.unop hf)
  rw [eqToHom_refl, Category.id_comp] at h'
  exact h'

private theorem restrictPseudofunctor_rightUnitality {R S : (D × D)ᵒᵖ} (f : R ⟶ S)
    (hf : f ≫ 𝟙 S = f) (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' (𝟙 S).unop f.unop f.unop (congrArg Quiver.Hom.unop hf)).hom.app n ≫
      (restrictFunctorIdIso S.unop.1 S.unop.2).hom.app ((restrictFunctor f.unop.1 f.unop.2).obj n) =
    𝟙 ((restrictFunctor f.unop.1 f.unop.2).obj n) := by
  rcases R with ⟨⟨a, b⟩⟩
  rcases S with ⟨⟨c, d⟩⟩
  have h : ∀ (x₁ : c ⟶ c) (x₂ : d ⟶ d) (hx₁ : x₁ = 𝟙 c) (hx₂ : x₂ = 𝟙 d)
      (hf' : ((x₁, x₂) : (c, d) ⟶ (c, d)) ≫ f.unop = f.unop),
      (restrictFunctorCompIso' ((x₁, x₂) : (c, d) ⟶ (c, d)) f.unop f.unop hf').hom.app n ≫
        eqToHom (by rw [hx₁, hx₂]; rfl) ≫
        (restrictFunctorIdIso c d).hom.app ((restrictFunctor f.unop.1 f.unop.2).obj n) =
      𝟙 ((restrictFunctor f.unop.1 f.unop.2).obj n) := by
    rintro x₁ x₂ rfl rfl hf'
    rw [eqToHom_refl]
    -- `Category.id_comp` reduces across the `(restrictFunctor _ _).obj _` / `Functor.comp_obj`
    -- defeq.
    erw [Category.id_comp]
    rw [restrictFunctorIdIso_hom_app]
    refine (LooseHom.comp_def _ _).trans (Eq.trans ?_ (LooseHom.id_def _).symm)
    apply IsCartesianCell.vcomp_ext (restrictCell f.unop.1 n f.unop.2)
      (Category.id_comp _) (Category.id_comp _)
    -- `id_vcomp` and `vcomp_assoc_right_globular_left` cross `LooseHom.id_def` and
    -- `Functor.comp_obj`.
    erw [PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_assoc_right_globular_left]
    dsimp only [restrictFunctor, Functor.comp_obj]
    exact restrictFunctorCompIso'_hom_app_vcomp_eq ((𝟙 c, 𝟙 d) : (c, d) ⟶ (c, d))
      f.unop f.unop hf' n
  exact (congrArg (_ ≫ ·)
    (by rw [eqToHom_refl]; exact (Category.id_comp _).symm)).trans
    (h (𝟙 (Opposite.op (c, d))).unop.1 (𝟙 (Opposite.op (c, d))).unop.2
      (by simp) (by simp) (congrArg Quiver.Hom.unop hf))

variable (D) in
/-- Restriction along tight arrows defines a `Cat`-valued pseudofunctor
`LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w}` sending `(a, b)` to `LooseHom a b` and `(f, g)` to
`restrictFunctor f g`. -/
-- Exposed so `(restrictPseudofunctor D).obj R` and `(restrictPseudofunctor D).map f` reduce
-- definitionally to `LooseHom` and `restrictFunctor`, as needed to state the componentwise
-- `mapId`/`mapComp` equations below.
@[expose]
noncomputable def restrictPseudofunctor :
    LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun R => Cat.of (LooseHom R.unop.1 R.unop.2))
    (fun f => restrictFunctor f.unop.1 f.unop.2)
    (fun R => restrictFunctorIdIso R.unop.1 R.unop.2)
    (fun f g fg h => restrictFunctorCompIso' g.unop f.unop fg.unop (by rw [← h]; rfl))
    (fun {R S T U} f g h fg gh fgh hfg hgh hfgh hfgh' n => by
      subst hfg hgh hfgh
      rw [restrictFunctor_map]
      refine (LooseHom.comp_def _ _).trans (Eq.trans ?_ (LooseHom.comp_def _ _).symm)
      apply IsCartesianCell.vcomp_ext
        (restrictCell h.unop.1 (restrict g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2)
          h.unop.2) (Category.id_comp _) (Category.id_comp _)
      apply IsCartesianCell.vcomp_ext
        (restrictCell g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2) rfl rfl
      apply IsCartesianCell.vcomp_ext (restrictCell f.unop.1 n f.unop.2) rfl rfl
      exact (restrictPseudofunctor_assoc_lhs f g h n).trans
        (restrictPseudofunctor_assoc_rhs f g h hfgh' n).symm)
    (fun {R S} f hf n => by exact restrictPseudofunctor_leftUnitality f hf n)
    (fun {R S} f hf n => by exact restrictPseudofunctor_rightUnitality f hf n)

@[simp]
theorem restrictPseudofunctor_obj (R : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctor D).obj R = Cat.of (LooseHom R.as.unop.1 R.as.unop.2) := (rfl)

@[simp]
theorem restrictPseudofunctor_map {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) :
    ((restrictPseudofunctor D).map f).toFunctor =
      restrictFunctor f.as.unop.1 f.as.unop.2 := (rfl)

@[simp]
theorem restrictPseudofunctor_mapId_hom_toNatTrans_app (R : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor D).mapId R).hom.toNatTrans.app n =
      (restrictFunctorIdIso R.as.unop.1 R.as.unop.2).hom.app n := (rfl)

@[simp]
theorem restrictPseudofunctor_mapId_inv_toNatTrans_app (R : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor D).mapId R).inv.toNatTrans.app n =
      (restrictFunctorIdIso R.as.unop.1 R.as.unop.2).inv.app n := (rfl)

@[simp]
theorem restrictPseudofunctor_mapComp_hom_toNatTrans_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor D).mapComp f g).hom.toNatTrans.app n =
      (restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2).hom.app n := by
  -- `restrictPseudofunctor` is defined via `LocallyDiscrete.mkCatPseudofunctor`, whose `.obj`
  -- reduces to `LooseHom` only at default transparency.
  erw [LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app,
    restrictFunctorCompIso'_eq]

@[simp]
theorem restrictPseudofunctor_mapComp_inv_toNatTrans_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor D).mapComp f g).inv.toNatTrans.app n =
      (restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2).inv.app n := by
  -- `restrictPseudofunctor` is defined via `LocallyDiscrete.mkCatPseudofunctor`, whose `.obj`
  -- reduces to `LooseHom` only at default transparency.
  erw [LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app,
    restrictFunctorCompIso'_eq]

/-- Given commutative squares `s : h ≫ p = f ≫ u` and `t : k ≫ q = g ≫ v`, the canonical
natural isomorphism `(p, q)^* ⋙ (h, k)^* ≅ (u, v)^* ⋙ (f, g)^*`. -/
noncomputable def restrictCommSqIso {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) :
    restrictFunctor p q ⋙ restrictFunctor h k ≅
      restrictFunctor u v ⋙ restrictFunctor f g :=
  Cat.Hom.toNatIso ((restrictPseudofunctor D).isoMapOfCommSq
    ((⟨by
      apply Quiver.Hom.unop_inj
      ext <;> dsimp <;> [exact s.w; exact t.w]⟩ :
      CommSq (CategoryTheory.Prod.mkHom p q).op (CategoryTheory.Prod.mkHom u v).op
        (CategoryTheory.Prod.mkHom h k).op (CategoryTheory.Prod.mkHom f g).op).toLoc))

private theorem eqToHom_vcomp_restrictCell {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (hf : f = f') (hg : g = g') (n : LooseHom c d) :
    vcomp (eqToHom (by rw [hf, hg] :
        (restrictFunctor f g).obj n = (restrictFunctor f' g').obj n))
      (restrictCell f' n g') (Category.id_comp f') (Category.id_comp g') =
      (restrictCell f n g).cast hf hg := by
  subst hf hg
  simp only [eqToHom_refl, LooseHom.id_def, PseudoDoubleCategoryStruct.Cell.cast_rfl]
  -- `cellId` lives in `Globular` / `LooseHom`, and `PseudoDoubleCategory.id_vcomp` matches after
  -- reducing the `restrictFunctor` / `Loose` object alias.
  erw [PseudoDoubleCategory.id_vcomp]

/-- On components, `(restrictCommSqIso s t).hom` factors as the inverse composition comparison
along `(h, p)` and `(k, q)`, an `eqToHom` along `s.w` and `t.w`, and the forward composition
comparison along `(f, u)` and `(g, v)`. -/
theorem restrictCommSqIso_hom_app {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (n : LooseHom c d) :
    (restrictCommSqIso s t).hom.app n =
      (restrictFunctorCompIso h p k q).inv.app n ≫
        eqToHom (by rw [s.w, t.w]) ≫
        (restrictFunctorCompIso f u g v).hom.app n := by
  dsimp only [restrictCommSqIso]
  -- `(restrictPseudofunctor D).map _` and `.obj _` reduce definitionally to `restrictFunctor`
  -- and `LooseHom`, so `erw` matches `Pseudofunctor.isoMapOfCommSq_hom_toNatTrans_app` and
  -- `mapComp`.
  rw [Cat.Hom.toNatIso_hom]
  erw [Pseudofunctor.isoMapOfCommSq_hom_toNatTrans_app,
    restrictPseudofunctor_mapComp_inv_toNatTrans_app,
    restrictPseudofunctor_mapComp_hom_toNatTrans_app]
  rfl

/-- On components, `(restrictCommSqIso s t).inv` factors as the inverse composition comparison
along `(f, u)` and `(g, v)`, an `eqToHom` along `s.w.symm` and `t.w.symm`, and the forward
composition comparison along `(h, p)` and `(k, q)`. -/
theorem restrictCommSqIso_inv_app {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (n : LooseHom c d) :
    (restrictCommSqIso s t).inv.app n =
      (restrictFunctorCompIso f u g v).inv.app n ≫
        eqToHom (by rw [s.w, t.w]) ≫
        (restrictFunctorCompIso h p k q).hom.app n := by
  dsimp only [restrictCommSqIso]
  -- `(restrictPseudofunctor D).map _` and `.obj _` reduce definitionally to `restrictFunctor`
  -- and `LooseHom`, so `erw` matches `Pseudofunctor.isoMapOfCommSq_inv_toNatTrans_app` and
  -- `mapComp`.
  rw [Cat.Hom.toNatIso_inv]
  erw [Pseudofunctor.isoMapOfCommSq_inv_toNatTrans_app,
    restrictPseudofunctor_mapComp_inv_toNatTrans_app,
    restrictPseudofunctor_mapComp_hom_toNatTrans_app]
  rfl

/-- Pasting `(restrictCommSqIso s t).hom` on top of the two-step restriction cells along
`(f, g)` and `(u, v)` recovers the two-step restriction cells along `(h, k)` and `(p, q)`. -/
theorem restrictCommSqIso_hom_app_vcomp {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (n : LooseHom c d) :
    vcomp ((restrictCommSqIso s t).hom.app n)
        (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) =
      (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl).cast s.w t.w := by
  rw [restrictCommSqIso_hom_app, LooseHom.comp_def, LooseHom.comp_def]
  -- `vcomp_assoc_right_globular_left` and `restrictCompIso_hom_vcomp` cross the
  -- `restrictFunctor` / `Functor.comp_obj` defeq on `n`.
  erw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    restrictFunctorCompIso_hom_app, GlobularIso.toIso_hom, restrictCompIso_hom_vcomp f u n g v,
    eqToHom_vcomp_restrictCell s.w t.w n,
    PseudoDoubleCategory.vcomp_cast_right]
  rw [restrictFunctorCompIso_inv_app, GlobularIso.toIso_inv]
  exact (PseudoDoubleCategory.cast_vcomp _ _ _ _ s.w t.w).symm.trans
    (congrArg (Cell.cast · s.w t.w) (restrictCompIso_inv_vcomp h p n k q))

/-- Pasting `(restrictCommSqIso s t).inv` on top of the two-step restriction cells along
`(h, k)` and `(p, q)` recovers the two-step restriction cells along `(f, g)` and `(u, v)`. -/
theorem restrictCommSqIso_inv_app_vcomp {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (n : LooseHom c d) :
    vcomp ((restrictCommSqIso s t).inv.app n)
        (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) =
      (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) rfl rfl).cast
        s.w.symm t.w.symm := by
  have heq : (restrictCommSqIso s t).inv.app n =
      (restrictCommSqIso (⟨s.w.symm⟩ : CommSq f h u p)
        (⟨t.w.symm⟩ : CommSq g k v q)).hom.app n :=
    (restrictCommSqIso_inv_app s t n).trans
      (restrictCommSqIso_hom_app (⟨s.w.symm⟩ : CommSq f h u p)
        (⟨t.w.symm⟩ : CommSq g k v q) n).symm
  rw [heq]
  exact restrictCommSqIso_hom_app_vcomp (⟨s.w.symm⟩ : CommSq f h u p)
    (⟨t.w.symm⟩ : CommSq g k v q) n

end RestrictionPseudofunctor

section ExtensionPseudofunctor

/-- Natural isomorphism identifying extension along a composite `(f ≫ h, g ≫ k)` with the
composite of the extension functors. -/
noncomputable def extendFunctorCompIso {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') :
    extendFunctor (f ≫ h) (g ≫ k) ≅ extendFunctor f g ⋙ extendFunctor h k :=
  NatIso.ofComponents (fun m => (extendCompIso f h m g k).toIso)
    (fun {m m'} α => by
      simp only [extendFunctor_map, Functor.comp_map, GlobularIso.toIso_hom]
      exact (LooseHom.comp_def _ _).trans ((Globular.comp_def _ _).symm.trans
        ((extendCompIso_naturality f h g k α).trans
          ((Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm))))

@[simp]
theorem extendFunctorCompIso_hom_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') (m : LooseHom a b) :
    (extendFunctorCompIso f h g k).hom.app m = (extendCompIso f h m g k).toIso.hom :=
  NatIso.ofComponents_hom_app _ _ m

@[simp]
theorem extendFunctorCompIso_inv_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (g : b ⟶ d) (k : d ⟶ e') (m : LooseHom a b) :
    (extendFunctorCompIso f h g k).inv.app m = (extendCompIso f h m g k).toIso.inv :=
  NatIso.ofComponents_inv_app _ _ m

/-- Flexible natural isomorphism identifying extension along a composite morphism in `D × D`. -/
noncomputable def extendFunctorCompIso' {R S T : D × D}
    (f : R ⟶ S) (h : S ⟶ T) (fh : R ⟶ T) (eq : f ≫ h = fh) :
    extendFunctor fh.1 fh.2 ≅ extendFunctor f.1 f.2 ⋙ extendFunctor h.1 h.2 :=
  eqToIso (by rw [← eq]; rfl) ≪≫ extendFunctorCompIso f.1 h.1 f.2 h.2

theorem extendFunctorCompIso'_eq {R S T : D × D} (f : R ⟶ S) (h : S ⟶ T) :
    extendFunctorCompIso' f h (f ≫ h) rfl = extendFunctorCompIso f.1 h.1 f.2 h.2 := by
  simp only [extendFunctorCompIso', eqToIso_refl, Iso.refl_trans]

/-- Pasting the two-step extension cells on top of the component of `extendFunctorCompIso'`
recovers the composite extension cell. -/
theorem extendCell_vcomp_extendFunctorCompIso'_hom_app {R S T : D × D}
    (f : R ⟶ S) (h : S ⟶ T) (fh : R ⟶ T) (eq : f ≫ h = fh) (m : LooseHom R.1 R.2) :
    vcomp (extendCell fh.1 m fh.2) ((extendFunctorCompIso' f h fh eq).hom.app m)
        (by rw [← eq, Category.comp_id]; rfl) (by rw [← eq, Category.comp_id]; rfl) =
      vcomp (extendCell f.1 m f.2) (extendCell h.1 (extend f.1 m f.2) h.2) rfl rfl := by
  subst eq
  rw [extendFunctorCompIso'_eq, extendFunctorCompIso_hom_app, GlobularIso.toIso_hom]
  exact extendCell_vcomp_extendCompIso_hom f.1 h.1 m f.2 h.2

private theorem extendCell_vcomp_extendFunctorCompIso'_hom_app_assoc {R S T : D × D}
    (f : R ⟶ S) (h : S ⟶ T) (fh : R ⟶ T) (eq : f ≫ h = fh) (m : LooseHom R.1 R.2)
    {e₁ e₂ : D} {n : LooseHom e₁ e₂} {l' : T.1 ⟶ e₁} {r' : T.2 ⟶ e₂}
    (γ : Cell ((extendFunctor f.1 f.2 ⋙ extendFunctor h.1 h.2).obj m) n l' r')
    {l₂₃ : T.1 ⟶ e₁} {r₂₃ : T.2 ⟶ e₂} (hl : 𝟙 T.1 ≫ l' = l₂₃) (hr : 𝟙 T.2 ≫ r' = r₂₃)
    {l₁₂₃ : R.1 ⟶ e₁} {r₁₂₃ : R.2 ⟶ e₂} (hl' : fh.1 ≫ l₂₃ = l₁₂₃) (hr' : fh.2 ≫ r₂₃ = r₁₂₃) :
    vcomp (extendCell fh.1 m fh.2)
        (vcomp ((extendFunctorCompIso' f h fh eq).hom.app m) γ hl hr) hl' hr' =
      vcomp (vcomp (extendCell f.1 m f.2) (extendCell h.1 (extend f.1 m f.2) h.2) rfl rfl) γ
        (by subst eq; exact (congrArg ((f ≫ h).1 ≫ ·)
          (hl.symm.trans (Category.id_comp _))).symm.trans hl')
        (by subst eq; exact (congrArg ((f ≫ h).2 ≫ ·)
          (hr.symm.trans (Category.id_comp _))).symm.trans hr') := by
  subst eq
  rw [← PseudoDoubleCategory.vcomp_assoc (extendCell (f ≫ h).1 m (f ≫ h).2)
    ((extendFunctorCompIso' f h (f ≫ h) rfl).hom.app m) γ
    (Category.comp_id _) (Category.comp_id _) hl hr
    (by exact (congrArg ((f ≫ h).1 ≫ ·) (hl.symm.trans (Category.id_comp _))).symm.trans hl')
    (by exact (congrArg ((f ≫ h).2 ≫ ·) (hr.symm.trans (Category.id_comp _))).symm.trans hr')
    hl' hr']
  congr 1
  exact extendCell_vcomp_extendFunctorCompIso'_hom_app f h (f ≫ h) rfl m

private theorem extendPseudofunctor_assoc {R S T U : D × D}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) (fg : R ⟶ T) (gh : S ⟶ U) (fgh : R ⟶ U)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' fg h fgh hfgh).hom.app m ≫
        (extendFunctor h.1 h.2).map ((extendFunctorCompIso' f g fg hfg).hom.app m) =
      (extendFunctorCompIso' f gh fgh hfgh').hom.app m ≫
        (extendFunctorCompIso' g h gh hgh).hom.app ((extendFunctor f.1 f.2).obj m) := by
  subst hfg hgh hfgh
  rw [extendFunctor_map]
  refine (LooseHom.comp_def _ _).trans (Eq.trans ?_ (LooseHom.comp_def _ _).symm)
  apply IsOpcartesianCell.vcomp_ext (extendCell ((f ≫ g) ≫ h).1 m ((f ≫ g) ≫ h).2)
    (Category.comp_id _) (Category.comp_id _)
  -- Reassociate and absorb `extendFunctorCompIso'` on both sides, crossing the
  -- `(extendFunctor _ _ ⋙ extendFunctor _ _).obj _` / `extend` definitional equality.
  erw [extendCell_vcomp_extendFunctorCompIso'_hom_app_assoc (f ≫ g) h ((f ≫ g) ≫ h) rfl m _
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)]
  erw [extendCell_vcomp_extendFunctorCompIso'_hom_app_assoc f (g ≫ h) ((f ≫ g) ≫ h) hfgh' m _
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)]
  erw [PseudoDoubleCategory.vcomp_assoc_right_globular_right, extendCell_vcomp_extendMap,
    PseudoDoubleCategory.vcomp_assoc_globular_middle]
  have hL₂ := extendCell_vcomp_extendFunctorCompIso'_hom_app f g (f ≫ g) rfl m
  have hR₂ := extendCell_vcomp_extendFunctorCompIso'_hom_app g h (g ≫ h) rfl (extend f.1 m f.2)
  -- `hL₂` and `hR₂` cancel the remaining two-step `extendFunctorCompIso'` components across
  -- `extendFunctor` / `Functor.comp_obj`.
  erw [hL₂]
  symm
  erw [PseudoDoubleCategory.vcomp_assoc_right_globular_right, hR₂]
  exact (PseudoDoubleCategory.vcomp_assoc (extendCell f.1 m f.2)
    (extendCell g.1 (extend f.1 m f.2) g.2)
    (extendCell h.1 (extend g.1 (extend f.1 m f.2) g.2) h.2)
    rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simp)).symm

private theorem extendPseudofunctor_leftUnitality {R S : D × D} (f : R ⟶ S) (hf : 𝟙 R ≫ f = f)
    (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' (𝟙 R) f f hf).hom.app m ≫
        (extendFunctor f.1 f.2).map ((extendFunctorIdIso R.1 R.2).symm.hom.app m) =
      𝟙 ((extendFunctor f.1 f.2).obj m) := by
  have hid : vcomp (extendCell (𝟙 R.1) m (𝟙 R.2)) ((extendFunctorIdIso R.1 R.2).inv.app m)
      (Category.comp_id _) (Category.comp_id _) = cellId m := by
    rw [← extendFunctorIdIso_hom_app]
    exact (LooseHom.comp_def _ _).symm.trans
      (((extendFunctorIdIso R.1 R.2).hom_inv_id_app m).trans (LooseHom.id_def _))
  rw [extendFunctor_map, Iso.symm_hom]
  refine (LooseHom.comp_def _ _).trans (Eq.trans ?_ (LooseHom.id_def _).symm)
  apply IsOpcartesianCell.vcomp_ext (extendCell f.1 m f.2)
    (Category.comp_id _) (Category.comp_id _)
  -- `LooseHom.id_def` and `extendCell_vcomp_extendFunctorCompIso'_hom_app_assoc` cross the
  -- `extendFunctor` / `Functor.comp_obj` defeq.
  erw [PseudoDoubleCategory.vcomp_id]
  erw [extendCell_vcomp_extendFunctorCompIso'_hom_app_assoc (𝟙 R) f f hf m _
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)]
  erw [PseudoDoubleCategory.vcomp_assoc_right_globular_right, extendCell_vcomp_extendMap,
    PseudoDoubleCategory.vcomp_assoc_globular_left, hid, PseudoDoubleCategory.id_vcomp]
  rfl

private theorem extendPseudofunctor_rightUnitality {R S : D × D} (f : R ⟶ S) (hf : f ≫ 𝟙 S = f)
    (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' f (𝟙 S) f hf).hom.app m ≫
        (extendFunctorIdIso S.1 S.2).symm.hom.app ((extendFunctor f.1 f.2).obj m) =
      𝟙 ((extendFunctor f.1 f.2).obj m) := by
  have hid : vcomp ((extendFunctorIdIso S.1 S.2).hom.app (extend f.1 m f.2))
      ((extendFunctorIdIso S.1 S.2).inv.app (extend f.1 m f.2))
      (Category.comp_id _) (Category.comp_id _) = cellId (extend f.1 m f.2) :=
    (LooseHom.comp_def _ _).symm.trans
      (((extendFunctorIdIso S.1 S.2).hom_inv_id_app (extend f.1 m f.2)).trans (LooseHom.id_def _))
  rw [Iso.symm_hom]
  refine (LooseHom.comp_def _ _).trans (Eq.trans ?_ (LooseHom.id_def _).symm)
  apply IsOpcartesianCell.vcomp_ext (extendCell f.1 m f.2)
    (Category.comp_id _) (Category.comp_id _)
  -- `LooseHom.id_def` and `extendCell_vcomp_extendFunctorCompIso'_hom_app_assoc` cross the
  -- `extendFunctor` / `Functor.comp_obj` defeq.
  erw [PseudoDoubleCategory.vcomp_id]
  erw [extendCell_vcomp_extendFunctorCompIso'_hom_app_assoc f (𝟙 S) f hf m _
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)]
  erw [PseudoDoubleCategory.vcomp_assoc_right_globular_right,
    ← extendFunctorIdIso_hom_app, hid, PseudoDoubleCategory.vcomp_id]

variable (D) in
/-- Extension along tight arrows defines a `Cat`-valued pseudofunctor
`LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w}` sending `(a, b)` to `LooseHom a b` and `(f, g)` to
`extendFunctor f g`. -/
-- Exposed so `(extendPseudofunctor D).obj R` and `(extendPseudofunctor D).map f` reduce
-- definitionally to `LooseHom` and `extendFunctor`, as needed to state the componentwise
-- `mapId`/`mapComp` equations below.
@[expose]
noncomputable def extendPseudofunctor :
    LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun R => Cat.of (LooseHom R.1 R.2))
    (fun f => extendFunctor f.1 f.2)
    (fun R => (extendFunctorIdIso R.1 R.2).symm)
    extendFunctorCompIso'
    (fun _ _ _ _ _ _ _ _ _ _ m => by exact extendPseudofunctor_assoc _ _ _ _ _ _ _ _ _ _ m)
    (fun _ _ m => by exact extendPseudofunctor_leftUnitality _ _ m)
    (fun _ _ m => by exact extendPseudofunctor_rightUnitality _ _ m)

@[simp]
theorem extendPseudofunctor_obj (R : LocallyDiscrete (D × D)) :
    (extendPseudofunctor D).obj R = Cat.of (LooseHom R.as.1 R.as.2) := (rfl)

@[simp]
theorem extendPseudofunctor_map {R S : LocallyDiscrete (D × D)} (f : R ⟶ S) :
    ((extendPseudofunctor D).map f).toFunctor = extendFunctor f.as.1 f.as.2 := (rfl)

@[simp]
theorem extendPseudofunctor_mapId_hom_toNatTrans_app (R : LocallyDiscrete (D × D))
    (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor D).mapId R).hom.toNatTrans.app m =
      (extendFunctorIdIso R.as.1 R.as.2).inv.app m := (rfl)

@[simp]
theorem extendPseudofunctor_mapId_inv_toNatTrans_app (R : LocallyDiscrete (D × D))
    (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor D).mapId R).inv.toNatTrans.app m =
      (extendFunctorIdIso R.as.1 R.as.2).hom.app m := (rfl)

@[simp]
theorem extendPseudofunctor_mapComp_hom_toNatTrans_app {R S T : LocallyDiscrete (D × D)}
    (f : R ⟶ S) (g : S ⟶ T) (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor D).mapComp f g).hom.toNatTrans.app m =
      (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2).hom.app m := by
  dsimp only [extendPseudofunctor]
  rw [LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app,
    extendFunctorCompIso'_eq]

@[simp]
theorem extendPseudofunctor_mapComp_inv_toNatTrans_app {R S T : LocallyDiscrete (D × D)}
    (f : R ⟶ S) (g : S ⟶ T) (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor D).mapComp f g).inv.toNatTrans.app m =
      (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2).inv.app m := by
  dsimp only [extendPseudofunctor]
  rw [LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app,
    extendFunctorCompIso'_eq]

/-- Given commutative squares `s : h ≫ p = f ≫ u` and `t : k ≫ q = g ≫ v`, the canonical
natural isomorphism `(h, k)_! ⋙ (p, q)_! ≅ (f, g)_! ⋙ (u, v)_!`. -/
noncomputable def extendCommSqIso {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) :
    extendFunctor h k ⋙ extendFunctor p q ≅
      extendFunctor f g ⋙ extendFunctor u v :=
  Cat.Hom.toNatIso ((extendPseudofunctor D).isoMapOfCommSq
    ((⟨by ext <;> dsimp <;> [exact s.w; exact t.w]⟩ :
      CommSq (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
        (CategoryTheory.Prod.mkHom p q) (CategoryTheory.Prod.mkHom u v)).toLoc))

private theorem extendCell_vcomp_eqToHom {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (hf : f = f') (hg : g = g') (m : LooseHom a b) :
    vcomp (extendCell f m g)
      (eqToHom (by rw [hf, hg] : (extendFunctor f g).obj m = (extendFunctor f' g').obj m))
      (Category.comp_id f) (Category.comp_id g) =
      (extendCell f' m g').cast hf.symm hg.symm := by
  subst hf hg
  simp only [eqToHom_refl, LooseHom.id_def, PseudoDoubleCategoryStruct.Cell.cast_rfl]
  -- `cellId` lives in `Globular` / `LooseHom`, and `PseudoDoubleCategory.vcomp_id` matches after
  -- reducing the `extendFunctor` / `Loose` object alias.
  erw [PseudoDoubleCategory.vcomp_id]

/-- On components, `(extendCommSqIso s t).hom` factors as the inverse composition comparison
along `(h, p)` and `(k, q)`, an `eqToHom` along `s.w` and `t.w`, and the forward composition
comparison along `(f, u)` and `(g, v)`. -/
theorem extendCommSqIso_hom_app {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a' b') :
    (extendCommSqIso s t).hom.app m =
      (extendFunctorCompIso h p k q).inv.app m ≫
        eqToHom (by rw [s.w, t.w]) ≫
        (extendFunctorCompIso f u g v).hom.app m := by
  dsimp only [extendCommSqIso]
  -- `(extendPseudofunctor D).map _` and `.obj _` reduce definitionally to `extendFunctor`
  -- and `LooseHom`, so `erw` matches `Pseudofunctor.isoMapOfCommSq_hom_toNatTrans_app` and
  -- `mapComp`.
  rw [Cat.Hom.toNatIso_hom]
  erw [Pseudofunctor.isoMapOfCommSq_hom_toNatTrans_app,
    extendPseudofunctor_mapComp_inv_toNatTrans_app,
    extendPseudofunctor_mapComp_hom_toNatTrans_app]
  rfl

/-- On components, `(extendCommSqIso s t).inv` factors as the inverse composition comparison
along `(f, u)` and `(g, v)`, an `eqToHom` along `s.w.symm` and `t.w.symm`, and the forward
composition comparison along `(h, p)` and `(k, q)`. -/
theorem extendCommSqIso_inv_app {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a' b') :
    (extendCommSqIso s t).inv.app m =
      (extendFunctorCompIso f u g v).inv.app m ≫
        eqToHom (by rw [s.w, t.w]) ≫
        (extendFunctorCompIso h p k q).hom.app m := by
  dsimp only [extendCommSqIso]
  -- `(extendPseudofunctor D).map _` and `.obj _` reduce definitionally to `extendFunctor`
  -- and `LooseHom`, so `erw` matches `Pseudofunctor.isoMapOfCommSq_inv_toNatTrans_app` and
  -- `mapComp`.
  rw [Cat.Hom.toNatIso_inv]
  erw [Pseudofunctor.isoMapOfCommSq_inv_toNatTrans_app,
    extendPseudofunctor_mapComp_inv_toNatTrans_app,
    extendPseudofunctor_mapComp_hom_toNatTrans_app]
  rfl

/-- Pasting the two-step extension cells along `(h, k)` and `(p, q)` on top of
`(extendCommSqIso s t).hom` recovers the two-step extension cells along `(f, g)` and `(u, v)`. -/
theorem extendCell_vcomp_extendCommSqIso_hom_app {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a' b') :
    vcomp (vcomp (extendCell h m k) (extendCell p (extend h m k) q) rfl rfl)
        ((extendCommSqIso s t).hom.app m) (Category.comp_id _) (Category.comp_id _) =
      (vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl).cast
        s.w.symm t.w.symm := by
  rw [extendCommSqIso_hom_app, LooseHom.comp_def, LooseHom.comp_def]
  -- `vcomp_assoc` and `extendCell_vcomp_extendCompIso_inv` cross the `extendFunctor` /
  -- `Functor.comp_obj` defeq without unfolding `extendFunctorCompIso`.
  erw [← PseudoDoubleCategory.vcomp_assoc
      (vcomp (extendCell h m k) (extendCell p (extend h m k) q) rfl rfl)
      ((extendFunctorCompIso h p k q).inv.app m) _
      (f₁₂ := h ≫ p) (g₁₂ := k ≫ q)
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := Category.comp_id _) (hg' := Category.comp_id _),
    extendFunctorCompIso_inv_app, GlobularIso.toIso_inv, extendCell_vcomp_extendCompIso_inv,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell (h ≫ p) m (k ≫ q))
      _ ((extendFunctorCompIso f u g v).hom.app m)
      (f₁₂ := h ≫ p) (g₁₂ := k ≫ q)
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := Category.comp_id _) (hg' := Category.comp_id _),
    extendCell_vcomp_eqToHom s.w t.w m, PseudoDoubleCategory.vcomp_cast_left,
    extendFunctorCompIso_hom_app, GlobularIso.toIso_hom]
  exact (PseudoDoubleCategory.cast_vcomp _ _ _ _ s.w.symm t.w.symm).symm.trans
    (congrArg (Cell.cast · s.w.symm t.w.symm) (extendCell_vcomp_extendCompIso_hom f u m g v))

/-- Pasting the two-step extension cells along `(f, g)` and `(u, v)` on top of
`(extendCommSqIso s t).inv` recovers the two-step extension cells along `(h, k)` and `(p, q)`. -/
theorem extendCell_vcomp_extendCommSqIso_inv_app {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a' b') :
    vcomp (vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl)
        ((extendCommSqIso s t).inv.app m) (Category.comp_id _) (Category.comp_id _) =
      (vcomp (extendCell h m k) (extendCell p (extend h m k) q) rfl rfl).cast s.w t.w := by
  have hi : ((extendCommSqIso s t).hom.app m) ≫ ((extendCommSqIso s t).inv.app m) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
  have hc := congrArg
    (vcomp · ((extendCommSqIso s t).inv.app m) (Category.comp_id _) (Category.comp_id _))
    (extendCell_vcomp_extendCommSqIso_hom_app s t m)
  dsimp only [extendFunctor, Functor.comp_obj] at hc hi
  -- `vcomp_vcomp_globular` / `LooseHom.comp_def` / `LooseHom.id_def` match `Globular` / `Loose`
  -- cells across the `extend` alias on `erw`.
  erw [vcomp_vcomp_globular, ← LooseHom.comp_def, hi, LooseHom.id_def,
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.vcomp_cast_left] at hc
  apply (Cell.cast_inj s.w.symm t.w.symm).mp
  refine (PseudoDoubleCategory.cast_vcomp
      (vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl)
      ((extendCommSqIso s t).inv.app m) (Category.comp_id _) (Category.comp_id _)
      s.w.symm t.w.symm).trans ?_
  exact hc.symm.trans ((Cell.cast_cast _ _ _ _ _).trans (Cell.cast_rfl _)).symm

end ExtensionPseudofunctor

section FiberPseudofunctor

open LooseArrow Functor
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

private theorem srcTgtCleavage_pullback_map' {a b c d : D} (f : (a, b) ⟶ (c, d))
    {n n' : LooseHom c d} (α : n ⟶ n') :
    (srcTgtCleavage.pullback f).map ((looseHomToFiber c d).map α) =
      (looseHomToFiber a b).map (restrictMap f.1 f.2 α) := by
  rcases f with ⟨f₁, f₂⟩
  exact srcTgtCleavage_pullback_map f₁ f₂ α

private theorem srcTgtCocleavage_pushforward_map' {a b c d : D} (f : (a, b) ⟶ (c, d))
    {m m' : LooseHom a b} (α : m ⟶ m') :
    (srcTgtCocleavage.pushforward f).map ((looseHomToFiber a b).map α) =
      (looseHomToFiber c d).map (extendMap f.1 f.2 α) := by
  rcases f with ⟨f₁, f₂⟩
  exact srcTgtCocleavage_pushforward_map f₁ f₂ α

private theorem srcTgtCleavage_pullbackId_app (a b : D) (n : LooseHom a b) :
    (srcTgtCleavage.pullbackId (a, b)).app ((looseHomToFiber a b).obj n) =
      (looseHomToFiber a b).mapIso ((restrictFunctorIdIso a b).app n) := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  rw [Iso.app_hom, Functor.Cleavage.fiberInclusion_map_pullbackId_hom_app]
  -- `(restrictFunctorIdIso a b).app n` is definitionally `toGlobularIso.toIso`, and
  -- `looseHomToFiber` sends `hom` to the same underlying `Globular` cell.
  erw [Functor.mapIso_hom, Iso.app_hom, looseHomToFiber_map, restrictFunctorIdIso_hom_app]
  rfl

private theorem srcTgtCocleavage_pushforwardId_app (a b : D) (m : LooseHom a b) :
    (srcTgtCocleavage.pushforwardId (a, b)).app ((looseHomToFiber a b).obj m) =
      (looseHomToFiber a b).mapIso ((extendFunctorIdIso a b).app m).symm := by
  have hinv :
      ((srcTgtCocleavage.pushforwardId (a, b)).app ((looseHomToFiber a b).obj m)).symm =
        ((looseHomToFiber a b).mapIso ((extendFunctorIdIso a b).app m).symm).symm := by
    apply Iso.ext
    apply Functor.Fiber.hom_ext
    rw [Iso.symm_hom, Iso.app_inv, Functor.Cocleavage.fiberInclusion_map_pushforwardId_inv_app]
    -- `(extendFunctorIdIso a b).app m` is definitionally `toGlobularIso.toIso`, matching
    -- `looseHomToFiber_map` on the inverse cell.
    erw [Iso.symm_hom, Functor.mapIso_inv, Iso.symm_inv, Iso.app_hom, looseHomToFiber_map,
      extendFunctorIdIso_hom_app]
    rfl
  exact congrArg Iso.symm hinv

omit [IsEquipment D] in
private theorem isEquivalence_uliftDown_looseHomToFiber (a b : D) :
    (ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
      looseHomToFiber a b).IsEquivalence := by
  rw [← fiberEquivLooseHom_inverse]
  exact (ULiftHom.equiv.symm.trans
    (ULift.equivalence.symm.trans (fiberEquivLooseHom a b).symm)).isEquivalence_functor

variable (D) in
/-- Universe-lifted restriction pseudofunctor landing in the same `Cat` universe as the fiber
pseudofunctors of `PseudoDoubleCategory.srcTgt D`. -/
-- Exposed so `(restrictPseudofunctorLift D).obj R` and `.map f` reduce definitionally to
-- `ULiftHom (ULift (LooseHom ...))`, as needed to state the comparison functor components below.
@[expose]
noncomputable def restrictPseudofunctorLift :
    LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{max v x, max u w} :=
  (restrictPseudofunctor D).comp Cat.uliftPseudofunctor.{v, u, x, w}.toPseudofunctor

@[simp]
theorem restrictPseudofunctorLift_obj (R : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorLift D).obj R =
      Cat.of (ULiftHom.{v} (ULift.{u} (LooseHom R.as.unop.1 R.as.unop.2))) := (rfl)

@[simp]
theorem restrictPseudofunctorLift_map_toFunctor {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) :
    ((restrictPseudofunctorLift D).map f).toFunctor =
      ULiftHom.down ⋙ ULift.downFunctor ⋙
        restrictFunctor f.as.unop.1 f.as.unop.2 ⋙ ULift.upFunctor ⋙ ULiftHom.up := (rfl)

variable (D) in
/-- Strong transformation identifying `restrictPseudofunctorLift D` with the pullback
pseudofunctor of the canonical restriction cleavage `srcTgtCleavage`. -/
noncomputable def restrictPseudofunctorToSrcTgtCleavage :
    restrictPseudofunctorLift D ⟶
      (srcTgtCleavage (D := D)).pseudofunctor :=
  Pseudofunctor.StrongTrans.mkOfEq
    (fun R =>
      (ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
        looseHomToFiber R.as.unop.1 R.as.unop.2).toCatHom)
    (fun {R S} _ _ => by
      rcases R with ⟨⟨⟨c, d⟩⟩⟩
      rcases S with ⟨⟨⟨a, b⟩⟩⟩
      rfl)
    (fun {R S} f {X Y} _ => by
      rcases R with ⟨⟨⟨c, d⟩⟩⟩
      rcases S with ⟨⟨⟨a, b⟩⟩⟩
      apply Functor.Fiber.hom_ext
      -- `restrictPseudofunctorLift` maps morphisms via `restrictMap` only at default transparency.
      erw [eqToHom_refl, Category.comp_id, Category.id_comp]
      exact congrArg Fiber.fiberInclusion.map
        (srcTgtCleavage_pullback_map' f.as.unop _).symm)
    (fun R X => by
      rcases R with ⟨⟨⟨a, b⟩⟩⟩
      dsimp only
      let n : LooseHom a b :=
        ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
      -- `restrictPseudofunctorLift` and `srcTgtCleavage.pseudofunctor` unfold to `LooseHom`
      -- and `Fiber` components at default transparency.
      erw [eqToHom_refl, Category.id_comp, Functor.Cleavage.pseudofunctor_mapId,
        Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, ← Iso.app_hom,
        srcTgtCleavage_pullbackId_app a b n,
        Cat.comp_uliftPseudofunctor_mapId_hom_toNatTrans_app,
        restrictPseudofunctor_mapId_hom_toNatTrans_app]
      rfl)
    (fun {R S T} f g X => by
      rcases R with ⟨⟨⟨e, f₀⟩⟩⟩
      rcases S with ⟨⟨⟨c, d⟩⟩⟩
      rcases T with ⟨⟨⟨a, b⟩⟩⟩
      dsimp only
      let n : LooseHom e f₀ :=
        ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
      -- `restrictPseudofunctorLift` and `srcTgtCleavage.pseudofunctor` unfold to `LooseHom`
      -- and `Fiber` components at default transparency.
      erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Functor.map_id,
        Category.id_comp, Category.comp_id, Category.comp_id,
        Functor.Cleavage.pseudofunctor_mapComp, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, ← Iso.app_hom,
        srcTgtCleavage_pullbackComp_app g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2,
        Cat.comp_uliftPseudofunctor_mapComp_hom_toNatTrans_app,
        restrictPseudofunctor_mapComp_hom_toNatTrans_app]
      rfl)

/-- On components, `restrictPseudofunctorToSrcTgtCleavage` forgets the universe lifts and embeds
`LooseHom` into the fiber of `srcTgt D`. -/
@[simp]
theorem restrictPseudofunctorToSrcTgtCleavage_app_toFunctor (R : LocallyDiscrete (D × D)ᵒᵖ) :
    ((restrictPseudofunctorToSrcTgtCleavage D).app R).toFunctor =
      ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
        looseHomToFiber R.as.unop.1 R.as.unop.2 := (rfl)

/-- On objects, the forward naturality component of `restrictPseudofunctorToSrcTgtCleavage` is an
`eqToHom`. -/
@[simp]
theorem restrictPseudofunctorToSrcTgtCleavage_naturality_hom_toNatTrans_app
    {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S)
    (X : (restrictPseudofunctorLift D).obj R) :
    ((restrictPseudofunctorToSrcTgtCleavage D).naturality f).hom.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, restrictPseudofunctorToSrcTgtCleavage_app_toFunctor]
        rcases R with ⟨⟨⟨c, d⟩⟩⟩
        rcases S with ⟨⟨⟨a, b⟩⟩⟩
        rfl) := (rfl)

/-- On objects, the inverse naturality component of `restrictPseudofunctorToSrcTgtCleavage` is an
`eqToHom`. -/
@[simp]
theorem restrictPseudofunctorToSrcTgtCleavage_naturality_inv_toNatTrans_app
    {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S)
    (X : (restrictPseudofunctorLift D).obj R) :
    ((restrictPseudofunctorToSrcTgtCleavage D).naturality f).inv.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, restrictPseudofunctorToSrcTgtCleavage_app_toFunctor]
        rcases R with ⟨⟨⟨c, d⟩⟩⟩
        rcases S with ⟨⟨⟨a, b⟩⟩⟩
        rfl) := (rfl)

instance isEquivalence_restrictPseudofunctorToSrcTgtCleavage_app
    (R : LocallyDiscrete (D × D)ᵒᵖ) :
    ((restrictPseudofunctorToSrcTgtCleavage D).app R).toFunctor.IsEquivalence := by
  rw [restrictPseudofunctorToSrcTgtCleavage_app_toFunctor]
  exact isEquivalence_uliftDown_looseHomToFiber R.as.unop.1 R.as.unop.2

variable (D) in
/-- Equivalence between the universe-lifted restriction pseudofunctor and the pullback
pseudofunctor of `srcTgtCleavage`. -/
noncomputable def restrictPseudofunctorEquivSrcTgtCleavage :
    Bicategory.Equivalence (restrictPseudofunctorLift D)
      (srcTgtCleavage (D := D)).pseudofunctor :=
  (restrictPseudofunctorToSrcTgtCleavage D).equivalenceOfIsEquivalence

variable (D) in
/-- Equivalence between the universe-lifted restriction pseudofunctor and the pullback
pseudofunctor of any cleavage `L` of `PseudoDoubleCategory.srcTgt D`. -/
noncomputable def restrictPseudofunctorEquivCleavage
    (L : (PseudoDoubleCategory.srcTgt D).Cleavage) :
    Bicategory.Equivalence (restrictPseudofunctorLift D) L.pseudofunctor :=
  (restrictPseudofunctorEquivSrcTgtCleavage D).trans (srcTgtCleavage.pseudofunctorEquivalence L)

variable (D) in
/-- Universe-lifted extension pseudofunctor landing in the same `Cat` universe as the fiber
pseudofunctors of `PseudoDoubleCategory.srcTgt D`. -/
-- Exposed so `(extendPseudofunctorLift D).obj R` and `.map f` reduce definitionally to
-- `ULiftHom (ULift (LooseHom ...))`, as needed to state the comparison functor components below.
@[expose]
noncomputable def extendPseudofunctorLift :
    LocallyDiscrete (D × D) ⥤ᵖ Cat.{max v x, max u w} :=
  (extendPseudofunctor D).comp Cat.uliftPseudofunctor.{v, u, x, w}.toPseudofunctor

@[simp]
theorem extendPseudofunctorLift_obj (R : LocallyDiscrete (D × D)) :
    (extendPseudofunctorLift D).obj R =
      Cat.of (ULiftHom.{v} (ULift.{u} (LooseHom R.as.1 R.as.2))) := (rfl)

@[simp]
theorem extendPseudofunctorLift_map_toFunctor {R S : LocallyDiscrete (D × D)} (f : R ⟶ S) :
    ((extendPseudofunctorLift D).map f).toFunctor =
      ULiftHom.down ⋙ ULift.downFunctor ⋙
        extendFunctor f.as.1 f.as.2 ⋙ ULift.upFunctor ⋙ ULiftHom.up := (rfl)

variable (D) in
/-- Strong transformation identifying `extendPseudofunctorLift D` with the pushforward
pseudofunctor of the canonical extension cocleavage `srcTgtCocleavage`. -/
noncomputable def extendPseudofunctorToSrcTgtCocleavage :
    extendPseudofunctorLift D ⟶
      (srcTgtCocleavage (D := D)).pseudofunctor :=
  Pseudofunctor.StrongTrans.mkOfEq
    (fun R =>
      (ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
        looseHomToFiber R.as.1 R.as.2).toCatHom)
    (fun {R S} _ _ => by
      rcases R with ⟨⟨a, b⟩⟩
      rcases S with ⟨⟨c, d⟩⟩
      rfl)
    (fun {R S} f {X Y} _ => by
      rcases R with ⟨⟨a, b⟩⟩
      rcases S with ⟨⟨c, d⟩⟩
      apply Functor.Fiber.hom_ext
      -- `extendPseudofunctorLift` maps morphisms via `extendMap` only at default transparency.
      erw [eqToHom_refl, Category.comp_id, Category.id_comp]
      exact congrArg Fiber.fiberInclusion.map
        (srcTgtCocleavage_pushforward_map' f.as _).symm)
    (fun R X => by
      rcases R with ⟨⟨a, b⟩⟩
      dsimp only
      let m : LooseHom a b :=
        ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
      -- `extendPseudofunctorLift` and `srcTgtCocleavage.pseudofunctor` unfold to `LooseHom`
      -- and `Fiber` components at default transparency.
      erw [eqToHom_refl, Category.id_comp, Functor.Cocleavage.pseudofunctor_mapId,
        Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, ← Iso.app_hom,
        srcTgtCocleavage_pushforwardId_app a b m,
        Cat.comp_uliftPseudofunctor_mapId_hom_toNatTrans_app,
        extendPseudofunctor_mapId_hom_toNatTrans_app]
      rfl)
    (fun {R S T} f g X => by
      rcases R with ⟨⟨a, b⟩⟩
      rcases S with ⟨⟨c, d⟩⟩
      rcases T with ⟨⟨e, f₀⟩⟩
      dsimp only
      let m : LooseHom a b :=
        ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
      -- `extendPseudofunctorLift` and `srcTgtCocleavage.pseudofunctor` unfold to `LooseHom`
      -- and `Fiber` components at default transparency.
      erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Functor.map_id,
        Category.id_comp, Category.comp_id, Category.comp_id,
        Functor.Cocleavage.pseudofunctor_mapComp, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, ← Iso.app_hom,
        srcTgtCocleavage_pushforwardComp_app f.as.1 g.as.1 m f.as.2 g.as.2,
        Cat.comp_uliftPseudofunctor_mapComp_hom_toNatTrans_app,
        extendPseudofunctor_mapComp_hom_toNatTrans_app]
      rfl)

/-- On components, `extendPseudofunctorToSrcTgtCocleavage` forgets the universe lifts and embeds
`LooseHom` into the fiber of `srcTgt D`. -/
@[simp]
theorem extendPseudofunctorToSrcTgtCocleavage_app_toFunctor (R : LocallyDiscrete (D × D)) :
    ((extendPseudofunctorToSrcTgtCocleavage D).app R).toFunctor =
      ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
        looseHomToFiber R.as.1 R.as.2 := (rfl)

/-- On objects, the forward naturality component of `extendPseudofunctorToSrcTgtCocleavage` is an
`eqToHom`. -/
@[simp]
theorem extendPseudofunctorToSrcTgtCocleavage_naturality_hom_toNatTrans_app
    {R S : LocallyDiscrete (D × D)} (f : R ⟶ S)
    (X : (extendPseudofunctorLift D).obj R) :
    ((extendPseudofunctorToSrcTgtCocleavage D).naturality f).hom.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, extendPseudofunctorToSrcTgtCocleavage_app_toFunctor]
        rcases R with ⟨⟨a, b⟩⟩
        rcases S with ⟨⟨c, d⟩⟩
        rfl) := (rfl)

/-- On objects, the inverse naturality component of `extendPseudofunctorToSrcTgtCocleavage` is an
`eqToHom`. -/
@[simp]
theorem extendPseudofunctorToSrcTgtCocleavage_naturality_inv_toNatTrans_app
    {R S : LocallyDiscrete (D × D)} (f : R ⟶ S)
    (X : (extendPseudofunctorLift D).obj R) :
    ((extendPseudofunctorToSrcTgtCocleavage D).naturality f).inv.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, extendPseudofunctorToSrcTgtCocleavage_app_toFunctor]
        rcases R with ⟨⟨a, b⟩⟩
        rcases S with ⟨⟨c, d⟩⟩
        rfl) := (rfl)

instance isEquivalence_extendPseudofunctorToSrcTgtCocleavage_app
    (R : LocallyDiscrete (D × D)) :
    ((extendPseudofunctorToSrcTgtCocleavage D).app R).toFunctor.IsEquivalence := by
  rw [extendPseudofunctorToSrcTgtCocleavage_app_toFunctor]
  exact isEquivalence_uliftDown_looseHomToFiber R.as.1 R.as.2

variable (D) in
/-- Equivalence between the universe-lifted extension pseudofunctor and the pushforward
pseudofunctor of `srcTgtCocleavage`. -/
noncomputable def extendPseudofunctorEquivSrcTgtCocleavage :
    Bicategory.Equivalence (extendPseudofunctorLift D)
      (srcTgtCocleavage (D := D)).pseudofunctor :=
  (extendPseudofunctorToSrcTgtCocleavage D).equivalenceOfIsEquivalence

variable (D) in
/-- Equivalence between the universe-lifted extension pseudofunctor and the pushforward
pseudofunctor of any cocleavage `K` of `PseudoDoubleCategory.srcTgt D`. -/
noncomputable def extendPseudofunctorEquivCocleavage
    (K : (PseudoDoubleCategory.srcTgt D).Cocleavage) :
    Bicategory.Equivalence (extendPseudofunctorLift D) K.pseudofunctor :=
  (extendPseudofunctorEquivSrcTgtCocleavage D).trans
    (srcTgtCocleavage.pseudofunctorEquivalence K)

end FiberPseudofunctor

end IsEquipment

end TauCeti
