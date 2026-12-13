/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Functor.ULift
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
import TauCeti.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.Category.Cat

/-!
# Restriction and extension pseudofunctors

We organize restriction and extension functors in an equipment `D` into pseudofunctors:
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

private theorem eqToHom_vcomp_restrictCell {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (hf : f = f') (hg : g = g') (n : LooseHom c d) :
    vcomp (eqToHom (C := LooseHom a b) (by rw [hf, hg] : restrict f n g = restrict f' n g'))
      (restrictCell f' n g') (Category.id_comp f') (Category.id_comp g') =
      (restrictCell f n g).cast hf hg := by
  subst hf hg
  simp only [eqToHom_refl, LooseHom.id_def, PseudoDoubleCategoryStruct.Cell.cast_rfl,
    PseudoDoubleCategory.id_vcomp]

private theorem restrictCompIso_hom_vcomp_eq {a' a c b' b d : D} (h : a' ⟶ a) (f : a ⟶ c)
    (n : Loose c d) (k : b' ⟶ b) (g : b ⟶ d) {l₁ l₂ : a' ⟶ c} {r₁ r₂ : b' ⟶ d}
    (hl₁ : h ≫ f = l₁) (hr₁ : k ≫ g = r₁) (hl₂ : 𝟙 a' ≫ l₁ = l₂) (hr₂ : 𝟙 b' ≫ r₁ = r₂) :
    vcomp (restrictCompIso h f n k g).hom
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hl₁ hr₁) hl₂ hr₂ =
      (restrictCell (h ≫ f) n (k ≫ g)).cast
        (hl₁.trans ((Category.id_comp _).symm.trans hl₂))
        (hr₁.trans ((Category.id_comp _).symm.trans hr₂)) := by
  subst hl₁ hr₁
  obtain rfl : l₂ = h ≫ f := hl₂.symm.trans (Category.id_comp _)
  obtain rfl : r₂ = k ≫ g := hr₂.symm.trans (Category.id_comp _)
  simpa only [PseudoDoubleCategoryStruct.Cell.cast_rfl] using
    restrictCompIso_hom_vcomp h f n k g

private theorem restrictCompIso_comp_id_hom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (n : LooseHom c d) :
    Globular.comp (restrictCompIso f (𝟙 c) n g (𝟙 d)).hom
        (restrictMap f g (restrictCell (𝟙 c) n (𝟙 d))) =
      eqToHom (C := LooseHom a b) (by rw [Category.comp_id, Category.comp_id] :
        restrict (f ≫ 𝟙 c) n (g ≫ 𝟙 d) = restrict f n g) := by
  rw [Globular.comp_def]
  apply IsCartesianCell.vcomp_ext (restrictCell f n g) (Category.id_comp f) (Category.id_comp g)
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left, restrictMap_vcomp_restrictCell,
    eqToHom_vcomp_restrictCell (Category.comp_id f) (Category.comp_id g) n,
    restrictCompIso_hom_vcomp_eq]

private theorem restrictCompIso_id_comp_hom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    (n : LooseHom c d) :
    Globular.comp (restrictCompIso (𝟙 a) f n (𝟙 b) g).hom
        (restrictCell (𝟙 a) (restrict f n g) (𝟙 b)) =
      eqToHom (C := LooseHom a b) (by rw [Category.id_comp, Category.id_comp] :
        restrict (𝟙 a ≫ f) n (𝟙 b ≫ g) = restrict f n g) := by
  rw [Globular.comp_def]
  apply IsCartesianCell.vcomp_ext (restrictCell f n g) (Category.id_comp f) (Category.id_comp g)
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    eqToHom_vcomp_restrictCell (Category.id_comp f) (Category.id_comp g) n,
    restrictCompIso_hom_vcomp_eq]

private theorem restrictCompIso_assoc_hom {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃)
    (f' : b₀ ⟶ b₁) (g' : b₁ ⟶ b₂) (h' : b₂ ⟶ b₃) (n : LooseHom a₃ b₃) :
    Globular.comp (restrictCompIso f (g ≫ h) n f' (g' ≫ h')).hom
        (restrictMap f f' (restrictCompIso g h n g' h').hom) =
      Globular.comp
        (eqToHom (C := LooseHom a₀ b₀) (by rw [Category.assoc, Category.assoc] :
          restrict (f ≫ g ≫ h) n (f' ≫ g' ≫ h') =
            restrict ((f ≫ g) ≫ h) n ((f' ≫ g') ≫ h')))
        (Globular.comp (restrictCompIso (f ≫ g) h n (f' ≫ g') h').hom
          (restrictCompIso f g (restrict h n h') f' g').hom) := by
  simp only [Globular.comp_def]
  apply IsCartesianCell.vcomp_ext (restrictCell f (restrict g (restrict h n h') g') f')
    (Category.id_comp _) (Category.id_comp _)
  apply IsCartesianCell.vcomp_ext (restrictCell g (restrict h n h') g') rfl rfl
  apply IsCartesianCell.vcomp_ext (restrictCell h n h') rfl rfl
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_globular_left _ _ (restrictCell h n h'),
    PseudoDoubleCategory.vcomp_assoc_globular_left _ _ (restrictCell g (restrict h n h') g'),
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc_right (f₂₃ := g ≫ h) (g₂₃ := g' ≫ h'),
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle,
    restrictCompIso_hom_vcomp_eq, PseudoDoubleCategory.vcomp_cast_right,
    restrictCompIso_hom_vcomp_eq]
  symm
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_globular_left _ _ (restrictCell h n h'),
    PseudoDoubleCategory.vcomp_assoc_right_globular_left
      (restrictCompIso (f ≫ g) h n (f' ≫ g') h').hom,
    restrictCompIso_hom_vcomp_eq,
    PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    restrictCompIso_hom_vcomp_eq,
    PseudoDoubleCategory.vcomp_cast_right,
    eqToHom_vcomp_restrictCell (Category.assoc f g h).symm (Category.assoc f' g' h').symm n]

private theorem restrictFunctorCompIso'_hom_app_eq {R S T : D × D}
    (h : T ⟶ S) (f : S ⟶ R) (hf : T ⟶ R) (eq : h ≫ f = hf) (n : LooseHom R.1 R.2) :
    (restrictFunctorCompIso' h f hf eq).hom.app n =
      eqToHom (C := LooseHom T.1 T.2) (by rw [← eq]; rfl :
        (restrictFunctor hf.1 hf.2).obj n =
          (restrictFunctor (h.1 ≫ f.1) (h.2 ≫ f.2)).obj n) ≫
        (restrictCompIso h.1 f.1 n h.2 f.2).hom := by
  subst eq
  rw [restrictFunctorCompIso'_eq, restrictFunctorCompIso_hom_app, GlobularIso.toIso_hom]
  exact (Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (eqToHom_refl (C := LooseHom T.1 T.2) _ rfl).symm)

private theorem restrictFunctorCompIso'_rfl_hom_app {R S T : D × D}
    (h : T ⟶ S) (f : S ⟶ R) (n : LooseHom R.1 R.2) :
    (restrictFunctorCompIso' h f (h ≫ f) rfl).hom.app n =
      (restrictCompIso h.1 f.1 n h.2 f.2).hom := by
  rw [restrictFunctorCompIso'_eq, restrictFunctorCompIso_hom_app, GlobularIso.toIso_hom]

private theorem restrictPseudofunctor_assoc {R S T U : (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) (fg : R ⟶ T) (gh : S ⟶ U) (fgh : R ⟶ U)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' gh.unop f.unop fgh.unop
        (by rw [← hfgh']; rfl)).hom.app n ≫
      (restrictFunctorCompIso' h.unop g.unop gh.unop
        (by rw [← hgh]; rfl)).hom.app ((restrictFunctor f.unop.1 f.unop.2).obj n) =
    (restrictFunctorCompIso' h.unop fg.unop fgh.unop
        (by rw [← hfgh]; rfl)).hom.app n ≫
      (restrictFunctor h.unop.1 h.unop.2).map
        ((restrictFunctorCompIso' g.unop f.unop fg.unop
          (by rw [← hfg]; rfl)).hom.app n) := by
  subst hfg hgh hfgh
  have h1 := restrictFunctorCompIso'_hom_app_eq (g ≫ h).unop f.unop ((f ≫ g) ≫ h).unop
    (congrArg Quiver.Hom.unop hfgh') n
  have h2 := restrictFunctorCompIso'_rfl_hom_app h.unop g.unop (restrict f.unop.1 n f.unop.2)
  have h3 := restrictFunctorCompIso'_rfl_hom_app h.unop (f ≫ g).unop n
  have h4 := restrictFunctorCompIso'_rfl_hom_app g.unop f.unop n
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine ((LooseHom.comp_def _ _).trans
    ((Globular.comp_def _ _).symm.trans
      (congrArg (Globular.comp _)
        ((LooseHom.comp_def _ _).trans (Globular.comp_def _ _).symm)))).trans ?_
  refine (restrictCompIso_assoc_hom h.unop.1 g.unop.1 f.unop.1
    h.unop.2 g.unop.2 f.unop.2 n).symm.trans ?_
  refine ((Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm).trans ?_
  exact Eq.symm (congrArg₂ (· ≫ ·) h3
    ((restrictFunctor_map h.unop.1 h.unop.2 _).trans (congrArg _ h4)))

private theorem restrictPseudofunctor_leftUnitality {R S : (D × D)ᵒᵖ} (f : R ⟶ S)
    (hf : 𝟙 R ≫ f = f) (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' f.unop (𝟙 R).unop f.unop (congrArg Quiver.Hom.unop hf)).hom.app n ≫
      (restrictFunctor f.unop.1 f.unop.2).map ((restrictFunctorIdIso R.unop.1 R.unop.2).hom.app n) =
    𝟙 ((restrictFunctor f.unop.1 f.unop.2).obj n) := by
  have h1 := restrictFunctorCompIso'_hom_app_eq f.unop (𝟙 R).unop f.unop
    (congrArg Quiver.Hom.unop hf) n
  have h2 :
      (restrictFunctor f.unop.1 f.unop.2).map ((restrictFunctorIdIso R.unop.1 R.unop.2).hom.app n) =
        restrictMap f.unop.1 f.unop.2 (restrictCell (𝟙 R.unop.1) n (𝟙 R.unop.2)) := by
    rw [restrictFunctor_map, restrictFunctorIdIso_hom_app]
    rfl
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((LooseHom.comp_def _ _).trans
    ((Globular.comp_def _ _).symm.trans
      (restrictCompIso_comp_id_hom f.unop.1 f.unop.2 n)))).trans ?_
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)

private theorem restrictPseudofunctor_rightUnitality {R S : (D × D)ᵒᵖ} (f : R ⟶ S)
    (hf : f ≫ 𝟙 S = f) (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' (𝟙 S).unop f.unop f.unop (congrArg Quiver.Hom.unop hf)).hom.app n ≫
      (restrictFunctorIdIso S.unop.1 S.unop.2).hom.app ((restrictFunctor f.unop.1 f.unop.2).obj n) =
    𝟙 ((restrictFunctor f.unop.1 f.unop.2).obj n) := by
  have h1 := restrictFunctorCompIso'_hom_app_eq (𝟙 S).unop f.unop f.unop
    (congrArg Quiver.Hom.unop hf) n
  have h2 :
      (restrictFunctorIdIso S.unop.1 S.unop.2).hom.app ((restrictFunctor f.unop.1 f.unop.2).obj n) =
        restrictCell (𝟙 S.unop.1) (restrict f.unop.1 n f.unop.2) (𝟙 S.unop.2) :=
    restrictFunctorIdIso_hom_app S.unop.1 S.unop.2 (restrict f.unop.1 n f.unop.2)
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((LooseHom.comp_def _ _).trans
    ((Globular.comp_def _ _).symm.trans
      (restrictCompIso_id_comp_hom f.unop.1 f.unop.2 n)))).trans ?_
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)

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
      exact (restrictPseudofunctor_assoc f g h fg gh fgh hfg hgh hfgh hfgh' n).symm)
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
  dsimp only [restrictPseudofunctor]
  rw [LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app]
  exact congrArg (fun α => NatTrans.app α.hom n) (restrictFunctorCompIso'_eq g.as.unop f.as.unop)

@[simp]
theorem restrictPseudofunctor_mapComp_inv_toNatTrans_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor D).mapComp f g).inv.toNatTrans.app n =
      (restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2).inv.app n := by
  dsimp only [restrictPseudofunctor]
  rw [LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app]
  exact congrArg (fun α => NatTrans.app α.inv n) (restrictFunctorCompIso'_eq g.as.unop f.as.unop)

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

/-- On components, `(restrictCommSqIso s t).hom` factors as the inverse composition comparison
along `(h, p)` and `(k, q)`, an `eqToHom` along `s.w` and `t.w`, and the forward composition
comparison along `(f, u)` and `(g, v)`. -/
theorem restrictCommSqIso_hom_app {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (n : LooseHom c d) :
    (restrictCommSqIso s t).hom.app n =
      (restrictFunctorCompIso h p k q).inv.app n ≫
        eqToHom (by rw [s.w, t.w]) ≫ (restrictFunctorCompIso f u g v).hom.app n := by
  dsimp only [restrictCommSqIso]
  -- `(restrictPseudofunctor D).map`/`.obj` reduce definitionally to `restrictFunctor`/`LooseHom`,
  -- so `erw` matches `Pseudofunctor.isoMapOfCommSq_hom_toNatTrans_app` and `mapComp`.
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
        eqToHom (by rw [s.w, t.w]) ≫ (restrictFunctorCompIso h p k q).hom.app n := by
  dsimp only [restrictCommSqIso]
  -- `(restrictPseudofunctor D).map`/`.obj` reduce definitionally to `restrictFunctor`/`LooseHom`,
  -- so `erw` matches `Pseudofunctor.isoMapOfCommSq_inv_toNatTrans_app` and `mapComp`.
  rw [Cat.Hom.toNatIso_inv]
  erw [Pseudofunctor.isoMapOfCommSq_inv_toNatTrans_app,
    restrictPseudofunctor_mapComp_inv_toNatTrans_app,
    restrictPseudofunctor_mapComp_hom_toNatTrans_app]
  rfl

private theorem restrictCompIso_inv_vcomp_eqToHom_vcomp_hom_vcomp {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (n : LooseHom c d) :
    vcomp (Globular.comp (restrictCompIso h p n k q).inv
        (Globular.comp (eqToHom (C := LooseHom a' b') (by rw [s.w, t.w] :
            restrict (h ≫ p) n (k ≫ q) = restrict (f ≫ u) n (g ≫ v)))
          (restrictCompIso f u n g v).hom))
        (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) =
      (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl).cast s.w t.w := by
  simp only [Globular.comp_def]
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    restrictCompIso_hom_vcomp f u n g v,
    eqToHom_vcomp_restrictCell s.w t.w n,
    PseudoDoubleCategory.vcomp_cast_right]
  exact (PseudoDoubleCategory.cast_vcomp _ _ _ _ s.w t.w).symm.trans
    (congrArg (Cell.cast · s.w t.w) (restrictCompIso_inv_vcomp h p n k q))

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
  have hhom :
      (restrictCommSqIso s t).hom.app n =
      Globular.comp (restrictCompIso h p n k q).inv
        (Globular.comp (eqToHom (C := LooseHom a' b') (by rw [s.w, t.w] :
            restrict (h ≫ p) n (k ≫ q) = restrict (f ≫ u) n (g ≫ v)))
          (restrictCompIso f u n g v).hom) := by
    rw [restrictCommSqIso_hom_app, restrictFunctorCompIso_inv_app, restrictFunctorCompIso_hom_app,
      GlobularIso.toIso_inv, GlobularIso.toIso_hom]
    exact (LooseHom.comp_def _ _).trans
      ((Globular.comp_def _ _).symm.trans
        (congrArg (Globular.comp (restrictCompIso h p n k q).inv)
          ((LooseHom.comp_def _ _).trans (Globular.comp_def _ _).symm)))
  exact (congrArg (vcomp · _ (Category.id_comp _) (Category.id_comp _)) hhom).trans
    (restrictCompIso_inv_vcomp_eqToHom_vcomp_hom_vcomp s t n)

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

private theorem extendCell_vcomp_eqToHom {a b c d : D} {f f' : a ⟶ c} {g g' : b ⟶ d}
    (hf : f = f') (hg : g = g') (m : LooseHom a b) :
    vcomp (extendCell f m g)
      (eqToHom (C := LooseHom c d) (by rw [hf, hg] : extend f m g = extend f' m g'))
      (Category.comp_id f) (Category.comp_id g) =
      (extendCell f' m g').cast hf.symm hg.symm := by
  subst hf hg
  simp only [eqToHom_refl, LooseHom.id_def, PseudoDoubleCategoryStruct.Cell.cast_rfl,
    PseudoDoubleCategory.vcomp_id]

private theorem extendCell_vcomp_extendCompIso_hom_eq {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (m : Loose a b) (g : b ⟶ d) (k : d ⟶ e')
    {l₁ : a ⟶ e} {r₁ : b ⟶ e'} (hl₁ : (f ≫ h) ≫ 𝟙 e = l₁) (hr₁ : (g ≫ k) ≫ 𝟙 e' = r₁) :
    vcomp (extendCell (f ≫ h) m (g ≫ k)) (extendCompIso f h m g k).hom hl₁ hr₁ =
      (vcomp (extendCell f m g) (extendCell h (extend f m g) k) rfl rfl).cast
        ((Category.comp_id _).symm.trans hl₁) ((Category.comp_id _).symm.trans hr₁) := by
  obtain rfl : l₁ = f ≫ h := hl₁.symm.trans (Category.comp_id _)
  obtain rfl : r₁ = g ≫ k := hr₁.symm.trans (Category.comp_id _)
  simpa only [PseudoDoubleCategoryStruct.Cell.cast_rfl] using
    extendCell_vcomp_extendCompIso_hom f h m g k

private theorem extendCompIso_id_comp_hom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (m : LooseHom a b) :
    Globular.comp (extendCompIso (𝟙 a) f m (𝟙 b) g).hom
        (extendMap f g (IsOpcartesianCell.desc (extendCell (𝟙 a) m (𝟙 b)) (cellId m)
          (Category.id_comp _) (Category.id_comp _))) =
      eqToHom (C := LooseHom c d) (by rw [Category.id_comp, Category.id_comp] :
        extend (𝟙 a ≫ f) m (𝟙 b ≫ g) = extend f m g) := by
  have hid := IsOpcartesianCell.vcomp_desc (extendCell (𝟙 a) m (𝟙 b)) (cellId m)
    (Category.id_comp _) (Category.id_comp _)
  rw [Globular.comp_def]
  apply IsOpcartesianCell.vcomp_ext (extendCell (𝟙 a ≫ f) m (𝟙 b ≫ g))
    (Category.comp_id _) (Category.comp_id _)
  rw [extendCell_vcomp_eqToHom (Category.id_comp f) (Category.id_comp g) m]
  symm
  rw [PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := 𝟙 a ≫ f) (g₁₂ := 𝟙 b ≫ g),
    extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_right, extendCell_vcomp_extendMap,
    PseudoDoubleCategory.vcomp_assoc_globular_left, hid,
    ← PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp f) (Category.id_comp g)
      (Category.id_comp f).symm (Category.id_comp g).symm,
    PseudoDoubleCategory.id_vcomp]

private theorem extendCompIso_comp_id_hom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (m : LooseHom a b) :
    Globular.comp (extendCompIso f (𝟙 c) m g (𝟙 d)).hom
        (IsOpcartesianCell.desc (extendCell (𝟙 c) (extend f m g) (𝟙 d))
          (cellId (extend f m g)) (Category.id_comp _) (Category.id_comp _)) =
      eqToHom (C := LooseHom c d) (by rw [Category.comp_id, Category.comp_id] :
        extend (f ≫ 𝟙 c) m (g ≫ 𝟙 d) = extend f m g) := by
  have hid := IsOpcartesianCell.vcomp_desc (extendCell (𝟙 c) (extend f m g) (𝟙 d))
    (cellId (extend f m g)) (Category.id_comp _) (Category.id_comp _)
  rw [Globular.comp_def]
  apply IsOpcartesianCell.vcomp_ext (extendCell (f ≫ 𝟙 c) m (g ≫ 𝟙 d))
    (Category.comp_id _) (Category.comp_id _)
  rw [extendCell_vcomp_eqToHom (Category.comp_id f) (Category.comp_id g) m]
  symm
  rw [PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := f ≫ 𝟙 c) (g₁₂ := g ≫ 𝟙 d),
    extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_right, hid,
    ← PseudoDoubleCategory.cast_vcomp _ _ (Category.comp_id f) (Category.comp_id g)
      (Category.comp_id f).symm (Category.comp_id g).symm,
    PseudoDoubleCategory.vcomp_id]

private theorem extendCompIso_assoc_hom {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃)
    (f' : b₀ ⟶ b₁) (g' : b₁ ⟶ b₂) (h' : b₂ ⟶ b₃) (m : LooseHom a₀ b₀) :
    Globular.comp (extendCompIso (f ≫ g) h m (f' ≫ g') h').hom
        (extendMap h h' (extendCompIso f g m f' g').hom) =
      Globular.comp
        (eqToHom (C := LooseHom a₃ b₃) (by rw [Category.assoc, Category.assoc] :
          extend ((f ≫ g) ≫ h) m ((f' ≫ g') ≫ h') =
            extend (f ≫ g ≫ h) m (f' ≫ g' ≫ h')))
        (Globular.comp (extendCompIso f (g ≫ h) m f' (g' ≫ h')).hom
          (extendCompIso g h (extend f m f') g' h').hom) := by
  simp only [Globular.comp_def]
  apply IsOpcartesianCell.vcomp_ext (extendCell ((f ≫ g) ≫ h) m ((f' ≫ g') ≫ h'))
    (Category.comp_id _) (Category.comp_id _)
  rw [PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := (f ≫ g) ≫ h) (g₁₂ := (f' ≫ g') ≫ h'),
    extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_right,
    extendCell_vcomp_extendMap, PseudoDoubleCategory.vcomp_assoc_globular_middle,
    extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_left]
  symm
  rw [PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := (f ≫ g) ≫ h) (g₁₂ := (f' ≫ g') ≫ h'),
    extendCell_vcomp_eqToHom (Category.assoc f g h) (Category.assoc f' g' h') m,
    PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := f ≫ g ≫ h) (g₁₂ := f' ≫ g' ≫ h'),
    extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_right,
    extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := f ≫ g) (g₁₂ := f' ≫ g')]

private theorem extendFunctorCompIso'_hom_app_eq {R S T : D × D}
    (f : R ⟶ S) (h : S ⟶ T) (fh : R ⟶ T) (eq : f ≫ h = fh) (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' f h fh eq).hom.app m =
      eqToHom (C := LooseHom T.1 T.2) (by rw [← eq]; rfl :
        (extendFunctor fh.1 fh.2).obj m =
          (extendFunctor (f.1 ≫ h.1) (f.2 ≫ h.2)).obj m) ≫
        (extendCompIso f.1 h.1 m f.2 h.2).hom := by
  subst eq
  rw [extendFunctorCompIso'_eq, extendFunctorCompIso_hom_app, GlobularIso.toIso_hom]
  exact (Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (eqToHom_refl (C := LooseHom T.1 T.2) _ rfl).symm)

private theorem extendFunctorCompIso'_rfl_hom_app {R S T : D × D}
    (f : R ⟶ S) (h : S ⟶ T) (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' f h (f ≫ h) rfl).hom.app m =
      (extendCompIso f.1 h.1 m f.2 h.2).hom := by
  rw [extendFunctorCompIso'_eq, extendFunctorCompIso_hom_app, GlobularIso.toIso_hom]

private theorem extendPseudofunctor_assoc {R S T U : D × D}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) (fg : R ⟶ T) (gh : S ⟶ U) (fgh : R ⟶ U)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' fg h fgh hfgh).hom.app m ≫
        (extendFunctor h.1 h.2).map ((extendFunctorCompIso' f g fg hfg).hom.app m) =
      (extendFunctorCompIso' f gh fgh hfgh').hom.app m ≫
        (extendFunctorCompIso' g h gh hgh).hom.app ((extendFunctor f.1 f.2).obj m) := by
  subst hfg hgh hfgh
  have h1 := extendFunctorCompIso'_rfl_hom_app (f ≫ g) h m
  have h2 := extendFunctorCompIso'_rfl_hom_app f g m
  have h3 := extendFunctorCompIso'_hom_app_eq f (g ≫ h) ((f ≫ g) ≫ h) hfgh' m
  have h4 := extendFunctorCompIso'_rfl_hom_app g h (extend f.1 m f.2)
  refine (congrArg₂ (· ≫ ·) h1 ((extendFunctor_map h.1 h.2 _).trans (congrArg _ h2))).trans ?_
  refine ((LooseHom.comp_def _ _).trans (Globular.comp_def _ _).symm).trans ?_
  refine (extendCompIso_assoc_hom f.1 g.1 h.1 f.2 g.2 h.2 m).trans ?_
  refine (congrArg (Globular.comp _)
    ((Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm)).trans ?_
  refine ((Globular.comp_def _ _).trans (LooseHom.comp_def _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact Eq.symm (congrArg₂ (· ≫ ·) h3 h4)

private theorem extendPseudofunctor_leftUnitality {R S : D × D} (f : R ⟶ S) (hf : 𝟙 R ≫ f = f)
    (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' (𝟙 R) f f hf).hom.app m ≫
        (extendFunctor f.1 f.2).map ((extendFunctorIdIso R.1 R.2).symm.hom.app m) =
      𝟙 ((extendFunctor f.1 f.2).obj m) := by
  have h1 := extendFunctorCompIso'_hom_app_eq (𝟙 R) f f hf m
  have h2 :
      (extendFunctor f.1 f.2).map ((extendFunctorIdIso R.1 R.2).symm.hom.app m) =
        extendMap f.1 f.2 ((extendFunctorIdIso R.1 R.2).inv.app m) := by
    rw [extendFunctor_map, Iso.symm_hom]
  rw [extendFunctorIdIso_inv_app] at h2
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((LooseHom.comp_def _ _).trans
    ((Globular.comp_def _ _).symm.trans
      (extendCompIso_id_comp_hom f.1 f.2 m)))).trans ?_
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)

private theorem extendPseudofunctor_rightUnitality {R S : D × D} (f : R ⟶ S) (hf : f ≫ 𝟙 S = f)
    (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' f (𝟙 S) f hf).hom.app m ≫
        (extendFunctorIdIso S.1 S.2).symm.hom.app ((extendFunctor f.1 f.2).obj m) =
      𝟙 ((extendFunctor f.1 f.2).obj m) := by
  have h1 := extendFunctorCompIso'_hom_app_eq f (𝟙 S) f hf m
  have h2 :
      (extendFunctorIdIso S.1 S.2).symm.hom.app ((extendFunctor f.1 f.2).obj m) =
        (extendFunctorIdIso S.1 S.2).inv.app (extend f.1 m f.2) :=
    (congrArg (fun α => NatTrans.app α _) (Iso.symm_hom _))
  rw [extendFunctorIdIso_inv_app] at h2
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((LooseHom.comp_def _ _).trans
    ((Globular.comp_def _ _).symm.trans
      (extendCompIso_comp_id_hom f.1 f.2 m)))).trans ?_
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)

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
  rw [LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app, extendFunctorCompIso'_eq]

@[simp]
theorem extendPseudofunctor_mapComp_inv_toNatTrans_app {R S T : LocallyDiscrete (D × D)}
    (f : R ⟶ S) (g : S ⟶ T) (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor D).mapComp f g).inv.toNatTrans.app m =
      (extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2).inv.app m := by
  dsimp only [extendPseudofunctor]
  rw [LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app, extendFunctorCompIso'_eq]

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

/-- On components, `(extendCommSqIso s t).hom` factors as the inverse composition comparison
along `(h, p)` and `(k, q)`, an `eqToHom` along `s.w` and `t.w`, and the forward composition
comparison along `(f, u)` and `(g, v)`. -/
theorem extendCommSqIso_hom_app {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a' b') :
    (extendCommSqIso s t).hom.app m =
      (extendFunctorCompIso h p k q).inv.app m ≫
        eqToHom (by rw [s.w, t.w]) ≫ (extendFunctorCompIso f u g v).hom.app m := by
  dsimp only [extendCommSqIso]
  -- `(extendPseudofunctor D).map`/`.obj` reduce definitionally to `extendFunctor`/`LooseHom`,
  -- so `erw` matches `Pseudofunctor.isoMapOfCommSq_hom_toNatTrans_app` and `mapComp`.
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
        eqToHom (by rw [s.w, t.w]) ≫ (extendFunctorCompIso h p k q).hom.app m := by
  dsimp only [extendCommSqIso]
  -- `(extendPseudofunctor D).map`/`.obj` reduce definitionally to `extendFunctor`/`LooseHom`,
  -- so `erw` matches `Pseudofunctor.isoMapOfCommSq_inv_toNatTrans_app` and `mapComp`.
  rw [Cat.Hom.toNatIso_inv]
  erw [Pseudofunctor.isoMapOfCommSq_inv_toNatTrans_app,
    extendPseudofunctor_mapComp_inv_toNatTrans_app,
    extendPseudofunctor_mapComp_hom_toNatTrans_app]
  rfl

private theorem extendCell_vcomp_extendCompIso_inv_vcomp_eqToHom_vcomp_hom
    {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a' b') :
    vcomp (vcomp (extendCell h m k) (extendCell p (extend h m k) q) rfl rfl)
        (Globular.comp (extendCompIso h p m k q).inv
          (Globular.comp (eqToHom (C := LooseHom c d) (by rw [s.w, t.w] :
              extend (h ≫ p) m (k ≫ q) = extend (f ≫ u) m (g ≫ v)))
            (extendCompIso f u m g v).hom))
        (Category.comp_id _) (Category.comp_id _) =
      (vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl).cast
        s.w.symm t.w.symm := by
  simp only [Globular.comp_def]
  rw [PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := h ≫ p) (g₁₂ := k ≫ q),
    extendCell_vcomp_extendCompIso_inv,
    PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := h ≫ p) (g₁₂ := k ≫ q),
    extendCell_vcomp_eqToHom s.w t.w m, PseudoDoubleCategory.vcomp_cast_left]
  exact (PseudoDoubleCategory.cast_vcomp _ _ _ _ s.w.symm t.w.symm).symm.trans
    (congrArg (Cell.cast · s.w.symm t.w.symm) (extendCell_vcomp_extendCompIso_hom f u m g v))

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
  have hhom :
      (extendCommSqIso s t).hom.app m =
      Globular.comp (extendCompIso h p m k q).inv
        (Globular.comp (eqToHom (C := LooseHom c d) (by rw [s.w, t.w] :
            extend (h ≫ p) m (k ≫ q) = extend (f ≫ u) m (g ≫ v)))
          (extendCompIso f u m g v).hom) := by
    rw [extendCommSqIso_hom_app, extendFunctorCompIso_inv_app, extendFunctorCompIso_hom_app,
      GlobularIso.toIso_inv, GlobularIso.toIso_hom]
    exact (LooseHom.comp_def _ _).trans
      ((Globular.comp_def _ _).symm.trans
        (congrArg (Globular.comp (extendCompIso h p m k q).inv)
          ((LooseHom.comp_def _ _).trans (Globular.comp_def _ _).symm)))
  exact (congrArg (vcomp _ · (Category.comp_id _) (Category.comp_id _)) hhom).trans
    (extendCell_vcomp_extendCompIso_inv_vcomp_eqToHom_vcomp_hom s t m)

/-- Pasting the two-step extension cells along `(f, g)` and `(u, v)` on top of
`(extendCommSqIso s t).inv` recovers the two-step extension cells along `(h, k)` and `(p, q)`. -/
theorem extendCell_vcomp_extendCommSqIso_inv_app {a' a c' c b' b d' d : D}
    {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
    {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}
    (s : CommSq h f p u) (t : CommSq k g q v) (m : LooseHom a' b') :
    vcomp (vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl)
        ((extendCommSqIso s t).inv.app m) (Category.comp_id _) (Category.comp_id _) =
      (vcomp (extendCell h m k) (extendCell p (extend h m k) q) rfl rfl).cast s.w t.w := by
  have heq : (extendCommSqIso s t).inv.app m =
      (extendCommSqIso (⟨s.w.symm⟩ : CommSq f h u p)
        (⟨t.w.symm⟩ : CommSq g k v q)).hom.app m :=
    (extendCommSqIso_inv_app s t m).trans
      (extendCommSqIso_hom_app (⟨s.w.symm⟩ : CommSq f h u p)
        (⟨t.w.symm⟩ : CommSq g k v q) m).symm
  rw [heq]
  exact extendCell_vcomp_extendCommSqIso_hom_app (⟨s.w.symm⟩ : CommSq f h u p)
    (⟨t.w.symm⟩ : CommSq g k v q) m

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

private theorem eqToHom_comp_eq {C : Type*} [Category C] {X Y : C}
    (hX : X = X) (f g : X ⟶ Y) (h : f = g) : eqToHom hX ≫ f = g := by simp [h]

private theorem comp_eqToHom_eq_eqToHom_comp {C : Type*} [Category C] {X Y : C}
    (hY : Y = Y) (hX : X = X) (f g : X ⟶ Y) (h : f = g) :
    f ≫ eqToHom hY = eqToHom hX ≫ g := by simp [h]

private theorem eqToHom_comp_eq_comp_eqToHom_map_eqToHom
    {A B C : Cat} (F₁ : A ⟶ B) (F₂ : B ⟶ C) {X₀ : A} {X : C}
    (hX : X = X) (hY : (F₁ ≫ F₂).toFunctor.obj X₀ = (F₁ ≫ F₂).toFunctor.obj X₀)
    (hX₁ : F₁.toFunctor.obj X₀ = F₁.toFunctor.obj X₀)
    (f g : X ⟶ (F₁ ≫ F₂).toFunctor.obj X₀) (h : f = g) :
    eqToHom hX ≫ f = g ≫ eqToHom hY ≫ F₂.toFunctor.map (eqToHom hX₁) := by simp [h]

private noncomputable def restrictLiftApp (R : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctorLift D).obj R ⟶ (srcTgtCleavage (D := D)).pseudofunctor.obj R :=
  (ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
    looseHomToFiber R.as.unop.1 R.as.unop.2).toCatHom

private theorem restrictPseudofunctorLift_map_toFiber {R S : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) {X Y : (restrictPseudofunctorLift D).obj R} (α : X ⟶ Y) :
    (restrictLiftApp (D := D) S).toFunctor.map
        (((restrictPseudofunctorLift D).map f).toFunctor.map α) =
      ((srcTgtCleavage (D := D)).pseudofunctor.map f).toFunctor.map
        ((restrictLiftApp (D := D) R).toFunctor.map α) := by
  apply Functor.Fiber.hom_ext
  exact congrArg Fiber.fiberInclusion.map (srcTgtCleavage_pullback_map' f.as.unop _).symm

private theorem restrictPseudofunctorLift_mapId_toFiber
    (R : LocallyDiscrete (D × D)ᵒᵖ) (X : (restrictPseudofunctorLift D).obj R) :
    ((srcTgtCleavage (D := D)).pseudofunctor.mapId R).hom.toNatTrans.app
        ((restrictLiftApp (D := D) R).toFunctor.obj X) =
      (restrictLiftApp (D := D) R).toFunctor.map
        (((restrictPseudofunctorLift D).mapId R).hom.toNatTrans.app X) := by
  rcases R with ⟨⟨⟨a, b⟩⟩⟩
  let n : LooseHom a b := ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
  have hlhs :
      ((srcTgtCleavage (D := D)).pseudofunctor.mapId ⟨Opposite.op (a, b)⟩).hom.toNatTrans.app
          ((restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.obj X) =
        (looseHomToFiber a b).map ((restrictFunctorIdIso a b).hom.app n) := by
    rw [Functor.Cleavage.pseudofunctor_mapId, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    exact congrArg Iso.hom (srcTgtCleavage_pullbackId_app a b n)
  have hrhs :
      (restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.map
          (((restrictPseudofunctorLift D).mapId ⟨Opposite.op (a, b)⟩).hom.toNatTrans.app X) =
        (looseHomToFiber a b).map ((restrictFunctorIdIso a b).hom.app n) := by
    have hinner :
        ((restrictPseudofunctorLift D).mapId ⟨Opposite.op (a, b)⟩).hom.toNatTrans.app X =
          ULiftHom.up.map (ULift.upFunctor.map ((restrictFunctorIdIso a b).hom.app n)) :=
      (Cat.comp_uliftPseudofunctor_mapId_hom_toNatTrans_app
          (restrictPseudofunctor D) ⟨Opposite.op (a, b)⟩ X).trans
        (congrArg (fun α => ULiftHom.up.map (ULift.upFunctor.map α))
          (restrictPseudofunctor_mapId_hom_toNatTrans_app ⟨Opposite.op (a, b)⟩ n))
    exact (congrArg (restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.map hinner).trans rfl
  exact hlhs.trans hrhs.symm

private theorem restrictPseudofunctorLift_mapComp_toFiber
    {R S T : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T)
    (X : (restrictPseudofunctorLift D).obj R) :
    ((srcTgtCleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
        ((restrictLiftApp (D := D) R).toFunctor.obj X) =
      (restrictLiftApp (D := D) T).toFunctor.map
        (((restrictPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) := by
  rcases R with ⟨⟨⟨e, f₀⟩⟩⟩; rcases S with ⟨⟨⟨c, d⟩⟩⟩; rcases T with ⟨⟨⟨a, b⟩⟩⟩
  let n : LooseHom e f₀ := ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
  have hlhs :
      ((srcTgtCleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
          ((restrictLiftApp (D := D) ⟨Opposite.op (e, f₀)⟩).toFunctor.obj X) =
        (looseHomToFiber a b).map
          ((restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2).hom.app n) := by
    rw [Functor.Cleavage.pseudofunctor_mapComp, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    exact congrArg Iso.hom
      (srcTgtCleavage_pullbackComp_app g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2)
  have hrhs :
      (restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.map
          (((restrictPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) =
        (looseHomToFiber a b).map
          ((restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2).hom.app n) := by
    have hinner :
        ((restrictPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X =
          ULiftHom.up.map (ULift.upFunctor.map
            ((restrictFunctorCompIso g.as.unop.1 f.as.unop.1 g.as.unop.2 f.as.unop.2).hom.app
              n)) :=
      (Cat.comp_uliftPseudofunctor_mapComp_hom_toNatTrans_app
          (restrictPseudofunctor D) f g X).trans
        (congrArg (fun α => ULiftHom.up.map (ULift.upFunctor.map α))
          (restrictPseudofunctor_mapComp_hom_toNatTrans_app f g n))
    exact (congrArg (restrictLiftApp (D := D) ⟨Opposite.op (a, b)⟩).toFunctor.map hinner).trans rfl
  exact hlhs.trans hrhs.symm

variable (D) in
/-- Strong transformation identifying `restrictPseudofunctorLift D` with the pullback
pseudofunctor of the canonical restriction cleavage `srcTgtCleavage`. -/
noncomputable def restrictPseudofunctorToSrcTgtCleavage :
    restrictPseudofunctorLift D ⟶ (srcTgtCleavage (D := D)).pseudofunctor :=
  Pseudofunctor.StrongTrans.mkOfEq
    restrictLiftApp
    (fun {_ _} _ _ => rfl)
    (fun {_ _} f {_ _} α => comp_eqToHom_eq_eqToHom_comp _ _ _ _
      (restrictPseudofunctorLift_map_toFiber f α))
    (fun R X => eqToHom_comp_eq _ _ _ (restrictPseudofunctorLift_mapId_toFiber R X))
    (fun {_ _ _} f g X => eqToHom_comp_eq_comp_eqToHom_map_eqToHom
      ((srcTgtCleavage (D := D)).pseudofunctor.map f)
      ((srcTgtCleavage (D := D)).pseudofunctor.map g) _ _ _ _ _
      (restrictPseudofunctorLift_mapComp_toFiber f g X))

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
        rcases R with ⟨⟨⟨c, d⟩⟩⟩; rcases S with ⟨⟨⟨a, b⟩⟩⟩; rfl) := (rfl)

/-- On objects, the inverse naturality component of `restrictPseudofunctorToSrcTgtCleavage` is an
`eqToHom`. -/
@[simp]
theorem restrictPseudofunctorToSrcTgtCleavage_naturality_inv_toNatTrans_app
    {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S)
    (X : (restrictPseudofunctorLift D).obj R) :
    ((restrictPseudofunctorToSrcTgtCleavage D).naturality f).inv.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, restrictPseudofunctorToSrcTgtCleavage_app_toFunctor]
        rcases R with ⟨⟨⟨c, d⟩⟩⟩; rcases S with ⟨⟨⟨a, b⟩⟩⟩; rfl) := (rfl)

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

private noncomputable def extendLiftApp (R : LocallyDiscrete (D × D)) :
    (extendPseudofunctorLift D).obj R ⟶ (srcTgtCocleavage (D := D)).pseudofunctor.obj R :=
  (ULiftHom.down.{x, max w u, v} ⋙ ULift.downFunctor.{x, w, u} ⋙
    looseHomToFiber R.as.1 R.as.2).toCatHom

private theorem extendPseudofunctorLift_map_toFiber {R S : LocallyDiscrete (D × D)}
    (f : R ⟶ S) {X Y : (extendPseudofunctorLift D).obj R} (α : X ⟶ Y) :
    (extendLiftApp (D := D) S).toFunctor.map
        (((extendPseudofunctorLift D).map f).toFunctor.map α) =
      ((srcTgtCocleavage (D := D)).pseudofunctor.map f).toFunctor.map
        ((extendLiftApp (D := D) R).toFunctor.map α) := by
  apply Functor.Fiber.hom_ext
  exact congrArg Fiber.fiberInclusion.map (srcTgtCocleavage_pushforward_map' f.as _).symm

private theorem extendPseudofunctorLift_mapId_toFiber
    (R : LocallyDiscrete (D × D)) (X : (extendPseudofunctorLift D).obj R) :
    ((srcTgtCocleavage (D := D)).pseudofunctor.mapId R).hom.toNatTrans.app
        ((extendLiftApp (D := D) R).toFunctor.obj X) =
      (extendLiftApp (D := D) R).toFunctor.map
        (((extendPseudofunctorLift D).mapId R).hom.toNatTrans.app X) := by
  rcases R with ⟨⟨a, b⟩⟩
  let m : LooseHom a b := ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
  have hlhs :
      ((srcTgtCocleavage (D := D)).pseudofunctor.mapId ⟨(a, b)⟩).hom.toNatTrans.app
          ((extendLiftApp (D := D) ⟨(a, b)⟩).toFunctor.obj X) =
        (looseHomToFiber a b).map ((extendFunctorIdIso a b).inv.app m) := by
    rw [Functor.Cocleavage.pseudofunctor_mapId, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    exact congrArg Iso.hom (srcTgtCocleavage_pushforwardId_app a b m)
  have hrhs :
      (extendLiftApp (D := D) ⟨(a, b)⟩).toFunctor.map
          (((extendPseudofunctorLift D).mapId ⟨(a, b)⟩).hom.toNatTrans.app X) =
        (looseHomToFiber a b).map ((extendFunctorIdIso a b).inv.app m) := by
    have hinner :
        ((extendPseudofunctorLift D).mapId ⟨(a, b)⟩).hom.toNatTrans.app X =
          ULiftHom.up.map (ULift.upFunctor.map ((extendFunctorIdIso a b).inv.app m)) :=
      (Cat.comp_uliftPseudofunctor_mapId_hom_toNatTrans_app
          (extendPseudofunctor D) ⟨(a, b)⟩ X).trans
        (congrArg (fun α => ULiftHom.up.map (ULift.upFunctor.map α))
          (extendPseudofunctor_mapId_hom_toNatTrans_app ⟨(a, b)⟩ m))
    exact (congrArg (extendLiftApp (D := D) ⟨(a, b)⟩).toFunctor.map hinner).trans rfl
  exact hlhs.trans hrhs.symm

private theorem extendPseudofunctorLift_mapComp_toFiber
    {R S T : LocallyDiscrete (D × D)} (f : R ⟶ S) (g : S ⟶ T)
    (X : (extendPseudofunctorLift D).obj R) :
    ((srcTgtCocleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
        ((extendLiftApp (D := D) R).toFunctor.obj X) =
      (extendLiftApp (D := D) T).toFunctor.map
        (((extendPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) := by
  rcases R with ⟨⟨a, b⟩⟩; rcases S with ⟨⟨c, d⟩⟩; rcases T with ⟨⟨e, f₀⟩⟩
  let m : LooseHom a b := ULift.downFunctor.{x, w, u}.obj (ULiftHom.down.{x, max w u, v}.obj X)
  have hlhs :
      ((srcTgtCocleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
          ((extendLiftApp (D := D) ⟨(a, b)⟩).toFunctor.obj X) =
        (looseHomToFiber e f₀).map
          ((extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2).hom.app m) := by
    rw [Functor.Cocleavage.pseudofunctor_mapComp, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    exact congrArg Iso.hom (srcTgtCocleavage_pushforwardComp_app f.as.1 g.as.1 m f.as.2 g.as.2)
  have hrhs :
      (extendLiftApp (D := D) ⟨(e, f₀)⟩).toFunctor.map
          (((extendPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X) =
        (looseHomToFiber e f₀).map
          ((extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2).hom.app m) := by
    have hinner :
        ((extendPseudofunctorLift D).mapComp f g).hom.toNatTrans.app X =
          ULiftHom.up.map (ULift.upFunctor.map
            ((extendFunctorCompIso f.as.1 g.as.1 f.as.2 g.as.2).hom.app m)) :=
      (Cat.comp_uliftPseudofunctor_mapComp_hom_toNatTrans_app
          (extendPseudofunctor D) f g X).trans
        (congrArg (fun α => ULiftHom.up.map (ULift.upFunctor.map α))
          (extendPseudofunctor_mapComp_hom_toNatTrans_app f g m))
    exact (congrArg (extendLiftApp (D := D) ⟨(e, f₀)⟩).toFunctor.map hinner).trans rfl
  exact hlhs.trans hrhs.symm

variable (D) in
/-- Strong transformation identifying `extendPseudofunctorLift D` with the pushforward
pseudofunctor of the canonical extension cocleavage `srcTgtCocleavage`. -/
noncomputable def extendPseudofunctorToSrcTgtCocleavage :
    extendPseudofunctorLift D ⟶ (srcTgtCocleavage (D := D)).pseudofunctor :=
  Pseudofunctor.StrongTrans.mkOfEq
    extendLiftApp
    (fun {_ _} _ _ => rfl)
    (fun {_ _} f {_ _} α => comp_eqToHom_eq_eqToHom_comp _ _ _ _
      (extendPseudofunctorLift_map_toFiber f α))
    (fun R X => eqToHom_comp_eq _ _ _ (extendPseudofunctorLift_mapId_toFiber R X))
    (fun {_ _ _} f g X => eqToHom_comp_eq_comp_eqToHom_map_eqToHom
      ((srcTgtCocleavage (D := D)).pseudofunctor.map f)
      ((srcTgtCocleavage (D := D)).pseudofunctor.map g) _ _ _ _ _
      (extendPseudofunctorLift_mapComp_toFiber f g X))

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
        rcases R with ⟨⟨a, b⟩⟩; rcases S with ⟨⟨c, d⟩⟩; rfl) := (rfl)

/-- On objects, the inverse naturality component of `extendPseudofunctorToSrcTgtCocleavage` is an
`eqToHom`. -/
@[simp]
theorem extendPseudofunctorToSrcTgtCocleavage_naturality_inv_toNatTrans_app
    {R S : LocallyDiscrete (D × D)} (f : R ⟶ S)
    (X : (extendPseudofunctorLift D).obj R) :
    ((extendPseudofunctorToSrcTgtCocleavage D).naturality f).inv.toNatTrans.app X =
      eqToHom (by
        simp only [Cat.Hom.comp_toFunctor, extendPseudofunctorToSrcTgtCocleavage_app_toFunctor]
        rcases R with ⟨⟨a, b⟩⟩; rcases S with ⟨⟨c, d⟩⟩; rfl) := (rfl)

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
