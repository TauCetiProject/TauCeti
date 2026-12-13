/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor
import TauCeti.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.Category.Cat

/-!
# Restriction and extension pseudofunctors

We organize restriction and extension functors in an equipment `D` into pseudofunctors:
- `IsEquipment.restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w}` and
  `IsEquipment.extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w}` package the family of
  restriction and extension functors, yielding canonical comparison isomorphisms
  `IsEquipment.restrictCommSqIso` and `IsEquipment.extendCommSqIso` for commutative squares.

For the comparison of their universe lifts with the pullback and pushforward pseudofunctors of
cleavages and cocleavages of `PseudoDoubleCategory.srcTgt D`, see
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.FiberPseudofunctor`.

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
      exact (LooseHom.comp_eq_globularComp _ _).trans
        ((restrictCompIso_naturality h f k g α).trans (LooseHom.comp_eq_globularComp _ _).symm))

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

/-- Component formula for `(restrictFunctorCompIso' h f hf eq).hom` for `h ≫ f = hf`. -/
theorem restrictFunctorCompIso'_hom_app_eq {R S T : D × D}
    (h : T ⟶ S) (f : S ⟶ R) (hf : T ⟶ R) (eq : h ≫ f = hf) (n : LooseHom R.1 R.2) :
    (restrictFunctorCompIso' h f hf eq).hom.app n =
      eqToHom (C := LooseHom T.1 T.2) (by rw [← eq]; rfl) ≫
        (restrictCompIso h.1 f.1 n h.2 f.2).hom := by
  subst eq
  simp only [restrictFunctorCompIso'_eq, restrictFunctorCompIso_hom_app, GlobularIso.toIso_hom]
  exact (Category.id_comp (obj := LooseHom T.1 T.2) _).symm

/-- Component formula for `(restrictFunctorCompIso' h f hf eq).inv` for `h ≫ f = hf`. -/
theorem restrictFunctorCompIso'_inv_app_eq {R S T : D × D}
    (h : T ⟶ S) (f : S ⟶ R) (hf : T ⟶ R) (eq : h ≫ f = hf) (n : LooseHom R.1 R.2) :
    (restrictFunctorCompIso' h f hf eq).inv.app n =
      (restrictCompIso h.1 f.1 n h.2 f.2).inv ≫
        eqToHom (C := LooseHom T.1 T.2) (by rw [← eq]; rfl) := by
  subst eq
  simp only [restrictFunctorCompIso'_eq, restrictFunctorCompIso_inv_app, GlobularIso.toIso_inv]
  exact (Category.comp_id (obj := LooseHom T.1 T.2) _).symm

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

private theorem restrictCompIso_assoc_lhs_vcomp {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃)
    (f' : b₀ ⟶ b₁) (g' : b₁ ⟶ b₂) (h' : b₂ ⟶ b₃) (n : LooseHom a₃ b₃) :
    vcomp
      (vcomp
        (vcomp
          (Globular.comp (restrictCompIso f (g ≫ h) n f' (g' ≫ h')).hom
            (restrictMap f f' (restrictCompIso g h n g' h').hom))
          (restrictCell f (restrict g (restrict h n h') g') f')
          (Category.id_comp _) (Category.id_comp _))
        (restrictCell g (restrict h n h') g') rfl rfl)
      (restrictCell h n h') rfl rfl =
    (restrictCell (f ≫ g ≫ h) n (f' ≫ g' ≫ h')).cast
      (Category.assoc f g h).symm (Category.assoc f' g' h').symm := by
  simp only [Globular.comp_def]
  -- Reassociate the globular composite onto the cartesian vertical composition.
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_globular_left _ _ (restrictCell h n h'),
    PseudoDoubleCategory.vcomp_assoc_globular_left _ _ (restrictCell g (restrict h n h') g')]
  -- Slide `restrictMap` past `restrictCell f`, then collapse the inner `(g, h)` pair.
  rw [restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc_right (f₂₃ := g ≫ h) (g₂₃ := g' ≫ h'),
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle,
    restrictCompIso_hom_vcomp_eq, PseudoDoubleCategory.vcomp_cast_right]
  -- Collapse the outer `(f, g ≫ h)` pair.
  rw [restrictCompIso_hom_vcomp_eq]

private theorem restrictCompIso_assoc_rhs_vcomp {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃)
    (f' : b₀ ⟶ b₁) (g' : b₁ ⟶ b₂) (h' : b₂ ⟶ b₃) (n : LooseHom a₃ b₃) :
    vcomp
      (vcomp
        (vcomp
          (Globular.comp
            (eqToHom (C := LooseHom a₀ b₀) (by rw [Category.assoc, Category.assoc] :
              restrict (f ≫ g ≫ h) n (f' ≫ g' ≫ h') =
                restrict ((f ≫ g) ≫ h) n ((f' ≫ g') ≫ h')))
            (Globular.comp (restrictCompIso (f ≫ g) h n (f' ≫ g') h').hom
              (restrictCompIso f g (restrict h n h') f' g').hom))
          (restrictCell f (restrict g (restrict h n h') g') f')
          (Category.id_comp _) (Category.id_comp _))
        (restrictCell g (restrict h n h') g') rfl rfl)
      (restrictCell h n h') rfl rfl =
    (restrictCell (f ≫ g ≫ h) n (f' ≫ g' ≫ h')).cast
      (Category.assoc f g h).symm (Category.assoc f' g' h').symm := by
  simp only [Globular.comp_def]
  -- Reassociate the globular composite and collapse the inner `(f, g)` pair.
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    PseudoDoubleCategory.vcomp_assoc_globular_left _ _ (restrictCell h n h'),
    PseudoDoubleCategory.vcomp_assoc_right_globular_left
      (restrictCompIso (f ≫ g) h n (f' ≫ g') h').hom,
    restrictCompIso_hom_vcomp_eq, PseudoDoubleCategory.vcomp_cast_right]
  -- Collapse the outer `(f ≫ g, h)` pair.
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left,
    restrictCompIso_hom_vcomp_eq, PseudoDoubleCategory.vcomp_cast_right]
  -- Absorb the associativity `eqToHom` into the composite restriction cell.
  rw [eqToHom_vcomp_restrictCell (Category.assoc f g h).symm (Category.assoc f' g' h').symm n]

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
  apply IsCartesianCell.vcomp_ext (restrictCell f (restrict g (restrict h n h') g') f')
    (Category.id_comp _) (Category.id_comp _)
  apply IsCartesianCell.vcomp_ext (restrictCell g (restrict h n h') g') rfl rfl
  apply IsCartesianCell.vcomp_ext (restrictCell h n h') rfl rfl
  exact (restrictCompIso_assoc_lhs_vcomp f g h f' g' h' n).trans
    (restrictCompIso_assoc_rhs_vcomp f g h f' g' h' n).symm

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
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans ?_ (Eq.symm (congrArg₂ (· ≫ ·) h3
    ((restrictFunctor_map h.unop.1 h.unop.2 _).trans (congrArg _ h4))))
  simp only [LooseHom.comp_eq_globularComp]
  exact (restrictCompIso_assoc_hom h.unop.1 g.unop.1 f.unop.1
    h.unop.2 g.unop.2 f.unop.2 n).symm

private theorem restrictPseudofunctor_leftUnitality {R S : (D × D)ᵒᵖ} (f : R ⟶ S)
    (hf : 𝟙 R ≫ f = f) (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' f.unop (𝟙 R).unop f.unop (congrArg Quiver.Hom.unop hf)).hom.app n ≫
      (restrictFunctor f.unop.1 f.unop.2).map ((restrictFunctorIdIso R.unop.1 R.unop.2).hom.app n) =
    𝟙 ((restrictFunctor f.unop.1 f.unop.2).obj n) := by
  have h1 := restrictFunctorCompIso'_hom_app_eq f.unop (𝟙 R).unop f.unop
    (congrArg Quiver.Hom.unop hf) n
  have h2 := (restrictFunctor_map f.unop.1 f.unop.2 _).trans
    (congrArg _ (restrictFunctorIdIso_hom_app R.unop.1 R.unop.2 n))
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((LooseHom.comp_eq_globularComp _ _).trans
    (restrictCompIso_comp_id_hom f.unop.1 f.unop.2 n))).trans ?_
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)

private theorem restrictPseudofunctor_rightUnitality {R S : (D × D)ᵒᵖ} (f : R ⟶ S)
    (hf : f ≫ 𝟙 S = f) (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' (𝟙 S).unop f.unop f.unop (congrArg Quiver.Hom.unop hf)).hom.app n ≫
      (restrictFunctorIdIso S.unop.1 S.unop.2).hom.app ((restrictFunctor f.unop.1 f.unop.2).obj n) =
    𝟙 ((restrictFunctor f.unop.1 f.unop.2).obj n) := by
  have h1 := restrictFunctorCompIso'_hom_app_eq (𝟙 S).unop f.unop f.unop
    (congrArg Quiver.Hom.unop hf) n
  have h2 := restrictFunctorIdIso_hom_app S.unop.1 S.unop.2 (restrict f.unop.1 n f.unop.2)
  refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((LooseHom.comp_eq_globularComp _ _).trans
    (restrictCompIso_id_comp_hom f.unop.1 f.unop.2 n))).trans ?_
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
    exact (LooseHom.comp_eq_globularComp _ _).trans
      (congrArg (Globular.comp _) (LooseHom.comp_eq_globularComp _ _))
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
  let s' : CommSq f h u p := ⟨s.w.symm⟩
  let t' : CommSq g k v q := ⟨t.w.symm⟩
  rw [(restrictCommSqIso_inv_app s t n).trans (restrictCommSqIso_hom_app s' t' n).symm]
  exact restrictCommSqIso_hom_app_vcomp s' t' n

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
      exact (LooseHom.comp_eq_globularComp _ _).trans
        ((extendCompIso_naturality f h g k α).trans (LooseHom.comp_eq_globularComp _ _).symm))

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

/-- Component formula for `(extendFunctorCompIso' f h fh eq).hom` for `f ≫ h = fh`. -/
theorem extendFunctorCompIso'_hom_app_eq {R S T : D × D}
    (f : R ⟶ S) (h : S ⟶ T) (fh : R ⟶ T) (eq : f ≫ h = fh) (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' f h fh eq).hom.app m =
      eqToHom (C := LooseHom T.1 T.2) (by rw [← eq]; rfl) ≫
        (extendCompIso f.1 h.1 m f.2 h.2).hom := by
  subst eq
  simp only [extendFunctorCompIso'_eq, extendFunctorCompIso_hom_app, GlobularIso.toIso_hom]
  exact (Category.id_comp (obj := LooseHom T.1 T.2) _).symm

/-- Component formula for `(extendFunctorCompIso' f h fh eq).inv` for `f ≫ h = fh`. -/
theorem extendFunctorCompIso'_inv_app_eq {R S T : D × D}
    (f : R ⟶ S) (h : S ⟶ T) (fh : R ⟶ T) (eq : f ≫ h = fh) (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' f h fh eq).inv.app m =
      (extendCompIso f.1 h.1 m f.2 h.2).inv ≫
        eqToHom (C := LooseHom T.1 T.2) (by rw [← eq]; rfl) := by
  subst eq
  simp only [extendFunctorCompIso'_eq, extendFunctorCompIso_inv_app, GlobularIso.toIso_inv]
  exact (Category.comp_id (obj := LooseHom T.1 T.2) _).symm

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

private theorem extendCompIso_assoc_lhs_vcomp {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃)
    (f' : b₀ ⟶ b₁) (g' : b₁ ⟶ b₂) (h' : b₂ ⟶ b₃) (m : LooseHom a₀ b₀) :
    vcomp (extendCell ((f ≫ g) ≫ h) m ((f' ≫ g') ≫ h'))
      (Globular.comp (extendCompIso (f ≫ g) h m (f' ≫ g') h').hom
        (extendMap h h' (extendCompIso f g m f' g').hom))
      (Category.comp_id _) (Category.comp_id _) =
    vcomp (vcomp (extendCell f m f') (extendCell g (extend f m f') g') rfl rfl)
      (extendCell h (extend g (extend f m f') g') h') rfl rfl := by
  simp only [Globular.comp_def]
  -- Expand the outer `(f ≫ g, h)` opcartesian comparison.
  rw [PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := (f ≫ g) ≫ h) (g₁₂ := (f' ≫ g') ≫ h'),
    extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_left]
  -- Slide `extendMap` past `extendCell h`.
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_right,
    extendCell_vcomp_extendMap, PseudoDoubleCategory.vcomp_assoc_globular_middle]
  -- Expand the inner `(f, g)` opcartesian comparison.
  rw [extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_left]

private theorem extendCompIso_assoc_rhs_vcomp {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : D}
    (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃)
    (f' : b₀ ⟶ b₁) (g' : b₁ ⟶ b₂) (h' : b₂ ⟶ b₃) (m : LooseHom a₀ b₀) :
    vcomp (extendCell ((f ≫ g) ≫ h) m ((f' ≫ g') ≫ h'))
      (Globular.comp
        (eqToHom (C := LooseHom a₃ b₃) (by rw [Category.assoc, Category.assoc] :
          extend ((f ≫ g) ≫ h) m ((f' ≫ g') ≫ h') =
            extend (f ≫ g ≫ h) m (f' ≫ g' ≫ h')))
        (Globular.comp (extendCompIso f (g ≫ h) m f' (g' ≫ h')).hom
          (extendCompIso g h (extend f m f') g' h').hom))
      (Category.comp_id _) (Category.comp_id _) =
    vcomp (vcomp (extendCell f m f') (extendCell g (extend f m f') g') rfl rfl)
      (extendCell h (extend g (extend f m f') g') h') rfl rfl := by
  simp only [Globular.comp_def]
  -- Absorb the associativity `eqToHom` into the composite extension cell.
  rw [PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := (f ≫ g) ≫ h) (g₁₂ := (f' ≫ g') ≫ h'),
    extendCell_vcomp_eqToHom (Category.assoc f g h) (Category.assoc f' g' h') m,
    PseudoDoubleCategory.vcomp_cast_left]
  -- Expand the outer `(f, g ≫ h)` opcartesian comparison.
  rw [PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := f ≫ g ≫ h) (g₁₂ := f' ≫ g' ≫ h'),
    extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_left]
  -- Expand the inner `(g, h)` comparison and reassociate to the left-nested normal form.
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_right,
    extendCell_vcomp_extendCompIso_hom_eq, PseudoDoubleCategory.vcomp_cast_right,
    PseudoDoubleCategory.vcomp_assoc_left (f₁₂ := f ≫ g) (g₁₂ := f' ≫ g')]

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
  apply IsOpcartesianCell.vcomp_ext (extendCell ((f ≫ g) ≫ h) m ((f' ≫ g') ≫ h'))
    (Category.comp_id _) (Category.comp_id _)
  exact (extendCompIso_assoc_lhs_vcomp f g h f' g' h' m).trans
    (extendCompIso_assoc_rhs_vcomp f g h f' g' h' m).symm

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
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (Eq.symm (congrArg₂ (· ≫ ·) h3 h4)))
  simp only [LooseHom.comp_eq_globularComp]
  exact extendCompIso_assoc_hom f.1 g.1 h.1 f.2 g.2 h.2 m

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
  refine (congrArg (_ ≫ ·) ((LooseHom.comp_eq_globularComp _ _).trans
    (extendCompIso_id_comp_hom f.1 f.2 m))).trans ?_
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
  refine (congrArg (_ ≫ ·) ((LooseHom.comp_eq_globularComp _ _).trans
    (extendCompIso_comp_id_hom f.1 f.2 m))).trans ?_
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
    exact (LooseHom.comp_eq_globularComp _ _).trans
      (congrArg (Globular.comp _) (LooseHom.comp_eq_globularComp _ _))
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
  let s' : CommSq f h u p := ⟨s.w.symm⟩
  let t' : CommSq g k v q := ⟨t.w.symm⟩
  rw [(extendCommSqIso_inv_app s t m).trans (extendCommSqIso_hom_app s' t' m).symm]
  exact extendCell_vcomp_extendCommSqIso_hom_app s' t' m

end ExtensionPseudofunctor

end IsEquipment

end TauCeti
