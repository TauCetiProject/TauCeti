/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor

/-!
# Restriction and extension pseudofunctors of an equipment

In an equipment `D`, restriction and extension assemble into `Cat`-valued pseudofunctors on
pairs of objects:
* `IsEquipment.restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w}` sending `(a, b)`
  to `LooseHom a b` and `(f, g)ᵒᵖ` to `restrictFunctor f g`.
* `IsEquipment.extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w}` sending `(a, b)` to
  `LooseHom a b` and `(f, g)` to `extendFunctor f g`.

Every pair of commutative tight squares `s : CommSq h f p u` and `t : CommSq k g q v` induces
canonical natural isomorphisms `restrictCommSqIso s t` and `extendCommSqIso s t`, which agree with
`Pseudofunctor.isoMapOfCommSq` for `restrictPseudofunctor` and `extendPseudofunctor` and satisfy the
unit and pasting laws.

## Main definitions

* `TauCeti.IsEquipment.restrictPseudofunctor`: the contravariant restriction pseudofunctor
  `LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w}`.
* `TauCeti.IsEquipment.extendPseudofunctor`: the covariant extension pseudofunctor
  `LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w}`.
* `TauCeti.IsEquipment.restrictCommSqIso` and `TauCeti.IsEquipment.extendCommSqIso`: the
  commutative-square natural isomorphisms for restriction and extension.

## References

* [M. Shulman, *Framed bicategories and monoidal fibrations*][Sh], Sections 4–5.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory CategoryTheory.Bicategory Opposite
open PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped LooseArrow

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

section PseudofunctorConstruction

/-- Canonical globular isomorphism comparing `restrict f' n g'` with `restrict h (restrict f n g) k`
along arbitrary factorizations `h ≫ f = f'` and `k ≫ g = g'`. -/
noncomputable def restrictCompIso' {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (f' : a' ⟶ c) (n : Loose c d)
    (k : b' ⟶ b) (g : b ⟶ d) (g' : b' ⟶ d)
    (hf : h ≫ f = f') (hg : k ≫ g = g') :
    GlobularIso (restrict f' n g') (restrict h (restrict f n g) k) :=
  let R₂ := Restriction.ofIsCartesianCell (restrictCell f n g)
  let R₁ : Restriction h (restrict f n g) k :=
    Restriction.ofIsCartesianCell (restrictCell h (restrict f n g) k)
  let R := Restriction.ofIsCartesianCell (restrictCell f' n g')
  Restriction.compIso R₂ R₁ R hf hg

theorem restrictCompIso'_hom_vcomp {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (f' : a' ⟶ c) (n : Loose c d)
    (k : b' ⟶ b) (g : b ⟶ d) (g' : b' ⟶ d)
    (hf : h ≫ f = f') (hg : k ≫ g = g') :
    vcomp (restrictCompIso' h f f' n k g g' hf hg).hom
        (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg)
        (Category.id_comp f') (Category.id_comp g') =
      restrictCell f' n g' := by
  let R₂ := Restriction.ofIsCartesianCell (restrictCell f n g)
  let R₁ : Restriction h (restrict f n g) k :=
    Restriction.ofIsCartesianCell (restrictCell h (restrict f n g) k)
  let R := Restriction.ofIsCartesianCell (restrictCell f' n g')
  exact Restriction.compIso_hom_vcomp_cell R₂ R₁ R hf hg

theorem restrictCompIso'_inv_vcomp {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (f' : a' ⟶ c) (n : Loose c d)
    (k : b' ⟶ b) (g : b ⟶ d) (g' : b' ⟶ d)
    (hf : h ≫ f = f') (hg : k ≫ g = g') :
    vcomp (restrictCompIso' h f f' n k g g' hf hg).inv (restrictCell f' n g')
        (Category.id_comp f') (Category.id_comp g') =
      vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg := by
  let R₂ := Restriction.ofIsCartesianCell (restrictCell f n g)
  let R₁ : Restriction h (restrict f n g) k :=
    Restriction.ofIsCartesianCell (restrictCell h (restrict f n g) k)
  let R := Restriction.ofIsCartesianCell (restrictCell f' n g')
  exact Restriction.compIso_inv_vcomp_cell R₂ R₁ R hf hg

private lemma isCartesianCell_vcomp_restrictCell {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (f' : a' ⟶ c) (n : Loose c d)
    (k : b' ⟶ b) (g : b ⟶ d) (g' : b' ⟶ d) (hf : h ≫ f = f') (hg : k ≫ g = g') :
    IsCartesianCell (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) hf hg) :=
  let R₂ := Restriction.ofIsCartesianCell (restrictCell f n g)
  let R₁ : Restriction h (restrict f n g) k :=
    Restriction.ofIsCartesianCell (restrictCell h (restrict f n g) k)
  (R₂.comp R₁ hf hg).isCartesianCell

theorem restrictFunctorCompIso'_naturality {R S T : (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    {n n' : LooseHom R.unop.1 R.unop.2} (α : n ⟶ n') :
    (restrictFunctor fg.unop.1 fg.unop.2).map α ≫
        (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n' g.unop.2 f.unop.2 fg.unop.2
          (congrArg (fun φ ↦ φ.unop.1) hfg) (congrArg (fun φ ↦ φ.unop.2) hfg)).hom =
      (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n g.unop.2 f.unop.2 fg.unop.2
          (congrArg (fun φ ↦ φ.unop.1) hfg) (congrArg (fun φ ↦ φ.unop.2) hfg)).hom ≫
        (restrictFunctor f.unop.1 f.unop.2 ⋙ restrictFunctor g.unop.1 g.unop.2).map α := by
  have hf := congrArg (fun φ ↦ φ.unop.1) hfg; have hg := congrArg (fun φ ↦ φ.unop.2) hfg
  let tgt := vcomp (restrictCell g.unop.1 (restrict f.unop.1 n' f.unop.2) g.unop.2)
    (restrictCell f.unop.1 n' f.unop.2) hf hg
  have : IsCartesianCell tgt :=
    isCartesianCell_vcomp_restrictCell g.unop.1 f.unop.1 fg.unop.1 n' g.unop.2 f.unop.2 fg.unop.2
      hf hg
  refine IsCartesianCell.vcomp_ext tgt (Category.id_comp _) (Category.id_comp _) ?_
  -- Normalize `restrictFunctor` and `LooseHom.comp` endpoints for `vcomp_assoc`.
  erw [restrictFunctor_map, Functor.comp_map, restrictFunctor_map, restrictFunctor_map,
    LooseHom.comp_def, LooseHom.comp_def]
  change vcomp (vcomp (restrictMap fg.unop.1 fg.unop.2 α)
        (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n' g.unop.2 f.unop.2 fg.unop.2 hf hg).hom
        (Category.id_comp _) (Category.id_comp _)) tgt (Category.id_comp _) (Category.id_comp _) =
    vcomp (vcomp (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n g.unop.2 f.unop.2 fg.unop.2
          hf hg).hom (restrictMap g.unop.1 g.unop.2 (restrictMap f.unop.1 f.unop.2 α))
        (Category.id_comp _) (Category.id_comp _)) tgt (Category.id_comp _) (Category.id_comp _)
  rw [PseudoDoubleCategory.vcomp_assoc _ _ tgt
      (f₂₃ := fg.unop.1) (g₂₃ := fg.unop.2) (f₁₂₃ := fg.unop.1) (g₁₂₃ := fg.unop.2),
    restrictCompIso'_hom_vcomp (hf := hf) (hg := hg), restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left _ _ _ (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_assoc_globular_left
      (restrictMap g.unop.1 g.unop.2 (restrictMap f.unop.1 f.unop.2 α)) _ _,
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle
      (restrictCell g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2) _
      (restrictCell f.unop.1 n' f.unop.2) (Category.comp_id _) (Category.comp_id _) hf hg,
    restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_assoc (restrictCell g.unop.1 _ g.unop.2)
      (restrictCell f.unop.1 n f.unop.2) α hf hg (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) hf hg,
    ← PseudoDoubleCategory.vcomp_assoc (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n
      g.unop.2 f.unop.2 fg.unop.2 hf hg).hom _ α
      (f₁₂ := fg.unop.1) (g₁₂ := fg.unop.2) (f₂₃ := fg.unop.1) (g₂₃ := fg.unop.2)
      (f₁₂₃ := fg.unop.1) (g₁₂₃ := fg.unop.2),
    restrictCompIso'_hom_vcomp (hf := hf) (hg := hg)]

/-- Natural isomorphism `restrictFunctor fg.unop.1 fg.unop.2 ≅ restrictFunctor f.unop.1 f.unop.2
⋙ restrictFunctor g.unop.1 g.unop.2` for an arbitrary factorization `f ≫ g = fg`. -/
noncomputable def restrictFunctorCompIso' {R S T : (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg) :
    restrictFunctor fg.unop.1 fg.unop.2 ≅
      restrictFunctor f.unop.1 f.unop.2 ⋙ restrictFunctor g.unop.1 g.unop.2 :=
  NatIso.ofComponents
    (fun n ↦ (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n g.unop.2 f.unop.2 fg.unop.2
      (congrArg (fun φ ↦ φ.unop.1) hfg) (congrArg (fun φ ↦ φ.unop.2) hfg)).toIso)
    fun α ↦ by
      -- Unfold `GlobularIso.toIso` on the unexposed restriction functor endpoints.
      erw [GlobularIso.toIso_hom, GlobularIso.toIso_hom]
      exact restrictFunctorCompIso'_naturality f g fg hfg α

@[simp]
theorem restrictFunctorCompIso'_hom_app {R S T : (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' f g fg hfg).hom.app n =
      (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n g.unop.2 f.unop.2 fg.unop.2
        (congrArg (fun φ ↦ φ.unop.1) hfg) (congrArg (fun φ ↦ φ.unop.2) hfg)).hom := by
  -- Match the component through the dependent `restrictFunctor` object types.
  erw [restrictFunctorCompIso', NatIso.ofComponents_hom_app _ _ n, GlobularIso.toIso_hom]

@[simp]
theorem restrictFunctorCompIso'_inv_app {R S T : (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' f g fg hfg).inv.app n =
      (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n g.unop.2 f.unop.2 fg.unop.2
        (congrArg (fun φ ↦ φ.unop.1) hfg) (congrArg (fun φ ↦ φ.unop.2) hfg)).inv := by
  -- Match the component through the dependent `restrictFunctor` object types.
  erw [restrictFunctorCompIso', NatIso.ofComponents_inv_app _ _ n, GlobularIso.toIso_inv]

theorem restrictFunctorCompIso'_associativity_lhs {R S T U : (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) (fg : R ⟶ T) (fgh : R ⟶ U)
    (n : LooseHom R.unop.1 R.unop.2)
    (hf : (f ≫ g).unop.1 = fg.unop.1) (hg : (f ≫ g).unop.2 = fg.unop.2)
    (h3 : (fg ≫ h).unop.1 = fgh.unop.1) (h4 : (fg ≫ h).unop.2 = fgh.unop.2) :
    vcomp (vcomp (restrictCompIso' h.unop.1 fg.unop.1 fgh.unop.1 n h.unop.2 fg.unop.2 fgh.unop.2
          h3 h4).hom
        (restrictMap h.unop.1 h.unop.2
          (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n g.unop.2 f.unop.2 fg.unop.2
            hf hg).hom)
        (Category.id_comp _) (Category.id_comp _))
      (vcomp (restrictCell h.unop.1 (restrict g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2)
          h.unop.2)
        (vcomp (restrictCell g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2)
          (restrictCell f.unop.1 n f.unop.2) hf hg) h3 h4)
      (Category.id_comp _) (Category.id_comp _) = restrictCell fgh.unop.1 n fgh.unop.2 := by
  rw [PseudoDoubleCategory.vcomp_assoc_right_globular_left _ _ _ (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_assoc_globular_left (restrictMap h.unop.1 h.unop.2 _) _ _,
    restrictMap_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_assoc_right_globular_middle (restrictCell h.unop.1 _ h.unop.2)
      (restrictCompIso' _ _ _ _ _ _ _ hf hg).hom _ (Category.comp_id _) (Category.comp_id _)
      h3 h4,
    restrictCompIso'_hom_vcomp (hf := hf) (hg := hg),
    restrictCompIso'_hom_vcomp (hf := h3) (hg := h4)]

theorem restrictFunctorCompIso'_associativity {R S T U : (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) (fg : R ⟶ T) (gh : S ⟶ U) (fgh : R ⟶ U)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' fg h fgh hfgh).hom.app n ≫
        (restrictFunctor h.unop.1 h.unop.2).map
          ((restrictFunctorCompIso' f g fg hfg).hom.app n) =
      (restrictFunctorCompIso' f gh fgh hfgh').hom.app n ≫
        (restrictFunctorCompIso' g h gh hgh).hom.app
          ((restrictFunctor f.unop.1 f.unop.2).obj n) := by
  have hf := congrArg (fun φ ↦ φ.unop.1) hfg; have hg := congrArg (fun φ ↦ φ.unop.2) hfg
  have h1 := congrArg (fun φ ↦ φ.unop.1) hgh; have h2 := congrArg (fun φ ↦ φ.unop.2) hgh
  have h3 := congrArg (fun φ ↦ φ.unop.1) hfgh; have h4 := congrArg (fun φ ↦ φ.unop.2) hfgh
  have h5 := congrArg (fun φ ↦ φ.unop.1) hfgh'; have h6 := congrArg (fun φ ↦ φ.unop.2) hfgh'
  let R₁ := Restriction.ofIsCartesianCell (restrictCell f.unop.1 n f.unop.2)
  let R₂ : Restriction g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2 :=
    Restriction.ofIsCartesianCell (restrictCell g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2)
  let R₃ : Restriction h.unop.1 (restrict g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2)
      h.unop.2 :=
    Restriction.ofIsCartesianCell
      (restrictCell h.unop.1 (restrict g.unop.1 (restrict f.unop.1 n f.unop.2) g.unop.2) h.unop.2)
  have : IsCartesianCell (vcomp (restrictCell h.unop.1 _ h.unop.2)
      (vcomp (restrictCell g.unop.1 _ g.unop.2) (restrictCell f.unop.1 n f.unop.2) hf hg) h3 h4) :=
    ((R₁.comp R₂ hf hg).comp R₃ h3 h4).isCartesianCell
  refine IsCartesianCell.vcomp_ext (vcomp (restrictCell h.unop.1 _ h.unop.2)
      (vcomp (restrictCell g.unop.1 _ g.unop.2) (restrictCell f.unop.1 n f.unop.2) hf hg) h3 h4)
    (Category.id_comp _) (Category.id_comp _) ?_
  -- Normalize `restrictFunctorCompIso'` and `LooseHom.comp` endpoints for `vcomp_assoc`.
  erw [restrictFunctorCompIso'_hom_app, restrictFunctorCompIso'_hom_app,
    restrictFunctorCompIso'_hom_app, restrictFunctorCompIso'_hom_app, restrictFunctor_map,
    LooseHom.comp_def, LooseHom.comp_def]
  change vcomp (vcomp (restrictCompIso' h.unop.1 fg.unop.1 fgh.unop.1 n h.unop.2 fg.unop.2
          fgh.unop.2 h3 h4).hom
        (restrictMap h.unop.1 h.unop.2
          (restrictCompIso' g.unop.1 f.unop.1 fg.unop.1 n g.unop.2 f.unop.2 fg.unop.2 hf hg).hom)
        (Category.id_comp _) (Category.id_comp _)) _ (Category.id_comp _) (Category.id_comp _) =
    vcomp (vcomp (restrictCompIso' gh.unop.1 f.unop.1 fgh.unop.1 n gh.unop.2 f.unop.2 fgh.unop.2
          h5 h6).hom
        (restrictCompIso' h.unop.1 g.unop.1 gh.unop.1 (restrict f.unop.1 n f.unop.2)
          h.unop.2 g.unop.2 gh.unop.2 h1 h2).hom
        (Category.id_comp _) (Category.id_comp _)) _ (Category.id_comp _) (Category.id_comp _)
  rw [restrictFunctorCompIso'_associativity_lhs f g h fg fgh n hf hg h3 h4,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left
      (restrictCompIso' gh.unop.1 f.unop.1 fgh.unop.1 n gh.unop.2 f.unop.2 fgh.unop.2 h5 h6).hom
      _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    ← PseudoDoubleCategory.vcomp_assoc (restrictCell h.unop.1 _ h.unop.2)
      (restrictCell g.unop.1 _ g.unop.2) (restrictCell f.unop.1 n f.unop.2)
      h1 h2 hf hg h5 h6 h3 h4,
    PseudoDoubleCategory.vcomp_assoc_globular_left
      (restrictCompIso' h.unop.1 g.unop.1 gh.unop.1 _ h.unop.2 g.unop.2 gh.unop.2 h1 h2).hom _ _,
    restrictCompIso'_hom_vcomp (hf := h1) (hg := h2),
    restrictCompIso'_hom_vcomp (hf := h5) (hg := h6)]

theorem restrictFunctorCompIso'_left_unitality {R S : (D × D)ᵒᵖ}
    (f : R ⟶ S) (hf : 𝟙 R ≫ f = f) (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' (𝟙 R) f f hf).hom.app n ≫
        (restrictFunctor f.unop.1 f.unop.2).map
          ((restrictFunctorIdIso R.unop.1 R.unop.2).hom.app n) =
      𝟙 _ := by
  apply IsCartesianCell.vcomp_ext (restrictCell f.unop.1 n f.unop.2)
    (Category.id_comp _) (Category.id_comp _)
  -- Normalize `restrictFunctorCompIso'`, `restrictFunctorIdIso`, and `LooseHom` endpoints.
  erw [restrictFunctorCompIso'_hom_app, restrictFunctor_map, restrictFunctorIdIso_hom_app,
    LooseHom.comp_def, LooseHom.id_def]
  change vcomp (vcomp (restrictCompIso' f.unop.1 (𝟙 R.unop.1) f.unop.1 n f.unop.2 (𝟙 R.unop.2)
          f.unop.2 (Category.comp_id _) (Category.comp_id _)).hom
        (restrictMap f.unop.1 f.unop.2 (restrictCell (𝟙 R.unop.1) n (𝟙 R.unop.2)))
        (Category.id_comp _) (Category.id_comp _))
      (restrictCell f.unop.1 n f.unop.2) (Category.id_comp _) (Category.id_comp _) =
    vcomp (cellId (restrict f.unop.1 n f.unop.2)) (restrictCell f.unop.1 n f.unop.2)
      (Category.id_comp _) (Category.id_comp _)
  rw [PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc _ _ (restrictCell f.unop.1 n f.unop.2)
      (f₂₃ := f.unop.1) (g₂₃ := f.unop.2) (f₁₂₃ := f.unop.1) (g₁₂₃ := f.unop.2),
    restrictMap_vcomp_restrictCell,
    restrictCompIso'_hom_vcomp (hf := Category.comp_id f.unop.1)
      (hg := Category.comp_id f.unop.2)]

theorem restrictFunctorCompIso'_right_unitality {R S : (D × D)ᵒᵖ}
    (f : R ⟶ S) (hf : f ≫ 𝟙 S = f) (n : LooseHom R.unop.1 R.unop.2) :
    (restrictFunctorCompIso' f (𝟙 S) f hf).hom.app n ≫
        (restrictFunctorIdIso S.unop.1 S.unop.2).hom.app
          ((restrictFunctor f.unop.1 f.unop.2).obj n) =
      𝟙 _ := by
  apply IsCartesianCell.vcomp_ext (restrictCell f.unop.1 n f.unop.2)
    (Category.id_comp _) (Category.id_comp _)
  -- Normalize `restrictFunctorCompIso'`, `restrictFunctorIdIso`, and `LooseHom` endpoints.
  erw [restrictFunctorCompIso'_hom_app, restrictFunctorIdIso_hom_app, LooseHom.comp_def,
    LooseHom.id_def]
  change vcomp (vcomp (restrictCompIso' (𝟙 S.unop.1) f.unop.1 f.unop.1 n (𝟙 S.unop.2) f.unop.2
          f.unop.2 (Category.id_comp _) (Category.id_comp _)).hom
        (restrictCell (𝟙 S.unop.1) (restrict f.unop.1 n f.unop.2) (𝟙 S.unop.2))
        (Category.id_comp _) (Category.id_comp _))
      (restrictCell f.unop.1 n f.unop.2) (Category.id_comp _) (Category.id_comp _) =
    vcomp (cellId (restrict f.unop.1 n f.unop.2)) (restrictCell f.unop.1 n f.unop.2)
      (Category.id_comp _) (Category.id_comp _)
  rw [PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc_right_globular_left _ _ _ (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)]
  exact restrictCompIso'_hom_vcomp (n := n) (hf := Category.id_comp f.unop.1)
    (hg := Category.id_comp f.unop.2)

/-- The restriction pseudofunctor `LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w}` sending `(a, b)` to
`LooseHom a b` and `(f, g)ᵒᵖ` to `restrictFunctor f g`. -/
-- Exposed so objects and maps reduce definitionally to `LooseHom` and `restrictFunctor`.
@[expose]
noncomputable def restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun R ↦ Cat.of (LooseHom R.unop.1 R.unop.2))
    (map := fun f ↦ restrictFunctor f.unop.1 f.unop.2)
    (mapId := fun R ↦ restrictFunctorIdIso R.unop.1 R.unop.2)
    (mapComp := fun f g fg hfg ↦ restrictFunctorCompIso' f g fg hfg)
    (fun f g h fg gh fgh hfg hgh hfgh n ↦
      restrictFunctorCompIso'_associativity f g h fg gh fgh hfg hgh hfgh
        (Category.comp_eq_of_comp_eq hfg hgh hfgh) n)
    (fun f n ↦ restrictFunctorCompIso'_left_unitality f (Category.id_comp f) n)
    (fun f n ↦ restrictFunctorCompIso'_right_unitality f (Category.comp_id f) n)

@[simp]
lemma restrictPseudofunctor_obj (R : LocallyDiscrete (D × D)ᵒᵖ) :
    (restrictPseudofunctor (D := D)).obj R = Cat.of (LooseHom R.as.unop.1 R.as.unop.2) :=
  rfl

@[simp]
lemma restrictPseudofunctor_map_toFunctor {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) :
    ((restrictPseudofunctor (D := D)).map f).toFunctor =
      restrictFunctor f.as.unop.1 f.as.unop.2 :=
  rfl

@[simp]
lemma restrictPseudofunctor_mapId_hom_toNatTrans_app (R : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor (D := D)).mapId R).hom.toNatTrans.app n =
      (restrictFunctorIdIso R.as.unop.1 R.as.unop.2).hom.app n :=
  rfl

@[simp]
lemma restrictPseudofunctor_mapId_inv_toNatTrans_app (R : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor (D := D)).mapId R).inv.toNatTrans.app n =
      (restrictFunctorIdIso R.as.unop.1 R.as.unop.2).inv.app n :=
  rfl

private lemma restrictCompIso'_rfl_hom_eq {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (n : Loose c d) (k : b' ⟶ b) (g : b ⟶ d) :
    (restrictCompIso' h f (h ≫ f) n k g (k ≫ g) rfl rfl).hom =
      (restrictCompIso h f n k g).hom := by
  have : IsCartesianCell
      (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl) :=
    isCartesianCell_vcomp_restrictCell h f (h ≫ f) n k g (k ≫ g) rfl rfl
  refine IsCartesianCell.vcomp_ext
    (vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl)
    (Category.id_comp _) (Category.id_comp _) ?_
  rw [restrictCompIso'_hom_vcomp, restrictCompIso_hom_vcomp]

private lemma restrictCompIso'_rfl_inv_eq {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (n : Loose c d) (k : b' ⟶ b) (g : b ⟶ d) :
    (restrictCompIso' h f (h ≫ f) n k g (k ≫ g) rfl rfl).inv =
      (restrictCompIso h f n k g).inv := by
  refine IsCartesianCell.vcomp_ext (restrictCell (h ≫ f) n (k ≫ g))
    (Category.id_comp _) (Category.id_comp _) ?_
  rw [restrictCompIso'_inv_vcomp, restrictCompIso_inv_vcomp]

@[simp]
lemma restrictPseudofunctor_mapComp_hom_toNatTrans_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor (D := D)).mapComp f g).hom.toNatTrans.app n =
      (restrictCompIso g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2).hom := by
  erw [LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app,
    restrictFunctorCompIso'_hom_app]
  · exact restrictCompIso'_rfl_hom_eq _ _ n _ _
  · intros; exact restrictFunctorCompIso'_associativity ..
  · intros; exact restrictFunctorCompIso'_left_unitality ..
  · intros; exact restrictFunctorCompIso'_right_unitality ..

@[simp]
lemma restrictPseudofunctor_mapComp_inv_toNatTrans_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor (D := D)).mapComp f g).inv.toNatTrans.app n =
      (restrictCompIso g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2).inv := by
  erw [LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app,
    restrictFunctorCompIso'_inv_app]
  · exact restrictCompIso'_rfl_inv_eq _ _ n _ _
  · intros; exact restrictFunctorCompIso'_associativity ..
  · intros; exact restrictFunctorCompIso'_left_unitality ..
  · intros; exact restrictFunctorCompIso'_right_unitality ..

private lemma restrictPseudofunctor_mapId'_hom_toNatTrans_app {R : LocallyDiscrete (D × D)ᵒᵖ}
    (e : R ⟶ R) (he : e = 𝟙 R) (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor (D := D)).mapId' e he).hom.toNatTrans.app n =
      eqToHom (by subst he; rfl) ≫ (restrictFunctorIdIso R.as.unop.1 R.as.unop.2).hom.app n := by
  subst he
  -- Clear `eqToHom` and `mapId'` modulo the unexposed `restrictPseudofunctor.obj` coercion.
  erw [eqToHom_refl, Category.id_comp, Pseudofunctor.mapId'_eq_mapId]
  rfl

private lemma restrictPseudofunctor_mapComp'_hom_toNatTrans_app_gen
    {R S T : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor (D := D)).mapComp' f g fg hfg).hom.toNatTrans.app n =
      (restrictCompIso' g.as.unop.1 f.as.unop.1 fg.as.unop.1 n g.as.unop.2 f.as.unop.2
        fg.as.unop.2 (congrArg (fun φ ↦ φ.as.unop.1) hfg)
        (congrArg (fun φ ↦ φ.as.unop.2) hfg)).hom := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp, restrictPseudofunctor_mapComp_hom_toNatTrans_app]
  exact (restrictCompIso'_rfl_hom_eq _ _ n _ _).symm

private lemma restrictPseudofunctor_mapComp'_inv_toNatTrans_app_gen
    {R S T : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    ((restrictPseudofunctor (D := D)).mapComp' f g fg hfg).inv.toNatTrans.app n =
      (restrictCompIso' g.as.unop.1 f.as.unop.1 fg.as.unop.1 n g.as.unop.2 f.as.unop.2
        fg.as.unop.2 (congrArg (fun φ ↦ φ.as.unop.1) hfg)
        (congrArg (fun φ ↦ φ.as.unop.2) hfg)).inv := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp, restrictPseudofunctor_mapComp_inv_toNatTrans_app]
  exact (restrictCompIso'_rfl_inv_eq _ _ n _ _).symm

/-- Canonical globular isomorphism comparing `extend f' m g'` with `extend h (extend f m g) k`
along arbitrary factorizations `f ≫ h = f'` and `g ≫ k = g'`. -/
noncomputable def extendCompIso' {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (f' : a ⟶ e) (m : Loose a b)
    (g : b ⟶ d) (k : d ⟶ e') (g' : b ⟶ e')
    (hf : f ≫ h = f') (hg : g ≫ k = g') :
    GlobularIso (extend f' m g') (extend h (extend f m g) k) :=
  let E₁ := Extension.ofIsOpcartesianCell (extendCell f m g)
  let E₂ : Extension h (extend f m g) k :=
    Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k)
  let E := Extension.ofIsOpcartesianCell (extendCell f' m g')
  Extension.compIso E₁ E₂ E hf hg

theorem extendCell_vcomp_extendCompIso'_hom {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (f' : a ⟶ e) (m : Loose a b)
    (g : b ⟶ d) (k : d ⟶ e') (g' : b ⟶ e')
    (hf : f ≫ h = f') (hg : g ≫ k = g') :
    vcomp (extendCell f' m g') (extendCompIso' f h f' m g k g' hf hg).hom
        (Category.comp_id f') (Category.comp_id g') =
      vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg := by
  let E₁ := Extension.ofIsOpcartesianCell (extendCell f m g)
  let E₂ : Extension h (extend f m g) k :=
    Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k)
  let E := Extension.ofIsOpcartesianCell (extendCell f' m g')
  exact Extension.cell_vcomp_compIso_hom E₁ E₂ E hf hg

theorem extendCell_vcomp_extendCompIso'_inv {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (f' : a ⟶ e) (m : Loose a b)
    (g : b ⟶ d) (k : d ⟶ e') (g' : b ⟶ e')
    (hf : f ≫ h = f') (hg : g ≫ k = g') :
    vcomp (vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg)
        (extendCompIso' f h f' m g k g' hf hg).inv
        (Category.comp_id f') (Category.comp_id g') =
      extendCell f' m g' := by
  let E₁ := Extension.ofIsOpcartesianCell (extendCell f m g)
  let E₂ : Extension h (extend f m g) k :=
    Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k)
  let E := Extension.ofIsOpcartesianCell (extendCell f' m g')
  exact Extension.cell_vcomp_compIso_inv E₁ E₂ E hf hg

theorem extendFunctorCompIso'_naturality {R S T : D × D}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    {m m' : LooseHom R.1 R.2} (α : m ⟶ m') :
    (extendFunctor fg.1 fg.2).map α ≫
        (extendCompIso' f.1 g.1 fg.1 m' f.2 g.2 fg.2
          (congrArg Prod.fst hfg) (congrArg Prod.snd hfg)).hom =
      (extendCompIso' f.1 g.1 fg.1 m f.2 g.2 fg.2
          (congrArg Prod.fst hfg) (congrArg Prod.snd hfg)).hom ≫
        (extendFunctor f.1 f.2 ⋙ extendFunctor g.1 g.2).map α := by
  have hf := congrArg Prod.fst hfg
  have hg := congrArg Prod.snd hfg
  apply IsOpcartesianCell.vcomp_ext (extendCell fg.1 m fg.2)
    (Category.comp_id fg.1) (Category.comp_id fg.2)
  -- Normalize `extendFunctor` and `LooseHom.comp` endpoints for `vcomp_assoc`.
  erw [extendFunctor_map, Functor.comp_map, extendFunctor_map, extendFunctor_map,
    LooseHom.comp_def, LooseHom.comp_def]
  change vcomp (extendCell fg.1 m fg.2)
      (vcomp (extendMap fg.1 fg.2 α)
        (extendCompIso' f.1 g.1 fg.1 m' f.2 g.2 fg.2 hf hg).hom
        (Category.id_comp _) (Category.id_comp _))
      (Category.comp_id _) (Category.comp_id _) =
    vcomp (extendCell fg.1 m fg.2)
      (vcomp (extendCompIso' f.1 g.1 fg.1 m f.2 g.2 fg.2 hf hg).hom
        (extendMap g.1 g.2 (extendMap f.1 f.2 α))
        (Category.id_comp _) (Category.id_comp _))
      (Category.comp_id _) (Category.comp_id _)
  rw [← PseudoDoubleCategory.vcomp_assoc (extendCell fg.1 m fg.2)
      (extendMap fg.1 fg.2 α) (extendCompIso' _ _ _ m' _ _ _ hf hg).hom
      (f₁₂ := fg.1) (g₁₂ := fg.2) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _) (f₁₂₃ := fg.1) (g₁₂₃ := fg.2),
    extendCell_vcomp_extendMap,
    PseudoDoubleCategory.vcomp_assoc α (extendCell fg.1 m' fg.2) _
      (f₂₃ := fg.1) (g₂₃ := fg.2) (f₁₂₃ := fg.1) (g₁₂₃ := fg.2),
    extendCell_vcomp_extendCompIso'_hom (hf := hf) (hg := hg),
    ← PseudoDoubleCategory.vcomp_assoc (extendCell fg.1 m fg.2)
      (extendCompIso' _ _ _ m _ _ _ hf hg).hom _
      (f₁₂ := fg.1) (g₁₂ := fg.2) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _) (f₁₂₃ := fg.1) (g₁₂₃ := fg.2),
    extendCell_vcomp_extendCompIso'_hom (hf := hf) (hg := hg),
    PseudoDoubleCategory.vcomp_assoc (extendCell f.1 m f.2) (extendCell g.1 _ g.2) _
      (f₂₃ := g.1) (g₂₃ := g.2) (f₁₂₃ := fg.1) (g₁₂₃ := fg.2),
    extendCell_vcomp_extendMap,
    PseudoDoubleCategory.vcomp_assoc_globular_middle (extendCell f.1 m f.2)
      (extendMap f.1 f.2 α) (extendCell g.1 (extend f.1 m' f.2) g.2)
      (Category.id_comp _) (Category.id_comp _) hf hg,
    extendCell_vcomp_extendMap, PseudoDoubleCategory.vcomp_assoc_right_globular_left]

/-- Natural isomorphism `extendFunctor fg.1 fg.2 ≅ extendFunctor f.1 f.2 ⋙ extendFunctor g.1 g.2`
for an arbitrary factorization `f ≫ g = fg`. -/
noncomputable def extendFunctorCompIso' {R S T : D × D}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg) :
    extendFunctor fg.1 fg.2 ≅ extendFunctor f.1 f.2 ⋙ extendFunctor g.1 g.2 :=
  NatIso.ofComponents
    (fun m ↦ (extendCompIso' f.1 g.1 fg.1 m f.2 g.2 fg.2
      (congrArg Prod.fst hfg) (congrArg Prod.snd hfg)).toIso)
    fun α ↦ by
      -- Unfold `GlobularIso.toIso` on the unexposed extension functor endpoints.
      erw [GlobularIso.toIso_hom, GlobularIso.toIso_hom]
      exact extendFunctorCompIso'_naturality f g fg hfg α

@[simp]
theorem extendFunctorCompIso'_hom_app {R S T : D × D}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' f g fg hfg).hom.app m =
      (extendCompIso' f.1 g.1 fg.1 m f.2 g.2 fg.2
        (congrArg Prod.fst hfg) (congrArg Prod.snd hfg)).hom := by
  -- Match the component through the dependent `extendFunctor` object types.
  erw [extendFunctorCompIso', NatIso.ofComponents_hom_app _ _ m, GlobularIso.toIso_hom]

@[simp]
theorem extendFunctorCompIso'_inv_app {R S T : D × D}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' f g fg hfg).inv.app m =
      (extendCompIso' f.1 g.1 fg.1 m f.2 g.2 fg.2
        (congrArg Prod.fst hfg) (congrArg Prod.snd hfg)).inv := by
  -- Match the component through the dependent `extendFunctor` object types.
  erw [extendFunctorCompIso', NatIso.ofComponents_inv_app _ _ m, GlobularIso.toIso_inv]

theorem extendFunctorCompIso'_associativity_lhs {R S T U : D × D}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) (fg : R ⟶ T) (fgh : R ⟶ U)
    (m : LooseHom R.1 R.2)
    (hf : (f ≫ g).1 = fg.1) (hg : (f ≫ g).2 = fg.2)
    (h3 : (fg ≫ h).1 = fgh.1) (h4 : (fg ≫ h).2 = fgh.2) :
    vcomp (extendCell fgh.1 m fgh.2)
        (vcomp (extendCompIso' fg.1 h.1 fgh.1 m fg.2 h.2 fgh.2 h3 h4).hom
          (extendMap h.1 h.2 (extendCompIso' f.1 g.1 fg.1 m f.2 g.2 fg.2 hf hg).hom)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp (extendCell f.1 m f.2) (extendCell g.1 _ g.2) hf hg)
        (extendCell h.1 _ h.2) h3 h4 := by
  rw [← PseudoDoubleCategory.vcomp_assoc (extendCell fgh.1 m fgh.2)
      (extendCompIso' _ _ _ _ _ _ _ h3 h4).hom _
      (f₁₂ := fgh.1) (g₁₂ := fgh.2) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _)
      (f₁₂₃ := fgh.1) (g₁₂₃ := fgh.2),
    extendCell_vcomp_extendCompIso'_hom (hf := h3) (hg := h4),
    PseudoDoubleCategory.vcomp_assoc_right_globular_right (extendCell fg.1 m fg.2)
      (extendCell h.1 _ h.2) _ h3 h4 (Category.comp_id _) (Category.comp_id _),
    extendCell_vcomp_extendMap,
    PseudoDoubleCategory.vcomp_assoc_globular_middle (extendCell fg.1 m fg.2)
      (extendCompIso' _ _ _ _ _ _ _ hf hg).hom (extendCell h.1 _ h.2)
      (Category.id_comp _) (Category.id_comp _) h3 h4,
    extendCell_vcomp_extendCompIso'_hom (hf := hf) (hg := hg)]

theorem extendFunctorCompIso'_associativity {R S T U : D × D}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U)
    (fg : R ⟶ T) (gh : S ⟶ U) (fgh : R ⟶ U)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' fg h fgh hfgh).hom.app m ≫
        (extendFunctor h.1 h.2).map ((extendFunctorCompIso' f g fg hfg).hom.app m) =
      (extendFunctorCompIso' f gh fgh hfgh').hom.app m ≫
        (extendFunctorCompIso' g h gh hgh).hom.app ((extendFunctor f.1 f.2).obj m) := by
  have hf := congrArg Prod.fst hfg; have hg := congrArg Prod.snd hfg
  have h1 := congrArg Prod.fst hgh; have h2 := congrArg Prod.snd hgh
  have h3 := congrArg Prod.fst hfgh; have h4 := congrArg Prod.snd hfgh
  have h5 := congrArg Prod.fst hfgh'; have h6 := congrArg Prod.snd hfgh'
  refine IsOpcartesianCell.vcomp_ext (extendCell fgh.1 m fgh.2)
    (Category.comp_id _) (Category.comp_id _) ?_
  -- Normalize `extendFunctorCompIso'` and `LooseHom.comp` endpoints for `vcomp_assoc`.
  erw [extendFunctorCompIso'_hom_app, extendFunctorCompIso'_hom_app,
    extendFunctorCompIso'_hom_app, extendFunctorCompIso'_hom_app, extendFunctor_map,
    LooseHom.comp_def, LooseHom.comp_def]
  change vcomp (extendCell fgh.1 m fgh.2)
      (vcomp (extendCompIso' fg.1 h.1 fgh.1 m fg.2 h.2 fgh.2 h3 h4).hom
        (extendMap h.1 h.2 (extendCompIso' f.1 g.1 fg.1 m f.2 g.2 fg.2 hf hg).hom)
        (Category.id_comp _) (Category.id_comp _))
      (Category.comp_id _) (Category.comp_id _) =
    vcomp (extendCell fgh.1 m fgh.2)
      (vcomp (extendCompIso' f.1 gh.1 fgh.1 m f.2 gh.2 fgh.2 h5 h6).hom
        (extendCompIso' g.1 h.1 gh.1 (extend f.1 m f.2) g.2 h.2 gh.2 h1 h2).hom
        (Category.id_comp _) (Category.id_comp _))
      (Category.comp_id _) (Category.comp_id _)
  rw [extendFunctorCompIso'_associativity_lhs f g h fg fgh m hf hg h3 h4,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell fgh.1 m fgh.2)
      (extendCompIso' _ _ _ _ _ _ _ h5 h6).hom _
      (f₁₂ := fgh.1) (g₁₂ := fgh.2) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _) (f₁₂₃ := fgh.1) (g₁₂₃ := fgh.2),
    extendCell_vcomp_extendCompIso'_hom (hf := h5) (hg := h6),
    PseudoDoubleCategory.vcomp_assoc (extendCell f.1 m f.2) (extendCell gh.1 _ gh.2) _
      (f₂₃ := gh.1) (g₂₃ := gh.2) (f₁₂₃ := fgh.1) (g₁₂₃ := fgh.2),
    extendCell_vcomp_extendCompIso'_hom (hf := h1) (hg := h2),
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f.1 m f.2) (extendCell g.1 _ g.2)
      (extendCell h.1 _ h.2) hf hg h1 h2 h3 h4 h5 h6]

theorem extendFunctorCompIso'_left_unitality {R S : D × D}
    (f : R ⟶ S) (hf : 𝟙 R ≫ f = f) (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' (𝟙 R) f f hf).hom.app m ≫
        (extendFunctor f.1 f.2).map ((extendFunctorIdIso R.1 R.2).symm.hom.app m) =
      𝟙 _ := by
  apply IsOpcartesianCell.vcomp_ext (extendCell f.1 m f.2)
    (Category.comp_id _) (Category.comp_id _)
  -- Normalize `extendFunctorCompIso'`, `extendFunctorIdIso`, and `LooseHom` endpoints.
  erw [extendFunctorCompIso'_hom_app, extendFunctor_map, Iso.symm_hom, extendFunctorIdIso_inv_app,
    LooseHom.comp_def, LooseHom.id_def]
  change vcomp (extendCell f.1 m f.2)
      (vcomp (extendCompIso' (𝟙 R.1) f.1 f.1 m (𝟙 R.2) f.2 f.2
          (Category.id_comp _) (Category.id_comp _)).hom
        (extendMap f.1 f.2 (IsOpcartesianCell.desc (extendCell (𝟙 R.1) m (𝟙 R.2))
          (cellId m) (Category.id_comp _) (Category.id_comp _)))
        (Category.id_comp _) (Category.id_comp _))
      (Category.comp_id _) (Category.comp_id _) =
    vcomp (extendCell f.1 m f.2) (cellId (extend f.1 m f.2))
      (Category.comp_id _) (Category.comp_id _)
  rw [PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f.1 m f.2)
      (extendCompIso' _ _ _ _ _ _ _ (Category.id_comp f.1) (Category.id_comp f.2)).hom _
      (f₁₂ := f.1) (g₁₂ := f.2) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _) (f₁₂₃ := f.1) (g₁₂₃ := f.2),
    extendCell_vcomp_extendCompIso'_hom (hf := Category.id_comp f.1)
      (hg := Category.id_comp f.2),
    PseudoDoubleCategory.vcomp_assoc _ (extendCell f.1 _ f.2) _
      (f₂₃ := f.1) (g₂₃ := f.2) (f₁₂₃ := f.1) (g₁₂₃ := f.2),
    extendCell_vcomp_extendMap,
    PseudoDoubleCategory.vcomp_assoc_globular_middle (extendCell (𝟙 R.1) m (𝟙 R.2)) _
      (extendCell f.1 m f.2) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _),
    show vcomp (extendCell (𝟙 R.1) m (𝟙 R.2))
        (IsOpcartesianCell.desc (extendCell (𝟙 R.1) m (𝟙 R.2)) (cellId m)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) = cellId m from
      IsOpcartesianCell.vcomp_desc _ (cellId m) _ _,
    PseudoDoubleCategory.id_vcomp]

theorem extendFunctorCompIso'_right_unitality {R S : D × D}
    (f : R ⟶ S) (hf : f ≫ 𝟙 S = f) (m : LooseHom R.1 R.2) :
    (extendFunctorCompIso' f (𝟙 S) f hf).hom.app m ≫
        (extendFunctorIdIso S.1 S.2).symm.hom.app ((extendFunctor f.1 f.2).obj m) =
      𝟙 _ := by
  apply IsOpcartesianCell.vcomp_ext (extendCell f.1 m f.2)
    (Category.comp_id _) (Category.comp_id _)
  -- Normalize `extendFunctorCompIso'`, `extendFunctorIdIso`, and `LooseHom` endpoints.
  erw [extendFunctorCompIso'_hom_app, Iso.symm_hom, extendFunctorIdIso_inv_app, LooseHom.comp_def,
    LooseHom.id_def]
  change vcomp (extendCell f.1 m f.2)
      (vcomp (extendCompIso' f.1 (𝟙 S.1) f.1 m f.2 (𝟙 S.2) f.2
          (Category.comp_id _) (Category.comp_id _)).hom
        (IsOpcartesianCell.desc (extendCell (𝟙 S.1) (extend f.1 m f.2) (𝟙 S.2))
          (cellId (extend f.1 m f.2)) (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _))
      (Category.comp_id _) (Category.comp_id _) =
    vcomp (extendCell f.1 m f.2) (cellId (extend f.1 m f.2))
      (Category.comp_id _) (Category.comp_id _)
  rw [PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_assoc (extendCell f.1 m f.2)
      (extendCompIso' _ _ _ _ _ _ _ (Category.comp_id f.1) (Category.comp_id f.2)).hom _
      (f₁₂ := f.1) (g₁₂ := f.2) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _) (f₁₂₃ := f.1) (g₁₂₃ := f.2),
    extendCell_vcomp_extendCompIso'_hom (hf := Category.comp_id f.1)
      (hg := Category.comp_id f.2),
    PseudoDoubleCategory.vcomp_assoc_right_globular_right (extendCell f.1 m f.2)
      (extendCell (𝟙 S.1) (extend f.1 m f.2) (𝟙 S.2)) _
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
    show vcomp (extendCell (𝟙 S.1) (extend f.1 m f.2) (𝟙 S.2))
        (IsOpcartesianCell.desc (extendCell (𝟙 S.1) (extend f.1 m f.2) (𝟙 S.2))
          (cellId (extend f.1 m f.2)) (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.comp_id _) = cellId (extend f.1 m f.2) from
      IsOpcartesianCell.vcomp_desc _ (cellId (extend f.1 m f.2)) _ _,
    PseudoDoubleCategory.vcomp_id]

/-- The extension pseudofunctor `LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w}` sending `(a, b)` to
`LooseHom a b` and `(f, g)` to `extendFunctor f g`. -/
-- Exposed so objects and maps reduce definitionally to `LooseHom` and `extendFunctor`.
@[expose]
noncomputable def extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun R ↦ Cat.of (LooseHom R.1 R.2))
    (map := fun f ↦ extendFunctor f.1 f.2)
    (mapId := fun R ↦ (extendFunctorIdIso R.1 R.2).symm)
    (mapComp := fun f g fg hfg ↦ extendFunctorCompIso' f g fg hfg)
    (fun f g h fg gh fgh hfg hgh hfgh m ↦
      extendFunctorCompIso'_associativity f g h fg gh fgh hfg hgh hfgh
        (Category.comp_eq_of_comp_eq hfg hgh hfgh) m)
    (fun f m ↦ extendFunctorCompIso'_left_unitality f (Category.id_comp f) m)
    (fun f m ↦ extendFunctorCompIso'_right_unitality f (Category.comp_id f) m)

@[simp]
lemma extendPseudofunctor_obj (R : LocallyDiscrete (D × D)) :
    (extendPseudofunctor (D := D)).obj R = Cat.of (LooseHom R.as.1 R.as.2) :=
  rfl

@[simp]
lemma extendPseudofunctor_map_toFunctor {R S : LocallyDiscrete (D × D)} (f : R ⟶ S) :
    ((extendPseudofunctor (D := D)).map f).toFunctor = extendFunctor f.as.1 f.as.2 :=
  rfl

@[simp]
lemma extendPseudofunctor_mapId_hom_toNatTrans_app (R : LocallyDiscrete (D × D))
    (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor (D := D)).mapId R).hom.toNatTrans.app m =
      (extendFunctorIdIso R.as.1 R.as.2).inv.app m :=
  rfl

@[simp]
lemma extendPseudofunctor_mapId_inv_toNatTrans_app (R : LocallyDiscrete (D × D))
    (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor (D := D)).mapId R).inv.toNatTrans.app m =
      (extendFunctorIdIso R.as.1 R.as.2).hom.app m :=
  rfl

private lemma isOpcartesianCell_vcomp_extendCell {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (f' : a ⟶ e) (m : Loose a b)
    (g : b ⟶ d) (k : d ⟶ e') (g' : b ⟶ e') (hf : f ≫ h = f') (hg : g ≫ k = g') :
    IsOpcartesianCell (vcomp (extendCell f m g) (extendCell h (extend f m g) k) hf hg) :=
  let E₁ := Extension.ofIsOpcartesianCell (extendCell f m g)
  let E₂ : Extension h (extend f m g) k :=
    Extension.ofIsOpcartesianCell (extendCell h (extend f m g) k)
  (E₁.comp E₂ hf hg).isOpcartesianCell

private lemma extendCompIso'_rfl_hom_eq {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (m : Loose a b) (g : b ⟶ d) (k : d ⟶ e') :
    (extendCompIso' f h (f ≫ h) m g k (g ≫ k) rfl rfl).hom =
      (extendCompIso f h m g k).hom := by
  refine IsOpcartesianCell.vcomp_ext (extendCell (f ≫ h) m (g ≫ k))
    (Category.comp_id _) (Category.comp_id _) ?_
  rw [extendCell_vcomp_extendCompIso'_hom, extendCell_vcomp_extendCompIso_hom]

private lemma extendCompIso'_rfl_inv_eq {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (m : Loose a b) (g : b ⟶ d) (k : d ⟶ e') :
    (extendCompIso' f h (f ≫ h) m g k (g ≫ k) rfl rfl).inv =
      (extendCompIso f h m g k).inv := by
  have : IsOpcartesianCell (vcomp (extendCell f m g) (extendCell h (extend f m g) k) rfl rfl) :=
    isOpcartesianCell_vcomp_extendCell f h (f ≫ h) m g k (g ≫ k) rfl rfl
  refine IsOpcartesianCell.vcomp_ext
    (vcomp (extendCell f m g) (extendCell h (extend f m g) k) rfl rfl)
    (Category.comp_id _) (Category.comp_id _) ?_
  rw [extendCell_vcomp_extendCompIso'_inv, extendCell_vcomp_extendCompIso_inv]

@[simp]
lemma extendPseudofunctor_mapComp_hom_toNatTrans_app {R S T : LocallyDiscrete (D × D)}
    (f : R ⟶ S) (g : S ⟶ T) (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor (D := D)).mapComp f g).hom.toNatTrans.app m =
      (extendCompIso f.as.1 g.as.1 m f.as.2 g.as.2).hom := by
  erw [LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app,
    extendFunctorCompIso'_hom_app]
  · exact extendCompIso'_rfl_hom_eq _ _ m _ _
  · intros; exact extendFunctorCompIso'_associativity ..
  · intros; exact extendFunctorCompIso'_left_unitality ..
  · intros; exact extendFunctorCompIso'_right_unitality ..

@[simp]
lemma extendPseudofunctor_mapComp_inv_toNatTrans_app {R S T : LocallyDiscrete (D × D)}
    (f : R ⟶ S) (g : S ⟶ T) (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor (D := D)).mapComp f g).inv.toNatTrans.app m =
      (extendCompIso f.as.1 g.as.1 m f.as.2 g.as.2).inv := by
  erw [LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app,
    extendFunctorCompIso'_inv_app]
  · exact extendCompIso'_rfl_inv_eq _ _ m _ _
  · intros; exact extendFunctorCompIso'_associativity ..
  · intros; exact extendFunctorCompIso'_left_unitality ..
  · intros; exact extendFunctorCompIso'_right_unitality ..

private lemma extendPseudofunctor_mapId'_hom_toNatTrans_app {R : LocallyDiscrete (D × D)}
    (e : R ⟶ R) (he : e = 𝟙 R) (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor (D := D)).mapId' e he).hom.toNatTrans.app m =
      eqToHom (by subst he; rfl) ≫ (extendFunctorIdIso R.as.1 R.as.2).inv.app m := by
  subst he
  -- Clear `eqToHom` and `mapId'` modulo the unexposed `extendPseudofunctor.obj` coercion.
  erw [eqToHom_refl, Category.id_comp, Pseudofunctor.mapId'_eq_mapId]
  rfl

private lemma extendPseudofunctor_mapComp'_hom_toNatTrans_app_gen
    {R S T : LocallyDiscrete (D × D)} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor (D := D)).mapComp' f g fg hfg).hom.toNatTrans.app m =
      (extendCompIso' f.as.1 g.as.1 fg.as.1 m f.as.2 g.as.2 fg.as.2
        (congrArg (fun φ ↦ φ.as.1) hfg) (congrArg (fun φ ↦ φ.as.2) hfg)).hom := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp, extendPseudofunctor_mapComp_hom_toNatTrans_app]
  exact (extendCompIso'_rfl_hom_eq _ _ m _ _).symm

private lemma extendPseudofunctor_mapComp'_inv_toNatTrans_app_gen
    {R S T : LocallyDiscrete (D × D)} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (hfg : f ≫ g = fg)
    (m : LooseHom R.as.1 R.as.2) :
    ((extendPseudofunctor (D := D)).mapComp' f g fg hfg).inv.toNatTrans.app m =
      (extendCompIso' f.as.1 g.as.1 fg.as.1 m f.as.2 g.as.2 fg.as.2
        (congrArg (fun φ ↦ φ.as.1) hfg) (congrArg (fun φ ↦ φ.as.2) hfg)).inv := by
  subst hfg
  rw [Pseudofunctor.mapComp'_eq_mapComp, extendPseudofunctor_mapComp_inv_toNatTrans_app]
  exact (extendCompIso'_rfl_inv_eq _ _ m _ _).symm

end PseudofunctorConstruction

section CommSq

variable {a' a c' c b' b d' d : D}
  {h : a' ⟶ a} {f : a' ⟶ c'} {p : a ⟶ c} {u : c' ⟶ c}
  {k : b' ⟶ b} {g : b' ⟶ d'} {q : b ⟶ d} {v : d' ⟶ d}

/-- Canonical natural isomorphism `restrictFunctor u v ⋙ restrictFunctor f g ≅
restrictFunctor p q ⋙ restrictFunctor h k` associated to a pair of commutative tight squares
`h ≫ p = f ≫ u` and `k ≫ q = g ≫ v`. -/
noncomputable def restrictCommSqIso (s : CommSq h f p u) (t : CommSq k g q v) :
    restrictFunctor u v ⋙ restrictFunctor f g ≅
      restrictFunctor p q ⋙ restrictFunctor h k :=
  (restrictFunctorCompIso' (CategoryTheory.Prod.mkHom u v).op
      (CategoryTheory.Prod.mkHom f g).op (CategoryTheory.Prod.mkHom (h ≫ p) (k ≫ q)).op
      (Quiver.Hom.unop_inj (Prod.ext s.w.symm t.w.symm))).symm ≪≫
    restrictFunctorCompIso' (CategoryTheory.Prod.mkHom p q).op
      (CategoryTheory.Prod.mkHom h k).op (CategoryTheory.Prod.mkHom (h ≫ p) (k ≫ q)).op rfl

@[simp]
theorem restrictCommSqIso_hom_app (s : CommSq h f p u) (t : CommSq k g q v)
    (n : LooseHom c d) :
    (restrictCommSqIso s t).hom.app n =
      (restrictCompIso' f u (h ≫ p) n g v (k ≫ q) s.w.symm t.w.symm).inv ≫
        (restrictCompIso h p n k q).hom := by
  dsimp only [restrictCommSqIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  -- Unfold `restrictFunctorCompIso'` and identify `restrictCompIso'` with `restrictCompIso`.
  erw [restrictFunctorCompIso'_inv_app, restrictFunctorCompIso'_hom_app]
  exact congrArg (_ ≫ ·) (restrictCompIso'_rfl_hom_eq h p n k q)

/-- Characterization of `(restrictCommSqIso s t).hom.app n` by pasting with the defining
cartesian cells. -/
theorem restrictCommSqIso_hom_app_vcomp (s : CommSq h f p u) (t : CommSq k g q v)
    (n : LooseHom c d) :
    vcomp ((restrictCommSqIso s t).hom.app n)
        (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl)
        (Category.id_comp (h ≫ p)) (Category.id_comp (k ≫ q)) =
      vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) s.w.symm t.w.symm := by
  -- Expand `restrictCommSqIso_hom_app` and `LooseHom.comp` endpoints for `vcomp_assoc`.
  erw [restrictCommSqIso_hom_app, LooseHom.comp_def]
  change vcomp (vcomp (restrictCompIso' f u (h ≫ p) n g v (k ≫ q) s.w.symm t.w.symm).inv
        (restrictCompIso h p n k q).hom (Category.id_comp _) (Category.id_comp _))
      (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl)
      (Category.id_comp _) (Category.id_comp _) =
    vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) s.w.symm t.w.symm
  rw [PseudoDoubleCategory.vcomp_assoc _ (restrictCompIso h p n k q).hom _
      (f₂₃ := h ≫ p) (g₂₃ := k ≫ q) (f₁₂₃ := h ≫ p) (g₁₂₃ := k ≫ q),
    restrictCompIso_hom_vcomp, restrictCompIso'_inv_vcomp (hf := s.w.symm) (hg := t.w.symm)]

/-- Uniqueness of `(restrictCommSqIso s t).hom.app n`. -/
theorem restrictCommSqIso_hom_app_uniq (s : CommSq h f p u) (t : CommSq k g q v)
    (n : LooseHom c d)
    (β : Globular (restrict f (restrict u n v) g) (restrict h (restrict p n q) k))
    (hβ : vcomp β (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl)
        (Category.id_comp (h ≫ p)) (Category.id_comp (k ≫ q)) =
      vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) s.w.symm t.w.symm) :
    β = (restrictCommSqIso s t).hom.app n := by
  have : IsCartesianCell
      (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl) :=
    isCartesianCell_vcomp_restrictCell h p (h ≫ p) n k q (k ≫ q) rfl rfl
  refine IsCartesianCell.vcomp_ext
    (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl)
    (Category.id_comp _) (Category.id_comp _) ?_
  exact hβ.trans (restrictCommSqIso_hom_app_vcomp s t n).symm

/-- `restrictCommSqIso s t` equals `Pseudofunctor.isoMapOfCommSq` of `restrictPseudofunctor`. -/
theorem restrictPseudofunctor_isoMapOfCommSq (s : CommSq h f p u) (t : CommSq k g q v) :
    let sq : CommSq (CategoryTheory.Prod.mkHom u v).op (CategoryTheory.Prod.mkHom p q).op
        (CategoryTheory.Prod.mkHom f g).op (CategoryTheory.Prod.mkHom h k).op :=
      ⟨by exact Quiver.Hom.unop_inj (Prod.ext s.w.symm t.w.symm)⟩
    Cat.Hom.toNatIso ((restrictPseudofunctor (D := D)).isoMapOfCommSq sq.toLoc) =
      restrictCommSqIso s t := by
  intro sq
  ext n
  dsimp only [Cat.Hom.toNatIso, NatIso.ofComponents_hom_app]
  -- Expand `isoMapOfCommSq` via the common diagonal `(h ≫ p, k ≫ q)` to match `restrictCommSqIso`.
  erw [Pseudofunctor.isoMapOfCommSq_eq (F := restrictPseudofunctor (D := D)) sq.toLoc
      (CategoryTheory.Prod.mkHom (h ≫ p) (k ≫ q)).op.toLoc
      ((Quiver.Hom.comp_toLoc _ _).trans
        (congrArg Quiver.Hom.toLoc (Quiver.Hom.unop_inj (Prod.ext s.w.symm t.w.symm)))),
    Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
    restrictPseudofunctor_mapComp'_inv_toNatTrans_app_gen,
    restrictPseudofunctor_mapComp'_hom_toNatTrans_app_gen,
    restrictCompIso'_rfl_hom_eq, restrictCommSqIso_hom_app]
  rfl

theorem restrictPseudofunctor_isoMapOfCommSq_hom_app (s : CommSq h f p u) (t : CommSq k g q v)
    (sq : CommSq (CategoryTheory.Prod.mkHom u v).op (CategoryTheory.Prod.mkHom p q).op
        (CategoryTheory.Prod.mkHom f g).op (CategoryTheory.Prod.mkHom h k).op)
    (n : LooseHom c d) :
    ((restrictPseudofunctor (D := D)).isoMapOfCommSq sq.toLoc).hom.toNatTrans.app n =
      (restrictCommSqIso s t).hom.app n :=
  congrArg (fun φ ↦ φ.hom.app n) (restrictPseudofunctor_isoMapOfCommSq s t)

/-- Canonical natural isomorphism `extendFunctor h k ⋙ extendFunctor p q ≅
extendFunctor f g ⋙ extendFunctor u v` associated to a pair of commutative tight squares
`h ≫ p = f ≫ u` and `k ≫ q = g ≫ v`. -/
noncomputable def extendCommSqIso (s : CommSq h f p u) (t : CommSq k g q v) :
    extendFunctor h k ⋙ extendFunctor p q ≅
      extendFunctor f g ⋙ extendFunctor u v :=
  (extendFunctorCompIso' (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom p q)
      (CategoryTheory.Prod.mkHom (f ≫ u) (g ≫ v)) (Prod.ext s.w t.w)).symm ≪≫
    extendFunctorCompIso' (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom u v)
      (CategoryTheory.Prod.mkHom (f ≫ u) (g ≫ v)) rfl

@[simp]
theorem extendCommSqIso_hom_app (s : CommSq h f p u) (t : CommSq k g q v)
    (m : LooseHom a' b') :
    (extendCommSqIso s t).hom.app m =
      (extendCompIso' h p (f ≫ u) m k q (g ≫ v) s.w t.w).inv ≫
        (extendCompIso f u m g v).hom := by
  dsimp only [extendCommSqIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  -- Unfold `extendFunctorCompIso'` and identify `extendCompIso'` with `extendCompIso`.
  erw [extendFunctorCompIso'_inv_app, extendFunctorCompIso'_hom_app]
  exact congrArg (_ ≫ ·) (extendCompIso'_rfl_hom_eq f u m g v)

/-- Characterization of `(extendCommSqIso s t).hom.app m` by pasting with the defining
opcartesian cells. -/
theorem extendCommSqIso_hom_app_vcomp (s : CommSq h f p u) (t : CommSq k g q v)
    (m : LooseHom a' b') :
    vcomp (vcomp (extendCell h m k) (extendCell p (extend h m k) q) s.w t.w)
        ((extendCommSqIso s t).hom.app m)
        (Category.comp_id (f ≫ u)) (Category.comp_id (g ≫ v)) =
      vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl := by
  -- Expand `extendCommSqIso_hom_app` and `LooseHom.comp` endpoints for `vcomp_assoc`.
  erw [extendCommSqIso_hom_app, LooseHom.comp_def]
  change vcomp (vcomp (extendCell h m k) (extendCell p (extend h m k) q) s.w t.w)
      (vcomp (extendCompIso' h p (f ≫ u) m k q (g ≫ v) s.w t.w).inv (extendCompIso f u m g v).hom
        (Category.id_comp _) (Category.id_comp _))
      (Category.comp_id _) (Category.comp_id _) =
    vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl
  rw [← PseudoDoubleCategory.vcomp_assoc (vcomp (extendCell h m k) (extendCell p _ q) s.w t.w)
      _ (extendCompIso f u m g v).hom
      (f₁₂ := f ≫ u) (g₁₂ := g ≫ v) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _) (f₁₂₃ := f ≫ u) (g₁₂₃ := g ≫ v),
    extendCell_vcomp_extendCompIso'_inv (hf := s.w) (hg := t.w),
    extendCell_vcomp_extendCompIso_hom]

/-- Uniqueness of `(extendCommSqIso s t).hom.app m`. -/
theorem extendCommSqIso_hom_app_uniq (s : CommSq h f p u) (t : CommSq k g q v)
    (m : LooseHom a' b')
    (β : Globular (extend p (extend h m k) q) (extend u (extend f m g) v))
    (hβ : vcomp (vcomp (extendCell h m k) (extendCell p (extend h m k) q) s.w t.w) β
        (Category.comp_id (f ≫ u)) (Category.comp_id (g ≫ v)) =
      vcomp (extendCell f m g) (extendCell u (extend f m g) v) rfl rfl) :
    β = (extendCommSqIso s t).hom.app m := by
  have : IsOpcartesianCell
      (vcomp (extendCell h m k) (extendCell p (extend h m k) q) s.w t.w) :=
    isOpcartesianCell_vcomp_extendCell h p (f ≫ u) m k q (g ≫ v) s.w t.w
  refine IsOpcartesianCell.vcomp_ext
    (vcomp (extendCell h m k) (extendCell p (extend h m k) q) s.w t.w)
    (Category.comp_id _) (Category.comp_id _) ?_
  exact hβ.trans (extendCommSqIso_hom_app_vcomp s t m).symm

/-- `extendCommSqIso s t` equals `Pseudofunctor.isoMapOfCommSq` of `extendPseudofunctor`. -/
theorem extendPseudofunctor_isoMapOfCommSq (s : CommSq h f p u) (t : CommSq k g q v) :
    let sq : CommSq (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
        (CategoryTheory.Prod.mkHom p q) (CategoryTheory.Prod.mkHom u v) :=
      ⟨by exact Prod.ext s.w t.w⟩
    Cat.Hom.toNatIso ((extendPseudofunctor (D := D)).isoMapOfCommSq sq.toLoc) =
      extendCommSqIso s t := by
  intro sq
  ext m
  dsimp only [Cat.Hom.toNatIso, NatIso.ofComponents_hom_app]
  -- Expand `isoMapOfCommSq` via the common diagonal `(f ≫ u, g ≫ v)` to match `extendCommSqIso`.
  erw [Pseudofunctor.isoMapOfCommSq_eq (F := extendPseudofunctor (D := D)) sq.toLoc
      (CategoryTheory.Prod.mkHom (f ≫ u) (g ≫ v)).toLoc
      ((Quiver.Hom.comp_toLoc _ _).trans (congrArg Quiver.Hom.toLoc (Prod.ext s.w t.w))),
    Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
    extendPseudofunctor_mapComp'_inv_toNatTrans_app_gen,
    extendPseudofunctor_mapComp'_hom_toNatTrans_app_gen,
    extendCompIso'_rfl_hom_eq, extendCommSqIso_hom_app]
  rfl

theorem extendPseudofunctor_isoMapOfCommSq_hom_app (s : CommSq h f p u) (t : CommSq k g q v)
    (sq : CommSq (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom f g)
        (CategoryTheory.Prod.mkHom p q) (CategoryTheory.Prod.mkHom u v))
    (m : LooseHom a' b') :
    ((extendPseudofunctor (D := D)).isoMapOfCommSq sq.toLoc).hom.toNatTrans.app m =
      (extendCommSqIso s t).hom.app m :=
  congrArg (fun φ ↦ φ.hom.app m) (extendPseudofunctor_isoMapOfCommSq s t)

end CommSq

section CommSqLaws

/-- Horizontal pasting law for `restrictCommSqIso`. -/
theorem restrictCommSqIso_horiz_comp {a₀ a₁ a₂ c₀ c₁ c₂ b₀ b₁ b₂ d₀ d₁ d₂ : D}
    {h₁ : a₀ ⟶ a₁} {h₂ : a₁ ⟶ a₂} {u₁ : c₀ ⟶ c₁} {u₂ : c₁ ⟶ c₂}
    {f₀ : a₀ ⟶ c₀} {f₁ : a₁ ⟶ c₁} {f₂ : a₂ ⟶ c₂}
    {k₁ : b₀ ⟶ b₁} {k₂ : b₁ ⟶ b₂} {v₁ : d₀ ⟶ d₁} {v₂ : d₁ ⟶ d₂}
    {g₀ : b₀ ⟶ d₀} {g₁ : b₁ ⟶ d₁} {g₂ : b₂ ⟶ d₂}
    (s₁ : CommSq h₁ f₀ f₁ u₁) (s₂ : CommSq h₂ f₁ f₂ u₂)
    (t₁ : CommSq k₁ g₀ g₁ v₁) (t₂ : CommSq k₂ g₁ g₂ v₂) (n : LooseHom c₂ d₂) :
    (restrictCommSqIso (s₁.horiz_comp s₂) (t₁.horiz_comp t₂)).hom.app n ≫
        (restrictCompIso h₁ h₂ (restrict f₂ n g₂) k₁ k₂).hom =
      (restrictFunctor f₀ g₀).map (restrictCompIso u₁ u₂ n v₁ v₂).hom ≫
        (restrictCommSqIso s₁ t₁).hom.app (restrict u₂ n v₂) ≫
          (restrictFunctor h₁ k₁).map ((restrictCommSqIso s₂ t₂).hom.app n) := by
  let sq₁ : CommSq (CategoryTheory.Prod.mkHom u₂ v₂).op (CategoryTheory.Prod.mkHom f₂ g₂).op
      (CategoryTheory.Prod.mkHom f₁ g₁).op (CategoryTheory.Prod.mkHom h₂ k₂).op :=
    ⟨Quiver.Hom.unop_inj (Prod.ext s₂.w.symm t₂.w.symm)⟩
  let sq₂ : CommSq (CategoryTheory.Prod.mkHom u₁ v₁).op (CategoryTheory.Prod.mkHom f₁ g₁).op
      (CategoryTheory.Prod.mkHom f₀ g₀).op (CategoryTheory.Prod.mkHom h₁ k₁).op :=
    ⟨Quiver.Hom.unop_inj (Prod.ext s₁.w.symm t₁.w.symm)⟩
  let sq : CommSq (CategoryTheory.Prod.mkHom (u₁ ≫ u₂) (v₁ ≫ v₂)).op
      (CategoryTheory.Prod.mkHom f₂ g₂).op (CategoryTheory.Prod.mkHom f₀ g₀).op
      (CategoryTheory.Prod.mkHom (h₁ ≫ h₂) (k₁ ≫ k₂)).op :=
    ⟨Quiver.Hom.unop_inj (Prod.ext (s₁.horiz_comp s₂).w.symm (t₁.horiz_comp t₂).w.symm)⟩
  have hp := Pseudofunctor.isoMapOfCommSq_hom_whiskerLeft_mapComp'_app
    (restrictPseudofunctor (D := D)) (sq := sq.toLoc) (sq₁ := sq₁.toLoc) (sq₂ := sq₂.toLoc)
    rfl rfl n
  erw [restrictPseudofunctor_isoMapOfCommSq_hom_app (s₁.horiz_comp s₂) (t₁.horiz_comp t₂) sq n,
    restrictPseudofunctor_isoMapOfCommSq_hom_app s₂ t₂ sq₁ n,
    restrictPseudofunctor_isoMapOfCommSq_hom_app s₁ t₁ sq₂ (restrict u₂ n v₂),
    restrictPseudofunctor_mapComp'_hom_toNatTrans_app_gen,
    restrictPseudofunctor_mapComp'_hom_toNatTrans_app_gen] at hp
  dsimp only [Quiver.Hom.toLoc, CategoryTheory.Prod.mkHom,
    restrictPseudofunctor_map_toFunctor, restrictFunctor] at hp
  erw [restrictCompIso'_rfl_hom_eq, restrictCompIso'_rfl_hom_eq,
    ← restrictFunctor_map, ← restrictFunctor_map] at hp
  exact hp

/-- Vertical pasting law for `restrictCommSqIso`. -/
theorem restrictCommSqIso_vert_comp {a₀ c₀ e₀ a₁ c₁ e₁ b₀ d₀ f₀ b₁ d₁ f₁ : D}
    {h₀ : a₀ ⟶ a₁} {h₁ : c₀ ⟶ c₁} {h₂ : e₀ ⟶ e₁}
    {f₁' : a₀ ⟶ c₀} {f₂' : c₀ ⟶ e₀} {p₁ : a₁ ⟶ c₁} {p₂ : c₁ ⟶ e₁}
    {k₀ : b₀ ⟶ b₁} {k₁ : d₀ ⟶ d₁} {k₂ : f₀ ⟶ f₁}
    {g₁' : b₀ ⟶ d₀} {g₂' : d₀ ⟶ f₀} {q₁ : b₁ ⟶ d₁} {q₂ : d₁ ⟶ f₁}
    (s₁ : CommSq h₀ f₁' p₁ h₁) (s₂ : CommSq h₁ f₂' p₂ h₂)
    (t₁ : CommSq k₀ g₁' q₁ k₁) (t₂ : CommSq k₁ g₂' q₂ k₂) (n : LooseHom e₁ f₁) :
    (restrictCommSqIso (s₁.vert_comp s₂) (t₁.vert_comp t₂)).hom.app n ≫
        (restrictFunctor h₀ k₀).map (restrictCompIso p₁ p₂ n q₁ q₂).hom =
      (restrictCompIso f₁' f₂' (restrict h₂ n k₂) g₁' g₂').hom ≫
        (restrictFunctor f₁' g₁').map ((restrictCommSqIso s₂ t₂).hom.app n) ≫
          (restrictCommSqIso s₁ t₁).hom.app (restrict p₂ n q₂) := by
  let sq₁ : CommSq (CategoryTheory.Prod.mkHom h₂ k₂).op (CategoryTheory.Prod.mkHom p₂ q₂).op
      (CategoryTheory.Prod.mkHom f₂' g₂').op (CategoryTheory.Prod.mkHom h₁ k₁).op :=
    ⟨Quiver.Hom.unop_inj (Prod.ext s₂.w.symm t₂.w.symm)⟩
  let sq₂ : CommSq (CategoryTheory.Prod.mkHom h₁ k₁).op (CategoryTheory.Prod.mkHom p₁ q₁).op
      (CategoryTheory.Prod.mkHom f₁' g₁').op (CategoryTheory.Prod.mkHom h₀ k₀).op :=
    ⟨Quiver.Hom.unop_inj (Prod.ext s₁.w.symm t₁.w.symm)⟩
  let sq : CommSq (CategoryTheory.Prod.mkHom h₂ k₂).op (CategoryTheory.Prod.mkHom (p₁ ≫ p₂)
      (q₁ ≫ q₂)).op (CategoryTheory.Prod.mkHom (f₁' ≫ f₂') (g₁' ≫ g₂')).op
      (CategoryTheory.Prod.mkHom h₀ k₀).op :=
    ⟨Quiver.Hom.unop_inj (Prod.ext (s₁.vert_comp s₂).w.symm (t₁.vert_comp t₂).w.symm)⟩
  have hpst := Pseudofunctor.isoMapOfCommSq_hom_whiskerRight_mapComp'_app
    (restrictPseudofunctor (D := D)) (sq := sq.toLoc) (sq₁ := sq₁.toLoc) (sq₂ := sq₂.toLoc)
    rfl rfl n
  erw [restrictPseudofunctor_isoMapOfCommSq_hom_app (s₁.vert_comp s₂) (t₁.vert_comp t₂) sq n,
    restrictPseudofunctor_isoMapOfCommSq_hom_app s₂ t₂ sq₁ n,
    restrictPseudofunctor_isoMapOfCommSq_hom_app s₁ t₁ sq₂ (restrict p₂ n q₂),
    restrictPseudofunctor_mapComp'_hom_toNatTrans_app_gen,
    restrictPseudofunctor_mapComp'_hom_toNatTrans_app_gen] at hpst
  dsimp only [Quiver.Hom.toLoc, CategoryTheory.Prod.mkHom,
    restrictPseudofunctor_map_toFunctor, restrictFunctor] at hpst
  erw [restrictCompIso'_rfl_hom_eq, restrictCompIso'_rfl_hom_eq,
    ← restrictFunctor_map, ← restrictFunctor_map] at hpst
  exact hpst

/-- Horizontal identity law for `restrictCommSqIso`. -/
theorem restrictCommSqIso_horiz_id {a c b d : D} (f : a ⟶ c) (g : b ⟶ d)
    (s : CommSq (𝟙 a) f f (𝟙 c)) (t : CommSq (𝟙 b) g g (𝟙 d)) (n : LooseHom c d) :
    (restrictCommSqIso s t).hom.app n ≫ (restrictFunctorIdIso a b).hom.app (restrict f n g) =
      (restrictFunctor f g).map ((restrictFunctorIdIso c d).hom.app n) := by
  let sq : CommSq (CategoryTheory.Prod.mkHom (𝟙 c) (𝟙 d)).op (CategoryTheory.Prod.mkHom f g).op
      (CategoryTheory.Prod.mkHom f g).op (CategoryTheory.Prod.mkHom (𝟙 a) (𝟙 b)).op :=
    ⟨Quiver.Hom.unop_inj (Prod.ext s.w.symm t.w.symm)⟩
  have hp := Pseudofunctor.isoMapOfCommSq_hom_whiskerLeft_mapId'_app
    (restrictPseudofunctor (D := D)) (sq := sq.toLoc) rfl rfl n
  erw [restrictPseudofunctor_isoMapOfCommSq_hom_app s t sq n,
    restrictPseudofunctor_mapId'_hom_toNatTrans_app,
    restrictPseudofunctor_mapId'_hom_toNatTrans_app] at hp
  dsimp only [Quiver.Hom.toLoc, CategoryTheory.Prod.mkHom,
    restrictPseudofunctor_map_toFunctor, restrictFunctor] at hp
  erw [eqToHom_refl, eqToHom_refl, ← restrictFunctor_map] at hp
  simp only [Category.id_comp] at hp
  exact hp

/-- Vertical identity law for `restrictCommSqIso`. -/
theorem restrictCommSqIso_vert_id {a' a b' b : D} (h : a' ⟶ a) (k : b' ⟶ b)
    (s : CommSq h (𝟙 a') (𝟙 a) h) (t : CommSq k (𝟙 b') (𝟙 b) k) (n : LooseHom a b) :
    (restrictCommSqIso s t).hom.app n ≫
        (restrictFunctor h k).map ((restrictFunctorIdIso a b).hom.app n) =
      (restrictFunctorIdIso a' b').hom.app (restrict h n k) := by
  let sq : CommSq (CategoryTheory.Prod.mkHom h k).op (CategoryTheory.Prod.mkHom (𝟙 a) (𝟙 b)).op
      (CategoryTheory.Prod.mkHom (𝟙 a') (𝟙 b')).op (CategoryTheory.Prod.mkHom h k).op :=
    ⟨Quiver.Hom.unop_inj (Prod.ext s.w.symm t.w.symm)⟩
  have hp := Pseudofunctor.isoMapOfCommSq_hom_whiskerRight_mapId'_app
    (restrictPseudofunctor (D := D)) (sq := sq.toLoc) rfl rfl n
  erw [restrictPseudofunctor_isoMapOfCommSq_hom_app s t sq n,
    restrictPseudofunctor_mapId'_hom_toNatTrans_app,
    restrictPseudofunctor_mapId'_hom_toNatTrans_app] at hp
  dsimp only [Quiver.Hom.toLoc, CategoryTheory.Prod.mkHom,
    restrictPseudofunctor_map_toFunctor, restrictFunctor] at hp
  erw [eqToHom_refl, eqToHom_refl, ← restrictFunctor_map] at hp
  simp only [Category.id_comp] at hp
  exact hp

/-- Horizontal pasting law for `extendCommSqIso`. -/
theorem extendCommSqIso_horiz_comp {a₀ a₁ a₂ c₀ c₁ c₂ b₀ b₁ b₂ d₀ d₁ d₂ : D}
    {h₁ : a₀ ⟶ a₁} {h₂ : a₁ ⟶ a₂} {u₁ : c₀ ⟶ c₁} {u₂ : c₁ ⟶ c₂}
    {f₀ : a₀ ⟶ c₀} {f₁ : a₁ ⟶ c₁} {f₂ : a₂ ⟶ c₂}
    {k₁ : b₀ ⟶ b₁} {k₂ : b₁ ⟶ b₂} {v₁ : d₀ ⟶ d₁} {v₂ : d₁ ⟶ d₂}
    {g₀ : b₀ ⟶ d₀} {g₁ : b₁ ⟶ d₁} {g₂ : b₂ ⟶ d₂}
    (s₁ : CommSq h₁ f₀ f₁ u₁) (s₂ : CommSq h₂ f₁ f₂ u₂)
    (t₁ : CommSq k₁ g₀ g₁ v₁) (t₂ : CommSq k₂ g₁ g₂ v₂) (m : LooseHom a₀ b₀) :
    (extendCommSqIso (s₁.horiz_comp s₂) (t₁.horiz_comp t₂)).hom.app m ≫
        (extendCompIso u₁ u₂ (extend f₀ m g₀) v₁ v₂).hom =
      (extendFunctor f₂ g₂).map ((extendCompIso h₁ h₂ m k₁ k₂).hom) ≫
        (extendCommSqIso s₂ t₂).hom.app (extend h₁ m k₁) ≫
          (extendFunctor u₂ v₂).map ((extendCommSqIso s₁ t₁).hom.app m) := by
  let sq₁ : CommSq (CategoryTheory.Prod.mkHom h₁ k₁) (CategoryTheory.Prod.mkHom f₀ g₀)
      (CategoryTheory.Prod.mkHom f₁ g₁) (CategoryTheory.Prod.mkHom u₁ v₁) :=
    ⟨Prod.ext s₁.w t₁.w⟩
  let sq₂ : CommSq (CategoryTheory.Prod.mkHom h₂ k₂) (CategoryTheory.Prod.mkHom f₁ g₁)
      (CategoryTheory.Prod.mkHom f₂ g₂) (CategoryTheory.Prod.mkHom u₂ v₂) :=
    ⟨Prod.ext s₂.w t₂.w⟩
  let sq : CommSq (CategoryTheory.Prod.mkHom (h₁ ≫ h₂) (k₁ ≫ k₂))
      (CategoryTheory.Prod.mkHom f₀ g₀) (CategoryTheory.Prod.mkHom f₂ g₂)
      (CategoryTheory.Prod.mkHom (u₁ ≫ u₂) (v₁ ≫ v₂)) :=
    ⟨Prod.ext (s₁.horiz_comp s₂).w (t₁.horiz_comp t₂).w⟩
  have hp := Pseudofunctor.isoMapOfCommSq_hom_whiskerLeft_mapComp'_app
    (extendPseudofunctor (D := D)) (sq := sq.toLoc) (sq₁ := sq₁.toLoc) (sq₂ := sq₂.toLoc)
    rfl rfl m
  erw [extendPseudofunctor_isoMapOfCommSq_hom_app (s₁.horiz_comp s₂) (t₁.horiz_comp t₂) sq m,
    extendPseudofunctor_isoMapOfCommSq_hom_app s₂ t₂ sq₂ (extend h₁ m k₁),
    extendPseudofunctor_isoMapOfCommSq_hom_app s₁ t₁ sq₁ m,
    extendPseudofunctor_mapComp'_hom_toNatTrans_app_gen,
    extendPseudofunctor_mapComp'_hom_toNatTrans_app_gen] at hp
  dsimp only [Quiver.Hom.toLoc, CategoryTheory.Prod.mkHom,
    extendPseudofunctor_map_toFunctor, extendFunctor] at hp
  erw [extendCompIso'_rfl_hom_eq, extendCompIso'_rfl_hom_eq,
    ← extendFunctor_map, ← extendFunctor_map] at hp
  exact hp

/-- Vertical pasting law for `extendCommSqIso`. -/
theorem extendCommSqIso_vert_comp {a₀ c₀ e₀ a₁ c₁ e₁ b₀ d₀ f₀ b₁ d₁ f₁ : D}
    {h₀ : a₀ ⟶ a₁} {h₁ : c₀ ⟶ c₁} {h₂ : e₀ ⟶ e₁}
    {f₁' : a₀ ⟶ c₀} {f₂' : c₀ ⟶ e₀} {p₁ : a₁ ⟶ c₁} {p₂ : c₁ ⟶ e₁}
    {k₀ : b₀ ⟶ b₁} {k₁ : d₀ ⟶ d₁} {k₂ : f₀ ⟶ f₁}
    {g₁' : b₀ ⟶ d₀} {g₂' : d₀ ⟶ f₀} {q₁ : b₁ ⟶ d₁} {q₂ : d₁ ⟶ f₁}
    (s₁ : CommSq h₀ f₁' p₁ h₁) (s₂ : CommSq h₁ f₂' p₂ h₂)
    (t₁ : CommSq k₀ g₁' q₁ k₁) (t₂ : CommSq k₁ g₂' q₂ k₂) (m : LooseHom a₀ b₀) :
    (extendCommSqIso (s₁.vert_comp s₂) (t₁.vert_comp t₂)).hom.app m ≫
        (extendFunctor h₂ k₂).map ((extendCompIso f₁' f₂' m g₁' g₂').hom) =
      (extendCompIso p₁ p₂ (extend h₀ m k₀) q₁ q₂).hom ≫
        (extendFunctor p₂ q₂).map ((extendCommSqIso s₁ t₁).hom.app m) ≫
          (extendCommSqIso s₂ t₂).hom.app (extend f₁' m g₁') := by
  let sq₁ : CommSq (CategoryTheory.Prod.mkHom h₀ k₀) (CategoryTheory.Prod.mkHom f₁' g₁')
      (CategoryTheory.Prod.mkHom p₁ q₁) (CategoryTheory.Prod.mkHom h₁ k₁) :=
    ⟨Prod.ext s₁.w t₁.w⟩
  let sq₂ : CommSq (CategoryTheory.Prod.mkHom h₁ k₁) (CategoryTheory.Prod.mkHom f₂' g₂')
      (CategoryTheory.Prod.mkHom p₂ q₂) (CategoryTheory.Prod.mkHom h₂ k₂) :=
    ⟨Prod.ext s₂.w t₂.w⟩
  let sq : CommSq (CategoryTheory.Prod.mkHom h₀ k₀)
      (CategoryTheory.Prod.mkHom (f₁' ≫ f₂') (g₁' ≫ g₂'))
      (CategoryTheory.Prod.mkHom (p₁ ≫ p₂) (q₁ ≫ q₂)) (CategoryTheory.Prod.mkHom h₂ k₂) :=
    ⟨Prod.ext (s₁.vert_comp s₂).w (t₁.vert_comp t₂).w⟩
  have hpst := Pseudofunctor.isoMapOfCommSq_hom_whiskerRight_mapComp'_app
    (extendPseudofunctor (D := D)) (sq := sq.toLoc) (sq₁ := sq₁.toLoc) (sq₂ := sq₂.toLoc)
    rfl rfl m
  erw [extendPseudofunctor_isoMapOfCommSq_hom_app (s₁.vert_comp s₂) (t₁.vert_comp t₂) sq m,
    extendPseudofunctor_isoMapOfCommSq_hom_app s₁ t₁ sq₁ m,
    extendPseudofunctor_isoMapOfCommSq_hom_app s₂ t₂ sq₂ (extend f₁' m g₁'),
    extendPseudofunctor_mapComp'_hom_toNatTrans_app_gen,
    extendPseudofunctor_mapComp'_hom_toNatTrans_app_gen] at hpst
  dsimp only [Quiver.Hom.toLoc, CategoryTheory.Prod.mkHom,
    extendPseudofunctor_map_toFunctor, extendFunctor] at hpst
  erw [extendCompIso'_rfl_hom_eq, extendCompIso'_rfl_hom_eq,
    ← extendFunctor_map, ← extendFunctor_map] at hpst
  exact hpst

/-- Horizontal identity law for `extendCommSqIso`. -/
theorem extendCommSqIso_horiz_id {a c b d : D} (f : a ⟶ c) (g : b ⟶ d)
    (s : CommSq (𝟙 a) f f (𝟙 c)) (t : CommSq (𝟙 b) g g (𝟙 d)) (m : LooseHom a b) :
    (extendCommSqIso s t).hom.app m ≫ (extendFunctorIdIso c d).inv.app (extend f m g) =
      (extendFunctor f g).map ((extendFunctorIdIso a b).inv.app m) := by
  let sq : CommSq (CategoryTheory.Prod.mkHom (𝟙 a) (𝟙 b)) (CategoryTheory.Prod.mkHom f g)
      (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom (𝟙 c) (𝟙 d)) :=
    ⟨Prod.ext s.w t.w⟩
  have hp := Pseudofunctor.isoMapOfCommSq_hom_whiskerLeft_mapId'_app
    (extendPseudofunctor (D := D)) (sq := sq.toLoc) rfl rfl m
  erw [extendPseudofunctor_isoMapOfCommSq_hom_app s t sq m,
    extendPseudofunctor_mapId'_hom_toNatTrans_app,
    extendPseudofunctor_mapId'_hom_toNatTrans_app] at hp
  dsimp only [Quiver.Hom.toLoc, CategoryTheory.Prod.mkHom,
    extendPseudofunctor_map_toFunctor, extendFunctor] at hp
  erw [eqToHom_refl, eqToHom_refl, ← extendFunctor_map] at hp
  simp only [Category.id_comp] at hp
  exact hp

/-- Vertical identity law for `extendCommSqIso`. -/
theorem extendCommSqIso_vert_id {a' a b' b : D} (h : a' ⟶ a) (k : b' ⟶ b)
    (s : CommSq h (𝟙 a') (𝟙 a) h) (t : CommSq k (𝟙 b') (𝟙 b) k) (m : LooseHom a' b') :
    (extendCommSqIso s t).hom.app m ≫
        (extendFunctor h k).map ((extendFunctorIdIso a' b').inv.app m) =
      (extendFunctorIdIso a b).inv.app (extend h m k) := by
  let sq : CommSq (CategoryTheory.Prod.mkHom h k) (CategoryTheory.Prod.mkHom (𝟙 a') (𝟙 b'))
      (CategoryTheory.Prod.mkHom (𝟙 a) (𝟙 b)) (CategoryTheory.Prod.mkHom h k) :=
    ⟨Prod.ext s.w t.w⟩
  have hp := Pseudofunctor.isoMapOfCommSq_hom_whiskerRight_mapId'_app
    (extendPseudofunctor (D := D)) (sq := sq.toLoc) rfl rfl m
  erw [extendPseudofunctor_isoMapOfCommSq_hom_app s t sq m,
    extendPseudofunctor_mapId'_hom_toNatTrans_app,
    extendPseudofunctor_mapId'_hom_toNatTrans_app] at hp
  dsimp only [Quiver.Hom.toLoc, CategoryTheory.Prod.mkHom,
    extendPseudofunctor_map_toFunctor, extendFunctor] at hp
  erw [eqToHom_refl, eqToHom_refl, ← extendFunctor_map] at hp
  simp only [Category.id_comp] at hp
  exact hp

end CommSqLaws

end IsEquipment

end TauCeti
