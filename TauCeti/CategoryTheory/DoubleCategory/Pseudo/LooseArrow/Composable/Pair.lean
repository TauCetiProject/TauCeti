/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic

/-!
# Composable pairs of loose arrows under commuting functors

Given functors `F₀ : D ⥤ E` and `F₁ : LooseArrow D ⥤ LooseArrow E` commuting strictly with the
source and target functors (`F₁ ⋙ src E = src D ⋙ F₀` and `F₁ ⋙ tgt E = tgt D ⋙ F₀`), the
category `ComposablePair D` of composable pairs of loose arrows inherits an induced functor
`ComposablePair.mapOfComm`, natural transformations `ComposablePair.natTransOfComm` from
compatible lifts along `src` and `tgt`, and strict projection compatibilities.

## Main declarations

* `TauCeti.LooseArrow.ComposablePair.hom_ext_of_fst_snd`: projection extensionality for morphisms
  of composable pairs.
* `TauCeti.LooseArrow.leftUnitorPair_comp_fst`, `leftUnitorPair_comp_snd`,
  `rightUnitorPair_comp_fst`, `rightUnitorPair_comp_snd`: strict unitor pair projection equations.
* `TauCeti.LooseArrow.ComposablePair.mapOfComm`, `ComposablePair.natTransOfComm`,
  `ComposablePair.isIso_natTransOfComm`: functoriality, naturality, and isomorphism preservation
  for composable pairs.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2 and §8.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti.LooseArrow

open CategoryTheory PseudoDoubleCategory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Heterogeneous transport and lift helpers -/

section Helpers

/-- Morphisms in `LooseArrow D` are heterogeneously equal when their endpoints, tight frames,
and cells agree. -/
theorem hom_hext {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {X Y X' Y' : LooseArrow.{u₁, v₁, w₁, x₁} D} {φ : X ⟶ Y} {ψ : X' ⟶ Y'}
    (hX : X = X') (hY : Y = Y') (hl : φ.left ≍ ψ.left) (hr : φ.right ≍ ψ.right)
    (hc : φ.cell ≍ ψ.cell) : φ ≍ ψ := by
  subst hX hY
  exact heq_of_eq (Hom.ext' (eq_of_heq hl) (eq_of_heq hr) hc)

/-- Underlying cells of heterogeneously equal morphisms in `LooseArrow D` are heterogeneously
equal. -/
theorem hom_cell_heq_of_heq {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {X Y X' Y' : LooseArrow.{u₁, v₁, w₁, x₁} D} {φ : X ⟶ Y} {ψ : X' ⟶ Y'}
    (hX : X = X') (hY : Y = Y') (h : φ ≍ ψ) : φ.cell ≍ ψ.cell := by
  subst hX hY
  obtain rfl := eq_of_heq h
  rfl

/-- Underlying loose arrows of equal objects in `LooseArrow D` are heterogeneously equal. -/
theorem loose_heq_of_eq {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategoryStruct.{u₁, v₁, w₁, x₁} D]
    {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D} (h : X = Y) : X.loose ≍ Y.loose := by
  subst h
  rfl

/-- Transporting the loose arrow preserves `cellId` heterogeneously. -/
theorem cellId_cast_heq {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategoryStruct.{u₁, v₁, w₁, x₁} D]
    {a b a' b' : D} (m : Loose a b) (ha : a = a') (hb : b = b') :
    cellId (m.cast ha hb) ≍ cellId m := by
  subst ha hb
  rfl

/-- Vertical composition preserves heterogeneous equality of cells. -/
theorem vcomp_heq_of_heq {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {a b c d e e' a' b' c' d' e₁ e₁' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {m' : Loose a' b'} {n' : Loose c' d'} {p' : Loose e₁ e₁'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    {f₁ : a' ⟶ c'} {g₁ : b' ⟶ d'} {f₁' : c' ⟶ e₁} {g₁' : d' ⟶ e₁'}
    {f₁'' : a' ⟶ e₁} {g₁'' : b' ⟶ e₁'}
    {α : Cell m n f g} {β : Cell n p f' g'}
    {α' : Cell m' n' f₁ g₁} {β' : Cell n' p' f₁' g₁'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e₁) (he' : e' = e₁')
    (hm : m ≍ m') (hn : n ≍ n') (hp : p ≍ p')
    (hf : f ≍ f₁) (hg : g ≍ g₁) (hf' : f' ≍ f₁') (hg' : g' ≍ g₁')
    (hα : α ≍ α') (hβ : β ≍ β')
    (hcomp₁ : f ≫ f' = f'') (hcomp₂ : g ≫ g' = g'')
    (hcomp₁' : f₁ ≫ f₁' = f₁'') (hcomp₂' : g₁ ≫ g₁' = g₁'') :
    vcomp α β hcomp₁ hcomp₂ ≍ vcomp α' β' hcomp₁' hcomp₂' := by
  subst ha hb hc hd he he'
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hn
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hf'
  obtain rfl := eq_of_heq hg'
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hβ
  exact PseudoDoubleCategory.vcomp_heq_vcomp α β hcomp₁ hcomp₂ hcomp₁' hcomp₂'

/-- Transport `IsHomLift` for `src` along a strictly commuting functor pair. -/
theorem isHomLift_src_map_of_comm
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    {R S : D} {a b : LooseArrow.{u₁, v₁, w₁, x₁} D} (f : R ⟶ S) (φ : a ⟶ b)
    [(PseudoDoubleCategory.src D).IsHomLift f φ] :
    (PseudoDoubleCategory.src E).IsHomLift (F₀.map f) (F₁.map φ) := by
  refine IsHomLift.of_fac' (PseudoDoubleCategory.src E) (F₀.map f) (F₁.map φ)
    ((Functor.congr_obj hFsrc a).trans
      (congrArg F₀.obj (IsHomLift.domain_eq (PseudoDoubleCategory.src D) f φ)))
    ((Functor.congr_obj hFsrc b).trans
      (congrArg F₀.obj (IsHomLift.codomain_eq (PseudoDoubleCategory.src D) f φ))) ?_
  have hmap := Functor.congr_hom hFsrc φ
  have hfac := IsHomLift.fac' (PseudoDoubleCategory.src D) f φ
  simp only [Functor.comp_map] at hmap
  rw [hmap, hfac]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Transport `IsHomLift` for `tgt` along a strictly commuting functor pair. -/
theorem isHomLift_tgt_map_of_comm
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {R S : D} {a b : LooseArrow.{u₁, v₁, w₁, x₁} D} (f : R ⟶ S) (φ : a ⟶ b)
    [(PseudoDoubleCategory.tgt D).IsHomLift f φ] :
    (PseudoDoubleCategory.tgt E).IsHomLift (F₀.map f) (F₁.map φ) := by
  refine IsHomLift.of_fac' (PseudoDoubleCategory.tgt E) (F₀.map f) (F₁.map φ)
    ((Functor.congr_obj hFtgt a).trans
      (congrArg F₀.obj (IsHomLift.domain_eq (PseudoDoubleCategory.tgt D) f φ)))
    ((Functor.congr_obj hFtgt b).trans
      (congrArg F₀.obj (IsHomLift.codomain_eq (PseudoDoubleCategory.tgt D) f φ))) ?_
  have hmap := Functor.congr_hom hFtgt φ
  have hfac := IsHomLift.fac' (PseudoDoubleCategory.tgt D) f φ
  simp only [Functor.comp_map] at hmap
  rw [hmap, hfac]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Functor composition helper for cells of loose arrows transported by `mapOfComm`. -/
theorem mapOfComm_cell_comp
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {X₀ Y₀ Z₀ : LooseArrow.{u₁, v₁, w₁, x₁} D} (φ₀ : X₀ ⟶ Y₀) (ψ₀ : Y₀ ⟶ Z₀)
    {mX : Loose (F₀.obj X₀.src) (F₀.obj X₀.tgt)}
    {mY : Loose (F₀.obj Y₀.src) (F₀.obj Y₀.tgt)}
    {mZ : Loose (F₀.obj Z₀.src) (F₀.obj Z₀.tgt)}
    (hmX : mX ≍ (F₁.obj X₀).loose) (hmY : mY ≍ (F₁.obj Y₀).loose)
    (hmZ : mZ ≍ (F₁.obj Z₀).loose)
    (cφ : Cell mX mY (F₀.map φ₀.left) (F₀.map φ₀.right))
    (cψ : Cell mY mZ (F₀.map ψ₀.left) (F₀.map ψ₀.right))
    (hcφ : cφ ≍ (F₁.map φ₀).cell) (hcψ : cψ ≍ (F₁.map ψ₀).cell) :
    (F₁.map (φ₀ ≫ ψ₀)).cell.castEndpoints
        (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFtgt X₀)
        (Functor.congr_obj hFsrc Z₀) (Functor.congr_obj hFtgt Z₀)
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFsrc Z₀)).mp
          (Functor.congr_hom hFsrc (φ₀ ≫ ψ₀)))
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt X₀) (Functor.congr_obj hFtgt Z₀)).mp
          (Functor.congr_hom hFtgt (φ₀ ≫ ψ₀))) ≍
      vcomp cφ cψ rfl rfl := by
  refine (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans ?_
  rw [Functor.map_comp, comp_cell]
  exact vcomp_heq_of_heq
    (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFtgt X₀)
    (Functor.congr_obj hFsrc Y₀) (Functor.congr_obj hFtgt Y₀)
    (Functor.congr_obj hFsrc Z₀) (Functor.congr_obj hFtgt Z₀)
    hmX.symm hmY.symm hmZ.symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFsrc Y₀)).mp
      (Functor.congr_hom hFsrc φ₀))
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt X₀) (Functor.congr_obj hFtgt Y₀)).mp
      (Functor.congr_hom hFtgt φ₀))
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc Y₀) (Functor.congr_obj hFsrc Z₀)).mp
      (Functor.congr_hom hFsrc ψ₀))
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt Y₀) (Functor.congr_obj hFtgt Z₀)).mp
      (Functor.congr_hom hFtgt ψ₀))
    hcφ.symm hcψ.symm rfl rfl rfl rfl

/-- Naturality helper for cells transported by `natTransOfComm`. -/
theorem natTransOfComm_cell_naturality
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    {F₀ F₀' : D ⥤ E}
    {F₁ F₁' : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (hFsrc' : F₁' ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀')
    (hFtgt' : F₁' ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀')
    (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
    (hτtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X))
    {X₀ Y₀ : LooseArrow.{u₁, v₁, w₁, x₁} D} (φ₀ : X₀ ⟶ Y₀)
    {m₁ : Loose (F₀.obj X₀.src) (F₀.obj X₀.tgt)}
    {n₁ : Loose (F₀.obj Y₀.src) (F₀.obj Y₀.tgt)}
    {m₂ : Loose (F₀'.obj X₀.src) (F₀'.obj X₀.tgt)}
    {n₂ : Loose (F₀'.obj Y₀.src) (F₀'.obj Y₀.tgt)}
    (hm₁ : m₁ ≍ (F₁.obj X₀).loose) (hn₁ : n₁ ≍ (F₁.obj Y₀).loose)
    (hm₂ : m₂ ≍ (F₁'.obj X₀).loose) (hn₂ : n₂ ≍ (F₁'.obj Y₀).loose)
    (cF : Cell m₁ n₁ (F₀.map φ₀.left) (F₀.map φ₀.right))
    (cY : Cell n₁ n₂ (τ₀.app Y₀.src) (τ₀.app Y₀.tgt))
    (cX : Cell m₁ m₂ (τ₀.app X₀.src) (τ₀.app X₀.tgt))
    (cF' : Cell m₂ n₂ (F₀'.map φ₀.left) (F₀'.map φ₀.right))
    (hcF : cF ≍ (F₁.map φ₀).cell) (hcY : cY ≍ (τ₁.app Y₀).cell)
    (hcX : cX ≍ (τ₁.app X₀).cell) (hcF' : cF' ≍ (F₁'.map φ₀).cell) :
    vcomp cF cY rfl rfl ≍ vcomp cX cF' rfl rfl := by
  have hL := vcomp_heq_of_heq
    (Functor.congr_obj hFsrc X₀).symm (Functor.congr_obj hFtgt X₀).symm
    (Functor.congr_obj hFsrc Y₀).symm (Functor.congr_obj hFtgt Y₀).symm
    (Functor.congr_obj hFsrc' Y₀).symm (Functor.congr_obj hFtgt' Y₀).symm
    hm₁ hn₁ hn₂
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFsrc Y₀)).mp
      (Functor.congr_hom hFsrc φ₀)).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt X₀) (Functor.congr_obj hFtgt Y₀)).mp
      (Functor.congr_hom hFtgt φ₀)).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc Y₀) (Functor.congr_obj hFsrc' Y₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _ (τ₀.app Y₀.src) (τ₁.app Y₀)
        (hτsrc Y₀))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt Y₀) (Functor.congr_obj hFtgt' Y₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _ (τ₀.app Y₀.tgt) (τ₁.app Y₀)
        (hτtgt Y₀))).symm
    hcF hcY rfl rfl rfl rfl
  have hR := vcomp_heq_of_heq
    (Functor.congr_obj hFsrc X₀).symm (Functor.congr_obj hFtgt X₀).symm
    (Functor.congr_obj hFsrc' X₀).symm (Functor.congr_obj hFtgt' X₀).symm
    (Functor.congr_obj hFsrc' Y₀).symm (Functor.congr_obj hFtgt' Y₀).symm
    hm₁ hm₂ hn₂
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc X₀) (Functor.congr_obj hFsrc' X₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _ (τ₀.app X₀.src) (τ₁.app X₀)
        (hτsrc X₀))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt X₀) (Functor.congr_obj hFtgt' X₀)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _ (τ₀.app X₀.tgt) (τ₁.app X₀)
        (hτtgt X₀))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc' X₀) (Functor.congr_obj hFsrc' Y₀)).mp
      (Functor.congr_hom hFsrc' φ₀)).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt' X₀) (Functor.congr_obj hFtgt' Y₀)).mp
      (Functor.congr_hom hFtgt' φ₀)).symm
    hcX hcF' rfl rfl rfl rfl
  have hnat : (F₁.map φ₀ ≫ τ₁.app Y₀).cell ≍ (τ₁.app X₀ ≫ F₁'.map φ₀).cell := by
    rw [τ₁.naturality φ₀]
  exact (hL.trans hnat).trans hR.symm

end Helpers

/-! ### Extensionality and unitor projections for composable pairs -/

section Projections

variable (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]

/-- Two objects of `ComposablePair D` are equal when their endpoints agree and their loose
arrows are heterogeneously equal. -/
theorem ComposablePair.ext' {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D}
    (hl : X.left = Y.left) (hm : X.mid = Y.mid) (hr : X.right = Y.right)
    (hf : X.fstLoose ≍ Y.fstLoose) (hs : X.sndLoose ≍ Y.sndLoose) : X = Y := by
  cases X; cases Y; cases hl; cases hm; cases hr; cases hf; cases hs; rfl

/-- Morphisms in `ComposablePair D` are heterogeneously equal when their objects, tight frames,
and cells agree. -/
theorem ComposablePair.hom_hext {D : Type u₁} [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {X Y X' Y' : ComposablePair.{u₁, v₁, w₁, x₁} D}
    {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (hX : X = X') (hY : Y = Y')
    (hl : φ.left ≍ ψ.left) (hm : φ.mid ≍ ψ.mid) (hr : φ.right ≍ ψ.right)
    (hf : φ.fstCell ≍ ψ.fstCell) (hs : φ.sndCell ≍ ψ.sndCell) : φ ≍ ψ := by
  subst hX hY
  exact heq_of_eq (ComposablePair.Hom.ext' (eq_of_heq hl) (eq_of_heq hm) (eq_of_heq hr) hf hs)

/-- Morphisms in `ComposablePair D` are equal when their `fst` and `snd` projections agree. -/
theorem ComposablePair.hom_ext_of_fst_snd {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D}
    {φ ψ : X ⟶ Y}
    (hfst : (ComposablePair.fst D).map φ = (ComposablePair.fst D).map ψ)
    (hsnd : (ComposablePair.snd D).map φ = (ComposablePair.snd D).map ψ) :
    φ = ψ :=
  ComposablePair.hom_ext
    (congrArg LooseArrow.Hom.left hfst) (congrArg LooseArrow.Hom.right hfst)
    (congrArg LooseArrow.Hom.right hsnd)
    (LooseArrow.cell_cast_eq_of_eq hfst) (LooseArrow.cell_cast_eq_of_eq hsnd)

theorem leftUnitorPair_comp_fst :
    leftUnitorPair.{u₁, v₁, w₁, x₁} D ⋙ ComposablePair.fst D =
      PseudoDoubleCategory.src D ⋙ unit D := rfl

theorem leftUnitorPair_comp_snd :
    leftUnitorPair.{u₁, v₁, w₁, x₁} D ⋙ ComposablePair.snd D = 𝟭 (LooseArrow D) := rfl

theorem rightUnitorPair_comp_fst :
    rightUnitorPair.{u₁, v₁, w₁, x₁} D ⋙ ComposablePair.fst D = 𝟭 (LooseArrow D) := rfl

theorem rightUnitorPair_comp_snd :
    rightUnitorPair.{u₁, v₁, w₁, x₁} D ⋙ ComposablePair.snd D =
      PseudoDoubleCategory.tgt D ⋙ unit D := rfl

end Projections

/-! ### Induced functors and natural transformations on composable pairs -/

section Pair

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

section Map

variable {F₀ : D ⥤ E} {F₁ : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
  (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
  (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)

/-- Functor on `ComposablePair` induced by functors `F₀ : D ⥤ E` and
`F₁ : LooseArrow D ⥤ LooseArrow E` commuting strictly with `src` and `tgt`. -/
@[expose]
def ComposablePair.mapOfComm :
    ComposablePair.{u₁, v₁, w₁, x₁} D ⥤ ComposablePair.{u₂, v₂, w₂, x₂} E where
  obj X :=
    { left := F₀.obj X.left
      mid := F₀.obj X.mid
      right := F₀.obj X.right
      fstLoose := (F₁.obj ((ComposablePair.fst D).obj X)).loose.cast
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
      sndLoose := (F₁.obj ((ComposablePair.snd D).obj X)).loose.cast
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _) }
  map {X Y} φ :=
    { left := F₀.map φ.left
      mid := F₀.map φ.mid
      right := F₀.map φ.right
      fstCell := (F₁.map ((ComposablePair.fst D).map φ)).cell.castEndpoints
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc _)).mp
          (Functor.congr_hom hFsrc ((ComposablePair.fst D).map φ)))
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt _)).mp
          (Functor.congr_hom hFtgt ((ComposablePair.fst D).map φ)))
      sndCell := (F₁.map ((ComposablePair.snd D).map φ)).cell.castEndpoints
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc _)).mp
          (Functor.congr_hom hFsrc ((ComposablePair.snd D).map φ)))
        ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt _)).mp
          (Functor.congr_hom hFtgt ((ComposablePair.snd D).map φ))) }
  map_id X := by
    refine ComposablePair.Hom.ext' (F₀.map_id X.left) (F₀.map_id X.mid) (F₀.map_id X.right) ?_ ?_
    · refine (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans ?_
      rw [Functor.map_id, Functor.map_id]
      exact (cellId_cast_heq _ _ _).symm
    · refine (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans ?_
      rw [Functor.map_id, Functor.map_id]
      exact (cellId_cast_heq _ _ _).symm
  map_comp {X Y Z} φ ψ := by
    refine ComposablePair.Hom.ext'
      (F₀.map_comp φ.left ψ.left) (F₀.map_comp φ.mid ψ.mid) (F₀.map_comp φ.right ψ.right) ?_ ?_
    · rw [ComposablePair.comp_fstCell]
      exact mapOfComm_cell_comp hFsrc hFtgt ((ComposablePair.fst D).map φ)
        ((ComposablePair.fst D).map ψ) (Loose.cast_heq _ _ _) (Loose.cast_heq _ _ _)
        (Loose.cast_heq _ _ _) _ _ (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
    · rw [ComposablePair.comp_sndCell]
      exact mapOfComm_cell_comp hFsrc hFtgt ((ComposablePair.snd D).map φ)
        ((ComposablePair.snd D).map ψ) (Loose.cast_heq _ _ _) (Loose.cast_heq _ _ _)
        (Loose.cast_heq _ _ _) _ _ (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)

@[simp]
theorem ComposablePair.mapOfComm_obj_left (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).left = F₀.obj X.left := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_obj_mid (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).mid = F₀.obj X.mid := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_obj_right (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).right = F₀.obj X.right := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_map_left {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).left = F₀.map φ.left := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_map_mid {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D} (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).mid = F₀.map φ.mid := (rfl)

@[simp]
theorem ComposablePair.mapOfComm_map_right {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).right = F₀.map φ.right := (rfl)

theorem ComposablePair.mapOfComm_obj_fstLoose_heq (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).fstLoose ≍
      (F₁.obj ((ComposablePair.fst D).obj X)).loose := by
  dsimp only [ComposablePair.mapOfComm]
  exact Loose.cast_heq _ _ _

theorem ComposablePair.mapOfComm_obj_sndLoose_heq (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).obj X).sndLoose ≍
      (F₁.obj ((ComposablePair.snd D).obj X)).loose := by
  dsimp only [ComposablePair.mapOfComm]
  exact Loose.cast_heq _ _ _

theorem ComposablePair.mapOfComm_map_fstCell_heq {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).fstCell ≍
      (F₁.map ((ComposablePair.fst D).map φ)).cell := by
  dsimp only [ComposablePair.mapOfComm]
  exact Cell.castEndpoints_heq _ _ _ _ _ _ _

theorem ComposablePair.mapOfComm_map_sndCell_heq {X Y : ComposablePair.{u₁, v₁, w₁, x₁} D}
    (φ : X ⟶ Y) :
    ((ComposablePair.mapOfComm hFsrc hFtgt).map φ).sndCell ≍
      (F₁.map ((ComposablePair.snd D).map φ)).cell := by
  dsimp only [ComposablePair.mapOfComm]
  exact Cell.castEndpoints_heq _ _ _ _ _ _ _

/-- `ComposablePair.mapOfComm` commutes strictly with `fst`. -/
theorem ComposablePair.mapOfComm_comp_fst :
    ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.fst E =
      ComposablePair.fst D ⋙ F₁ := by
  refine Functor.hext (fun X => ?_) (fun X Y φ => ?_)
  · exact LooseArrow.ext'
      (Functor.congr_obj hFsrc ((ComposablePair.fst D).obj X)).symm
      (Functor.congr_obj hFtgt ((ComposablePair.fst D).obj X)).symm
      (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt X)
  · refine TauCeti.LooseArrow.hom_hext ?_ ?_ ?_ ?_ ?_
    · exact LooseArrow.ext'
        (Functor.congr_obj hFsrc ((ComposablePair.fst D).obj X)).symm
        (Functor.congr_obj hFtgt ((ComposablePair.fst D).obj X)).symm
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt X)
    · exact LooseArrow.ext'
        (Functor.congr_obj hFsrc ((ComposablePair.fst D).obj Y)).symm
        (Functor.congr_obj hFtgt ((ComposablePair.fst D).obj Y)).symm
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt Y)
    · exact ((conj_eqToHom_iff_heq _ _
          (Functor.congr_obj hFsrc ((ComposablePair.fst D).obj X))
          (Functor.congr_obj hFsrc ((ComposablePair.fst D).obj Y))).mp
        (Functor.congr_hom hFsrc ((ComposablePair.fst D).map φ))).symm
    · exact ((conj_eqToHom_iff_heq _ _
          (Functor.congr_obj hFtgt ((ComposablePair.fst D).obj X))
          (Functor.congr_obj hFtgt ((ComposablePair.fst D).obj Y))).mp
        (Functor.congr_hom hFtgt ((ComposablePair.fst D).map φ))).symm
    · exact ComposablePair.mapOfComm_map_fstCell_heq hFsrc hFtgt φ

/-- `ComposablePair.mapOfComm` commutes strictly with `snd`. -/
theorem ComposablePair.mapOfComm_comp_snd :
    ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.snd E =
      ComposablePair.snd D ⋙ F₁ := by
  refine Functor.hext (fun X => ?_) (fun X Y φ => ?_)
  · exact LooseArrow.ext'
      (Functor.congr_obj hFsrc ((ComposablePair.snd D).obj X)).symm
      (Functor.congr_obj hFtgt ((ComposablePair.snd D).obj X)).symm
      (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X)
  · refine TauCeti.LooseArrow.hom_hext ?_ ?_ ?_ ?_ ?_
    · exact LooseArrow.ext'
        (Functor.congr_obj hFsrc ((ComposablePair.snd D).obj X)).symm
        (Functor.congr_obj hFtgt ((ComposablePair.snd D).obj X)).symm
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X)
    · exact LooseArrow.ext'
        (Functor.congr_obj hFsrc ((ComposablePair.snd D).obj Y)).symm
        (Functor.congr_obj hFtgt ((ComposablePair.snd D).obj Y)).symm
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt Y)
    · exact ((conj_eqToHom_iff_heq _ _
          (Functor.congr_obj hFsrc ((ComposablePair.snd D).obj X))
          (Functor.congr_obj hFsrc ((ComposablePair.snd D).obj Y))).mp
        (Functor.congr_hom hFsrc ((ComposablePair.snd D).map φ))).symm
    · exact ((conj_eqToHom_iff_heq _ _
          (Functor.congr_obj hFtgt ((ComposablePair.snd D).obj X))
          (Functor.congr_obj hFtgt ((ComposablePair.snd D).obj Y))).mp
        (Functor.congr_hom hFtgt ((ComposablePair.snd D).map φ))).symm
    · exact ComposablePair.mapOfComm_map_sndCell_heq hFsrc hFtgt φ

end Map

section IdComp

/-- `ComposablePair.mapOfComm` on identity functors is the identity functor. -/
theorem ComposablePair.mapOfComm_id (D : Type u₁) [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] :
    ComposablePair.mapOfComm (D := D) (E := D) (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl =
      𝟭 (ComposablePair D) := by
  have hobj : ∀ X : ComposablePair D,
      (ComposablePair.mapOfComm (D := D) (E := D) (F₀ := 𝟭 D)
        (F₁ := 𝟭 (LooseArrow D)) rfl rfl).obj X = X := by
    intro X
    exact ComposablePair.ext' rfl rfl rfl
      (ComposablePair.mapOfComm_obj_fstLoose_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl X)
      (ComposablePair.mapOfComm_obj_sndLoose_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl X)
  refine Functor.hext hobj (fun X Y φ => ?_)
  exact ComposablePair.hom_hext (hobj X) (hobj Y) HEq.rfl HEq.rfl HEq.rfl
    (ComposablePair.mapOfComm_map_fstCell_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl φ)
    (ComposablePair.mapOfComm_map_sndCell_heq (F₀ := 𝟭 D) (F₁ := 𝟭 (LooseArrow D)) rfl rfl φ)

/-- `ComposablePair.mapOfComm` respects composition of commuting functor pairs. -/
theorem ComposablePair.mapOfComm_comp
    {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
    {F₀ : D ⥤ E} {F₁ : LooseArrow D ⥤ LooseArrow E}
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    {G₀ : E ⥤ K} {G₁ : LooseArrow E ⥤ LooseArrow K}
    (hGsrc : G₁ ⋙ PseudoDoubleCategory.src K = PseudoDoubleCategory.src E ⋙ G₀)
    (hGtgt : G₁ ⋙ PseudoDoubleCategory.tgt K = PseudoDoubleCategory.tgt E ⋙ G₀) :
    ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.mapOfComm hGsrc hGtgt =
      ComposablePair.mapOfComm (D := D) (E := K) (F₀ := F₀ ⋙ G₀) (F₁ := F₁ ⋙ G₁)
        (by rw [Functor.assoc, hGsrc, ← Functor.assoc, hFsrc, Functor.assoc])
        (by rw [Functor.assoc, hGtgt, ← Functor.assoc, hFtgt, Functor.assoc]) := by
  have hsrc : (F₁ ⋙ G₁) ⋙ PseudoDoubleCategory.src K =
      PseudoDoubleCategory.src D ⋙ (F₀ ⋙ G₀) := by
    rw [Functor.assoc, hGsrc, ← Functor.assoc, hFsrc, Functor.assoc]
  have htgt : (F₁ ⋙ G₁) ⋙ PseudoDoubleCategory.tgt K =
      PseudoDoubleCategory.tgt D ⋙ (F₀ ⋙ G₀) := by
    rw [Functor.assoc, hGtgt, ← Functor.assoc, hFtgt, Functor.assoc]
  have hobj : ∀ X : ComposablePair D,
      (ComposablePair.mapOfComm hFsrc hFtgt ⋙ ComposablePair.mapOfComm hGsrc hGtgt).obj X =
        (ComposablePair.mapOfComm hsrc htgt).obj X := by
    intro X
    have hfst := Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) X
    have hsnd := Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) X
    refine ComposablePair.ext' rfl rfl rfl ?_ ?_
    · exact ((ComposablePair.mapOfComm_obj_fstLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj hfst))).trans
        (ComposablePair.mapOfComm_obj_fstLoose_heq hsrc htgt X).symm
    · exact ((ComposablePair.mapOfComm_obj_sndLoose_heq hGsrc hGtgt _).trans
        (loose_heq_of_eq (congrArg G₁.obj hsnd))).trans
        (ComposablePair.mapOfComm_obj_sndLoose_heq hsrc htgt X).symm
  refine Functor.hext hobj (fun X Y φ => ?_)
  refine ComposablePair.hom_hext (hobj X) (hobj Y) HEq.rfl HEq.rfl HEq.rfl ?_ ?_
  · have hG := congrArg G₁.map (Functor.congr_hom (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) φ)
    simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at hG
    have hcell := hom_cell_heq_of_heq
      (congrArg G₁.obj (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) X))
      (congrArg G₁.obj (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) Y))
      ((conj_eqToHom_iff_heq' _ _ _ _).mp hG)
    exact ((ComposablePair.mapOfComm_map_fstCell_heq hGsrc hGtgt _).trans hcell).trans
      (ComposablePair.mapOfComm_map_fstCell_heq hsrc htgt φ).symm
  · have hG := congrArg G₁.map (Functor.congr_hom (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) φ)
    simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at hG
    have hcell := hom_cell_heq_of_heq
      (congrArg G₁.obj (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) X))
      (congrArg G₁.obj (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) Y))
      ((conj_eqToHom_iff_heq' _ _ _ _).mp hG)
    exact ((ComposablePair.mapOfComm_map_sndCell_heq hGsrc hGtgt _).trans hcell).trans
      (ComposablePair.mapOfComm_map_sndCell_heq hsrc htgt φ).symm

end IdComp

section NatTrans

variable {F₀ F₀' : D ⥤ E}
  {F₁ F₁' : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
  (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
  (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
  (hFsrc' : F₁' ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀')
  (hFtgt' : F₁' ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀')

private theorem isHomLift_src_inv_app
    (hFsrc : F₁ ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀)
    (hFsrc' : F₁' ⋙ PseudoDoubleCategory.src E = PseudoDoubleCategory.src D ⋙ F₀')
    (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
    [IsIso τ₀] [IsIso τ₁]
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
    (X : LooseArrow D) :
    (PseudoDoubleCategory.src E).IsHomLift ((inv τ₀).app X.src) ((inv τ₁).app X) := by
  have hL : (PseudoDoubleCategory.src E).obj (F₁'.obj X) = F₀'.obj X.src :=
    Functor.congr_obj hFsrc' X
  have hR : (PseudoDoubleCategory.src E).obj (F₁.obj X) = F₀.obj X.src :=
    Functor.congr_obj hFsrc X
  refine IsHomLift.of_fac' (PseudoDoubleCategory.src E) ((inv τ₀).app X.src) ((inv τ₁).app X)
    hL hR ?_
  simp only [NatIso.isIso_inv_app, Functor.map_inv]
  have hfac : (τ₁.app X).left = eqToHom hR ≫ τ₀.app X.src ≫ eqToHom hL.symm :=
    @IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
      (τ₀.app X.src) (τ₁.app X) (hτsrc X)
  exact IsIso.inv_eq_of_hom_inv_id (by simp [hfac])

private theorem isHomLift_tgt_inv_app
    (hFtgt : F₁ ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀)
    (hFtgt' : F₁' ⋙ PseudoDoubleCategory.tgt E = PseudoDoubleCategory.tgt D ⋙ F₀')
    (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
    [IsIso τ₀] [IsIso τ₁]
    (hτtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X))
    (X : LooseArrow D) :
    (PseudoDoubleCategory.tgt E).IsHomLift ((inv τ₀).app X.tgt) ((inv τ₁).app X) := by
  have hL : (PseudoDoubleCategory.tgt E).obj (F₁'.obj X) = F₀'.obj X.tgt :=
    Functor.congr_obj hFtgt' X
  have hR : (PseudoDoubleCategory.tgt E).obj (F₁.obj X) = F₀.obj X.tgt :=
    Functor.congr_obj hFtgt X
  refine IsHomLift.of_fac' (PseudoDoubleCategory.tgt E) ((inv τ₀).app X.tgt) ((inv τ₁).app X)
    hL hR ?_
  simp only [NatIso.isIso_inv_app, Functor.map_inv]
  have hfac : (τ₁.app X).right = eqToHom hR ≫ τ₀.app X.tgt ≫ eqToHom hL.symm :=
    @IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
      (τ₀.app X.tgt) (τ₁.app X) (hτtgt X)
  exact IsIso.inv_eq_of_hom_inv_id (by simp [hfac])

/-- Natural transformation between `ComposablePair.mapOfComm` functors induced by
`τ₀ : F₀ ⟶ F₀'` and `τ₁ : F₁ ⟶ F₁'` whose components lift `τ₀` along `src` and `tgt`. -/
def ComposablePair.natTransOfComm (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
    (hτsrc : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
    (hτtgt : ∀ X : LooseArrow D,
      (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X)) :
    ComposablePair.mapOfComm hFsrc hFtgt ⟶ ComposablePair.mapOfComm hFsrc' hFtgt' where
  app X :=
    { left := τ₀.app X.left
      mid := τ₀.app X.mid
      right := τ₀.app X.right
      fstCell :=
        (τ₁.app ((ComposablePair.fst D).obj X)).cell.castEndpoints
          (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
          (Functor.congr_obj hFsrc' _) (Functor.congr_obj hFtgt' _)
          ((conj_eqToHom_iff_heq _ _
              (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc' _)).mp
            (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
              (τ₀.app ((ComposablePair.fst D).obj X).src)
              (τ₁.app ((ComposablePair.fst D).obj X))
              (hτsrc ((ComposablePair.fst D).obj X))))
          ((conj_eqToHom_iff_heq _ _
              (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt' _)).mp
            (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
              (τ₀.app ((ComposablePair.fst D).obj X).tgt)
              (τ₁.app ((ComposablePair.fst D).obj X))
              (hτtgt ((ComposablePair.fst D).obj X))))
      sndCell :=
        (τ₁.app ((ComposablePair.snd D).obj X)).cell.castEndpoints
          (Functor.congr_obj hFsrc _) (Functor.congr_obj hFtgt _)
          (Functor.congr_obj hFsrc' _) (Functor.congr_obj hFtgt' _)
          ((conj_eqToHom_iff_heq _ _
              (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc' _)).mp
            (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
              (τ₀.app ((ComposablePair.snd D).obj X).src)
              (τ₁.app ((ComposablePair.snd D).obj X))
              (hτsrc ((ComposablePair.snd D).obj X))))
          ((conj_eqToHom_iff_heq _ _
              (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt' _)).mp
            (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
              (τ₀.app ((ComposablePair.snd D).obj X).tgt)
              (τ₁.app ((ComposablePair.snd D).obj X))
              (hτtgt ((ComposablePair.snd D).obj X)))) }
  naturality {X Y} φ := by
    refine ComposablePair.Hom.ext'
      (τ₀.naturality φ.left) (τ₀.naturality φ.mid) (τ₀.naturality φ.right) ?_ ?_
    · exact natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposablePair.fst D).map φ)
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt X)
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc hFtgt Y)
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc' hFtgt' X)
        (ComposablePair.mapOfComm_obj_fstLoose_heq hFsrc' hFtgt' Y)
        _ _ _ _
        (ComposablePair.mapOfComm_map_fstCell_heq hFsrc hFtgt φ)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (ComposablePair.mapOfComm_map_fstCell_heq hFsrc' hFtgt' φ)
    · exact natTransOfComm_cell_naturality hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt
        ((ComposablePair.snd D).map φ)
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt X)
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc hFtgt Y)
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc' hFtgt' X)
        (ComposablePair.mapOfComm_obj_sndLoose_heq hFsrc' hFtgt' Y)
        _ _ _ _
        (ComposablePair.mapOfComm_map_sndCell_heq hFsrc hFtgt φ)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)
        (ComposablePair.mapOfComm_map_sndCell_heq hFsrc' hFtgt' φ)

section

variable (τ₀ : F₀ ⟶ F₀') (τ₁ : F₁ ⟶ F₁')
  (hτsrc : ∀ X : LooseArrow D, (PseudoDoubleCategory.src E).IsHomLift (τ₀.app X.src) (τ₁.app X))
  (hτtgt : ∀ X : LooseArrow D, (PseudoDoubleCategory.tgt E).IsHomLift (τ₀.app X.tgt) (τ₁.app X))

@[simp]
theorem ComposablePair.natTransOfComm_app_left (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).left =
      τ₀.app X.left := (rfl)

@[simp]
theorem ComposablePair.natTransOfComm_app_mid (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).mid =
      τ₀.app X.mid := (rfl)

@[simp]
theorem ComposablePair.natTransOfComm_app_right (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).right =
      τ₀.app X.right := (rfl)

theorem ComposablePair.natTransOfComm_app_fstCell_heq (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).fstCell ≍
      (τ₁.app ((ComposablePair.fst D).obj X)).cell := by
  dsimp only [ComposablePair.natTransOfComm]
  exact Cell.castEndpoints_heq _ _ _ _ _ _ _

theorem ComposablePair.natTransOfComm_app_sndCell_heq (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X).sndCell ≍
      (τ₁.app ((ComposablePair.snd D).obj X)).cell := by
  dsimp only [ComposablePair.natTransOfComm]
  exact Cell.castEndpoints_heq _ _ _ _ _ _ _

theorem ComposablePair.fst_map_natTransOfComm_app (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    (ComposablePair.fst E).map
        ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X) =
      eqToHom (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) X) ≫
        τ₁.app ((ComposablePair.fst D).obj X) ≫
        eqToHom (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc' hFtgt') X).symm := by
  rw [conj_eqToHom_iff_heq']
  refine TauCeti.LooseArrow.hom_hext
    (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc hFtgt) X)
    (Functor.congr_obj (ComposablePair.mapOfComm_comp_fst hFsrc' hFtgt') X)
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc' _)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
        (τ₀.app ((ComposablePair.fst D).obj X).src)
        (τ₁.app ((ComposablePair.fst D).obj X))
        (hτsrc ((ComposablePair.fst D).obj X)))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt' _)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
        (τ₀.app ((ComposablePair.fst D).obj X).tgt)
        (τ₁.app ((ComposablePair.fst D).obj X))
        (hτtgt ((ComposablePair.fst D).obj X)))).symm
    (ComposablePair.natTransOfComm_app_fstCell_heq hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X)

theorem ComposablePair.snd_map_natTransOfComm_app (X : ComposablePair.{u₁, v₁, w₁, x₁} D) :
    (ComposablePair.snd E).map
        ((ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt).app X) =
      eqToHom (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) X) ≫
        τ₁.app ((ComposablePair.snd D).obj X) ≫
        eqToHom (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc' hFtgt') X).symm := by
  rw [conj_eqToHom_iff_heq']
  refine TauCeti.LooseArrow.hom_hext
    (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc hFtgt) X)
    (Functor.congr_obj (ComposablePair.mapOfComm_comp_snd hFsrc' hFtgt') X)
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFsrc _) (Functor.congr_obj hFsrc' _)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.src E) _ _ _ _
        (τ₀.app ((ComposablePair.snd D).obj X).src)
        (τ₁.app ((ComposablePair.snd D).obj X))
        (hτsrc ((ComposablePair.snd D).obj X)))).symm
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hFtgt _) (Functor.congr_obj hFtgt' _)).mp
      (@IsHomLift.fac' _ _ _ _ (PseudoDoubleCategory.tgt E) _ _ _ _
        (τ₀.app ((ComposablePair.snd D).obj X).tgt)
        (τ₁.app ((ComposablePair.snd D).obj X))
        (hτtgt ((ComposablePair.snd D).obj X)))).symm
    (ComposablePair.natTransOfComm_app_sndCell_heq hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt X)

/-- `ComposablePair.natTransOfComm` is an isomorphism whenever `τ₀` and `τ₁` are isomorphisms. -/
theorem ComposablePair.isIso_natTransOfComm [IsIso τ₀] [IsIso τ₁] :
    IsIso (ComposablePair.natTransOfComm hFsrc hFtgt hFsrc' hFtgt' τ₀ τ₁ hτsrc hτtgt) := by
  refine ⟨⟨ComposablePair.natTransOfComm hFsrc' hFtgt' hFsrc hFtgt (inv τ₀) (inv τ₁)
    (isHomLift_src_inv_app hFsrc hFsrc' τ₀ τ₁ hτsrc)
    (isHomLift_tgt_inv_app hFtgt hFtgt' τ₀ τ₁ hτtgt), ?_, ?_⟩⟩
  · refine NatTrans.ext (funext fun X => ComposablePair.hom_ext_of_fst_snd E ?_ ?_)
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposablePair.fst_map_natTransOfComm_app, ComposablePair.fst_map_natTransOfComm_app]
      simp [NatIso.isIso_inv_app]
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposablePair.snd_map_natTransOfComm_app, ComposablePair.snd_map_natTransOfComm_app]
      simp [NatIso.isIso_inv_app]
  · refine NatTrans.ext (funext fun X => ComposablePair.hom_ext_of_fst_snd E ?_ ?_)
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposablePair.fst_map_natTransOfComm_app, ComposablePair.fst_map_natTransOfComm_app]
      simp [NatIso.isIso_inv_app]
    · simp only [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, Functor.map_id]
      rw [ComposablePair.snd_map_natTransOfComm_app, ComposablePair.snd_map_natTransOfComm_app]
      simp [NatIso.isIso_inv_app]

end

end NatTrans

end Pair

end TauCeti.LooseArrow
