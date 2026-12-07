/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Internal.Basic

/-!
# Extracting an internal pseudo double category from `PseudoDoubleCategory`

Every `PseudoDoubleCategory D` yields an `InternalPseudoDoubleCategory D (LooseArrow D)` whose
object-of-arrows category is `LooseArrow D`, with `src`, `tgt`, `unit`, and `comp` given by the
canonical functors constructed in `TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow`.

## Main declarations

* `TauCeti.PseudoDoubleCategory.toInternal`: the `InternalPseudoDoubleCategory` formed by `D` and
  `LooseArrow D` for any `PseudoDoubleCategory D`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 2.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct InternalPseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section ToInternal

section ImplicitHelpers

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private def castLoose {b b' c : D} (h : b = b') (n : Loose b' c) : Loose b c :=
  h ▸ n

private theorem castLoose_rfl {b c : D} (h : b = b) (n : Loose b c) :
    castLoose h n = n :=
  rfl

private def internalPairSndCell
    {X Y : ComposablePair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)}
    (φ : X ⟶ Y) :
    Cell (castLoose X.eq X.snd.loose) (castLoose Y.eq Y.snd.loose) φ.fst.right φ.snd.right := by
  rcases X with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, hx⟩
  rcases Y with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, hy⟩
  rcases φ with ⟨⟨_, _, _⟩, ⟨_, _, c₂⟩, hcompat⟩
  have hc : _ ≫ eqToHom hy = eqToHom hx ≫ _ := hcompat
  dsimp [PseudoDoubleCategory.src, PseudoDoubleCategory.tgt] at hx hy hc
  subst hx hy
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hc
  exact c₂.cast hc.symm rfl

private theorem internalPairSndCell_heq
    {X Y : ComposablePair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)}
    (φ : X ⟶ Y) :
    HEq (internalPairSndCell φ) φ.snd.cell := by
  rcases X with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, hx⟩
  rcases Y with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, hy⟩
  rcases φ with ⟨⟨_, _, _⟩, ⟨_, _, c₂⟩, hcompat⟩
  dsimp [PseudoDoubleCategory.src, PseudoDoubleCategory.tgt] at hx hy
  subst hx hy
  simp only [internalPairSndCell]
  exact Cell.cast_heq c₂ _ rfl

private theorem vcomp_heq_of_heq
    {a b c d e e' : D} {m₁ m₂ : Loose a b} {n₁ n₂ : Loose c d} {p₁ p₂ : Loose e e'}
    {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d} {f₁' f₂' : c ⟶ e} {g₁' g₂' : d ⟶ e'}
    {f''₁ f''₂ : a ⟶ e} {g''₁ g''₂ : b ⟶ e'}
    {α₁ : Cell m₁ n₁ f₁ g₁} {α₂ : Cell m₂ n₂ f₂ g₂}
    {β₁ : Cell n₁ p₁ f₁' g₁'} {β₂ : Cell n₂ p₂ f₂' g₂'}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hp : p₁ = p₂)
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hf' : f₁' = f₂') (hg' : g₁' = g₂')
    (hα : α₁ ≍ α₂) (hβ : β₁ ≍ β₂)
    (hc₁ : f₁ ≫ f₁' = f''₁) (hd₁ : g₁ ≫ g₁' = g''₁)
    (hc₂ : f₂ ≫ f₂' = f''₂) (hd₂ : g₂ ≫ g₂' = g''₂) :
    vcomp α₁ β₁ hc₁ hd₁ ≍ vcomp α₂ β₂ hc₂ hd₂ := by
  subst hm hn hp hf hg hf' hg'
  cases hα
  cases hβ
  subst hc₁ hd₁ hc₂ hd₂
  rfl

private theorem hcomp_heq_of_heq
    {a b c a' b' c' : D} {m₁ m₂ : Loose a b} {m₁' m₂' : Loose b c}
    {n₁ n₂ : Loose a' b'} {n₁' n₂' : Loose b' c'}
    {f₁ f₂ : a ⟶ a'} {g₁ g₂ : b ⟶ b'} {h₁ h₂ : c ⟶ c'}
    {α₁ : Cell m₁ n₁ f₁ g₁} {α₂ : Cell m₂ n₂ f₂ g₂}
    {β₁ : Cell m₁' n₁' g₁ h₁} {β₂ : Cell m₂' n₂' g₂ h₂}
    (hm : m₁ = m₂) (hm' : m₁' = m₂') (hn : n₁ = n₂) (hn' : n₁' = n₂')
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (hα : α₁ ≍ α₂) (hβ : β₁ ≍ β₂) :
    hcomp α₁ β₁ ≍ hcomp α₂ β₂ := by
  subst hm hm' hn hn' hf hg hh
  cases hα
  cases hβ
  rfl

private theorem cellId_heq_of_eq {a b : D} {m₁ m₂ : Loose a b} (hm : m₁ = m₂) :
    cellId m₁ ≍ cellId m₂ := by
  subst hm
  rfl

end ImplicitHelpers

section ExplicitFunctors

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private def internalPairToLoosePair :
    ComposablePair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D) ⥤
      LooseArrow.ComposablePair.{u, v, w, x} D where
  obj X := ⟨X.fst.src, X.fst.tgt, X.snd.tgt, X.fst.loose, castLoose X.eq X.snd.loose⟩
  map {X Y} φ := ⟨φ.fst.left, φ.fst.right, φ.snd.right, φ.fst.cell, internalPairSndCell φ⟩
  map_id X := by
    rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, hx⟩
    have hx' : b = b' := hx
    revert hx
    cases hx'
    intro hx
    refine LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl HEq.rfl ?_
    exact (internalPairSndCell_heq (D := D)
        (𝟙 (⟨⟨a, b, m⟩, ⟨b, c, n⟩, hx⟩ : ComposablePair _ _))).trans
      (cellId_heq_of_eq (castLoose_rfl hx n).symm)
  map_comp {X Y Z} φ ψ := by
    rcases X with ⟨⟨_, b₁, _⟩, ⟨b₁', _, n₁⟩, hx⟩
    dsimp [PseudoDoubleCategory.src, PseudoDoubleCategory.tgt] at hx
    obtain rfl : b₁' = b₁ := hx.symm
    rcases Y with ⟨⟨_, b₂, _⟩, ⟨b₂', _, n₂⟩, hy⟩
    dsimp [PseudoDoubleCategory.src, PseudoDoubleCategory.tgt] at hy
    obtain rfl : b₂' = b₂ := hy.symm
    rcases Z with ⟨⟨_, b₃, _⟩, ⟨b₃', _, n₃⟩, hz⟩
    dsimp [PseudoDoubleCategory.src, PseudoDoubleCategory.tgt] at hz
    obtain rfl : b₃' = b₃ := hz.symm
    have hφ : φ.fst.right ≫ eqToHom (rfl : _ = _) = eqToHom (rfl : _ = _) ≫ φ.snd.left :=
      φ.compat
    have hψ : ψ.fst.right ≫ eqToHom (rfl : _ = _) = eqToHom (rfl : _ = _) ≫ ψ.snd.left :=
      ψ.compat
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hφ hψ
    refine LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl HEq.rfl ?_
    exact (internalPairSndCell_heq (D := D) (φ ≫ ψ)).trans
      ((heq_of_eq (LooseArrow.comp_cell φ.snd ψ.snd)).trans
        (vcomp_heq_of_heq (castLoose_rfl hx n₁).symm (castLoose_rfl hy n₂).symm
          (castLoose_rfl hz n₃).symm hφ.symm rfl hψ.symm rfl
          (internalPairSndCell_heq (D := D) φ).symm
          (internalPairSndCell_heq (D := D) ψ).symm rfl rfl rfl rfl))

private theorem toInternal_comp_src :
    (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) ⋙
        PseudoDoubleCategory.src.{u, v, w, x} D =
      ComposablePair.fstFunctor (PseudoDoubleCategory.src D) (PseudoDoubleCategory.tgt D) ⋙
        PseudoDoubleCategory.src D :=
  rfl

private theorem toInternal_comp_tgt :
    (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) ⋙ PseudoDoubleCategory.tgt D =
      ComposablePair.sndFunctor (PseudoDoubleCategory.src.{u, v, w, x} D)
        (PseudoDoubleCategory.tgt D) ⋙ PseudoDoubleCategory.tgt D :=
  rfl

private def toInternalAssociatorIso
    (X : ComposableTriple (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)) :
    (InternalPseudoDoubleCategory.pairLeft (PseudoDoubleCategory.src D)
        (PseudoDoubleCategory.tgt D) (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)
        (toInternal_comp_tgt D) ⋙
          (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).obj X ≅
      (InternalPseudoDoubleCategory.pairRight (PseudoDoubleCategory.src D)
        (PseudoDoubleCategory.tgt D) (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)
        (toInternal_comp_src D) ⋙
          (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).obj X := by
  rcases X with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, h₁, h₂⟩
  dsimp [PseudoDoubleCategory.src, PseudoDoubleCategory.tgt] at h₁ h₂
  subst h₁ h₂
  exact
    { hom := ⟨𝟙 _, 𝟙 _, associator _ _ _⟩
      inv := ⟨𝟙 _, 𝟙 _, associatorInv _ _ _⟩
      hom_inv_id := LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) <| by
        rw [LooseArrow.comp_cell, LooseArrow.id_cell]
        exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
          (Category.id_comp _) (Category.id_comp _)).trans
          (heq_of_eq (PseudoDoubleCategory.associator_vcomp_inv _ _ _))
      inv_hom_id := LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) <| by
        rw [LooseArrow.comp_cell, LooseArrow.id_cell]
        exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl
          (Category.id_comp _) (Category.id_comp _)).trans
          (heq_of_eq (PseudoDoubleCategory.associatorInv_vcomp _ _ _)) }

private theorem toInternalAssociatorIso_hom_left
    (X : ComposableTriple (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)) :
    (toInternalAssociatorIso D X).hom.left = 𝟙 X.fst.src := by
  rcases X with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, h₁, h₂⟩
  have h₁' : _ = _ := h₁; have h₂' : _ = _ := h₂
  obtain rfl : _ = _ := h₁'.symm; obtain rfl : _ = _ := h₂'.symm; rfl

private theorem toInternalAssociatorIso_hom_right
    (X : ComposableTriple (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)) :
    (toInternalAssociatorIso D X).hom.right = 𝟙 X.thd.tgt := by
  rcases X with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, h₁, h₂⟩
  have h₁' : _ = _ := h₁; have h₂' : _ = _ := h₂
  obtain rfl : _ = _ := h₁'.symm; obtain rfl : _ = _ := h₂'.symm; rfl

private def toInternalLeftUnitorIso (X : LooseArrow D) :
    (leftUnitorPair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (PseudoDoubleCategory.unit D) (PseudoDoubleCategory.unit_comp_tgt D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).obj X ≅
      (𝟭 (LooseArrow D)).obj X :=
  (PseudoDoubleCategory.leftUnitorNatIso D).app X

private def toInternalRightUnitorIso (X : LooseArrow D) :
    (rightUnitorPair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (PseudoDoubleCategory.unit D) (PseudoDoubleCategory.unit_comp_src D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).obj X ≅
      (𝟭 (LooseArrow D)).obj X :=
  (PseudoDoubleCategory.rightUnitorNatIso D).app X

private theorem toInternal_leftUnitor_map_left {X Y : LooseArrow D} (φ : X ⟶ Y) :
    ((leftUnitorPair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (PseudoDoubleCategory.unit D) (PseudoDoubleCategory.unit_comp_tgt D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map φ).left = φ.left := rfl

private theorem toInternal_leftUnitor_map_right {X Y : LooseArrow D} (φ : X ⟶ Y) :
    ((leftUnitorPair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (PseudoDoubleCategory.unit D) (PseudoDoubleCategory.unit_comp_tgt D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map φ).right = φ.right := rfl

private theorem toInternal_rightUnitor_map_left {X Y : LooseArrow D} (φ : X ⟶ Y) :
    ((rightUnitorPair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (PseudoDoubleCategory.unit D) (PseudoDoubleCategory.unit_comp_src D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map φ).left = φ.left := rfl

private theorem toInternal_rightUnitor_map_right {X Y : LooseArrow D} (φ : X ⟶ Y) :
    ((rightUnitorPair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (PseudoDoubleCategory.unit D) (PseudoDoubleCategory.unit_comp_src D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map φ).right = φ.right := rfl

private theorem toInternal_pairLeft_map_left
    {X Y : ComposableTriple (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)}
    (φ : X ⟶ Y) :
    ((pairLeft (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) (toInternal_comp_tgt D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map φ).left = φ.fst.left := rfl

private theorem toInternal_pairLeft_map_right
    {X Y : ComposableTriple (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)}
    (φ : X ⟶ Y) :
    ((pairLeft (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) (toInternal_comp_tgt D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map φ).right = φ.thd.right := rfl

private theorem toInternal_pairRight_map_left
    {X Y : ComposableTriple (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)}
    (φ : X ⟶ Y) :
    ((pairRight (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) (toInternal_comp_src D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map φ).left = φ.fst.left := rfl

private theorem toInternal_pairRight_map_right
    {X Y : ComposableTriple (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)}
    (φ : X ⟶ Y) :
    ((pairRight (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) (toInternal_comp_src D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map φ).right = φ.thd.right := rfl

end ExplicitFunctors

section ImplicitIsoHelpers

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem toInternalAssociatorIso_hom_cell_heq {a b c d : D}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) (h₁ h₂) :
    HEq (toInternalAssociatorIso D ⟨⟨a, b, m⟩, ⟨b, c, n⟩, ⟨c, d, p⟩, h₁, h₂⟩).hom.cell
      (associator m n p) := by
  dsimp [toInternalAssociatorIso]; exact HEq.rfl

private theorem toInternalLeftUnitorIso_hom_eq (X : LooseArrow D) :
    (toInternalLeftUnitorIso D X).hom = ⟨𝟙 X.src, 𝟙 X.tgt, leftUnitor X.loose⟩ :=
  PseudoDoubleCategory.leftUnitorNatIso_hom_app D X

private theorem toInternalLeftUnitorIso_hom_left (X : LooseArrow D) :
    (toInternalLeftUnitorIso D X).hom.left = 𝟙 X.src :=
  congrArg LooseArrow.Hom.left (toInternalLeftUnitorIso_hom_eq X)

private theorem toInternalLeftUnitorIso_hom_right (X : LooseArrow D) :
    (toInternalLeftUnitorIso D X).hom.right = 𝟙 X.tgt :=
  congrArg LooseArrow.Hom.right (toInternalLeftUnitorIso_hom_eq X)

private theorem toInternalLeftUnitorIso_hom_cell_heq (X : LooseArrow D) :
    HEq (toInternalLeftUnitorIso D X).hom.cell (leftUnitor X.loose) := by
  rw [toInternalLeftUnitorIso_hom_eq]; exact HEq.rfl

private theorem toInternalRightUnitorIso_hom_eq (X : LooseArrow D) :
    (toInternalRightUnitorIso D X).hom = ⟨𝟙 X.src, 𝟙 X.tgt, rightUnitor X.loose⟩ :=
  PseudoDoubleCategory.rightUnitorNatIso_hom_app D X

private theorem toInternalRightUnitorIso_hom_left (X : LooseArrow D) :
    (toInternalRightUnitorIso D X).hom.left = 𝟙 X.src :=
  congrArg LooseArrow.Hom.left (toInternalRightUnitorIso_hom_eq X)

private theorem toInternalRightUnitorIso_hom_right (X : LooseArrow D) :
    (toInternalRightUnitorIso D X).hom.right = 𝟙 X.tgt :=
  congrArg LooseArrow.Hom.right (toInternalRightUnitorIso_hom_eq X)

private theorem toInternalRightUnitorIso_hom_cell_heq (X : LooseArrow D) :
    HEq (toInternalRightUnitorIso D X).hom.cell (rightUnitor X.loose) := by
  rw [toInternalRightUnitorIso_hom_eq]; exact HEq.rfl

end ImplicitIsoHelpers

private def toInternalLeftUnitor (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    leftUnitorPair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (PseudoDoubleCategory.unit D) (PseudoDoubleCategory.unit_comp_tgt D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) ≅ 𝟭 (LooseArrow D) :=
  NatIso.ofComponents (toInternalLeftUnitorIso D)
    fun {X Y} φ => by
      refine LooseArrow.Hom.ext'
        (by
          rw [LooseArrow.comp_left, LooseArrow.comp_left, toInternal_leftUnitor_map_left,
            toInternalLeftUnitorIso_hom_left, toInternalLeftUnitorIso_hom_left, Functor.id_map]
          exact (Category.comp_id φ.left).trans (Category.id_comp φ.left).symm)
        (by
          rw [LooseArrow.comp_right, LooseArrow.comp_right, toInternal_leftUnitor_map_right,
            toInternalLeftUnitorIso_hom_right, toInternalLeftUnitorIso_hom_right, Functor.id_map]
          exact (Category.comp_id φ.right).trans (Category.id_comp φ.right).symm) ?_
      dsimp [internalPairToLoosePair, PseudoDoubleCategory.comp]
      rw [LooseArrow.comp_cell, LooseArrow.comp_cell]
      have hx : castLoose (Functor.congr_obj (PseudoDoubleCategory.unit_comp_tgt D) X.src)
          X.loose = X.loose := castLoose_rfl _ _
      have hy : castLoose (Functor.congr_obj (PseudoDoubleCategory.unit_comp_tgt D) Y.src)
          Y.loose = Y.loose := castLoose_rfl _ _
      exact (vcomp_heq_of_heq rfl rfl rfl rfl rfl (toInternalLeftUnitorIso_hom_left Y)
        (toInternalLeftUnitorIso_hom_right Y)
        (hcomp_heq_of_heq rfl hx rfl hy rfl rfl rfl HEq.rfl (internalPairSndCell_heq _))
        (toInternalLeftUnitorIso_hom_cell_heq Y) rfl rfl
        (Category.comp_id _) (Category.comp_id _)).trans <|
        (heq_of_eq (PseudoDoubleCategory.leftUnitor_naturality φ.cell)).trans
          (vcomp_heq_of_heq rfl rfl rfl (toInternalLeftUnitorIso_hom_left X).symm
            (toInternalLeftUnitorIso_hom_right X).symm rfl rfl
            (toInternalLeftUnitorIso_hom_cell_heq X).symm HEq.rfl
            (Category.id_comp _) (Category.id_comp _) rfl rfl)

private def toInternalRightUnitor (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    rightUnitorPair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (PseudoDoubleCategory.unit D) (PseudoDoubleCategory.unit_comp_src D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) ≅ 𝟭 (LooseArrow D) :=
  NatIso.ofComponents (toInternalRightUnitorIso D)
    fun {X Y} φ => by
      refine LooseArrow.Hom.ext'
        (by
          rw [LooseArrow.comp_left, LooseArrow.comp_left, toInternal_rightUnitor_map_left,
            toInternalRightUnitorIso_hom_left, toInternalRightUnitorIso_hom_left, Functor.id_map]
          exact (Category.comp_id φ.left).trans (Category.id_comp φ.left).symm)
        (by
          rw [LooseArrow.comp_right, LooseArrow.comp_right, toInternal_rightUnitor_map_right,
            toInternalRightUnitorIso_hom_right, toInternalRightUnitorIso_hom_right, Functor.id_map]
          exact (Category.comp_id φ.right).trans (Category.id_comp φ.right).symm) ?_
      dsimp [internalPairToLoosePair, PseudoDoubleCategory.comp]
      rw [LooseArrow.comp_cell, LooseArrow.comp_cell]
      have hx : castLoose (Functor.congr_obj (PseudoDoubleCategory.unit_comp_src D) X.tgt)
          (looseId X.tgt) = looseId X.tgt := castLoose_rfl _ _
      have hy : castLoose (Functor.congr_obj (PseudoDoubleCategory.unit_comp_src D) Y.tgt)
          (looseId Y.tgt) = looseId Y.tgt := castLoose_rfl _ _
      exact (vcomp_heq_of_heq rfl rfl rfl rfl rfl (toInternalRightUnitorIso_hom_left Y)
        (toInternalRightUnitorIso_hom_right Y)
        (hcomp_heq_of_heq rfl hx rfl hy rfl rfl rfl HEq.rfl (internalPairSndCell_heq _))
        (toInternalRightUnitorIso_hom_cell_heq Y) rfl rfl
        (Category.comp_id _) (Category.comp_id _)).trans <|
        (heq_of_eq (PseudoDoubleCategory.rightUnitor_naturality φ.cell)).trans
          (vcomp_heq_of_heq rfl rfl rfl (toInternalRightUnitorIso_hom_left X).symm
            (toInternalRightUnitorIso_hom_right X).symm rfl rfl
            (toInternalRightUnitorIso_hom_cell_heq X).symm HEq.rfl
            (Category.id_comp _) (Category.id_comp _) rfl rfl)

private theorem toInternal_pairLeft_map_cell_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : D}
    {m₁ : Loose a₁ b₁} {n₁ : Loose b₁ c₁} {p₁ : Loose c₁ d₁}
    {m₂ : Loose a₂ b₂} {n₂ : Loose b₂ c₂} {p₂ : Loose c₂ d₂}
    {f₀ : a₁ ⟶ a₂} {f₁ : b₁ ⟶ b₂} {f₂ : c₁ ⟶ c₂} {f₃ : d₁ ⟶ d₂}
    (α₁ : Cell m₁ m₂ f₀ f₁) (α₂ : Cell n₁ n₂ f₁ f₂) (α₃ : Cell p₁ p₂ f₂ f₃)
    (h₁ h₂ h₁y h₂y hc₁₂ hc₂₃) :
    HEq (((pairLeft (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
          (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) (toInternal_comp_tgt D) ⋙
          (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map
        ({ fst := (⟨f₀, f₁, α₁⟩ : LooseArrow.Hom ⟨a₁, b₁, m₁⟩ ⟨a₂, b₂, m₂⟩),
           snd := (⟨f₁, f₂, α₂⟩ : LooseArrow.Hom ⟨b₁, c₁, n₁⟩ ⟨b₂, c₂, n₂⟩),
           thd := (⟨f₂, f₃, α₃⟩ : LooseArrow.Hom ⟨c₁, d₁, p₁⟩ ⟨c₂, d₂, p₂⟩),
           compat₁₂ := hc₁₂, compat₂₃ := hc₂₃ } :
          (⟨⟨a₁, b₁, m₁⟩, ⟨b₁, c₁, n₁⟩, ⟨c₁, d₁, p₁⟩, h₁, h₂⟩ : ComposableTriple _ _) ⟶
            ⟨⟨a₂, b₂, m₂⟩, ⟨b₂, c₂, n₂⟩, ⟨c₂, d₂, p₂⟩, h₁y, h₂y⟩)).cell)
      (hcomp (hcomp α₁ α₂) α₃) := by
  dsimp [InternalPseudoDoubleCategory.pairLeft, internalPairToLoosePair, PseudoDoubleCategory.comp]
  exact hcomp_heq_of_heq rfl (castLoose_rfl _ _) rfl (castLoose_rfl _ _) rfl rfl rfl
    (hcomp_heq_of_heq rfl (castLoose_rfl _ _) rfl (castLoose_rfl _ _) rfl rfl rfl
      HEq.rfl (internalPairSndCell_heq _))
    (internalPairSndCell_heq _)

private theorem toInternal_pairRight_map_cell_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : D}
    {m₁ : Loose a₁ b₁} {n₁ : Loose b₁ c₁} {p₁ : Loose c₁ d₁}
    {m₂ : Loose a₂ b₂} {n₂ : Loose b₂ c₂} {p₂ : Loose c₂ d₂}
    {f₀ : a₁ ⟶ a₂} {f₁ : b₁ ⟶ b₂} {f₂ : c₁ ⟶ c₂} {f₃ : d₁ ⟶ d₂}
    (α₁ : Cell m₁ m₂ f₀ f₁) (α₂ : Cell n₁ n₂ f₁ f₂) (α₃ : Cell p₁ p₂ f₂ f₃)
    (h₁ h₂ h₁y h₂y hc₁₂ hc₂₃) :
    HEq (((pairRight (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
          (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) (toInternal_comp_src D) ⋙
          (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D)).map
        ({ fst := (⟨f₀, f₁, α₁⟩ : LooseArrow.Hom ⟨a₁, b₁, m₁⟩ ⟨a₂, b₂, m₂⟩),
           snd := (⟨f₁, f₂, α₂⟩ : LooseArrow.Hom ⟨b₁, c₁, n₁⟩ ⟨b₂, c₂, n₂⟩),
           thd := (⟨f₂, f₃, α₃⟩ : LooseArrow.Hom ⟨c₁, d₁, p₁⟩ ⟨c₂, d₂, p₂⟩),
           compat₁₂ := hc₁₂, compat₂₃ := hc₂₃ } :
          (⟨⟨a₁, b₁, m₁⟩, ⟨b₁, c₁, n₁⟩, ⟨c₁, d₁, p₁⟩, h₁, h₂⟩ : ComposableTriple _ _) ⟶
            ⟨⟨a₂, b₂, m₂⟩, ⟨b₂, c₂, n₂⟩, ⟨c₂, d₂, p₂⟩, h₁y, h₂y⟩)).cell)
      (hcomp α₁ (hcomp α₂ α₃)) := by
  dsimp [InternalPseudoDoubleCategory.pairRight, internalPairToLoosePair, PseudoDoubleCategory.comp]
  exact hcomp_heq_of_heq rfl (castLoose_rfl _ _) rfl (castLoose_rfl _ _) rfl rfl rfl HEq.rfl
    ((internalPairSndCell_heq _).trans
      (hcomp_heq_of_heq rfl (castLoose_rfl _ _) rfl (castLoose_rfl _ _) rfl rfl rfl
        HEq.rfl (internalPairSndCell_heq _)))

private def toInternalAssociator (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    pairLeft (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) (toInternal_comp_tgt D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) ≅
      pairRight (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) (toInternal_comp_src D) ⋙
      (internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D) :=
  NatIso.ofComponents (toInternalAssociatorIso D)
    fun {X Y} φ => by
      rcases X with ⟨⟨_, b₁, _⟩, ⟨b₁', c₁, _⟩, ⟨c₁', _, _⟩, h₁, h₂⟩
      dsimp [PseudoDoubleCategory.src, PseudoDoubleCategory.tgt] at h₁ h₂
      obtain rfl : b₁' = b₁ := h₁.symm
      obtain rfl : c₁' = c₁ := h₂.symm
      rcases Y with ⟨⟨_, b₂, _⟩, ⟨b₂', c₂, _⟩, ⟨c₂', _, _⟩, h₁y, h₂y⟩
      dsimp [PseudoDoubleCategory.src, PseudoDoubleCategory.tgt] at h₁y h₂y
      obtain rfl : b₂' = b₂ := h₁y.symm
      obtain rfl : c₂' = c₂ := h₂y.symm
      rcases φ with ⟨⟨f₁, g₁, α₁⟩, ⟨f₂, g₂, α₂⟩, ⟨f₃, g₃, α₃⟩, hφ₁₂, hφ₂₃⟩
      have hg₁₂ : g₁ ≫ eqToHom (rfl : _ = _) = eqToHom (rfl : _ = _) ≫ f₂ := hφ₁₂
      have hg₂₃ : g₂ ≫ eqToHom (rfl : _ = _) = eqToHom (rfl : _ = _) ≫ f₃ := hφ₂₃
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hg₁₂ hg₂₃
      subst hg₁₂ hg₂₃
      refine LooseArrow.Hom.ext'
        (by
          rw [LooseArrow.comp_left, LooseArrow.comp_left, toInternal_pairLeft_map_left,
            toInternal_pairRight_map_left, toInternalAssociatorIso_hom_left,
            toInternalAssociatorIso_hom_left]
          exact (Category.comp_id _).trans (Category.id_comp _).symm)
        (by
          rw [LooseArrow.comp_right, LooseArrow.comp_right, toInternal_pairLeft_map_right,
            toInternal_pairRight_map_right, toInternalAssociatorIso_hom_right,
            toInternalAssociatorIso_hom_right]
          exact (Category.comp_id _).trans (Category.id_comp _).symm) ?_
      rw [LooseArrow.comp_cell, LooseArrow.comp_cell]
      exact (vcomp_heq_of_heq rfl rfl rfl rfl rfl (toInternalAssociatorIso_hom_left D _)
        (toInternalAssociatorIso_hom_right D _)
        (toInternal_pairLeft_map_cell_heq α₁ α₂ α₃ h₁ h₂ h₁y h₂y _ _)
        (toInternalAssociatorIso_hom_cell_heq _ _ _ h₁y h₂y) rfl rfl
        (Category.comp_id _) (Category.comp_id _)).trans <|
        (heq_of_eq (PseudoDoubleCategory.associator_naturality α₁ α₂ α₃)).trans
          (vcomp_heq_of_heq rfl rfl rfl (toInternalAssociatorIso_hom_left D _).symm
            (toInternalAssociatorIso_hom_right D _).symm rfl rfl
            (toInternalAssociatorIso_hom_cell_heq _ _ _ h₁ h₂).symm
            (toInternal_pairRight_map_cell_heq α₁ α₂ α₃ h₁ h₂ h₁y h₂y _ _).symm
            (Category.id_comp _) (Category.id_comp _) rfl rfl)

private theorem toInternalAssociator_hom_left (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D]
    (X : ComposableTriple (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)) :
    ((toInternalAssociator D).hom.app X).left = 𝟙 X.fst.src :=
  toInternalAssociatorIso_hom_left D X

private theorem toInternalAssociator_hom_right (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D]
    (X : ComposableTriple (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)) :
    ((toInternalAssociator D).hom.app X).right = 𝟙 X.thd.tgt :=
  toInternalAssociatorIso_hom_right D X

section Coherences

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem toInternalAssociator_hom_cell_heq {a b c d : D}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) (h₁ h₂) :
    HEq ((toInternalAssociator D).hom.app ⟨⟨a, b, m⟩, ⟨b, c, n⟩, ⟨c, d, p⟩, h₁, h₂⟩).cell
      (associator m n p) :=
  toInternalAssociatorIso_hom_cell_heq m n p h₁ h₂

private theorem toInternalLeftUnitor_hom_left (X : LooseArrow D) :
    ((toInternalLeftUnitor D).hom.app X).left = 𝟙 X.src :=
  toInternalLeftUnitorIso_hom_left X

private theorem toInternalLeftUnitor_hom_right (X : LooseArrow D) :
    ((toInternalLeftUnitor D).hom.app X).right = 𝟙 X.tgt :=
  toInternalLeftUnitorIso_hom_right X

private theorem toInternalLeftUnitor_hom_cell_heq (X : LooseArrow D) :
    HEq ((toInternalLeftUnitor D).hom.app X).cell (leftUnitor X.loose) :=
  toInternalLeftUnitorIso_hom_cell_heq X

private theorem toInternalRightUnitor_hom_left (X : LooseArrow D) :
    ((toInternalRightUnitor D).hom.app X).left = 𝟙 X.src :=
  toInternalRightUnitorIso_hom_left X

private theorem toInternalRightUnitor_hom_right (X : LooseArrow D) :
    ((toInternalRightUnitor D).hom.app X).right = 𝟙 X.tgt :=
  toInternalRightUnitorIso_hom_right X

private theorem toInternalRightUnitor_hom_cell_heq (X : LooseArrow D) :
    HEq ((toInternalRightUnitor D).hom.app X).cell (rightUnitor X.loose) :=
  toInternalRightUnitorIso_hom_cell_heq X

private structure IsGlobularLift {a b : D} {m n : Loose a b}
    (α : Cell m n (𝟙 a) (𝟙 b)) {X Y : LooseArrow D} (φ : X ⟶ Y) : Prop where
  src_eq : X.src = a
  tgt_eq : X.tgt = b
  dst_src_eq : Y.src = a
  dst_tgt_eq : Y.tgt = b
  src_loose_heq : HEq X.loose m
  dst_loose_heq : HEq Y.loose n
  left_heq : HEq φ.left (𝟙 a)
  right_heq : HEq φ.right (𝟙 b)
  cell_heq : HEq φ.cell α

private theorem IsGlobularLift.ext {a b : D} {m n : Loose a b}
    {α β : Cell m n (𝟙 a) (𝟙 b)} {X Y : LooseArrow D} {φ ψ : X ⟶ Y}
    (hφ : IsGlobularLift α φ) (hψ : IsGlobularLift β ψ) (hαβ : α = β) : φ = ψ := by
  subst hαβ
  refine LooseArrow.Hom.ext' ?_ ?_ (hφ.cell_heq.trans hψ.cell_heq.symm)
  · exact eq_of_heq (hφ.left_heq.trans hψ.left_heq.symm)
  · exact eq_of_heq (hφ.right_heq.trans hψ.right_heq.symm)

private theorem IsGlobularLift.id_mk {a b : D} (m : Loose a b) :
    IsGlobularLift (cellId m) (𝟙 (LooseArrow.mk a b m)) where
  src_eq := rfl
  tgt_eq := rfl
  dst_src_eq := rfl
  dst_tgt_eq := rfl
  src_loose_heq := HEq.rfl
  dst_loose_heq := HEq.rfl
  left_heq := HEq.rfl
  right_heq := HEq.rfl
  cell_heq := HEq.rfl

private theorem IsGlobularLift.eqToHom_comp {a b : D} {m n : Loose a b}
    {α : Cell m n (𝟙 a) (𝟙 b)} {X Y Z : LooseArrow D} {φ : X ⟶ Y}
    (hφ : IsGlobularLift α φ) (h : Z = X) :
    IsGlobularLift α (eqToHom h ≫ φ) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact hφ

private theorem IsGlobularLift.vcomp {a b : D} {m n p : Loose a b}
    {α : Cell m n (𝟙 a) (𝟙 b)} {β : Cell n p (𝟙 a) (𝟙 b)}
    {X Y Z : LooseArrow D} {φ : X ⟶ Y} {ψ : Y ⟶ Z}
    (hφ : IsGlobularLift α φ) (hψ : IsGlobularLift β ψ) :
    IsGlobularLift (vcomp α β (Category.id_comp _) (Category.id_comp _)) (φ ≫ ψ) := by
  rcases hφ with ⟨hx1, hx2, hy1, hy2, hm, hn, hφl, hφr, hφc⟩
  rcases hψ with ⟨_, _, hz1, hz2, _, hp, hψl, hψr, hψc⟩
  rcases X with ⟨a₁, b₁, x⟩; rcases Y with ⟨a₂, b₂, y⟩; rcases Z with ⟨a₃, b₃, z⟩
  dsimp at hx1 hx2 hy1 hy2 hz1 hz2 hm hn hp hφl hφr hψl hψr
  subst hx1 hx2 hy1 hy2 hz1 hz2
  have hx : x = m := eq_of_heq hm
  have hy : y = n := eq_of_heq hn
  have hz : z = p := eq_of_heq hp
  have hfl : φ.left = 𝟙 _ := eq_of_heq hφl
  have hfr : φ.right = 𝟙 _ := eq_of_heq hφr
  have hgl : ψ.left = 𝟙 _ := eq_of_heq hψl
  have hgr : ψ.right = 𝟙 _ := eq_of_heq hψr
  refine ⟨rfl, rfl, rfl, rfl, heq_of_eq hx, heq_of_eq hz, ?_, ?_, ?_⟩
  · exact heq_of_eq (by change φ.left ≫ ψ.left = 𝟙 _; rw [hfl, hgl, Category.id_comp])
  · exact heq_of_eq (by change φ.right ≫ ψ.right = 𝟙 _; rw [hfr, hgr, Category.id_comp])
  · exact (heq_of_eq (LooseArrow.comp_cell φ ψ)).trans
      (vcomp_heq_of_heq hx hy hz hfl hfr hgl hgr hφc hψc
        rfl rfl (Category.id_comp _) (Category.id_comp _))

private theorem IsGlobularLift.hcomp {a b c : D} {m₁ n₁ : Loose a b} {m₂ n₂ : Loose b c}
    {α : Cell m₁ n₁ (𝟙 a) (𝟙 b)} {β : Cell m₂ n₂ (𝟙 b) (𝟙 c)}
    {X Y : ComposablePair (PseudoDoubleCategory.src.{u, v, w, x} D) (PseudoDoubleCategory.tgt D)}
    {φ : X ⟶ Y} (h₁ : IsGlobularLift α φ.fst) (h₂ : IsGlobularLift β φ.snd) :
    IsGlobularLift (hcomp α β)
      ((internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D).map φ) := by
  rcases h₁ with ⟨ha₁, hb₁, ha₂, hb₂, hx1, hy1, hφ1l, hφ1r, hφ1c⟩
  rcases h₂ with ⟨hb₁', hc₁, hb₂', hc₂, hx2, hy2, hφ2l, hφ2r, hφ2c⟩
  rcases X with ⟨⟨a₁, b₁, x₁⟩, ⟨b₁', c₁, x₂⟩, hx⟩
  rcases Y with ⟨⟨a₂, b₂, y₁⟩, ⟨b₂', c₂, y₂⟩, hy⟩
  dsimp [PseudoDoubleCategory.src, PseudoDoubleCategory.tgt] at hx hy
  subst hx hy
  dsimp at ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ hx1 hy1 hx2 hy2 hφ1l hφ1r hφ2l hφ2r
  subst ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
  have hm₁ : x₁ = m₁ := eq_of_heq hx1
  have hm₂ : x₂ = m₂ := eq_of_heq hx2
  have hn₁ : y₁ = n₁ := eq_of_heq hy1
  have hn₂ : y₂ = n₂ := eq_of_heq hy2
  dsimp [Functor.comp_obj, Functor.comp_map, internalPairToLoosePair, PseudoDoubleCategory.comp]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, hφ1l, hφ2r, ?_⟩
  · exact heq_of_eq (congrArg₂ looseComp hm₁ ((castLoose_rfl _ _).trans hm₂))
  · exact heq_of_eq (congrArg₂ looseComp hn₁ ((castLoose_rfl _ _).trans hn₂))
  · exact hcomp_heq_of_heq hm₁ ((castLoose_rfl _ _).trans hm₂)
      hn₁ ((castLoose_rfl _ _).trans hn₂)
      (eq_of_heq hφ1l) (eq_of_heq hφ1r) (eq_of_heq hφ2r)
      hφ1c ((internalPairSndCell_heq _).trans hφ2c)

private theorem IsGlobularLift.leftUnitor {a b : D} (m : Loose a b) :
    IsGlobularLift (leftUnitor m) ((toInternalLeftUnitor D).hom.app ⟨a, b, m⟩) where
  src_eq := rfl
  tgt_eq := rfl
  dst_src_eq := rfl
  dst_tgt_eq := rfl
  src_loose_heq := HEq.rfl
  dst_loose_heq := HEq.rfl
  left_heq := heq_of_eq (toInternalLeftUnitor_hom_left ⟨a, b, m⟩)
  right_heq := heq_of_eq (toInternalLeftUnitor_hom_right ⟨a, b, m⟩)
  cell_heq := toInternalLeftUnitor_hom_cell_heq ⟨a, b, m⟩

private theorem IsGlobularLift.rightUnitor {a b : D} (m : Loose a b) :
    IsGlobularLift (rightUnitor m) ((toInternalRightUnitor D).hom.app ⟨a, b, m⟩) where
  src_eq := rfl
  tgt_eq := rfl
  dst_src_eq := rfl
  dst_tgt_eq := rfl
  src_loose_heq := HEq.rfl
  dst_loose_heq := HEq.rfl
  left_heq := heq_of_eq (toInternalRightUnitor_hom_left ⟨a, b, m⟩)
  right_heq := heq_of_eq (toInternalRightUnitor_hom_right ⟨a, b, m⟩)
  cell_heq := toInternalRightUnitor_hom_cell_heq ⟨a, b, m⟩

private theorem IsGlobularLift.associator {a b c d : D}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) (h₁ h₂) :
    IsGlobularLift (associator m n p)
      ((toInternalAssociator D).hom.app ⟨⟨a, b, m⟩, ⟨b, c, n⟩, ⟨c, d, p⟩, h₁, h₂⟩) where
  src_eq := rfl
  tgt_eq := rfl
  dst_src_eq := rfl
  dst_tgt_eq := rfl
  src_loose_heq := HEq.rfl
  dst_loose_heq := HEq.rfl
  left_heq := heq_of_eq (toInternalAssociator_hom_left D _)
  right_heq := heq_of_eq (toInternalAssociator_hom_right D _)
  cell_heq := toInternalAssociator_hom_cell_heq m n p h₁ h₂

end Coherences

/-- The internal pseudo double category associated to any `PseudoDoubleCategory D`, with
`D₁ = LooseArrow D`. -/
def PseudoDoubleCategory.toInternal (D : Type u) [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] :
    InternalPseudoDoubleCategory.{u, v, max u w, max v x} D (LooseArrow.{u, v, w, x} D) where
  src := PseudoDoubleCategory.src D
  tgt := PseudoDoubleCategory.tgt D
  unit := PseudoDoubleCategory.unit D
  comp := internalPairToLoosePair D ⋙ PseudoDoubleCategory.comp D
  unit_src := PseudoDoubleCategory.unit_comp_src D
  unit_tgt := PseudoDoubleCategory.unit_comp_tgt D
  comp_src := toInternal_comp_src D
  comp_tgt := toInternal_comp_tgt D
  leftUnitor := toInternalLeftUnitor D
  rightUnitor := toInternalRightUnitor D
  associator := toInternalAssociator D
  leftUnitor_src m := PseudoDoubleCategory.isHomLift_src_leftUnitorNatIso_hom D m
  leftUnitor_tgt m := PseudoDoubleCategory.isHomLift_tgt_leftUnitorNatIso_hom D m
  rightUnitor_src m := PseudoDoubleCategory.isHomLift_src_rightUnitorNatIso_hom D m
  rightUnitor_tgt m := PseudoDoubleCategory.isHomLift_tgt_rightUnitorNatIso_hom D m
  associator_src X := Functor.isHomLift_iff_map_eq.mpr (toInternalAssociator_hom_left D X)
  associator_tgt X := Functor.isHomLift_iff_map_eq.mpr (toInternalAssociator_hom_right D X)
  pentagon {m n p q} h₁ h₂ h₃ := by
    rcases m with ⟨a, b, m⟩; rcases n with ⟨b', c, n⟩
    rcases p with ⟨c', d, p⟩; rcases q with ⟨d', e, q⟩
    have h₁' : b = b' := h₁; have h₂' : c = c' := h₂; have h₃' : d = d' := h₃
    obtain rfl : b' = b := h₁'.symm
    obtain rfl : c' = c := h₂'.symm
    obtain rfl : d' = d := h₃'.symm
    refine (Category.assoc _ _ _).symm.trans (IsGlobularLift.ext ?_ ?_
      (PseudoDoubleCategory.pentagon m n p q))
    · refine ((IsGlobularLift.hcomp (IsGlobularLift.associator m n p _ _)
        (IsGlobularLift.id_mk q)).vcomp
        (IsGlobularLift.associator m (looseComp n p) q _ _)).vcomp
        (IsGlobularLift.hcomp (IsGlobularLift.id_mk m) (IsGlobularLift.associator n p q _ _))
    · exact (IsGlobularLift.associator (looseComp m n) p q _ _).vcomp
        (IsGlobularLift.associator m n (looseComp p q) _ _)
  triangle {m n} h := by
    rcases m with ⟨a, b, m⟩; rcases n with ⟨b', c, n⟩
    have h' : b = b' := h; obtain rfl : b' = b := h'.symm
    refine IsGlobularLift.ext ?_ ?_ (PseudoDoubleCategory.triangle m n)
    · refine IsGlobularLift.vcomp ?_ ?_
      · exact IsGlobularLift.associator m (looseId _) n _ _
      · refine IsGlobularLift.hcomp ?_ ?_
        · exact IsGlobularLift.id_mk m
        · exact (IsGlobularLift.leftUnitor n).eqToHom_comp _
    · refine IsGlobularLift.hcomp ?_ ?_
      · exact IsGlobularLift.rightUnitor m
      · exact IsGlobularLift.id_mk n

end ToInternal

end TauCeti
