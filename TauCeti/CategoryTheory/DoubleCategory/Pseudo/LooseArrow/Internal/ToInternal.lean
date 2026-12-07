/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Internal.Basic
public import Mathlib.CategoryTheory.IsoCat

/-!
# Forward internal packaging of a pseudo double category

Given any `PseudoDoubleCategory D`, `TauCeti.PseudoDoubleCategory.toInternal D` packages
`(D, LooseArrow D)` as an `InternalPseudoDoubleCategory D (LooseArrow D)` (Shulman, Definition 2.1).

## Main declarations

* `TauCeti.PseudoDoubleCategory.composablePairIsoInternal`: strict isomorphism of categories
  between `LooseArrow.ComposablePair D` and
  `InternalPseudoDoubleCategory.ComposablePair (src D) (tgt D)`.
* `TauCeti.PseudoDoubleCategory.toInternalData`: the underlying `InternalPseudoDoubleCategoryData`
  on `(D, LooseArrow D)`.
* `TauCeti.PseudoDoubleCategory.toInternal`: the bundled `InternalPseudoDoubleCategory`
  on `D` and `LooseArrow D`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 2.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

section RoundTripHelpers

private theorem vcomp_heq_of_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D]
    {a b c d e e' : D} {m₁ m₂ : PseudoDoubleCategoryStruct.Loose a b}
    {n₁ n₂ : PseudoDoubleCategoryStruct.Loose c d}
    {p₁ p₂ : PseudoDoubleCategoryStruct.Loose e e'}
    {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d} {f₁' f₂' : c ⟶ e} {g₁' g₂' : d ⟶ e'}
    {fh₁ : a ⟶ e} {gh₁ : b ⟶ e'} {fh₂ : a ⟶ e} {gh₂ : b ⟶ e'}
    {α₁ : PseudoDoubleCategoryStruct.Cell m₁ n₁ f₁ g₁}
    {β₁ : PseudoDoubleCategoryStruct.Cell n₁ p₁ f₁' g₁'}
    {α₂ : PseudoDoubleCategoryStruct.Cell m₂ n₂ f₂ g₂}
    {β₂ : PseudoDoubleCategoryStruct.Cell n₂ p₂ f₂' g₂'}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hp : p₁ = p₂)
    (hf₁ : f₁ = f₂) (hg₁ : g₁ = g₂) (hf₁' : f₁' = f₂') (hg₁' : g₁' = g₂')
    (hα : α₁ ≍ α₂) (hβ : β₁ ≍ β₂)
    (heq₁ : f₁ ≫ f₁' = fh₁) (heg₁ : g₁ ≫ g₁' = gh₁)
    (heq₂ : f₂ ≫ f₂' = fh₂) (heg₂ : g₂ ≫ g₂' = gh₂) :
    PseudoDoubleCategoryStruct.vcomp α₁ β₁ heq₁ heg₁ ≍
      PseudoDoubleCategoryStruct.vcomp α₂ β₂ heq₂ heg₂ := by
  subst hm hn hp hf₁ hg₁ hf₁' hg₁' heq₁ heg₁ heq₂ heg₂
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hβ
  rfl

private theorem hcomp_heq_of_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D]
    {a b c a' b' c' : D} {m₁ m₂ : PseudoDoubleCategoryStruct.Loose a b}
    {n₁ n₂ : PseudoDoubleCategoryStruct.Loose b c}
    {m₁' m₂' : PseudoDoubleCategoryStruct.Loose a' b'}
    {n₁' n₂' : PseudoDoubleCategoryStruct.Loose b' c'}
    {f₁ f₂ : a ⟶ a'} {g₁ g₂ : b ⟶ b'} {h₁ h₂ : c ⟶ c'}
    {α₁ : PseudoDoubleCategoryStruct.Cell m₁ m₁' f₁ g₁}
    {β₁ : PseudoDoubleCategoryStruct.Cell n₁ n₁' g₁ h₁}
    {α₂ : PseudoDoubleCategoryStruct.Cell m₂ m₂' f₂ g₂}
    {β₂ : PseudoDoubleCategoryStruct.Cell n₂ n₂' g₂ h₂}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hm' : m₁' = m₂') (hn' : n₁' = n₂')
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (hα : α₁ ≍ α₂) (hβ : β₁ ≍ β₂) :
    PseudoDoubleCategoryStruct.hcomp α₁ β₁ ≍ PseudoDoubleCategoryStruct.hcomp α₂ β₂ := by
  subst hm hn hm' hn' hf hg hh
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hβ
  rfl

private theorem associator_heq_of_eq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D] {a b c d : D}
    {m m' : PseudoDoubleCategoryStruct.Loose a b}
    {n n' : PseudoDoubleCategoryStruct.Loose b c}
    {p p' : PseudoDoubleCategoryStruct.Loose c d}
    (hm : m = m') (hn : n = n') (hp : p = p') :
    PseudoDoubleCategoryStruct.associator m n p ≍
      PseudoDoubleCategoryStruct.associator m' n' p' := by
  subst hm hn hp; rfl

/-- The left vertical component of `eqToHom h` in `LooseArrow D` is `eqToHom` of the
equality on `src`. -/
@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.LooseArrow.eqToHom_left {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {X Y : LooseArrow D} (h : X = Y) :
    (eqToHom h).left = eqToHom (congrArg LooseArrow.src h) := by
  subst h; rfl

/-- The right vertical component of `eqToHom h` in `LooseArrow D` is `eqToHom` of the
equality on `tgt`. -/
@[simp]
theorem _root_.TauCeti.PseudoDoubleCategory.LooseArrow.eqToHom_right {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {X Y : LooseArrow D} (h : X = Y) :
    (eqToHom h).right = eqToHom (congrArg LooseArrow.tgt h) := by
  subst h; rfl

private theorem eqToHom_cell_vcomp_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {X Y Z : LooseArrow D} (h : X = Y) (φ : Y ⟶ Z) :
    (eqToHom h ≫ φ).cell ≍ φ.cell := by
  subst h; rw [eqToHom_refl, Category.id_comp]

end RoundTripHelpers

/-! ### Forward packaging of a `PseudoDoubleCategory` as an internal one -/

namespace PseudoDoubleCategory

open InternalPseudoDoubleCategory

section ToInternal

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem eqToHom_tgt_src_elim {a b c a' b' c' : D}
    {m : Loose a b} {n : Loose b c} {m' : Loose a' b'} {n' : Loose b' c'}
    (hx : (tgt D).obj ⟨a, b, m⟩ = (src D).obj ⟨b, c, n⟩)
    (hy : (tgt D).obj ⟨a', b', m'⟩ = (src D).obj ⟨b', c', n'⟩)
    (φ₁ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a', b', m'⟩)
    (φ₂ : (⟨b, c, n⟩ : LooseArrow D) ⟶ ⟨b', c', n'⟩)
    (h : (tgt D).map φ₁ ≫ eqToHom hy = eqToHom hx ≫ (src D).map φ₂) :
    φ₁.right = φ₂.left := by
  have hx' : (eqToHom hx : b ⟶ b) = 𝟙 b := eqToHom_refl b _
  have hy' : (eqToHom hy : b' ⟶ b') = 𝟙 b' := eqToHom_refl b' _
  have h' : φ₁.right ≫ (eqToHom hy : b' ⟶ b') = (eqToHom hx : b ⟶ b) ≫ φ₂.left := h
  simpa [hx', hy'] using h'

theorem tgt_map_comp_eqToHom_src_map {a b c a' b' c' : D}
    {m : Loose a b} {n : Loose b c} {m' : Loose a' b'} {n' : Loose b' c'}
    {φ₁ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a', b', m'⟩}
    {φ₂ : (⟨b, c, n⟩ : LooseArrow D) ⟶ ⟨b', c', n'⟩} (h : φ₁.right = φ₂.left) :
    (tgt D).map φ₁ ≫ eqToHom (rfl : (tgt D).obj ⟨a', b', m'⟩ = (src D).obj ⟨b', c', n'⟩) =
      eqToHom (rfl : (tgt D).obj ⟨a, b, m⟩ = (src D).obj ⟨b, c, n⟩) ≫ (src D).map φ₂ :=
  (by simpa using h : φ₁.right ≫ 𝟙 b' = 𝟙 b ≫ φ₂.left)

theorem pair_hom_frames {X Y : ComposablePair (src D) (tgt D)} (φ : X ⟶ Y) :
    φ.fst.right ≍ φ.snd.left := by
  rcases X with ⟨⟨sx, mx, lx⟩, ⟨sx', mx', lx'⟩, hx⟩
  rcases Y with ⟨⟨sy, my, ly⟩, ⟨sy', my', ly'⟩, hy⟩
  simp only [tgt_obj, src_obj] at hx hy
  subst sx' sy'
  exact heq_of_eq (eqToHom_tgt_src_elim D hx hy φ.fst φ.snd φ.eq)

/-- Compatibility of vertical composition with `Cell.castEndpoints`. -/
private theorem vcomp_castEndpoints {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g')
    (ha₁ : a = a) (hb₁ : b = b) (hc₁ : c = c) (hd₁ : d = d)
    (hf₁ : f ≍ f) (hg₁ : g ≍ g)
    (hc₂ : c = c) (hd₂ : d = d) (he₂ : e = e) (he₂' : e' = e')
    (hf₂ : f' ≍ f') (hg₂ : g' ≍ g') :
    vcomp α β rfl rfl ≍
      vcomp (α.castEndpoints ha₁ hb₁ hc₁ hd₁ hf₁ hg₁)
        (β.castEndpoints hc₂ hd₂ he₂ he₂' hf₂ hg₂) rfl rfl := by
  rw [eq_of_heq (Cell.castEndpoints_heq α ha₁ hb₁ hc₁ hd₁ hf₁ hg₁),
      eq_of_heq (Cell.castEndpoints_heq β hc₂ hd₂ he₂ he₂' hf₂ hg₂)]
  exact vcomp_heq_vcomp α β _ _ _ _

/-- Two morphisms of `LooseArrow.ComposablePair D` over equal objects are heterogeneously equal
when their components are heterogeneously equal. -/
theorem composablePairHom_hext {X X' Y Y' : LooseArrow.ComposablePair.{u, v, w, x} D}
    {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (hX : X = X') (hY : Y = Y')
    (hl : φ.left ≍ ψ.left) (hm : φ.mid ≍ ψ.mid) (hr : φ.right ≍ ψ.right)
    (hf : φ.fstCell ≍ ψ.fstCell) (hs : φ.sndCell ≍ ψ.sndCell) :
    φ ≍ ψ := by
  cases hX; cases hY
  exact heq_of_eq (LooseArrow.ComposablePair.Hom.ext'
    (eq_of_heq hl) (eq_of_heq hm) (eq_of_heq hr) hf hs)

/-- Strict isomorphism of categories between `LooseArrow.ComposablePair D` and the strict fiber
product `InternalPseudoDoubleCategory.ComposablePair (src D) (tgt D)`. -/
@[expose]
def composablePairIsoInternal :
    IsoCat (LooseArrow.ComposablePair.{u, v, w, x} D)
      (InternalPseudoDoubleCategory.ComposablePair (src D) (tgt D)) where
  functor :=
    { obj X := ⟨⟨X.left, X.mid, X.fstLoose⟩, ⟨X.mid, X.right, X.sndLoose⟩, rfl⟩
      map φ := ⟨⟨φ.left, φ.mid, φ.fstCell⟩, ⟨φ.mid, φ.right, φ.sndCell⟩,
        tgt_map_comp_eqToHom_src_map D rfl⟩ }
  inverse :=
    { obj X := ⟨X.fst.src, X.fst.tgt, X.snd.tgt, X.fst.loose, X.snd.loose.cast X.eq.symm rfl⟩
      map {X Y} φ := ⟨φ.fst.left, φ.fst.right, φ.snd.right, φ.fst.cell,
        φ.snd.cell.castEndpoints X.eq.symm rfl Y.eq.symm rfl
          (pair_hom_frames D φ).symm HEq.rfl⟩
      map_id X := by
        rcases X with ⟨⟨sa, sb, sm⟩, ⟨sb', sc, sn⟩, hx⟩
        simp only [tgt_obj, src_obj] at hx; subst sb'
        exact LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl HEq.rfl
          ((Cell.castEndpoints_heq _ _ _ _ _ _ _).trans HEq.rfl)
      map_comp {X Y Z} φ ψ := by
        rcases φ with ⟨⟨fl, fm, fc⟩, ⟨sl, sr, sc⟩, hφ⟩
        rcases ψ with ⟨⟨fl', fm', fc'⟩, ⟨sl', sr', sc'⟩, hψ⟩
        rcases X with ⟨⟨xa, xb, xm⟩, ⟨xb', xc, xn⟩, hx⟩
        rcases Y with ⟨⟨ya, yb, ym⟩, ⟨yb', yc, yn⟩, hy⟩
        rcases Z with ⟨⟨za, zb, zm⟩, ⟨zb', zc, zn⟩, hz⟩
        simp only [tgt_obj, src_obj] at hx hy hz
        subst xb' yb' zb'
        have h1 : sl = fm := (eqToHom_tgt_src_elim D hx hy _ _ hφ).symm
        have h2 : sl' = fm' := (eqToHom_tgt_src_elim D hy hz _ _ hψ).symm
        subst sl sl'
        refine LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl HEq.rfl ?_
        exact (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans
          (vcomp_castEndpoints D sc sc' _ _ _ _ _ _ _ _ _ _ _ _) }
  unit_eq := Functor.hext (fun _ => rfl) fun _ _ _ =>
    composablePairHom_hext D rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      ((Cell.castEndpoints_heq _ _ _ _ _ _ _).symm)
  counit_eq := by
    refine Functor.hext (fun X => ?_) fun {X Y} φ => ?_
    · rcases X with ⟨⟨sa, sb, sm⟩, ⟨sb', sc, sn⟩, hx⟩
      simp only [tgt_obj, src_obj] at hx; subst sb'; rfl
    · rcases X with ⟨⟨sa, sb, sm⟩, ⟨sb', sc, sn⟩, hx⟩
      rcases Y with ⟨⟨ta, tb, tm⟩, ⟨tb', tc, tn⟩, hy⟩
      rcases φ with ⟨⟨fl, fm, fc⟩, ⟨sl, sr, sc'⟩, hφ⟩
      simp only [tgt_obj, src_obj] at hx hy
      subst sb' tb'
      have h1 : sl = fm := (eqToHom_tgt_src_elim D hx hy _ _ hφ).symm
      subst sl
      exact heq_of_eq (ComposablePair.hom_ext rfl (LooseArrow.Hom.ext' rfl rfl
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)))

@[simp]
theorem composablePairIsoInternal_functor_obj (X : LooseArrow.ComposablePair.{u, v, w, x} D) :
    (composablePairIsoInternal D).functor.obj X =
      ⟨⟨X.left, X.mid, X.fstLoose⟩, ⟨X.mid, X.right, X.sndLoose⟩, rfl⟩ := by
  rfl

@[simp]
theorem composablePairIsoInternal_functor_map {X Y : LooseArrow.ComposablePair.{u, v, w, x} D}
    (φ : X ⟶ Y) :
    (composablePairIsoInternal D).functor.map φ =
      ⟨⟨φ.left, φ.mid, φ.fstCell⟩, ⟨φ.mid, φ.right, φ.sndCell⟩,
        tgt_map_comp_eqToHom_src_map D rfl⟩ :=
  rfl

@[simp]
theorem composablePairIsoInternal_inverse_obj (X : ComposablePair (src D) (tgt D)) :
    (composablePairIsoInternal D).inverse.obj X =
      ⟨X.fst.src, X.fst.tgt, X.snd.tgt, X.fst.loose, X.snd.loose.cast X.eq.symm rfl⟩ := by
  rfl

@[simp]
theorem composablePairIsoInternal_inverse_map {X Y : ComposablePair (src D) (tgt D)} (φ : X ⟶ Y) :
    (composablePairIsoInternal D).inverse.map φ =
      ⟨φ.fst.left, φ.fst.right, φ.snd.right, φ.fst.cell,
        φ.snd.cell.castEndpoints X.eq.symm rfl Y.eq.symm rfl
          (pair_hom_frames D φ).symm HEq.rfl⟩ := by
  rfl

/-- The underlying `InternalPseudoDoubleCategoryData` for `PseudoDoubleCategory.toInternal D`. -/
@[expose, reducible]
def toInternalData :
    InternalPseudoDoubleCategoryData.{u, v, max u w, max v x} D (LooseArrow.{u, v, w, x} D) where
  src := src D
  tgt := tgt D
  unit := unit D
  comp := (composablePairIsoInternal D).inverse ⋙ hcompFunctor D
  unit_comp_src := unit_comp_src D
  unit_comp_tgt := unit_comp_tgt D
  comp_comp_src := rfl
  comp_comp_tgt := Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

@[simp]
theorem toInternalData_src : (toInternalData D).src = src D := (rfl)

@[simp]
theorem toInternalData_tgt : (toInternalData D).tgt = tgt D := (rfl)

@[simp]
theorem toInternalData_comp :
    (toInternalData D).comp = (composablePairIsoInternal D).inverse ⋙ hcompFunctor D := (rfl)

/-- View a composable triple in `ComposableTriple (src D) (tgt D)` as a
`LooseArrow.ComposableTriple D` by casting its middle and third loose arrows. -/
@[expose, reducible]
def toLooseComposableTriple (X : ComposableTriple (src D) (tgt D)) :
    LooseArrow.ComposableTriple.{u, v, w, x} D :=
  ⟨X.fst.src, X.fst.tgt, X.snd.tgt, X.thd.tgt,
    X.fst.loose, X.snd.loose.cast X.eq₁₂.symm rfl, X.thd.loose.cast X.eq₂₃.symm rfl⟩

theorem toInternalData_pairLeft_comp_obj (X : ComposableTriple (src D) (tgt D)) :
    ((toInternalData D).pairLeft ⋙ (toInternalData D).comp).obj X =
      (pairLeft D ⋙ hcompFunctor D).obj (toLooseComposableTriple D X) := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, ⟨c', d, p⟩, h₁, h₂⟩
  simp only [tgt_obj, src_obj] at h₁ h₂
  subst b' c'
  rfl

theorem toInternalData_pairRight_comp_obj (X : ComposableTriple (src D) (tgt D)) :
    ((toInternalData D).pairRight ⋙ (toInternalData D).comp).obj X =
      (pairRight D ⋙ hcompFunctor D).obj (toLooseComposableTriple D X) := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, ⟨c', d, p⟩, h₁, h₂⟩
  simp only [tgt_obj, src_obj] at h₁ h₂
  subst b' c'
  rfl

/-- Component at `X` of the associator isomorphism for `toInternal D`. -/
@[expose]
def toInternalAssociatorComponent (X : ComposableTriple (src D) (tgt D)) :
    ((toInternalData D).pairLeft ⋙ (toInternalData D).comp).obj X ≅
      ((toInternalData D).pairRight ⋙ (toInternalData D).comp).obj X :=
  eqToIso (toInternalData_pairLeft_comp_obj D X) ≪≫
    (associatorNatIso D).app (toLooseComposableTriple D X) ≪≫
      (eqToIso (toInternalData_pairRight_comp_obj D X)).symm

private theorem toInternalAssociatorComponent_hom_of_mk {a b c d : D}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (toInternalAssociatorComponent D
        ⟨⟨a, b, m⟩, ⟨b, c, n⟩, ⟨c, d, p⟩, rfl, rfl⟩).hom =
      ⟨𝟙 a, 𝟙 d, associator m n p⟩ := by
  have h1 : ((associatorNatIso D).app ⟨a, b, c, d, m, n, p⟩).hom =
      ⟨𝟙 a, 𝟙 d, associator m n p⟩ :=
    associatorNatIso_hom_app D ⟨a, b, c, d, m, n, p⟩
  have h2 : (⟨𝟙 a, 𝟙 d, associator m n p⟩ :
      (pairLeft D ⋙ hcompFunctor D).obj ⟨a, b, c, d, m, n, p⟩ ⟶
        (pairRight D ⋙ hcompFunctor D).obj ⟨a, b, c, d, m, n, p⟩) ≍
      (⟨𝟙 a, 𝟙 d, associator m n p⟩ :
        ((toInternalData D).pairLeft ⋙ (toInternalData D).comp).obj
          ⟨⟨a, b, m⟩, ⟨b, c, n⟩, ⟨c, d, p⟩, rfl, rfl⟩ ⟶
        ((toInternalData D).pairRight ⋙ (toInternalData D).comp).obj
          ⟨⟨a, b, m⟩, ⟨b, c, n⟩, ⟨c, d, p⟩, rfl, rfl⟩) :=
    HEq.rfl
  exact ((conj_eqToHom_iff_heq' _ _
    (toInternalData_pairLeft_comp_obj D ⟨⟨a, b, m⟩, ⟨b, c, n⟩, ⟨c, d, p⟩, rfl, rfl⟩)
    (toInternalData_pairRight_comp_obj D
      ⟨⟨a, b, m⟩, ⟨b, c, n⟩, ⟨c, d, p⟩, rfl, rfl⟩).symm).mpr
    (((heq_of_eq h1).trans h2).symm)).symm

private theorem toInternalAssociatorComponent_hom_left_eq_id
    (X : ComposableTriple (src D) (tgt D)) :
    (toInternalAssociatorComponent D X).hom.left = 𝟙 X.fst.src := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, ⟨c', d, p⟩, h₁, h₂⟩
  simp only [tgt_obj, src_obj] at h₁ h₂
  subst b' c'
  rw [toInternalAssociatorComponent_hom_of_mk]

private theorem toInternalAssociatorComponent_hom_right_eq_id
    (X : ComposableTriple (src D) (tgt D)) :
    (toInternalAssociatorComponent D X).hom.right = 𝟙 X.thd.tgt := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, ⟨c', d, p⟩, h₁, h₂⟩
  simp only [tgt_obj, src_obj] at h₁ h₂
  subst b' c'
  rw [toInternalAssociatorComponent_hom_of_mk]

theorem src_map_toInternalAssociatorComponent (X : ComposableTriple (src D) (tgt D)) :
    (toInternalData D).src.map (toInternalAssociatorComponent D X).hom =
      eqToHom ((toInternalData D).src_pairLeft_comp_eq_pairRight_comp_obj X) := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, ⟨c', d, p⟩, h₁, h₂⟩
  simp only [tgt_obj, src_obj] at h₁ h₂
  subst b' c'
  rw [toInternalAssociatorComponent_hom_of_mk]
  change 𝟙 a = eqToHom (rfl : a = a)
  simp

theorem tgt_map_toInternalAssociatorComponent (X : ComposableTriple (src D) (tgt D)) :
    (toInternalData D).tgt.map (toInternalAssociatorComponent D X).hom =
      eqToHom ((toInternalData D).tgt_pairLeft_comp_eq_pairRight_comp_obj X) := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, ⟨c', d, p⟩, h₁, h₂⟩
  simp only [tgt_obj, src_obj] at h₁ h₂
  subst b' c'
  rw [toInternalAssociatorComponent_hom_of_mk]
  change 𝟙 d = eqToHom (rfl : d = d)
  simp

private theorem toInternalAssociatorComponent_hom_left (X : ComposableTriple (src D) (tgt D)) :
    (toInternalAssociatorComponent D X).hom.left =
      eqToHom ((toInternalData D).src_pairLeft_comp_eq_pairRight_comp_obj X) :=
  src_map_toInternalAssociatorComponent D X

private theorem toInternalAssociatorComponent_hom_right (X : ComposableTriple (src D) (tgt D)) :
    (toInternalAssociatorComponent D X).hom.right =
      eqToHom ((toInternalData D).tgt_pairLeft_comp_eq_pairRight_comp_obj X) :=
  tgt_map_toInternalAssociatorComponent D X

private theorem toInternalAssociatorComponent_hom_cell_heq (X : ComposableTriple (src D) (tgt D)) :
    (toInternalAssociatorComponent D X).hom.cell ≍
      associator X.fst.loose (X.snd.loose.cast X.eq₁₂.symm rfl)
        (X.thd.loose.cast X.eq₂₃.symm rfl) := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, ⟨c', d, p⟩, h₁, h₂⟩
  simp only [tgt_obj, src_obj] at h₁ h₂
  subst b' c'
  rw [toInternalAssociatorComponent_hom_of_mk]
  exact associator_heq_of_eq rfl (eq_of_heq (Loose.cast_heq _ _ _)).symm
    (eq_of_heq (Loose.cast_heq _ _ _)).symm

private theorem toInternalData_comp_map_left {X Y : ComposablePair (src D) (tgt D)} (φ : X ⟶ Y) :
    ((toInternalData D).comp.map φ).left = φ.fst.left := rfl

private theorem toInternalData_comp_map_right {X Y : ComposablePair (src D) (tgt D)} (φ : X ⟶ Y) :
    ((toInternalData D).comp.map φ).right = φ.snd.right := rfl

private theorem toInternalData_comp_map_cell_heq
    {X Y : ComposablePair (src D) (tgt D)} (φ : X ⟶ Y) :
    ((toInternalData D).comp.map φ).cell ≍
      hcomp φ.fst.cell (φ.snd.cell.castEndpoints X.eq.symm rfl Y.eq.symm rfl
        (pair_hom_frames D φ).symm HEq.rfl) :=
  HEq.rfl

/-- Naturality of the associator in `PseudoDoubleCategory.toInternal D`. -/
theorem toInternal_associator_naturality
    {X Y : ComposableTriple (src D) (tgt D)} (φ : X ⟶ Y) :
    ((toInternalData D).pairLeft ⋙ (toInternalData D).comp).map φ ≫
        (toInternalAssociatorComponent D Y).hom =
      (toInternalAssociatorComponent D X).hom ≫
        ((toInternalData D).pairRight ⋙ (toInternalData D).comp).map φ := by
  rcases X with ⟨⟨xa, xb, xm⟩, ⟨xb', xc, xn⟩, ⟨xc', xd, xp⟩, hx₁, hx₂⟩
  rcases Y with ⟨⟨ya, yb, ym⟩, ⟨yb', yc, yn⟩, ⟨yc', yd, yp⟩, hy₁, hy₂⟩
  simp only [tgt_obj, src_obj] at hx₁ hx₂ hy₁ hy₂
  subst xb' xc' yb' yc'
  rcases φ with ⟨⟨f₀, f₁, c₁⟩, ⟨f₁', f₂, c₂⟩, ⟨f₂', f₃, c₃⟩, h₁₂, h₂₃⟩
  have hf₁ : f₁' = f₁ := (eqToHom_tgt_src_elim D hx₁ hy₁ _ _ h₁₂).symm
  have hf₂ : f₂' = f₂ := (eqToHom_tgt_src_elim D hx₂ hy₂ _ _ h₂₃).symm
  subst f₁' f₂'
  dsimp only at f₀ f₁ f₂ f₃ c₁ c₂ c₃
  rw [toInternalAssociatorComponent_hom_of_mk D ym yn yp,
    toInternalAssociatorComponent_hom_of_mk D xm xn xp]
  refine LooseArrow.Hom.ext' ?_ ?_ ?_
  · exact (Category.comp_id f₀).trans (Category.id_comp f₀).symm
  · exact (Category.comp_id f₃).trans (Category.id_comp f₃).symm
  · rw [LooseArrow.comp_cell, LooseArrow.comp_cell]
    have hmid := vcomp_naturality_heq (hcomp (hcomp c₁ c₂) c₃) (hcomp c₁ (hcomp c₂ c₃))
      (associator xm xn xp) (associator ym yn yp) (associator_naturality c₁ c₂ c₃)
    refine HEq.trans ?_ (hmid.trans (HEq.symm ?_))
    · refine vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl ?_ HEq.rfl _ _ _ _
      dsimp only [Functor.comp_map, InternalPseudoDoubleCategoryData.pairLeft_map]
      exact (toInternalData_comp_map_cell_heq D _).trans
        (hcomp_heq_of_heq rfl (eq_of_heq (Loose.cast_heq _ _ _)) rfl
          (eq_of_heq (Loose.cast_heq _ _ _)) rfl rfl rfl
          ((toInternalData_comp_map_cell_heq D _).trans
            (hcomp_heq_of_heq rfl (eq_of_heq (Loose.cast_heq _ _ _)) rfl
              (eq_of_heq (Loose.cast_heq _ _ _)) rfl rfl rfl HEq.rfl
              (Cell.castEndpoints_heq _ _ _ _ _ _ _)))
          (Cell.castEndpoints_heq _ _ _ _ _ _ _))
    · refine vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl HEq.rfl ?_ _ _ _ _
      dsimp only [Functor.comp_map, InternalPseudoDoubleCategoryData.pairRight_map]
      exact (toInternalData_comp_map_cell_heq D _).trans
        (hcomp_heq_of_heq rfl (eq_of_heq (Loose.cast_heq _ _ _)) rfl
          (eq_of_heq (Loose.cast_heq _ _ _)) rfl rfl rfl HEq.rfl
          ((Cell.castEndpoints_heq _ _ _ _ _ _ _).trans
            ((toInternalData_comp_map_cell_heq D _).trans
              (hcomp_heq_of_heq rfl (eq_of_heq (Loose.cast_heq _ _ _)) rfl
                (eq_of_heq (Loose.cast_heq _ _ _)) rfl rfl rfl HEq.rfl
                (Cell.castEndpoints_heq _ _ _ _ _ _ _)))))

private theorem toInternal_pentagon_lhs_cell_heq {m n p q : LooseArrow D}
    (h₁ : (tgt D).obj m = (src D).obj n) (h₂ : (tgt D).obj n = (src D).obj p)
    (h₃ : (tgt D).obj p = (src D).obj q) :
    ((toInternalData D).comp.map (⟨(toInternalAssociatorComponent D ⟨m, n, p, h₁, h₂⟩).hom,
      𝟙 q, by rw [tgt_map_toInternalAssociatorComponent, Functor.map_id, Category.comp_id,
        eqToHom_trans]⟩ :
      ComposablePair.Hom ((toInternalData D).pairLeft.obj
        ⟨(toInternalData D).comp.obj ⟨m, n, h₁⟩, p, q,
          ((toInternalData D).tgt_comp_obj ⟨m, n, h₁⟩).trans h₂, h₃⟩)
        ((toInternalData D).pairLeft.obj ⟨m, (toInternalData D).comp.obj ⟨n, p, h₂⟩, q,
          h₁.trans ((toInternalData D).src_comp_obj ⟨n, p, h₂⟩).symm,
          ((toInternalData D).tgt_comp_obj ⟨n, p, h₂⟩).trans h₃⟩)) ≫
      (toInternalAssociatorComponent D ⟨m, (toInternalData D).comp.obj ⟨n, p, h₂⟩, q,
        h₁.trans ((toInternalData D).src_comp_obj ⟨n, p, h₂⟩).symm,
        ((toInternalData D).tgt_comp_obj ⟨n, p, h₂⟩).trans h₃⟩).hom ≫
      (toInternalData D).comp.map (⟨𝟙 m, (toInternalAssociatorComponent D ⟨n, p, q, h₂, h₃⟩).hom,
        by rw [src_map_toInternalAssociatorComponent, Functor.map_id, Category.id_comp,
          eqToHom_trans]⟩ :
      ComposablePair.Hom ((toInternalData D).pairRight.obj
        ⟨m, (toInternalData D).comp.obj ⟨n, p, h₂⟩, q,
          h₁.trans ((toInternalData D).src_comp_obj ⟨n, p, h₂⟩).symm,
          ((toInternalData D).tgt_comp_obj ⟨n, p, h₂⟩).trans h₃⟩)
        ((toInternalData D).pairRight.obj ⟨m, n, (toInternalData D).comp.obj ⟨p, q, h₃⟩, h₁,
          h₂.trans ((toInternalData D).src_comp_obj ⟨p, q, h₃⟩).symm⟩))).cell ≍
    vcomp (vcomp (hcomp (associator m.loose (n.loose.cast h₁.symm rfl)
        (p.loose.cast h₂.symm rfl)) (cellId (q.loose.cast h₃.symm rfl)))
      (associator m.loose (looseComp (n.loose.cast h₁.symm rfl) (p.loose.cast h₂.symm rfl))
        (q.loose.cast h₃.symm rfl)) (Category.id_comp _) (Category.id_comp _))
      (hcomp (cellId m.loose)
        (associator (n.loose.cast h₁.symm rfl) (p.loose.cast h₂.symm rfl)
          (q.loose.cast h₃.symm rfl))) (Category.comp_id _) (Category.comp_id _) := by
  rcases m with ⟨a, b, m⟩; rcases n with ⟨b', c, n⟩
  rcases p with ⟨c', d, p⟩; rcases q with ⟨d', e, q⟩
  simp only [tgt_obj, src_obj] at h₁ h₂ h₃
  subst b' c' d'
  rw [← Category.assoc, LooseArrow.comp_cell, LooseArrow.comp_cell]
  apply vcomp_heq_of_heq
  · rfl
  · rfl
  · rfl
  · simp only [LooseArrow.comp_left, Functor.comp_map, composablePairIsoInternal_inverse_map,
      hcompFunctor_map, toInternalAssociatorComponent_hom_left_eq_id]
    exact Category.id_comp _
  · simp only [LooseArrow.comp_right, Functor.comp_map, composablePairIsoInternal_inverse_map,
      hcompFunctor_map, toInternalAssociatorComponent_hom_right_eq_id]
    exact Category.id_comp _
  · rfl
  · simp only [Functor.comp_map, composablePairIsoInternal_inverse_map, hcompFunctor_map,
      toInternalAssociatorComponent_hom_right_eq_id]
    rfl
  · apply vcomp_heq_of_heq
    · rfl
    · rfl
    · rfl
    · simp only [Functor.comp_map, composablePairIsoInternal_inverse_map, hcompFunctor_map,
        toInternalAssociatorComponent_hom_left_eq_id]
      rfl
    · simp only [Functor.comp_map, composablePairIsoInternal_inverse_map, hcompFunctor_map,
        LooseArrow.id_right]
      rfl
    · rw [toInternalAssociatorComponent_hom_left_eq_id]
    · rw [toInternalAssociatorComponent_hom_right_eq_id]
    · exact (toInternalData_comp_map_cell_heq D _).trans (hcomp_heq_of_heq rfl rfl rfl rfl
        (by rw [toInternalAssociatorComponent_hom_left_eq_id])
        (by rw [toInternalAssociatorComponent_hom_right_eq_id]) rfl
        ((toInternalAssociatorComponent_hom_cell_heq D _).trans (associator_heq_of_eq rfl rfl rfl))
        (Cell.castEndpoints_heq _ _ _ _ _ _ _))
    · exact (toInternalAssociatorComponent_hom_cell_heq D _).trans
        (associator_heq_of_eq rfl rfl rfl)
  · exact (toInternalData_comp_map_cell_heq D _).trans
      (hcomp_heq_of_heq rfl rfl rfl rfl rfl rfl
        (by rw [toInternalAssociatorComponent_hom_right_eq_id]) HEq.rfl
        ((Cell.castEndpoints_heq _ _ _ _ _ _ _).trans
          ((toInternalAssociatorComponent_hom_cell_heq D _).trans
            (associator_heq_of_eq rfl rfl rfl))))

/-- The pentagon identity for `PseudoDoubleCategory.toInternal D`. -/
theorem toInternal_pentagon {m n p q : LooseArrow D}
    (h₁ : (tgt D).obj m = (src D).obj n) (h₂ : (tgt D).obj n = (src D).obj p)
    (h₃ : (tgt D).obj p = (src D).obj q) :
    (toInternalData D).comp.map (⟨(toInternalAssociatorComponent D ⟨m, n, p, h₁, h₂⟩).hom,
      𝟙 q, by rw [tgt_map_toInternalAssociatorComponent, Functor.map_id, Category.comp_id,
        eqToHom_trans]⟩ :
      ComposablePair.Hom ((toInternalData D).pairLeft.obj
        ⟨(toInternalData D).comp.obj ⟨m, n, h₁⟩, p, q,
          ((toInternalData D).tgt_comp_obj ⟨m, n, h₁⟩).trans h₂, h₃⟩)
        ((toInternalData D).pairLeft.obj ⟨m, (toInternalData D).comp.obj ⟨n, p, h₂⟩, q,
          h₁.trans ((toInternalData D).src_comp_obj ⟨n, p, h₂⟩).symm,
          ((toInternalData D).tgt_comp_obj ⟨n, p, h₂⟩).trans h₃⟩)) ≫
      (toInternalAssociatorComponent D ⟨m, (toInternalData D).comp.obj ⟨n, p, h₂⟩, q,
        h₁.trans ((toInternalData D).src_comp_obj ⟨n, p, h₂⟩).symm,
        ((toInternalData D).tgt_comp_obj ⟨n, p, h₂⟩).trans h₃⟩).hom ≫
      (toInternalData D).comp.map (⟨𝟙 m, (toInternalAssociatorComponent D ⟨n, p, q, h₂, h₃⟩).hom,
        by rw [src_map_toInternalAssociatorComponent, Functor.map_id, Category.id_comp,
          eqToHom_trans]⟩ :
      ComposablePair.Hom ((toInternalData D).pairRight.obj
        ⟨m, (toInternalData D).comp.obj ⟨n, p, h₂⟩, q,
          h₁.trans ((toInternalData D).src_comp_obj ⟨n, p, h₂⟩).symm,
          ((toInternalData D).tgt_comp_obj ⟨n, p, h₂⟩).trans h₃⟩)
        ((toInternalData D).pairRight.obj ⟨m, n, (toInternalData D).comp.obj ⟨p, q, h₃⟩, h₁,
          h₂.trans ((toInternalData D).src_comp_obj ⟨p, q, h₃⟩).symm⟩)) =
    (toInternalAssociatorComponent D ⟨(toInternalData D).comp.obj ⟨m, n, h₁⟩, p, q,
        ((toInternalData D).tgt_comp_obj ⟨m, n, h₁⟩).trans h₂, h₃⟩).hom ≫
      (toInternalAssociatorComponent D ⟨m, n, (toInternalData D).comp.obj ⟨p, q, h₃⟩, h₁,
        h₂.trans ((toInternalData D).src_comp_obj ⟨p, q, h₃⟩).symm⟩).hom := by
  have hlhs := toInternal_pentagon_lhs_cell_heq D h₁ h₂ h₃
  rcases m with ⟨a, b, m⟩; rcases n with ⟨b', c, n⟩
  rcases p with ⟨c', d, p⟩; rcases q with ⟨d', e, q⟩
  simp only [tgt_obj, src_obj] at h₁ h₂ h₃
  subst b' c' d'
  refine LooseArrow.Hom.ext' ?_ ?_ ?_
  · rw [← Category.assoc]
    simp only [LooseArrow.comp_left, Functor.comp_map, composablePairIsoInternal_inverse_map,
      hcompFunctor_map, LooseArrow.id_left, toInternalAssociatorComponent_hom_left_eq_id]
    change (𝟙 a ≫ 𝟙 a) ≫ 𝟙 a = 𝟙 a ≫ 𝟙 a
    simp
  · rw [← Category.assoc]
    simp only [LooseArrow.comp_right, Functor.comp_map, composablePairIsoInternal_inverse_map,
      hcompFunctor_map, LooseArrow.id_right, toInternalAssociatorComponent_hom_right_eq_id]
    change (𝟙 e ≫ 𝟙 e) ≫ 𝟙 e = 𝟙 e ≫ 𝟙 e
    simp
  · refine hlhs.trans ((heq_of_eq (pentagon m n p q)).trans (HEq.symm ?_))
    rw [LooseArrow.comp_cell]
    exact vcomp_heq_of_heq rfl rfl rfl
      (by rw [toInternalAssociatorComponent_hom_left_eq_id]; rfl)
      (by rw [toInternalAssociatorComponent_hom_right_eq_id])
      (by rw [toInternalAssociatorComponent_hom_left_eq_id])
      (by rw [toInternalAssociatorComponent_hom_right_eq_id]; rfl)
      ((toInternalAssociatorComponent_hom_cell_heq D _).trans (associator_heq_of_eq rfl rfl rfl))
      ((toInternalAssociatorComponent_hom_cell_heq D _).trans (associator_heq_of_eq rfl rfl rfl))
      _ _ _ _

private theorem toInternalData_leftUnitorPair_comp_map
    {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) :
    ((toInternalData D).leftUnitorPair ⋙ (toInternalData D).comp).map φ =
      (leftUnitorPair D ⋙ hcompFunctor D).map φ := by
  refine LooseArrow.Hom.ext rfl rfl ?_
  change (hcomp (unitCell φ.left) (φ.cell.castEndpoints rfl rfl rfl rfl HEq.rfl HEq.rfl)).cast
    rfl rfl = hcomp (unitCell φ.left) φ.cell
  rw [Cell.castEndpoints_rfl, Cell.cast_rfl]
  rfl

private theorem toInternalData_rightUnitorPair_comp_map
    {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) :
    ((toInternalData D).rightUnitorPair ⋙ (toInternalData D).comp).map φ =
      (rightUnitorPair D ⋙ hcompFunctor D).map φ := by
  refine LooseArrow.Hom.ext rfl rfl ?_
  change (hcomp φ.cell ((unitCell φ.right).castEndpoints rfl rfl rfl rfl HEq.rfl HEq.rfl)).cast
    rfl rfl = hcomp φ.cell (unitCell φ.right)
  rw [Cell.castEndpoints_rfl, Cell.cast_rfl]
  rfl

theorem toInternal_triangle (X : ComposablePair (src D) (tgt D)) :
    (toInternalAssociatorComponent D ((toInternalData D).leftUnitTriple X)).hom ≫
        eqToHom (congrArg ((toInternalData D).pairRight ⋙ (toInternalData D).comp).obj
          ((toInternalData D).leftUnitTriple_eq_rightUnitTriple X)) ≫
        (toInternalData D).comp.map
          (⟨𝟙 X.fst, (leftUnitorNatIso D).hom.app X.snd, by
            rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, hx⟩
            simp only [tgt_obj, src_obj] at hx; subst b'
            change (tgt D).map (𝟙 ({ src := a, tgt := b, loose := m } : LooseArrow D)) ≫
                eqToHom (rfl : b = b) =
              eqToHom (rfl : b = b) ≫ (src D).map ((leftUnitorNatIso D).hom.app ⟨b, c, n⟩)
            rw [Functor.map_id, src_map_leftUnitorNatIso_hom_app, eqToHom_refl]
            change 𝟙 b ≫ eqToHom (rfl : b = b) = 𝟙 b ≫ 𝟙 b
            simp⟩ :
            ComposablePair.Hom
              ((toInternalData D).pairRight.obj ((toInternalData D).rightUnitTriple X)) X) =
      (toInternalData D).comp.map
        (⟨(rightUnitorNatIso D).hom.app X.fst, 𝟙 X.snd, by
          rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, hx⟩
          simp only [tgt_obj, src_obj] at hx; subst b'
          change (tgt D).map ((rightUnitorNatIso D).hom.app ⟨a, b, m⟩) ≫ eqToHom (rfl : b = b) =
            eqToHom (rfl : b = b) ≫
              (src D).map (𝟙 ({ src := b, tgt := c, loose := n } : LooseArrow D))
          rw [tgt_map_rightUnitorNatIso_hom_app, Functor.map_id, eqToHom_refl]
          change 𝟙 b ≫ eqToHom (rfl : b = b) = 𝟙 b ≫ 𝟙 b
          simp⟩ :
          ComposablePair.Hom
            ((toInternalData D).pairLeft.obj ((toInternalData D).leftUnitTriple X)) X) := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, h⟩
  simp only [tgt_obj, src_obj] at h; subst b'
  refine LooseArrow.Hom.ext' ?_ ?_ ?_
  · simp only [LooseArrow.comp_left, LooseArrow.eqToHom_left, Functor.comp_map,
      composablePairIsoInternal_inverse_map, hcompFunctor_map,
      toInternalAssociatorComponent_hom_left_eq_id, leftUnitorNatIso_hom_app,
      rightUnitorNatIso_hom_app, LooseArrow.id_left]
    change 𝟙 a ≫ eqToHom (rfl : a = a) ≫ 𝟙 a = 𝟙 a
    simp
  · simp only [LooseArrow.comp_right, LooseArrow.eqToHom_right, Functor.comp_map,
      composablePairIsoInternal_inverse_map, hcompFunctor_map,
      toInternalAssociatorComponent_hom_right_eq_id, leftUnitorNatIso_hom_app,
      rightUnitorNatIso_hom_app, LooseArrow.id_right]
    change 𝟙 c ≫ eqToHom (rfl : c = c) ≫ 𝟙 c = 𝟙 c
    simp
  · have htr := triangle m n
    rw [LooseArrow.comp_cell]
    refine HEq.trans ?_ ((heq_of_eq htr).trans (HEq.symm ?_))
    · apply vcomp_heq_of_heq
      · rfl
      · rfl
      · rfl
      · rw [toInternalAssociatorComponent_hom_left_eq_id]
      · rw [toInternalAssociatorComponent_hom_right_eq_id]
      · simp only [LooseArrow.comp_left, LooseArrow.eqToHom_left, Functor.comp_map,
          composablePairIsoInternal_inverse_map, hcompFunctor_map, LooseArrow.id_left]
        change eqToHom (rfl : a = a) ≫ 𝟙 a = 𝟙 a
        simp
      · simp only [LooseArrow.comp_right, LooseArrow.eqToHom_right, Functor.comp_map,
          composablePairIsoInternal_inverse_map, hcompFunctor_map, leftUnitorNatIso_hom_app]
        change eqToHom (rfl : c = c) ≫ 𝟙 c = 𝟙 c
        simp
      · exact (toInternalAssociatorComponent_hom_cell_heq D _).trans
          (associator_heq_of_eq rfl rfl rfl)
      · refine (eqToHom_cell_vcomp_heq _ _).trans ?_
        refine (toInternalData_comp_map_cell_heq D _).trans
          (hcomp_heq_of_heq rfl rfl rfl rfl rfl rfl
            (by dsimp only; rw [leftUnitorNatIso_hom_app])
            HEq.rfl ((Cell.castEndpoints_heq _ _ _ _ _ _ _).trans ?_))
        dsimp only
        rw [leftUnitorNatIso_hom_app]
        rfl
    · refine (toInternalData_comp_map_cell_heq D _).trans
        (hcomp_heq_of_heq rfl rfl rfl rfl
          (by dsimp only; rw [rightUnitorNatIso_hom_app])
          (by dsimp only; rw [rightUnitorNatIso_hom_app])
          rfl ?_ (Cell.castEndpoints_heq _ _ _ _ _ _ _))
      dsimp only
      rw [rightUnitorNatIso_hom_app]
      rfl

/-- Package any `PseudoDoubleCategory D` as an `InternalPseudoDoubleCategory D (LooseArrow D)`. -/
@[expose, reducible]
def toInternal :
    InternalPseudoDoubleCategory.{u, v, max u w, max v x} D (LooseArrow.{u, v, w, x} D) where
  toInternalPseudoDoubleCategoryData := toInternalData D
  leftUnitor := NatIso.ofComponents (fun X => (leftUnitorNatIso D).app X) fun φ => by
    rw [toInternalData_leftUnitorPair_comp_map]
    exact (leftUnitorNatIso D).hom.naturality φ
  rightUnitor := NatIso.ofComponents (fun X => (rightUnitorNatIso D).app X) fun φ => by
    rw [toInternalData_rightUnitorPair_comp_map]
    exact (rightUnitorNatIso D).hom.naturality φ
  associator := NatIso.ofComponents (toInternalAssociatorComponent D)
    fun φ => toInternal_associator_naturality D φ
  src_map_leftUnitor X := by
    change (src D).map ((leftUnitorNatIso D).hom.app X) = eqToHom (rfl : X.src = X.src)
    rw [src_map_leftUnitorNatIso_hom_app]
    exact (eqToHom_refl _ _).symm
  tgt_map_leftUnitor X := by
    change (tgt D).map ((leftUnitorNatIso D).hom.app X) = eqToHom (rfl : X.tgt = X.tgt)
    rw [tgt_map_leftUnitorNatIso_hom_app]
    exact (eqToHom_refl _ _).symm
  src_map_rightUnitor X := by
    change (src D).map ((rightUnitorNatIso D).hom.app X) = eqToHom (rfl : X.src = X.src)
    rw [src_map_rightUnitorNatIso_hom_app]
    exact (eqToHom_refl _ _).symm
  tgt_map_rightUnitor X := by
    change (tgt D).map ((rightUnitorNatIso D).hom.app X) = eqToHom (rfl : X.tgt = X.tgt)
    rw [tgt_map_rightUnitorNatIso_hom_app]
    exact (eqToHom_refl _ _).symm
  src_map_associator X := src_map_toInternalAssociatorComponent D X
  tgt_map_associator X := tgt_map_toInternalAssociatorComponent D X
  pentagon h₁ h₂ h₃ := toInternal_pentagon D h₁ h₂ h₃
  triangle X := toInternal_triangle D X

@[simp]
theorem toInternal_src : (toInternal D).src = src D := (rfl)

@[simp]
theorem toInternal_tgt : (toInternal D).tgt = tgt D := (rfl)

@[simp]
theorem toInternal_srcTgt : (toInternal D).srcTgt = srcTgt D := (rfl)

@[simp]
theorem toInternal_unit : (toInternal D).unit = unit D := (rfl)

@[simp]
theorem toInternal_comp :
    (toInternal D).comp = (composablePairIsoInternal D).inverse ⋙ hcompFunctor D := (rfl)

@[simp]
theorem toInternal_leftUnitor_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (toInternal D).leftUnitor.hom.app X = (leftUnitorNatIso D).hom.app X := (rfl)

@[simp]
theorem toInternal_rightUnitor_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (toInternal D).rightUnitor.hom.app X = (rightUnitorNatIso D).hom.app X := (rfl)

@[simp]
theorem toInternal_associator_hom_app (X : ComposableTriple (src D) (tgt D)) :
    (toInternal D).associator.hom.app X = (toInternalAssociatorComponent D X).hom := (rfl)

end ToInternal

end PseudoDoubleCategory

end TauCeti
