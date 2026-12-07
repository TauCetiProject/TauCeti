/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Internal.OfInternal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import Mathlib.CategoryTheory.IsoCat

/-!
# Forward internal packaging of a pseudo double category

Given any `PseudoDoubleCategory D`, `TauCeti.PseudoDoubleCategory.toInternal D` packages
`(D, LooseArrow D)` as an `InternalPseudoDoubleCategory D (LooseArrow D)` (Shulman, Definition 2.1).

## Main declarations

* `TauCeti.PseudoDoubleCategory.composablePairIsoCat`: strict isomorphism of categories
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

/-! ### Forward packaging of a `PseudoDoubleCategory` as an internal one -/

namespace PseudoDoubleCategory

open InternalPseudoDoubleCategory

section ToInternal

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- A strict composable pair of loose arrows has representatives with a common middle object. -/
theorem _root_.TauCeti.InternalPseudoDoubleCategory.ComposablePair.exists_loose_mk
    (X : ComposablePair (src D) (tgt D)) :
    ∃ (a b c : D) (m : Loose a b) (n : Loose b c),
      X = ⟨⟨a, b, m⟩, ⟨b, c, n⟩, rfl⟩ := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, h⟩
  simp only [tgt_obj, src_obj] at h
  subst b'
  exact ⟨a, b, c, m, n, rfl⟩

/-- A strict composable triple of loose arrows has representatives with common middle objects. -/
theorem _root_.TauCeti.InternalPseudoDoubleCategory.ComposableTriple.exists_loose_mk
    (X : ComposableTriple (src D) (tgt D)) :
    ∃ (a b c d : D) (m : Loose a b) (n : Loose b c) (p : Loose c d),
      X = ⟨⟨a, b, m⟩, ⟨b, c, n⟩, ⟨c, d, p⟩, rfl, rfl⟩ := by
  rcases X with ⟨⟨a, b, m⟩, ⟨b', c, n⟩, ⟨c', d, p⟩, h₁, h₂⟩
  simp only [tgt_obj, src_obj] at h₁ h₂
  subst b' c'
  exact ⟨a, b, c, d, m, n, p, rfl⟩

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
  -- Expose the projection functors before simplifying transport on the common middle objects.
  have h' : φ₁.right ≫ (eqToHom hy : b' ⟶ b') = (eqToHom hx : b ⟶ b) ≫ φ₂.left := h
  simpa [hx', hy'] using h'

/-- Equal middle frames give a morphism in the strict fiber product. -/
theorem tgt_map_comp_eqToHom_src_map {a b c a' b' c' : D}
    {m : Loose a b} {n : Loose b c} {m' : Loose a' b'} {n' : Loose b' c'}
    {φ₁ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨a', b', m'⟩}
    {φ₂ : (⟨b, c, n⟩ : LooseArrow D) ⟶ ⟨b', c', n'⟩} (h : φ₁.right = φ₂.left) :
    (tgt D).map φ₁ ≫ eqToHom (rfl : (tgt D).obj ⟨a', b', m'⟩ = (src D).obj ⟨b', c', n'⟩) =
      eqToHom (rfl : (tgt D).obj ⟨a, b, m⟩ = (src D).obj ⟨b, c, n⟩) ≫ (src D).map φ₂ :=
  (by simpa using h : φ₁.right ≫ 𝟙 b' = 𝟙 b ≫ φ₂.left)

/-- The middle frames of a strict fiber-product morphism are heterogeneously equal. -/
theorem fst_right_heq_snd_left {X Y : ComposablePair (src D) (tgt D)} (φ : X ⟶ Y) :
    φ.fst.right ≍ φ.snd.left := by
  rcases ComposablePair.exists_loose_mk D X with ⟨a, b, c, m, n, rfl⟩
  rcases ComposablePair.exists_loose_mk D Y with ⟨a', b', c', m', n', rfl⟩
  exact heq_of_eq (eqToHom_tgt_src_elim D rfl rfl φ.fst φ.snd φ.eq)

/-- Strict isomorphism of categories between `LooseArrow.ComposablePair D` and the strict fiber
product `InternalPseudoDoubleCategory.ComposablePair (src D) (tgt D)`. -/
@[expose]
def composablePairIsoCat :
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
          (fst_right_heq_snd_left D φ).symm HEq.rfl⟩
      map_id X := by
        rcases ComposablePair.exists_loose_mk D X with ⟨sa, sb, sc, sm, sn, rfl⟩
        exact LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl HEq.rfl
          ((Cell.castEndpoints_heq _ _ _ _ _ _ _).trans HEq.rfl)
      map_comp {X Y Z} φ ψ := by
        rcases φ with ⟨⟨fl, fm, fc⟩, ⟨sl, sr, sc⟩, hφ⟩
        rcases ψ with ⟨⟨fl', fm', fc'⟩, ⟨sl', sr', sc'⟩, hψ⟩
        rcases ComposablePair.exists_loose_mk D X with ⟨xa, xb, xc, xm, xn, rfl⟩
        rcases ComposablePair.exists_loose_mk D Y with ⟨ya, yb, yc, ym, yn, rfl⟩
        rcases ComposablePair.exists_loose_mk D Z with ⟨za, zb, zc, zm, zn, rfl⟩
        have h1 : sl = fm := (eqToHom_tgt_src_elim D rfl rfl _ _ hφ).symm
        have h2 : sl' = fm' := (eqToHom_tgt_src_elim D rfl rfl _ _ hψ).symm
        subst sl sl'
        refine LooseArrow.ComposablePair.Hom.ext' rfl rfl rfl HEq.rfl ?_
        exact (Cell.castEndpoints_heq _ _ _ _ _ _ _).trans
          (by
            exact vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl
              (heq_of_eq (Cell.castEndpoints_rfl sc).symm)
              (heq_of_eq (Cell.castEndpoints_rfl sc').symm) _ _ _ _) }
  unit_eq := Functor.hext (fun _ => rfl) fun _ _ _ =>
    LooseArrow.ComposablePair.Hom.hext D rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      ((Cell.castEndpoints_heq _ _ _ _ _ _ _).symm)
  counit_eq := by
    refine Functor.hext (fun X => ?_) fun {X Y} φ => ?_
    · rcases ComposablePair.exists_loose_mk D X with ⟨sa, sb, sc, sm, sn, rfl⟩
      rfl
    · rcases ComposablePair.exists_loose_mk D X with ⟨sa, sb, sc, sm, sn, rfl⟩
      rcases ComposablePair.exists_loose_mk D Y with ⟨ta, tb, tc, tm, tn, rfl⟩
      rcases φ with ⟨⟨fl, fm, fc⟩, ⟨sl, sr, sc'⟩, hφ⟩
      have h1 : sl = fm := (eqToHom_tgt_src_elim D rfl rfl _ _ hφ).symm
      subst sl
      exact heq_of_eq (ComposablePair.hom_ext rfl (LooseArrow.Hom.ext' rfl rfl
        (Cell.castEndpoints_heq _ _ _ _ _ _ _)))

@[simp]
theorem composablePairIsoCat_functor_obj (X : LooseArrow.ComposablePair.{u, v, w, x} D) :
    (composablePairIsoCat D).functor.obj X =
      ⟨⟨X.left, X.mid, X.fstLoose⟩, ⟨X.mid, X.right, X.sndLoose⟩, rfl⟩ := by
  rfl

@[simp]
theorem composablePairIsoCat_functor_map {X Y : LooseArrow.ComposablePair.{u, v, w, x} D}
    (φ : X ⟶ Y) :
    (composablePairIsoCat D).functor.map φ =
      ⟨⟨φ.left, φ.mid, φ.fstCell⟩, ⟨φ.mid, φ.right, φ.sndCell⟩,
        tgt_map_comp_eqToHom_src_map D rfl⟩ :=
  rfl

@[simp]
theorem composablePairIsoCat_inverse_obj (X : ComposablePair (src D) (tgt D)) :
    (composablePairIsoCat D).inverse.obj X =
      ⟨X.fst.src, X.fst.tgt, X.snd.tgt, X.fst.loose, X.snd.loose.cast X.eq.symm rfl⟩ := by
  rfl

@[simp]
theorem composablePairIsoCat_inverse_map {X Y : ComposablePair (src D) (tgt D)} (φ : X ⟶ Y) :
    (composablePairIsoCat D).inverse.map φ =
      ⟨φ.fst.left, φ.fst.right, φ.snd.right, φ.fst.cell,
        φ.snd.cell.castEndpoints X.eq.symm rfl Y.eq.symm rfl
          (fst_right_heq_snd_left D φ).symm HEq.rfl⟩ := by
  rfl

/-- The underlying `InternalPseudoDoubleCategoryData` for `PseudoDoubleCategory.toInternal D`.
The boundary functors compute definitionally, so strict composable pairs and triples can be
passed to the composition and coherence operations without transport. -/
@[expose, reducible]
def toInternalData :
    InternalPseudoDoubleCategoryData.{u, v, max u w, max v x} D (LooseArrow.{u, v, w, x} D) where
  src := src D
  tgt := tgt D
  unit := unit D
  comp := (composablePairIsoCat D).inverse ⋙ hcompFunctor D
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
    (toInternalData D).comp = (composablePairIsoCat D).inverse ⋙ hcompFunctor D := (rfl)

/-- View a composable triple in `ComposableTriple (src D) (tgt D)` as a
`LooseArrow.ComposableTriple D` by casting its middle and third loose arrows. -/
@[expose, reducible]
def toLooseComposableTriple (X : ComposableTriple (src D) (tgt D)) :
    LooseArrow.ComposableTriple.{u, v, w, x} D :=
  ⟨X.fst.src, X.fst.tgt, X.snd.tgt, X.thd.tgt,
    X.fst.loose, X.snd.loose.cast X.eq₁₂.symm rfl, X.thd.loose.cast X.eq₂₃.symm rfl⟩

/-- The left-associated internal composite agrees with loose composition. -/
theorem toInternalData_pairLeft_comp_obj (X : ComposableTriple (src D) (tgt D)) :
    ((toInternalData D).pairLeft ⋙ (toInternalData D).comp).obj X =
      (pairLeft D ⋙ hcompFunctor D).obj (toLooseComposableTriple D X) := by
  rcases ComposableTriple.exists_loose_mk D X with ⟨a, b, c, d, m, n, p, rfl⟩
  rfl

/-- The right-associated internal composite agrees with loose composition. -/
theorem toInternalData_pairRight_comp_obj (X : ComposableTriple (src D) (tgt D)) :
    ((toInternalData D).pairRight ⋙ (toInternalData D).comp).obj X =
      (pairRight D ⋙ hcompFunctor D).obj (toLooseComposableTriple D X) := by
  rcases ComposableTriple.exists_loose_mk D X with ⟨a, b, c, d, m, n, p, rfl⟩
  rfl

/-- Component at `X` of the associator isomorphism for `toInternal D`. -/
def toInternalAssociatorComponent (X : ComposableTriple (src D) (tgt D)) :
    ((toInternalData D).pairLeft ⋙ (toInternalData D).comp).obj X ≅
      ((toInternalData D).pairRight ⋙ (toInternalData D).comp).obj X :=
  eqToIso (toInternalData_pairLeft_comp_obj D X) ≪≫
    (associatorNatIso D).app (toLooseComposableTriple D X) ≪≫
      (eqToIso (toInternalData_pairRight_comp_obj D X)).symm

/-- On a triple with common middle objects, the internal associator is the associator cell. -/
@[simp]
theorem toInternalAssociatorComponent_hom_of_mk {a b c d : D}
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

/-- The left frame of the internal associator is the identity. -/
@[simp]
theorem toInternalAssociatorComponent_hom_left_eq_id
    (X : ComposableTriple (src D) (tgt D)) :
    (toInternalAssociatorComponent D X).hom.left = 𝟙 X.fst.src := by
  rcases ComposableTriple.exists_loose_mk D X with ⟨a, b, c, d, m, n, p, rfl⟩
  rw [toInternalAssociatorComponent_hom_of_mk]

/-- The right frame of the internal associator is the identity. -/
@[simp]
theorem toInternalAssociatorComponent_hom_right_eq_id
    (X : ComposableTriple (src D) (tgt D)) :
    (toInternalAssociatorComponent D X).hom.right = 𝟙 X.thd.tgt := by
  rcases ComposableTriple.exists_loose_mk D X with ⟨a, b, c, d, m, n, p, rfl⟩
  rw [toInternalAssociatorComponent_hom_of_mk]

/-- The internal associator component is globular under `src`. -/
theorem src_map_toInternalAssociatorComponent (X : ComposableTriple (src D) (tgt D)) :
    (toInternalData D).src.map (toInternalAssociatorComponent D X).hom =
      eqToHom ((toInternalData D).src_pairLeft_comp_eq_pairRight_comp_obj X) := by
  rcases ComposableTriple.exists_loose_mk D X with ⟨a, b, c, d, m, n, p, rfl⟩
  rw [toInternalAssociatorComponent_hom_of_mk]
  exact (eqToHom_refl _ _).symm

/-- The internal associator component is globular under `tgt`. -/
theorem tgt_map_toInternalAssociatorComponent (X : ComposableTriple (src D) (tgt D)) :
    (toInternalData D).tgt.map (toInternalAssociatorComponent D X).hom =
      eqToHom ((toInternalData D).tgt_pairLeft_comp_eq_pairRight_comp_obj X) := by
  rcases ComposableTriple.exists_loose_mk D X with ⟨a, b, c, d, m, n, p, rfl⟩
  rw [toInternalAssociatorComponent_hom_of_mk]
  exact (eqToHom_refl _ _).symm

/-- The cell of an internal associator component is the associator of the transported arrows. -/
theorem toInternalAssociatorComponent_hom_cell_heq (X : ComposableTriple (src D) (tgt D)) :
    (toInternalAssociatorComponent D X).hom.cell ≍
      associator X.fst.loose (X.snd.loose.cast X.eq₁₂.symm rfl)
        (X.thd.loose.cast X.eq₂₃.symm rfl) := by
  rcases ComposableTriple.exists_loose_mk D X with ⟨a, b, c, d, m, n, p, rfl⟩
  rw [toInternalAssociatorComponent_hom_of_mk]
  exact associator_heq_of_eq rfl (eq_of_heq (Loose.cast_heq _ _ _)).symm
    (eq_of_heq (Loose.cast_heq _ _ _)).symm

/-- Internal composition acts on cells by horizontal composition with endpoint transport. -/
theorem toInternalData_comp_map_cell_heq
    {X Y : ComposablePair (src D) (tgt D)} (φ : X ⟶ Y) :
    ((toInternalData D).comp.map φ).cell ≍
      hcomp φ.fst.cell (φ.snd.cell.castEndpoints X.eq.symm rfl Y.eq.symm rfl
        (fst_right_heq_snd_left D φ).symm HEq.rfl) :=
  HEq.rfl

/-- Naturality of the associator in `PseudoDoubleCategory.toInternal D`. -/
theorem toInternal_associator_naturality
    {X Y : ComposableTriple (src D) (tgt D)} (φ : X ⟶ Y) :
    ((toInternalData D).pairLeft ⋙ (toInternalData D).comp).map φ ≫
        (toInternalAssociatorComponent D Y).hom =
      (toInternalAssociatorComponent D X).hom ≫
        ((toInternalData D).pairRight ⋙ (toInternalData D).comp).map φ := by
  rcases ComposableTriple.exists_loose_mk D X with ⟨xa, xb, xc, xd, xm, xn, xp, rfl⟩
  rcases ComposableTriple.exists_loose_mk D Y with ⟨ya, yb, yc, yd, ym, yn, yp, rfl⟩
  rcases φ with ⟨⟨f₀, f₁, c₁⟩, ⟨f₁', f₂, c₂⟩, ⟨f₂', f₃, c₃⟩, h₁₂, h₂₃⟩
  have hf₁ : f₁' = f₁ := (eqToHom_tgt_src_elim D rfl rfl _ _ h₁₂).symm
  have hf₂ : f₂' = f₂ := (eqToHom_tgt_src_elim D rfl rfl _ _ h₂₃).symm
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
  · simp only [LooseArrow.comp_left, Functor.comp_map, composablePairIsoCat_inverse_map,
      hcompFunctor_map, toInternalAssociatorComponent_hom_left_eq_id]
    exact Category.id_comp _
  · simp only [LooseArrow.comp_right, Functor.comp_map, composablePairIsoCat_inverse_map,
      hcompFunctor_map, toInternalAssociatorComponent_hom_right_eq_id]
    exact Category.id_comp _
  · rfl
  · simp only [Functor.comp_map, composablePairIsoCat_inverse_map, hcompFunctor_map,
      toInternalAssociatorComponent_hom_right_eq_id]
    rfl
  · apply vcomp_heq_of_heq
    · rfl
    · rfl
    · rfl
    · simp only [Functor.comp_map, composablePairIsoCat_inverse_map, hcompFunctor_map,
        toInternalAssociatorComponent_hom_left_eq_id]
      rfl
    · simp only [Functor.comp_map, composablePairIsoCat_inverse_map, hcompFunctor_map,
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
    simp only [LooseArrow.comp_left, Functor.comp_map, composablePairIsoCat_inverse_map,
      hcompFunctor_map, LooseArrow.id_left, toInternalAssociatorComponent_hom_left_eq_id]
    -- Normalize the projected endpoints; simp does not unfold these semireducible functors.
    change (𝟙 a ≫ 𝟙 a) ≫ 𝟙 a = 𝟙 a ≫ 𝟙 a
    simp
  · rw [← Category.assoc]
    simp only [LooseArrow.comp_right, Functor.comp_map, composablePairIsoCat_inverse_map,
      hcompFunctor_map, LooseArrow.id_right, toInternalAssociatorComponent_hom_right_eq_id]
    -- Normalize the projected endpoints; simp does not unfold these semireducible functors.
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
  -- Expose the endpoint casts inserted by the internal composition functor.
  change (hcomp (unitCell φ.left) (φ.cell.castEndpoints rfl rfl rfl rfl HEq.rfl HEq.rfl)).cast
    rfl rfl = hcomp (unitCell φ.left) φ.cell
  rw [Cell.castEndpoints_rfl, Cell.cast_rfl]
  rfl

private theorem toInternalData_rightUnitorPair_comp_map
    {X Y : LooseArrow.{u, v, w, x} D} (φ : X ⟶ Y) :
    ((toInternalData D).rightUnitorPair ⋙ (toInternalData D).comp).map φ =
      (rightUnitorPair D ⋙ hcompFunctor D).map φ := by
  refine LooseArrow.Hom.ext rfl rfl ?_
  -- Expose the endpoint casts inserted by the internal composition functor.
  change (hcomp φ.cell ((unitCell φ.right).castEndpoints rfl rfl rfl rfl HEq.rfl HEq.rfl)).cast
    rfl rfl = hcomp φ.cell (unitCell φ.right)
  rw [Cell.castEndpoints_rfl, Cell.cast_rfl]
  rfl

/-- The triangle identity for `PseudoDoubleCategory.toInternal D`. -/
theorem toInternal_triangle (X : ComposablePair (src D) (tgt D)) :
    (toInternalAssociatorComponent D ((toInternalData D).leftUnitTriple X)).hom ≫
        eqToHom (congrArg ((toInternalData D).pairRight ⋙ (toInternalData D).comp).obj
          ((toInternalData D).leftUnitTriple_eq_rightUnitTriple X)) ≫
        (toInternalData D).comp.map
          (⟨𝟙 X.fst, (leftUnitorNatIso D).hom.app X.snd, by
            rcases ComposablePair.exists_loose_mk D X with ⟨a, b, c, m, n, rfl⟩
            -- Expose the coherence component and its reflexive endpoint identifications.
            change (tgt D).map (𝟙 ({ src := a, tgt := b, loose := m } : LooseArrow D)) ≫
                eqToHom (rfl : b = b) =
              eqToHom (rfl : b = b) ≫ (src D).map ((leftUnitorNatIso D).hom.app ⟨b, c, n⟩)
            rw [Functor.map_id, src_map_leftUnitorNatIso_hom_app, eqToHom_refl]
            -- Normalize the projected endpoints; simp does not unfold these semireducible functors.
            change 𝟙 b ≫ eqToHom (rfl : b = b) = 𝟙 b ≫ 𝟙 b
            simp⟩ :
            ComposablePair.Hom
              ((toInternalData D).pairRight.obj ((toInternalData D).rightUnitTriple X)) X) =
      (toInternalData D).comp.map
        (⟨(rightUnitorNatIso D).hom.app X.fst, 𝟙 X.snd, by
          rcases ComposablePair.exists_loose_mk D X with ⟨a, b, c, m, n, rfl⟩
          -- Expose the coherence component and its reflexive endpoint identifications.
          change (tgt D).map ((rightUnitorNatIso D).hom.app ⟨a, b, m⟩) ≫ eqToHom (rfl : b = b) =
            eqToHom (rfl : b = b) ≫
              (src D).map (𝟙 ({ src := b, tgt := c, loose := n } : LooseArrow D))
          rw [tgt_map_rightUnitorNatIso_hom_app, Functor.map_id, eqToHom_refl]
          -- Normalize the projected endpoints; simp does not unfold these semireducible functors.
          change 𝟙 b ≫ eqToHom (rfl : b = b) = 𝟙 b ≫ 𝟙 b
          simp⟩ :
          ComposablePair.Hom
            ((toInternalData D).pairLeft.obj ((toInternalData D).leftUnitTriple X)) X) := by
  rcases ComposablePair.exists_loose_mk D X with ⟨a, b, c, m, n, rfl⟩
  refine LooseArrow.Hom.ext' ?_ ?_ ?_
  · simp only [LooseArrow.comp_left, LooseArrow.eqToHom_left, Functor.comp_map,
      composablePairIsoCat_inverse_map, hcompFunctor_map,
      toInternalAssociatorComponent_hom_left_eq_id, leftUnitorNatIso_hom_app,
      rightUnitorNatIso_hom_app, LooseArrow.id_left]
    exact (Category.id_comp (𝟙 a ≫ 𝟙 a)).trans (Category.id_comp (𝟙 a))
  · simp only [LooseArrow.comp_right, LooseArrow.eqToHom_right, Functor.comp_map,
      composablePairIsoCat_inverse_map, hcompFunctor_map,
      toInternalAssociatorComponent_hom_right_eq_id, leftUnitorNatIso_hom_app,
      rightUnitorNatIso_hom_app, LooseArrow.id_right]
    exact (Category.id_comp (𝟙 c ≫ 𝟙 c)).trans (Category.id_comp (𝟙 c))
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
          composablePairIsoCat_inverse_map, hcompFunctor_map, LooseArrow.id_left]
        exact Category.id_comp (𝟙 a)
      · simp only [LooseArrow.comp_right, LooseArrow.eqToHom_right, Functor.comp_map,
          composablePairIsoCat_inverse_map, hcompFunctor_map, leftUnitorNatIso_hom_app]
        exact Category.id_comp (𝟙 c)
      · exact (toInternalAssociatorComponent_hom_cell_heq D _).trans
          (associator_heq_of_eq rfl rfl rfl)
      · refine (LooseArrow.eqToHom_cell_vcomp_heq _ _).trans ?_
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

/-- Package any `PseudoDoubleCategory D` as an `InternalPseudoDoubleCategory D (LooseArrow D)`.
The boundary functors compute definitionally, as in `toInternalData`. -/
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
    -- Expose the coherence component and its reflexive endpoint identifications.
    change (src D).map ((leftUnitorNatIso D).hom.app X) = eqToHom (rfl : X.src = X.src)
    rw [src_map_leftUnitorNatIso_hom_app]
    exact (eqToHom_refl _ _).symm
  tgt_map_leftUnitor X := by
    -- Expose the coherence component and its reflexive endpoint identifications.
    change (tgt D).map ((leftUnitorNatIso D).hom.app X) = eqToHom (rfl : X.tgt = X.tgt)
    rw [tgt_map_leftUnitorNatIso_hom_app]
    exact (eqToHom_refl _ _).symm
  src_map_rightUnitor X := by
    -- Expose the coherence component and its reflexive endpoint identifications.
    change (src D).map ((rightUnitorNatIso D).hom.app X) = eqToHom (rfl : X.src = X.src)
    rw [src_map_rightUnitorNatIso_hom_app]
    exact (eqToHom_refl _ _).symm
  tgt_map_rightUnitor X := by
    -- Expose the coherence component and its reflexive endpoint identifications.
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
    (toInternal D).comp = (composablePairIsoCat D).inverse ⋙ hcompFunctor D := (rfl)

@[simp]
theorem toInternal_leftUnitor_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (toInternal D).leftUnitor.hom.app X = (leftUnitorNatIso D).hom.app X := (rfl)

@[simp]
theorem toInternal_rightUnitor_hom_app (X : LooseArrow.{u, v, w, x} D) :
    (toInternal D).rightUnitor.hom.app X = (rightUnitorNatIso D).hom.app X := (rfl)

@[simp]
theorem toInternal_associator_hom_app (X : ComposableTriple (src D) (tgt D)) :
    (toInternal D).associator.hom.app X = (toInternalAssociatorComponent D X).hom := (rfl)

/-- Package an original cell as a cell between its canonical internal representatives. -/
def toInternalCellMk {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (PseudoDoubleCategoryStruct.ofInternal (toInternal D)).Cell
      ((toInternal D).looseMk ⟨a, b, m⟩ rfl rfl)
      ((toInternal D).looseMk ⟨c, d, n⟩ rfl rfl) f g :=
  -- Normalize the endpoint identifications of these canonical representatives.
  (toInternal D).cellMk ⟨f, g, α⟩
    (by
      change f = eqToHom (rfl : a = a) ≫ f ≫ eqToHom (rfl : c = c)
      simp)
    (by
      change g = eqToHom (rfl : b = b) ≫ g ≫ eqToHom (rfl : d = d)
      simp)

@[simp]
theorem cellVal_toInternalCellMk {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (toInternal D).cellVal (toInternalCellMk D α) = ⟨f, g, α⟩ := by
  unfold toInternalCellMk
  exact (toInternal D).cellVal_cellMk _ _ _

/-- A cell between canonical internal representatives has its specified left frame. -/
@[simp]
theorem toInternal_cellVal_left {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : (PseudoDoubleCategoryStruct.ofInternal (toInternal D)).Cell
      ((toInternal D).looseMk ⟨a, b, m⟩ rfl rfl)
      ((toInternal D).looseMk ⟨c, d, n⟩ rfl rfl) f g) :
    ((toInternal D).cellVal α).left = f := by
  have h := ((toInternal D).cellVal_prop α).1
  -- Compute the frame projection at the canonical representatives inside its defining module.
  change ((toInternal D).cellVal α).left =
    eqToHom (rfl : a = a) ≫ f ≫ eqToHom (rfl : c = c) at h
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-- A cell between canonical internal representatives has its specified right frame. -/
@[simp]
theorem toInternal_cellVal_right {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    (α : (PseudoDoubleCategoryStruct.ofInternal (toInternal D)).Cell
      ((toInternal D).looseMk ⟨a, b, m⟩ rfl rfl)
      ((toInternal D).looseMk ⟨c, d, n⟩ rfl rfl) f g) :
    ((toInternal D).cellVal α).right = g := by
  have h := ((toInternal D).cellVal_prop α).2
  -- Compute the frame projection at the canonical representatives inside its defining module.
  change ((toInternal D).cellVal α).right =
    eqToHom (rfl : b = b) ≫ g ≫ eqToHom (rfl : d = d) at h
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

end ToInternal

end PseudoDoubleCategory

end TauCeti
