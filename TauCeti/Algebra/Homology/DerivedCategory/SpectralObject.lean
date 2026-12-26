/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.SpectralObject.Edge
public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import TauCeti.CategoryTheory.Triangulated.TStructure.SpectralObject

/-!
# The hypercohomology spectral sequence of a homological functor

Let `X` be an object of the derived category `D(C)` of an abelian category, and let
`H : D(C) ⥤ A` be a homological functor to an abelian category, with its shift sequence
`n ↦ H.shift n`. The spectral object `(t.spectralObject X).mapHomologicalFunctor H` of the
truncations of `X` for the canonical t-structure (see
`TauCeti.CategoryTheory.Triangulated.TStructure.SpectralObject`) has the `E₂` spectral sequence

`E₂^{p,q} = (H.shift p).obj (Hᵠ(X)[0]) ⇒ (H.shift (p + q)).obj X`,

where `Hᵠ(X)[0]` is the `q`th cohomology object of `X` placed in degree `0`
(`DerivedCategory.spectralSequenceFirstPageXIso`): the truncation `τ_{≥q} τ_{<q+1} X` is
`Hᵠ(X)` placed in degree `q` (`DerivedCategory.truncGETruncLTIsoSingleFunctor`), which is the
shift by `-q` of `Hᵠ(X)[0]`. For `H = Hom(Z, -)` the object `(H.shift p).obj (M[0])` is
`Hom(Z, M[p])`, that is `Extᵖ(Z, M)` when `Z` is an object of `C` placed in degree `0`, and the
spectral sequence is the hypercohomology spectral sequence `Extᵖ(Z, Hᵠ(X)) ⇒ Ext^{p+q}(Z, X)`.
When `X` is `≥ 0` and `H` vanishes on the objects `≥ 1`, as for `Hom(Z, -)` with `Z` in degree
`0`, the spectral object is first quadrant
(`CategoryTheory.Triangulated.TStructure.isFirstQuadrant_mapHomologicalFunctor_spectralObject`), so
that the filtration of the abutment `(H.shift n).obj X` is finite and the pages stabilize to its
graded pieces.

## Main definitions and results

* `DerivedCategory.spectralSequenceFirstPageXIso`: the objects of the first page, and
  `DerivedCategory.spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom`: their
  naturality in `X`, also read through an identification of `H.shift p` on objects in degree `0`
  (`DerivedCategory.spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_trans_hom`).
* `DerivedCategory.spectralSequenceFirstPageXIso_inv_comp_EInftyToAbutment`: for `X ≥ 0`, the
  edge morphism `E₂^{n,0} ↠ E_∞^{n,0} ↪ (H.shift n).obj X` from the bottom row is `H.shift n`
  applied to the map `H⁰(X)[0] ≅ τ_{≥0} τ_{<1} X ≅ τ_{<1} X ⟶ X`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 5.7, for the hypercohomology spectral sequence `(Rᵖ F)(Hᵠ(K)) ⇒ R^{p+q} F(K)`.
* J.-L. Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque 239 (1996), II.4.
-/

public section

open CategoryTheory Triangulated Abelian.SpectralObject

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {A : Type*} [Category* A] [Abelian A] (H : DerivedCategory C ⥤ A) [H.IsHomological]
  [H.ShiftSequence ℤ] (X : DerivedCategory C)

/-- The object at `(p, q)` on the first page (numbered `2`) of the spectral sequence of the
truncations of `X` under a homological functor `H` is `(H.shift p).obj (Hᵠ(X)[0])`, the value of
`H.shift p` on the `q`th cohomology of `X` placed in degree `0`. -/
noncomputable def spectralSequenceFirstPageXIso (p q : ℤ) :
    ((((TStructure.t.spectralObject X).mapHomologicalFunctor H).spectralSequence
      coreE₂Cohomological).page 2).X ⟨p, q⟩ ≅
      (H.shift p).obj ((singleFunctor C 0).obj ((homologyFunctor C q).obj X)) :=
  ((TStructure.t.spectralObject X).mapHomologicalFunctor H).spectralSequenceFirstPageXIso
      coreE₂Cohomological (⟨p, q⟩ : ℤ × ℤ) q (q + 1 : ℤ) rfl rfl (p + q) rfl ≪≫
    eqToIso (TStructure.t.mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe H X (p + q) _) ≪≫
    (H.shift (p + q)).mapIso (truncGETruncLTIsoSingleFunctor X q) ≪≫
    (H.shift (p + q)).mapIso (((singleFunctors C).shiftIso (-q) q 0 (by lia)).app _).symm ≪≫
    (H.shiftIso (-q) (p + q) p (by lia)).app _

open Triangulated.TStructure in
/-- The identification `spectralSequenceFirstPageXIso` of the first page is natural in `X`: the
morphism of spectral sequences induced by `f : X ⟶ X'` is, at `(p, q)`, the value of `H.shift p`
on the map `Hᵠ(f)` placed in degree `0`. -/
@[reassoc]
lemma spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom {X X' : DerivedCategory C}
    (f : X ⟶ X') (p q : ℤ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((Triangulated.SpectralObject.mapHomologicalFunctorFunctor H EInt).map
          (TStructure.t.spectralObjectFunctor.map f)) 2 le_rfl ⟨p, q⟩ ≫
        (spectralSequenceFirstPageXIso H X' p q).hom =
      (spectralSequenceFirstPageXIso H X p q).hom ≫
        (H.shift p).map ((singleFunctor C 0).map ((homologyFunctor C q).map f)) := by
  simp only [spectralSequenceFirstPageXIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, Category.assoc]
  rw [Abelian.SpectralObject.spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom_assoc
    (X := (TStructure.t.spectralObject X).mapHomologicalFunctor H)
    (Y := (TStructure.t.spectralObject X').mapHomologicalFunctor H),
    mapHomologicalFunctorFunctor_map_spectralObjectFunctor_map_hom_app_mk₁_comp_eqToHom_assoc,
    ← H.shiftIso_hom_naturality]
  simp only [← Functor.map_comp_assoc, truncGETruncLTIsoSingleFunctor_hom_naturality_assoc]
  simp

open Triangulated.TStructure in
/-- The first page read through an identification `e` of `H.shift p` on objects in degree `0`
with a functor `Φ` is natural in `X`: the morphism of spectral sequences induced by
`f : X ⟶ X'` is, at `(p, q)`, the value of `Φ` on `Hᵠ(f)`. -/
@[reassoc]
lemma spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_trans_hom
    {Φ : C ⥤ A} {X X' : DerivedCategory C} (f : X ⟶ X') (p q : ℤ)
    (e : singleFunctor C 0 ⋙ H.shift p ≅ Φ) :
    spectralSequencePageXMap coreE₂Cohomological
        ((Triangulated.SpectralObject.mapHomologicalFunctorFunctor H EInt).map
          (TStructure.t.spectralObjectFunctor.map f)) 2 le_rfl ⟨p, q⟩ ≫
        (spectralSequenceFirstPageXIso H X' p q ≪≫ e.app _).hom =
      (spectralSequenceFirstPageXIso H X p q ≪≫ e.app _).hom ≫
        Φ.map ((homologyFunctor C q).map f) := by
  have he := e.hom.naturality ((homologyFunctor C q).map f)
  simp only [Functor.comp_map] at he
  rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom,
    reassoc_of% spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom, Category.assoc,
    he]

/-- `spectralSequenceFirstPageXIso` with the total degree `p + q` replaced by any `n = p + q`. -/
private lemma spectralSequenceFirstPageXIso_eq (p q n : ℤ) (hn : n = p + q) :
    spectralSequenceFirstPageXIso H X p q =
      ((TStructure.t.spectralObject X).mapHomologicalFunctor H).spectralSequenceFirstPageXIso
          coreE₂Cohomological (⟨p, q⟩ : ℤ × ℤ) q (q + 1 : ℤ) rfl rfl n hn ≪≫
        eqToIso (TStructure.t.mapHomologicalFunctor_spectralObject_H_obj_mk₁_coe H X n _) ≪≫
        (H.shift n).mapIso (truncGETruncLTIsoSingleFunctor X q) ≪≫
        (H.shift n).mapIso (((singleFunctors C).shiftIso (-q) q 0 (by lia)).app _).symm ≪≫
        (H.shiftIso (-q) n p (by lia)).app _ := by
  subst hn
  rfl

omit [Abelian A] [H.IsHomological] in
/-- The shift isomorphisms by `0` used in `spectralSequenceFirstPageXIso` on the row `q = 0`
cancel. -/
@[reassoc]
private lemma shiftIso_inv_app_comp_map_singleFunctors_shiftIso_hom_app (B : C) (a k : ℤ)
    (ha : a = 0) (h₁ : a + k = k) (h₂ : a + 0 = 0) :
    (H.shiftIso a k k h₁).inv.app ((singleFunctor C 0).obj B) ≫
      (H.shift k).map (((singleFunctors C).shiftIso a 0 0 h₂).hom.app B) = 𝟙 _ := by
  subst ha
  simp [Functor.shiftIso_zero, SingleFunctors.shiftIso_zero]

/-- **The bottom edge morphism of the spectral sequence of the truncations.** Let `X ≥ 0`. In
total degree `n`, the object `E₂^{n,0} = (H.shift n)(H⁰(X)[0])` of the first page maps onto the
limit object `E_∞^{n,0}`, which embeds into the abutment `(H.shift n).obj X`, the lowest piece
`F⁰` of its filtration being zero. This edge morphism is `H.shift n` applied to the map
`H⁰(X)[0] ≅ τ_{≥0} τ_{<1} X ≅ τ_{<1} X ⟶ X`. -/
@[reassoc]
lemma spectralSequenceFirstPageXIso_inv_comp_EInftyToAbutment [X.IsGE 0] (n : ℤ) :
    (spectralSequenceFirstPageXIso H X n 0).inv ≫
      ((TStructure.t.spectralObject X).mapHomologicalFunctor H).spectralSequencePageXToEInfty 2
        le_rfl (n, 0) n (add_zero n).symm
        (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj H X (a := 0) _ _
          (by simp)) ≫
      ((TStructure.t.spectralObject X).mapHomologicalFunctor H).EInftyToAbutment 0 n
        (Abelian.SpectralObject.isZero_abutmentFiltration _
          (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj H X (a := 0) _ _
            le_rfl)) ≫
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso H X n).hom =
    (H.shift n).map ((truncGETruncLTIsoSingleFunctor X 0).inv ≫
      inv ((TStructure.t.truncGEπ 0).app ((TStructure.t.truncLT 1).obj X)) ≫
      (TStructure.t.truncLTι 1).app X) := by
  let S := (TStructure.t.spectralObject X).mapHomologicalFunctor H
  -- The map `H^n(⊥ ≤ 1) ⟶ H^n(0 ≤ 1)` of the spectral object is `H.shift n` applied to
  -- `τ_{<1} X ⟶ τ_{≥0} τ_{<1} X`: the spectral object is by definition `H.shift n` applied to the
  -- functor `t.ω₁` of truncations, evaluated at `X`.
  have hπ : (S.H n).map (ComposableArrows.twoδ₁Toδ₀
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt)))
        (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one (0 : ℤ))) (homOfLE bot_le)
        (Subsingleton.elim _ _)) =
      (H.shift n).map ((TStructure.t.truncGEπ 0).app ((TStructure.t.truncLT 1).obj X)) := by
    rw [TStructure.t.mapHomologicalFunctor_spectralObject_H_map]
    congr 1
    simp [TStructure.ω₁_map]
  have key := S.H_map_comp_spectralSequencePageXToEInfty_EInftyToAbutment (n, 0) n
    (add_zero n).symm
    (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj H X (a := 0) _ _
      (by simp))
    (Abelian.SpectralObject.isZero_abutmentFiltration _
      (TStructure.t.isZero_mapHomologicalFunctor_spectralObject_H_obj H X (a := 0) _ _ le_rfl))
  replace key := key =≫ (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso H X n).hom
  simp only [Category.assoc] at key
  -- `erw` matches the integer `0 + 1` of the spectral object with the bound `1`.
  erw [hπ, TStructure.t.mapHomologicalFunctor_spectralObject_H_map_twoδ₂Toδ₁_comp_abutmentIso_hom
    H X n 1] at key
  rw [← IsIso.eq_inv_comp] at key
  -- Take the first page in total degree `n` rather than `n + 0`.
  rw [spectralSequenceFirstPageXIso_eq H X n 0 n (add_zero n).symm]
  simp only [Iso.trans_inv, Category.assoc, Iso.app_inv, Functor.mapIso_inv, Iso.symm_inv,
    Iso.app_hom, eqToIso.inv]
  -- On the row `q = 0` the shift isomorphisms by `-0` cancel.
  erw [shiftIso_inv_app_comp_map_singleFunctors_shiftIso_hom_app_assoc H _ (-0) _ neg_zero]
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, ← key]
  -- The identification of the object of the spectral object with a truncation is an equality
  -- of definitionally equal objects.
  erw [eqToHom_refl, Category.id_comp]

end DerivedCategory
