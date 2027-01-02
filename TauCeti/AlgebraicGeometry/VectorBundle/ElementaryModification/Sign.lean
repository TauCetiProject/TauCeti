/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification.Basic

/-!
# Elementary modifications of either sign

Let `γ : S ⟶ Z` be a morphism of schemes and `U` an open subscheme of `Z`, for instance the graph of
an `S`-point of a curve and its complement. An isomorphism `e : E|_U ≅ F|_U` of vector bundles is
_elementary of sign_ `1` along `γ` if it extends to an elementary modification `E ⟶ F`, and
_elementary of sign_ `-1` if its inverse extends to an elementary modification `F ⟶ E`. So `F`
arises from `E` by adding, respectively removing, one dimension along `γ`. If `γ` is a rational
point of a proper curve over a field, or more generally a section of a proper morphism, the sign is
the change of the degree (on the fibres), see `IsElementaryOfSign.fiberDegree_eq_add` in
`TauCeti/AlgebraicGeometry/VectorBundle/ElementaryModification/Degree.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsElementaryOfSign`: elementary modifications
  of a given sign;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isElementaryOfSign_neg_symm_iff`: passing to the
  inverse changes the sign;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsElementaryOfSign.pullbackOpenHom`: stability
  under base change;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsElementaryOfSign.tensorOpenIso`: stability
  under tensor products with line bundles.

## References

* Z. Yun, W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Ann. of Math. 189
  (2019), §3.1.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {S Z : Scheme.{u}} {γ : S ⟶ Z} {E F E' F' : FiniteLocallyFreeSheaf Z} {U V : Z.Opens}
  {μ : ℤˣ}

/-- An isomorphism `e : E|_U ≅ F|_U` of vector bundles over an open `U` is **elementary of sign**
`μ` along `γ : S ⟶ Z` if `e` extends to an elementary modification `E ⟶ F` along `γ`, for `μ = 1`,
respectively `e⁻¹` extends to an elementary modification `F ⟶ E` along `γ`, for `μ = -1`. -/
def IsElementaryOfSign (γ : S ⟶ Z) (μ : ℤˣ) (e : (pullback U.ι).obj E ≅ (pullback U.ι).obj F) :
    Prop :=
  if μ = 1 then ExtendsToElementaryModification γ e.hom else ExtendsToElementaryModification γ e.inv

variable {e : (pullback U.ι).obj E ≅ (pullback U.ι).obj F}

@[simp]
theorem isElementaryOfSign_one_iff :
    IsElementaryOfSign γ 1 e ↔ ExtendsToElementaryModification γ e.hom := by
  simp [IsElementaryOfSign]

@[simp]
theorem isElementaryOfSign_neg_one_iff :
    IsElementaryOfSign γ (-1) e ↔ ExtendsToElementaryModification γ e.inv := by
  simp [IsElementaryOfSign]

/-- The inverse of an elementary modification of sign `μ` has sign `-μ`. -/
@[simp]
theorem isElementaryOfSign_neg_symm_iff :
    IsElementaryOfSign γ (-μ) e.symm ↔ IsElementaryOfSign γ μ e := by
  obtain rfl | rfl := Int.units_eq_one_or μ <;> simp

/-- Being elementary of a given sign is invariant under isomorphisms of the two bundles. -/
theorem isElementaryOfSign_iff_of_iso {e' : (pullback U.ι).obj E' ≅ (pullback U.ι).obj F'}
    (a : E ≅ E') (b : F ≅ F')
    (w : e.hom ≫ (pullback U.ι).map b.hom = (pullback U.ι).map a.hom ≫ e'.hom) :
    IsElementaryOfSign γ μ e ↔ IsElementaryOfSign γ μ e' := by
  have w' : e'.hom ≫ (pullback U.ι).map b.inv = (pullback U.ι).map a.inv ≫ e.hom :=
    (CommSq.vert_inv (g := (pullback U.ι).mapIso a) (h := (pullback U.ι).mapIso b) ⟨w⟩).w
  obtain rfl | rfl := Int.units_eq_one_or μ
  · simp only [isElementaryOfSign_one_iff]
    exact ⟨fun he ↦ he.of_iso a b w, fun he ↦ he.of_iso a.symm b.symm w'⟩
  · simp only [isElementaryOfSign_neg_one_iff]
    exact ⟨fun he ↦ he.of_iso b a (CommSq.mk w).horiz_inv.w,
      fun he ↦ he.of_iso b.symm a.symm (CommSq.mk w').horiz_inv.w⟩

/-- The restriction to a smaller open of an elementary modification of sign `μ` has sign `μ`. -/
theorem IsElementaryOfSign.restrictOpenHom (he : IsElementaryOfSign γ μ e) (h : V ≤ U)
    {e' : (pullback V.ι).obj E ≅ (pullback V.ι).obj F}
    (w : e'.hom = FiniteLocallyFreeSheaf.restrictOpenHom h e.hom) : IsElementaryOfSign γ μ e' := by
  obtain rfl | rfl := Int.units_eq_one_or μ
  · rw [isElementaryOfSign_one_iff] at he ⊢
    exact w ▸ he.restrictOpenHom h
  · rw [isElementaryOfSign_neg_one_iff] at he ⊢
    have := he.restrictOpenHom h
    rwa [← IsIso.Iso.inv_hom e, restrictOpenHom_inv, ← IsIso.inv_eq_inv.mpr w,
      IsIso.Iso.inv_hom] at this

/-- The tensor product with a line bundle of an elementary modification of sign `μ` has sign `μ`. -/
protected theorem IsElementaryOfSign.tensorOpenIso (he : IsElementaryOfSign γ μ e)
    (L : InvertibleSheaf Z) :
    IsElementaryOfSign γ μ (tensorOpenIso ((InvertibleSheaf.toFiniteLocallyFree Z).obj L) e) := by
  obtain rfl | rfl := Int.units_eq_one_or μ
  · rw [isElementaryOfSign_one_iff] at he ⊢
    exact tensorOpenIso_hom _ e ▸ he.tensorOpenHom L
  · rw [isElementaryOfSign_neg_one_iff] at he ⊢
    exact tensorOpenIso_inv _ e ▸ he.tensorOpenHom L

/-- **Base change of elementary modifications of either sign.** Let `γ : Y ⟶ Z` be an affine
morphism and `π : Z ⟶ S` a morphism such that `Y` is flat over `S`, for instance a section of a
separated `π`. Let `g : Z' ⟶ Z` be the base change of a morphism `b : S' ⟶ S`, and `γ' : Y' ⟶ Z'`
that of `γ`. The pullback along `g` of an elementary modification of sign `μ` along `γ` is one of
sign `μ` along `γ'`. -/
theorem IsElementaryOfSign.pullbackOpenHom {S S' Y Y' Z Z' : Scheme.{u}} {γ : Y ⟶ Z}
    [IsAffineHom γ] {π : Z ⟶ S} [Flat (γ ≫ π)] {π' : Z' ⟶ S'} {b : S' ⟶ S} {g : Z' ⟶ Z}
    {γ' : Y' ⟶ Z'} {h : Y' ⟶ Y} (H : IsPullback g π' π b) (Hγ : IsPullback h γ' γ g)
    {E F : FiniteLocallyFreeSheaf Z} {U : Z.Opens} {V : Z'.Opens}
    {e : (pullback U.ι).obj E ≅ (pullback U.ι).obj F} (he : IsElementaryOfSign γ μ e)
    (hV : V ≤ g ⁻¹ᵁ U)
    {e' : (pullback V.ι).obj ((pullback g).obj E) ≅ (pullback V.ι).obj ((pullback g).obj F)}
    (w : e'.hom = g.pullbackOpenHom hV e.hom) : IsElementaryOfSign γ' μ e' := by
  obtain rfl | rfl := Int.units_eq_one_or μ
  · rw [isElementaryOfSign_one_iff] at he ⊢
    exact w ▸ he.pullbackOpenHom H Hγ hV
  · rw [isElementaryOfSign_neg_one_iff] at he ⊢
    have := he.pullbackOpenHom H Hγ hV
    rwa [← IsIso.Iso.inv_hom e, Scheme.Hom.pullbackOpenHom_inv, ← IsIso.inv_eq_inv.mpr w,
      IsIso.Iso.inv_hom] at this

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
