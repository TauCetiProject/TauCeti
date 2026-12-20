/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Away.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Principal localizations and restriction of scalars

Let `g : k →+* K` be a ring map, `A` a commutative `K`-algebra and `f : A`. Localizing `A` at `f`
over `K` and then restricting scalars to `k` gives the localization of the restricted `k`-algebra
at `f`: both are the ring `A[1/f]`, and their `k`-algebra structures agree. This file packages
the identification as an isomorphism of commutative `k`-algebras compatible with the
localization maps. It is how principal-localization covers of `K`-algebras are compared with
those of the underlying `k`-algebras.

## Main declarations

* `CommAlgCat.restrictScalarsAwayIso`: restricting the scalars of `A[1/f]` gives the principal
  localization of the restricted algebra at `f`.
* `CommAlgCat.restrictScalars_map_principalLocalizationMap_comp_restrictScalarsAwayIso_hom`:
  the isomorphism is compatible with the localization maps.
-/

public section

open CategoryTheory

universe u

namespace CommAlgCat

variable {k K : Type u} [CommRing k] [CommRing K] (g : k →+* K)

/-- Restricting the scalars of the principal localization `A[1/f]` of a `K`-algebra `A` along
`g : k →+* K` gives the principal localization at `f` of the restricted `k`-algebra. The
underlying ring isomorphism is the identity of `Localization.Away f`. -/
noncomputable def restrictScalarsAwayIso (A : CommAlgCat.{u} K) (f : A) :
    (restrictScalars g).obj (of K (Localization.Away f)) ≅
      of k (Localization.Away (M := (restrictScalars g).obj A) f) :=
  isoMk <| @AlgEquiv.ofCommutes k (Localization.Away f)
    (Localization.Away (M := (restrictScalars g).obj A) f) _ _ _ (Algebra.compHom _ g) _
    (RingEquiv.refl _) fun r ↦ by
      -- the `k`-algebra structure of the localization of the restricted algebra factors through
      -- the restricted algebra, whose structure map is `algebraMap K A ∘ g`
      change algebraMap K (Localization.Away f) (g r) =
        algebraMap ((restrictScalars g).obj A) (Localization.Away f)
          (algebraMap k ((restrictScalars g).obj A) r)
      rw [algebraMap_restrictScalarsObj, ← IsScalarTower.algebraMap_apply]

/-- The isomorphism `restrictScalarsAwayIso` acts as the identity on elements. -/
@[simp]
lemma restrictScalarsAwayIso_hom_hom_apply (A : CommAlgCat.{u} K) (f : A)
    (x : Localization.Away f) : (restrictScalarsAwayIso g A f).hom.hom x = x := by
  simp [restrictScalarsAwayIso]

/-- The inverse of `restrictScalarsAwayIso` acts as the identity on elements. -/
@[simp]
lemma restrictScalarsAwayIso_inv_hom_apply (A : CommAlgCat.{u} K) (f : A)
    (x : Localization.Away f) : (restrictScalarsAwayIso g A f).inv.hom x = x := by
  simp [restrictScalarsAwayIso]

/-- Restricting the scalars of the localization map `A ⟶ A[1/f]` gives the localization map of
the restricted algebra, through `restrictScalarsAwayIso`. -/
@[reassoc (attr := simp)]
lemma restrictScalars_map_principalLocalizationMap_comp_restrictScalarsAwayIso_hom
    (A : CommAlgCat.{u} K) (f : A) :
    (restrictScalars g).map (principalLocalizationMap A f) ≫ (restrictScalarsAwayIso g A f).hom =
      principalLocalizationMap ((restrictScalars g).obj A) f := by
  ext a
  rw [comp_apply, restrictScalarsAwayIso_hom_hom_apply]
  -- both sides are the algebra map `A → A[1/f]`; the restricted algebra has the same ring
  exact (principalLocalizationMap_hom_apply A f a).trans
    (principalLocalizationMap_hom_apply ((restrictScalars g).obj A) f a).symm

/-- The localization map of the restricted algebra, followed by the inverse of
`restrictScalarsAwayIso`, is the restriction of scalars of the localization map. -/
@[reassoc (attr := simp)]
lemma principalLocalizationMap_comp_restrictScalarsAwayIso_inv (A : CommAlgCat.{u} K) (f : A) :
    principalLocalizationMap ((restrictScalars g).obj A) f ≫ (restrictScalarsAwayIso g A f).inv =
      (restrictScalars g).map (principalLocalizationMap A f) := by
  rw [Iso.comp_inv_eq, restrictScalars_map_principalLocalizationMap_comp_restrictScalarsAwayIso_hom]

end CommAlgCat
