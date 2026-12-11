/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Binary products of type-valued functors

Complements to `Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes`: the forward map of
`FunctorToTypes.binaryProductIso F G : F ⨯ G ≅ FunctorToTypes.prod F G` evaluated at a point has
the two categorical projections of the point as components
(`CategoryTheory.FunctorToTypes.binaryProductIso_hom_app_fst`,
`CategoryTheory.FunctorToTypes.binaryProductIso_hom_app_snd`), the counterparts of Mathlib's
`binaryProductIso_inv_comp_fst_apply` and `binaryProductIso_inv_comp_snd_apply`.

## References

* https://github.com/TauCetiProject/TauCeti/pull/50061 (weiwensangsang): adapted from private
  helpers there.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{v} C] (F G : C ⥤ Type w)

/-- The first component of `binaryProductIso` at a point is its first categorical projection. -/
lemma binaryProductIso_hom_app_fst (c : C) (p : (F ⨯ G).obj c) :
    ((binaryProductIso F G).hom.app c p).fst = (Limits.prod.fst : F ⨯ G ⟶ F).app c p := by
  -- `FunctorToTypes.prod.fst_app` exposes `TypeCat.ofHom`, so `TypeCat.hom_ofHom`/`Fun.coe_mk`
  -- are required (`simpa` without `only` simplifies `binaryProductIso_hom_comp_fst` to `True`).
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, prod.fst_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (binaryProductIso_hom_comp_fst F G) c) p

/-- The second component of `binaryProductIso` at a point is its second categorical projection. -/
lemma binaryProductIso_hom_app_snd (c : C) (p : (F ⨯ G).obj c) :
    ((binaryProductIso F G).hom.app c p).snd = (Limits.prod.snd : F ⨯ G ⟶ G).app c p := by
  -- Same `TypeCat.ofHom` unfolding as `binaryProductIso_hom_app_fst`.
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, prod.snd_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (binaryProductIso_hom_comp_snd F G) c) p

end CategoryTheory.FunctorToTypes
