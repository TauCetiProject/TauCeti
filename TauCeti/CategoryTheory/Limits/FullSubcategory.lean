/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Limits created by a functor restricted to a full subcategory

Mathlib shows that the inclusion `P.ι` of a full subcategory creates the limits whose point
satisfies `P`. Here `P.ι` is followed by a functor `U` that creates limits: then `P.ι ⋙ U` creates
the limit of a diagram if `P` holds at the point of each limit cone that `U` preserves. The limit is
not assumed to exist, neither in the ambient category nor in the target of `U`. Dually for colimits.

These are `createsLimitFullSubcategoryInclusionComp` and
`createsColimitFullSubcategoryInclusionComp`, after Mathlib's
`createsLimitFullSubcategoryInclusion'` in `Mathlib/CategoryTheory/Limits/FullSubcategory.lean`.
-/

public section

namespace CategoryTheory.Limits

variable {J C D : Type*} [Category* J] [Category* C] [Category* D] {P : ObjectProperty C}

/-- Let `U : C ⥤ D` create the limit of a diagram `K` of objects satisfying `P`. If `P` holds at the
point of every limit cone over `K` in `C` that `U` maps to a limit cone, then the restriction of `U`
to the full subcategory of `P` creates the limit of `K`. -/
@[instance_reducible]
noncomputable def createsLimitFullSubcategoryInclusionComp (K : J ⥤ P.FullSubcategory) (U : C ⥤ D)
    [CreatesLimit (K ⋙ P.ι) U]
    (h : ∀ c : Cone (K ⋙ P.ι), IsLimit c → IsLimit (U.mapCone c) → P c.pt) :
    CreatesLimit K (P.ι ⋙ U) where
  lifts c hc :=
    let l : Cone (K ⋙ P.ι) := liftLimit (K := K ⋙ P.ι) (F := U) hc
    let e : U.mapCone l ≅ c := liftedLimitMapsToOriginal (K := K ⋙ P.ι) (F := U) hc
    let hl : IsLimit l := liftedLimitIsLimit (K := K ⋙ P.ι) (F := U) hc
    { liftedCone :=
        { pt := ⟨l.pt, h l hl (hc.ofIsoLimit e.symm)⟩
          π :=
            { app j := ObjectProperty.homMk (l.π.app j)
              naturality _ _ f := ObjectProperty.hom_ext _ (l.π.naturality f) } }
      validLift := Cone.ext ((Cone.forget _).mapIso e) fun j ↦ (e.hom.w j).symm }

/-- Let `U : C ⥤ D` create the colimit of a diagram `K` of objects satisfying `P`. If `P` holds at
the point of every colimit cocone over `K` in `C` that `U` maps to a colimit cocone, then the
restriction of `U` to the full subcategory of `P` creates the colimit of `K`. -/
@[instance_reducible]
noncomputable def createsColimitFullSubcategoryInclusionComp (K : J ⥤ P.FullSubcategory)
    (U : C ⥤ D) [CreatesColimit (K ⋙ P.ι) U]
    (h : ∀ c : Cocone (K ⋙ P.ι), IsColimit c → IsColimit (U.mapCocone c) → P c.pt) :
    CreatesColimit K (P.ι ⋙ U) where
  lifts c hc :=
    let l : Cocone (K ⋙ P.ι) := liftColimit (K := K ⋙ P.ι) (F := U) hc
    let e : U.mapCocone l ≅ c := liftedColimitMapsToOriginal (K := K ⋙ P.ι) (F := U) hc
    let hl : IsColimit l := liftedColimitIsColimit (K := K ⋙ P.ι) (F := U) hc
    { liftedCocone :=
        { pt := ⟨l.pt, h l hl (hc.ofIsoColimit e.symm)⟩
          ι :=
            { app j := ObjectProperty.homMk (l.ι.app j)
              naturality _ _ f := ObjectProperty.hom_ext _ (l.ι.naturality f) } }
      validLift := Cocone.ext ((Cocone.forget _).mapIso e) fun j ↦ e.hom.w j }

end CategoryTheory.Limits
