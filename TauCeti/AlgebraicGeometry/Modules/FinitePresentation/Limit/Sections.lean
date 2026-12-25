/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Hom.OnCover

/-!
# Sections of quasi-coherent modules on inverse limits

Let `F` be a quasi-coherent module on a quasi-compact quasi-separated scheme `S`, and let `T` be the
limit of a cofiltered system of schemes `T i` affine over `S`, with structure morphisms
`h i : T i ⟶ S` and `h : T ⟶ S`. Then `Γ(T, h^* F)` is the filtered colimit of the groups
`Γ(T i, (h i)^* F)`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.exists_bigSectionsRestrict_π_eq_of_isLimit`: every section on
  the limit comes from a stage.
* `AlgebraicGeometry.Scheme.Modules.exists_bigSectionsRestrict_map_eq_of_isLimit`: sections at a
  stage which agree on the limit agree at a later stage.
* `AlgebraicGeometry.Scheme.Modules.isColimitBigPresheafMapCocone`: the colimit formula.

The index category is only required to be essentially small, so that these apply to sequences of
schemes in any universe.

## References

* The Stacks Project, Lemma 32.4.7, [Tag 01Z0](https://stacks.math.columbia.edu/tag/01Z0), for the
  colimit formula. The proof here descends morphisms out of the structure sheaf, as in
  [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR).
-/

public section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Limits hiding pullback

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {S : Scheme.{u}} (F : S.Modules) [hF : F.IsQuasicoherent]

/-- Global sections of `h^* F`, for a scheme `h : T ⟶ S`, as elements of the presheaf of morphisms
from the structure sheaf to `F`, computed in the quasi-coherent modules. -/
private def bigSectionsEquivQcoh (T : Over S) :
    Γ((pullback T.hom).obj F, ⊤) ≃
      (qcohPseudofunctor.presheafHom (𝟙_ (TauCeti.AlgebraicGeometry.QuasicoherentSheaf S))
        ⟨F, hF⟩).obj (op T) :=
  -- By definition, the sections of `presheafHom` are the morphisms between the pulled-back
  -- quasi-coherent sheaves, that is, morphisms in a full subcategory of the modules.
  (bigSectionsEquiv F T).trans ((ObjectProperty.fullyFaithfulι _).homEquiv
    (X := (qcohPseudofunctor.map T.hom.op.toLoc).toFunctor.obj
      (𝟙_ (TauCeti.AlgebraicGeometry.QuasicoherentSheaf S)))
    (Y := (qcohPseudofunctor.map T.hom.op.toLoc).toFunctor.obj ⟨F, hF⟩)).symm

private lemma bigSectionsEquivQcoh_bigSectionsRestrict {T T' : Over S} (f : T ⟶ T')
    (s : Γ((pullback T'.hom).obj F, ⊤)) :
    bigSectionsEquivQcoh F T (bigSectionsRestrict F f s) =
      (qcohPseudofunctor.presheafHom (𝟙_ (TauCeti.AlgebraicGeometry.QuasicoherentSheaf S))
        ⟨F, hF⟩).map f.op (bigSectionsEquivQcoh F T' s) := by
  refine ObjectProperty.hom_ext _ ?_
  -- By definition, the restriction maps of `presheafHom` are the `pullHom` of the pseudofunctor.
  have h := qcohPseudofunctor_pullHom_hom
    (M₁ := 𝟙_ (TauCeti.AlgebraicGeometry.QuasicoherentSheaf S))
    (M₂ := (⟨F, hF⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S))
    (f₁ := T'.hom) (f₂ := T'.hom)
    (bigSectionsEquivQcoh F T' s) f.left T.hom T.hom (Over.w f) (Over.w f)
  exact (bigSectionsEquiv_bigSectionsRestrict F f s).trans h.symm

section Small

variable {I : Type u} [Category.{u} I] [IsFiltered I] [CompactSpace S]
  {D : Iᵒᵖ ⥤ Over S} [∀ j, IsAffineHom (D.obj j).hom] {c : Cone D}

/-- `exists_bigSectionsRestrict_map_eq_of_isLimit` for an index category in the universe of the
schemes. -/
private lemma exists_bigSectionsRestrict_map_eq_of_small
    (hc : IsLimit ((Over.forget S).mapCone c)) {i : I}
    {x y : Γ((pullback (D.obj (op i)).hom).obj F, ⊤)}
    (h : bigSectionsRestrict F (c.π.app (op i)) x = bigSectionsRestrict F (c.π.app (op i)) y) :
    ∃ (j : I) (a : i ⟶ j),
      bigSectionsRestrict F (D.map a.op) x = bigSectionsRestrict F (D.map a.op) y := by
  let M : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S := 𝟙_ _
  have : M.obj.IsFiniteType := inferInstanceAs (𝟙_ S.Modules).IsFiniteType
  obtain ⟨j, a, ha⟩ := D.exists_presheafHom_eq_of_limit_over_compact c hc i M ⟨F, hF⟩
    (((bigSectionsEquivQcoh_bigSectionsRestrict F _ x).symm.trans
      (congrArg (bigSectionsEquivQcoh F c.pt) h)).trans
        (bigSectionsEquivQcoh_bigSectionsRestrict F _ y))
  exact ⟨j, a, (bigSectionsEquivQcoh F _).injective
    (((bigSectionsEquivQcoh_bigSectionsRestrict F _ x).trans ha).trans
      (bigSectionsEquivQcoh_bigSectionsRestrict F _ y).symm)⟩

/-- `exists_bigSectionsRestrict_π_eq_of_isLimit` for an index category in the universe of the
schemes. -/
private lemma exists_bigSectionsRestrict_π_eq_of_small [QuasiSeparatedSpace S]
    (hc : IsLimit ((Over.forget S).mapCone c)) (x : Γ((pullback c.pt.hom).obj F, ⊤)) :
    ∃ (j : I) (y : Γ((pullback (D.obj (op j)).hom).obj F, ⊤)),
      bigSectionsRestrict F (c.π.app (op j)) y = x := by
  let M : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S := 𝟙_ _
  have : M.obj.IsFinitePresentation := inferInstanceAs (𝟙_ S.Modules).IsFinitePresentation
  obtain ⟨j, _, y, hy⟩ := D.exists_presheafHom_lift_of_limit_over_qcqs c hc
    IsFiltered.nonempty.some M ⟨F, hF⟩ (bigSectionsEquivQcoh F c.pt x)
  obtain ⟨y, rfl⟩ := (bigSectionsEquivQcoh F _).surjective y
  exact ⟨j, y, (bigSectionsEquivQcoh F _).injective
    ((bigSectionsEquivQcoh_bigSectionsRestrict F _ y).trans hy)⟩

end Small

variable {J : Type w} [Category.{v} J] [EssentiallySmall.{u} J] [IsFiltered J] [CompactSpace S]
  {D : Jᵒᵖ ⥤ Over S} [∀ j, IsAffineHom (D.obj j).hom] {c : Cone D}

/-- Two sections of a quasi-coherent module at one stage of an inverse system of schemes affine
over a quasi-compact base, which agree on the limit, already agree at a later stage. -/
theorem exists_bigSectionsRestrict_map_eq_of_isLimit (hc : IsLimit ((Over.forget S).mapCone c))
    {i : J} {x y : Γ((pullback (D.obj (op i)).hom).obj F, ⊤)}
    (h : bigSectionsRestrict F (c.π.app (op i)) x = bigSectionsRestrict F (c.π.app (op i)) y) :
    ∃ (j : J) (a : i ⟶ j),
      bigSectionsRestrict F (D.map a.op) x = bigSectionsRestrict F (D.map a.op) y := by
  let e : J ≌ SmallModel.{u} J := equivSmallModel J
  have : IsFiltered (SmallModel.{u} J) := IsFiltered.of_equivalence e
  have (j : (SmallModel.{u} J)ᵒᵖ) : IsAffineHom ((e.symm.op.functor ⋙ D).obj j).hom :=
    inferInstanceAs (IsAffineHom (D.obj (e.symm.op.functor.obj j)).hom)
  -- Move both sections to the stage of `D` indexed by the image of `i` in the small model.
  let η : i ⟶ e.inverse.obj (e.functor.obj i) := e.unit.app i
  obtain ⟨j, a, ha⟩ := exists_bigSectionsRestrict_map_eq_of_small F
    (D := e.symm.op.functor ⋙ D) (c := c.whisker e.symm.op.functor)
    ((hc.whiskerEquivalence e.symm.op).ofIsoLimit (Functor.mapConeWhisker _).symm)
    (i := e.functor.obj i)
    (x := bigSectionsRestrict F (D.map η.op) x) (y := bigSectionsRestrict F (D.map η.op) y)
    ((bigSectionsRestrict_cone_w F c η.op x).trans
      (h.trans (bigSectionsRestrict_cone_w F c η.op y).symm))
  refine ⟨e.inverse.obj j, η ≫ e.inverse.map a, ?_⟩
  rw [op_comp, D.map_comp, bigSectionsRestrict_comp, bigSectionsRestrict_comp]
  -- The transition maps of the reindexed diagram are those of `D`, by definition of `⋙`.
  exact ha

variable [QuasiSeparatedSpace S]

/-- Every section of a quasi-coherent module on the limit of an inverse system of schemes affine
over a quasi-compact quasi-separated base comes from a stage. -/
theorem exists_bigSectionsRestrict_π_eq_of_isLimit (hc : IsLimit ((Over.forget S).mapCone c))
    (x : Γ((pullback c.pt.hom).obj F, ⊤)) :
    ∃ (j : J) (y : Γ((pullback (D.obj (op j)).hom).obj F, ⊤)),
      bigSectionsRestrict F (c.π.app (op j)) y = x := by
  let e : J ≌ SmallModel.{u} J := equivSmallModel J
  have : IsFiltered (SmallModel.{u} J) := IsFiltered.of_equivalence e
  have (j : (SmallModel.{u} J)ᵒᵖ) : IsAffineHom ((e.symm.op.functor ⋙ D).obj j).hom :=
    inferInstanceAs (IsAffineHom (D.obj (e.symm.op.functor.obj j)).hom)
  obtain ⟨j, y, hy⟩ := exists_bigSectionsRestrict_π_eq_of_small F
    (D := e.symm.op.functor ⋙ D) (c := c.whisker e.symm.op.functor)
    ((hc.whiskerEquivalence e.symm.op).ofIsoLimit (Functor.mapConeWhisker _).symm) x
  -- The projections of the reindexed cone are those of `c`, by definition of `Cone.whisker`.
  exact ⟨e.inverse.obj j, y, hy⟩

/-- **Sections of a quasi-coherent module on a limit are the colimit of its sections at the
stages.** Here `D` is an inverse system of schemes affine over a quasi-compact quasi-separated
scheme `S`, and `F.bigPresheaf` sends `h : T ⟶ S` to `Γ(T, h^* F)`. -/
def isColimitBigPresheafMapCocone (hc : IsLimit ((Over.forget S).mapCone c)) :
    IsColimit (F.bigPresheaf.presheaf.mapCocone c.op) := by
  have hsurj (x : Γ((pullback c.pt.hom).obj F, ⊤)) : ∃ (j : Jᵒᵖᵒᵖ)
      (y : Γ((pullback (D.obj j.unop).hom).obj F, ⊤)),
        bigSectionsRestrict F (c.π.app j.unop) y = x := by
    obtain ⟨j, y, hy⟩ := exists_bigSectionsRestrict_π_eq_of_isLimit F hc x
    exact ⟨op (op j), y, hy⟩
  -- The maps of `bigPresheaf` are `bigSectionsRestrict` by definition
  -- (`bigPresheaf_presheaf_comp_forget_map_apply`).
  have h : IsColimit ((CategoryTheory.forget AddCommGrpCat).mapCocone
      (F.bigPresheaf.presheaf.mapCocone c.op)) :=
    Types.FilteredColimit.isColimitOf' _ _
      (fun x ↦ (hsurj x).imp fun _ ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩) fun i x y hxy ↦ by
        obtain ⟨j, a, ha⟩ := exists_bigSectionsRestrict_map_eq_of_isLimit F hc
          (i := i.unop.unop) (x := x) (y := y) hxy
        exact ⟨op (op j), a.op.op, ha⟩
  exact TauCeti.AddCommGrpCat.isColimitOfJointlySurjective _ hsurj
    fun _ _ _ _ hxy ↦ (Types.FilteredColimit.isColimit_eq_iff _ h).1 hxy

end

end AlgebraicGeometry.Scheme.Modules
