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

* The Stacks Project, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR), of which this is the
  case of morphisms out of the structure sheaf.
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
  (bigSectionsEquiv F T).trans
    { toFun φ := ObjectProperty.homMk φ
      invFun φ := φ.hom
      left_inv _ := rfl
      right_inv _ := rfl }

private lemma bigSectionsEquivQcoh_bigSectionsRestrict {T T' : Over S} (f : T ⟶ T')
    (s : Γ((pullback T'.hom).obj F, ⊤)) :
    bigSectionsEquivQcoh F T (bigSectionsRestrict F f s) =
      (qcohPseudofunctor.presheafHom (𝟙_ (TauCeti.AlgebraicGeometry.QuasicoherentSheaf S))
        ⟨F, hF⟩).map f.op (bigSectionsEquivQcoh F T' s) := by
  refine ObjectProperty.hom_ext _ ?_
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
    (hc.whiskerEquivalence e.symm.op) (i := e.functor.obj i)
    (x := bigSectionsRestrict F (D.map η.op) x) (y := bigSectionsRestrict F (D.map η.op) y)
    ((bigSectionsRestrict_cone_w F c η.op x).trans
      (h.trans (bigSectionsRestrict_cone_w F c η.op y).symm))
  refine ⟨e.inverse.obj j, η ≫ e.inverse.map a, ?_⟩
  rw [op_comp, D.map_comp, bigSectionsRestrict_comp, bigSectionsRestrict_comp]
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
    (hc.whiskerEquivalence e.symm.op) x
  exact ⟨e.inverse.obj j, y, hy⟩

/-- **Sections of a quasi-coherent module on a limit are the colimit of its sections at the
stages.** Here `D` is an inverse system of schemes affine over a quasi-compact quasi-separated
scheme `S`, and `F.bigPresheaf` sends `h : T ⟶ S` to `Γ(T, h^* F)`. -/
def isColimitBigPresheafMapCocone (hc : IsLimit ((Over.forget S).mapCone c)) :
    IsColimit (F.bigPresheaf.presheaf.mapCocone c.op) := by
  refine TauCeti.AddCommGrpCat.isColimitOfJointlySurjective _ (fun x ↦ ?_) fun i j x y h ↦ ?_
  · obtain ⟨j, y, hy⟩ := exists_bigSectionsRestrict_π_eq_of_isLimit F hc x
    exact ⟨op (op j), y, hy⟩
  · -- Move both sections to a common stage `k`, where the previous comparison applies.
    let k := IsFiltered.max i.unop.unop j.unop.unop
    let a : i.unop.unop ⟶ k := IsFiltered.leftToMax _ _
    let b : j.unop.unop ⟶ k := IsFiltered.rightToMax _ _
    obtain ⟨m, d, hd⟩ := exists_bigSectionsRestrict_map_eq_of_isLimit F hc
      (((bigSectionsRestrict_cone_w F c a.op x).trans h).trans
        (bigSectionsRestrict_cone_w F c b.op y).symm)
    refine ⟨op (op m), (a ≫ d).op.op, (b ≫ d).op.op, ?_⟩
    have hm {l : J} (e : l ⟶ k) (z : Γ((pullback (D.obj (op l)).hom).obj F, ⊤)) :
        bigSectionsRestrict F (D.map (e ≫ d).op) z =
          bigSectionsRestrict F (D.map d.op) (bigSectionsRestrict F (D.map e.op) z) := by
      rw [← bigSectionsRestrict_comp, ← D.map_comp, ← op_comp]
    exact ((hm a x).trans hd).trans (hm b y).symm

end

end AlgebraicGeometry.Scheme.Modules
