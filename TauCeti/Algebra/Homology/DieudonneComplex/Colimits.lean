/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import TauCeti.Algebra.Homology.DieudonneComplex.Basic

/-!
# Colimits of Dieudonné complexes

Colimits of Dieudonné complexes are computed on the underlying cochain complexes: the Frobenius
maps of the terms of a diagram induce a Frobenius on the colimit of the underlying diagram of
cochain complexes, and the result is a colimit of Dieudonné complexes. Statements about elements of
filtered colimits of complexes, such as `HomologicalComplex.isColimit_exists_rep`, therefore apply
to Dieudonné complexes through the forgetful functor.

The case of sequences is used to construct the saturation of a Dieudonné complex.

## Main results

* `TauCeti.DieudonneComplex.hasColimitsOfShape`: Dieudonné complexes have the colimits that
  abelian groups have.
* `TauCeti.DieudonneComplex.preservesColimitsOfShape_forget`: the forgetful functor to cochain
  complexes preserves them.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti

namespace DieudonneComplex

variable {p : ℕ} {J : Type w} [Category.{v} J] {G : J ⥤ DieudonneComplex.{u} p}

section Construction

variable [HasColimitsOfShape J AddCommGrpCat.{u}]
  {c : Cocone (G ⋙ forget p)} (hc : IsColimit c)

/-- The degree-`n` component of a leg of a cocone on the underlying cochain complexes. -/
private def leg (c : Cocone (G ⋙ forget p)) (j : J) (n : ℤ) : (G.obj j).X n ⟶ c.pt.X n :=
  (c.ι.app j).f n

omit [HasColimitsOfShape J AddCommGrpCat.{u}] in
@[reassoc]
private lemma map_leg {j k : J} (f : j ⟶ k) (n : ℤ) :
    (G.map f).hom.f n ≫ leg c k n = leg c j n :=
  HomologicalComplex.congr_hom (c.w f) n

omit [HasColimitsOfShape J AddCommGrpCat.{u}] in
@[reassoc]
private lemma leg_d (j : J) (n : ℤ) :
    leg c j n ≫ c.pt.d n (n + 1) = (G.obj j).d n (n + 1) ≫ leg c j (n + 1) :=
  (c.ι.app j).comm n (n + 1)

/-- The degree-`n` term of a colimit of the underlying cochain complexes is a colimit. -/
private noncomputable def isColimitEval (n : ℤ) :
    IsColimit ((HomologicalComplex.eval AddCommGrpCat.{u} (.up ℤ) n).mapCocone c) :=
  isColimitOfPreserves _ hc

include hc in
private lemma leg_hom_ext {n : ℤ} {A : AddCommGrpCat.{u}} {f g : c.pt.X n ⟶ A}
    (h : ∀ j, leg c j n ≫ f = leg c j n ≫ g) : f = g :=
  (isColimitEval hc n).hom_ext h

/-- The Frobenius on the colimit of the underlying cochain complexes, induced by the Frobenius
maps of the terms. -/
private noncomputable def colimitF (n : ℤ) : c.pt.X n ⟶ c.pt.X n :=
  (isColimitEval hc n).desc
    { pt := c.pt.X n
      ι :=
        { app j := (G.obj j).F n ≫ leg c j n
          naturality j k f := by
            refine Eq.trans ?_ (Category.comp_id _).symm
            exact ((G.map f).comm_F_assoc n (leg c k n)).symm.trans
              (congrArg ((G.obj j).F n ≫ ·) (map_leg f n)) } }

@[reassoc]
private lemma leg_colimitF (j : J) (n : ℤ) :
    leg c j n ≫ colimitF hc n = (G.obj j).F n ≫ leg c j n :=
  (isColimitEval hc n).fac _ j

private lemma colimitF_d (n : ℤ) :
    colimitF hc n ≫ c.pt.d n (n + 1) = p • (c.pt.d n (n + 1) ≫ colimitF hc (n + 1)) := by
  refine leg_hom_ext hc fun j ↦ ?_
  have hF : (G.obj j).F n ≫ (G.obj j).d n (n + 1) =
      p • ((G.obj j).d n (n + 1) ≫ (G.obj j).F (n + 1)) := by
    ext x
    simpa using (G.obj j).d_F n x
  rw [leg_colimitF_assoc, leg_d, reassoc_of% hF, Preadditive.comp_nsmul, leg_d_assoc,
    leg_colimitF, Preadditive.nsmul_comp, Category.assoc]

/-- The colimit of the underlying cochain complexes as a Dieudonné complex. -/
private noncomputable def colimitCocone : Cocone G where
  pt :=
    { toCochainComplex := c.pt
      F := colimitF hc
      d_F n x := by simpa using ConcreteCategory.congr_hom (colimitF_d hc n) x }
  ι :=
    { app j := ⟨c.ι.app j, fun n ↦ (leg_colimitF hc j n).symm⟩
      naturality j k f := hom_ext (c.ι.naturality f) }

/-- The Dieudonné complex on a colimit of the underlying cochain complexes is a colimit. -/
private noncomputable def isColimitColimitCocone : IsColimit (colimitCocone hc) where
  desc s := ⟨hc.desc ((forget p).mapCocone s), fun n ↦ leg_hom_ext hc fun j ↦ by
    have h (n : ℤ) : leg c j n ≫ (hc.desc ((forget p).mapCocone s)).f n = (s.ι.app j).hom.f n :=
      HomologicalComplex.congr_hom (hc.fac ((forget p).mapCocone s) j) n
    exact (leg_colimitF_assoc hc j n _).trans <|
      (congrArg ((G.obj j).F n ≫ ·) (h n)).trans <| ((s.ι.app j).comm_F n).trans
        ((reassoc_of% (h n)) _).symm⟩
  fac s j := hom_ext (hc.fac ((forget p).mapCocone s) j)
  uniq s m hm := hom_ext (hc.uniq ((forget p).mapCocone s) m.hom fun j ↦
    congrArg Hom.hom (hm j))

end Construction

instance hasColimitsOfShape [HasColimitsOfShape J AddCommGrpCat.{u}] :
    HasColimitsOfShape J (DieudonneComplex.{u} p) where
  has_colimit G := ⟨⟨_, isColimitColimitCocone (colimit.isColimit (G ⋙ forget p))⟩⟩

instance preservesColimitsOfShape_forget [HasColimitsOfShape J AddCommGrpCat.{u}] :
    PreservesColimitsOfShape J (forget.{u} p) where
  preservesColimit {G} := preservesColimit_of_preserves_colimit_cocone
    (isColimitColimitCocone (colimit.isColimit (G ⋙ forget p))) (colimit.isColimit (G ⋙ forget p))

end DieudonneComplex

end TauCeti
