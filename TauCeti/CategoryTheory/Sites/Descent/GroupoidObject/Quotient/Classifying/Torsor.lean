/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Torsor

/-!
# The classifying stack is the stack of torsors

Let `G` be a sheaf of groups on a site `(C, J)` with pullbacks, where `C : Type u` has morphisms in
`Type v` and `G` has values in `Type (max u v w)`. The classifying stack `BG = [pt/G]`
(`TauCeti.Stack.classifying J G`) is equivalent to the stack of `G`-torsors
`CategoryTheory.Sheaf.torsorPseudofunctor G`. This is the case of the trivial action on the terminal
sheaf of the comparison of quotient stacks with torsors with an equivariant map
(`TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Torsor`), because a torsor has a
unique equivariant map to the terminal sheaf.

## Main declarations

* `TauCeti.Stack.classifying.toTorsor J G`: the comparison of `BG` with `G`-torsors.
* `TauCeti.Stack.classifying.unitCompToTorsorIso J G`: its restriction to the action groupoid, and
  `TauCeti.Stack.classifying.toTorsorObjTrivialIso J G U`: it sends the trivial torsor over `U` to
  the trivial torsor under `G.over U`. On endomorphisms of the trivial torsor it identifies
  `TauCeti.Stack.classifying.endTrivialEquiv` with `CategoryTheory.Sheaf.Torsor.trivialOverEndEquiv`
  (`TauCeti.Stack.classifying.trivialOverEndEquiv_conj_toTorsorObjTrivialIso_map`).
* `TauCeti.Stack.classifying.torsorEquivalence J G`: the equivalence of `BG` with `G`-torsors.

* `TauCeti.Stack.classifying.nonempty_trivial_iso_iff` detects triviality over any object
  by a section of the corresponding torsor over the identity.
* `TauCeti.Stack.classifying.exists_not_iso_trivial_of_mk_ne_one` realizes a torsor of
  nontrivial class by an object over a terminal object whose image is isomorphic to the
  restricted torsor and which is not isomorphic to the point.

## References

* [Stacks Project, Lemma 95.15.4](https://stacks.math.columbia.edu/tag/0CQJ)
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.classifying

open CategoryTheory.Sheaf CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  (G : Sheaf J GrpCat.{max u v w})

/-- The comparison of the classifying stack `BG = [pt/G]` with the stack of `G`-torsors: the
comparison of the quotient stack with torsors with a map to the point, followed by forgetting
the map.

The body is exposed because the statement of `unitCompToTorsorIso_def` type-checks only through it;
use `toTorsor_def` rather than unfolding it. -/
@[expose] def toTorsor : classifying J G ⟶ torsorPseudofunctor G :=
  quotient.toTorsorWithMap J (point G) ≫ torsorWithMapForget (point G)

/-- The comparison `toTorsor` is the comparison of the quotient stack with torsors with a map to the
point, followed by forgetting the map. Its values on the image of the action groupoid are given by
`unitCompToTorsorIso`. -/
lemma toTorsor_def : toTorsor J G =
    quotient.toTorsorWithMap J (point G) ≫ torsorWithMapForget (point G) :=
  (rfl)

/-- The comparison of `BG` with torsors restricts, on the prestack of the action groupoid of the
point, to `MulActionSheaf.toTorsorWithMap` followed by forgetting the map. -/
def unitCompToTorsorIso : quotient.unit J (point G).actionGroupoid ≫ toTorsor J G ≅
    MulActionSheaf.toTorsorWithMap (point G) ≫ torsorWithMapForget (point G) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (quotient.unitCompToTorsorWithMapIso J (point G)) _

/-- The isomorphism `unitCompToTorsorIso` is `quotient.unitCompToTorsorWithMapIso` for the point,
followed by forgetting the map. -/
lemma unitCompToTorsorIso_def : unitCompToTorsorIso J G =
    (α_ _ _ _).symm ≪≫ whiskerRightIso (quotient.unitCompToTorsorWithMapIso J (point G))
      (torsorWithMapForget (point G)) :=
  (rfl)

/-- The comparison of `BG` with torsors sends the trivial torsor `classifying.trivial J G U`, the
image of the point over `U`, to the trivial torsor under `G.over U`. -/
def toTorsorObjTrivialIso (U : C) :
    ((toTorsor J G).app (.mk (op U))).toFunctor.obj (trivial J G U) ≅ Torsor.trivial (G.over U) :=
  (Cat.Hom.toNatIso (StrongTrans.isoApp (unitCompToTorsorIso J G) (.mk (op U)))).app
    (pointObj J G U)

/-- The isomorphism `toTorsorObjTrivialIso` is the component of `unitCompToTorsorIso` at the point
over `U`. -/
lemma toTorsorObjTrivialIso_def (U : C) : toTorsorObjTrivialIso J G U =
    (Cat.Hom.toNatIso (StrongTrans.isoApp (unitCompToTorsorIso J G) (.mk (op U)))).app
      (pointObj J G U) :=
  (rfl)

/-- The isomorphism `toTorsorObjTrivialIso` carries the image under `toTorsor` of the endomorphism
of `classifying.trivial J G U` given by a section `g` of `G` to the endomorphism of the trivial
torsor given by `g`, the right multiplication by `g⁻¹`. -/
@[reassoc]
lemma toTorsor_map_endTrivialEquiv_symm_comp_toTorsorObjTrivialIso_hom (U : C)
    (g : G.obj.obj (op U)) :
    ((toTorsor J G).app (.mk (op U))).toFunctor.map ((endTrivialEquiv J G U).symm g).asHom ≫
        (toTorsorObjTrivialIso J G U).hom =
      (toTorsorObjTrivialIso J G U).hom ≫ ((Torsor.trivialOverEndEquiv G U).symm g).asHom := by
  let e := actionGroupoid.homEquiv (U := op U) (pointObj J G U) (pointObj J G U)
  have h : (toTorsorWithMapFunctor (point G) (.mk (op U))).map (e.symm ⟨g, rfl⟩) =
      TorsorWithMap.trivialHom g rfl :=
    (toTorsorWithMapFunctor_map _ _).trans
      (TorsorWithMap.trivialHom_congr _ _ (congrArg Subtype.val (e.apply_symm_apply ⟨g, rfl⟩)))
  rw [endTrivialEquiv_symm_apply_asHom, ← TorsorWithMap.trivialHom_left (X := point G) g rfl, ← h]
  exact (Cat.Hom.toNatIso
    (StrongTrans.isoApp (unitCompToTorsorIso J G) (.mk (op U)))).hom.naturality (e.symm ⟨g, rfl⟩)

/-- **The comparison of `BG` with torsors on automorphisms of the trivial torsor**: through
`toTorsorObjTrivialIso`, the functor `toTorsor` identifies `classifying.endTrivialEquiv` with
`Torsor.trivialOverEndEquiv`. -/
lemma trivialOverEndEquiv_conj_toTorsorObjTrivialIso_map (U : C) (φ : End (trivial J G U)) :
    Torsor.trivialOverEndEquiv G U ((toTorsorObjTrivialIso J G U).conj
      (((toTorsor J G).app (.mk (op U))).toFunctor.mapEnd _ φ)) = endTrivialEquiv J G U φ := by
  obtain ⟨g, rfl⟩ := (endTrivialEquiv J G U).symm.surjective φ
  refine Eq.trans ((MulEquiv.eq_symm_apply (Torsor.trivialOverEndEquiv G U)).1 ?_)
    ((endTrivialEquiv J G U).apply_symm_apply g).symm
  exact End.homEquiv.injective ((Iso.conj_apply_asHom _ _).trans ((Iso.inv_comp_eq _).2
    (toTorsor_map_endTrivialEquiv_symm_comp_toTorsorObjTrivialIso_hom J G U g)))

/-- The comparison of `BG` with torsors is an equivalence on fibres, for sheaves with values in
`Type (max u v w)`. -/
instance isEquivalence_toTorsor_app (a : LocallyDiscrete Cᵒᵖ) :
    ((toTorsor J G).app a).toFunctor.IsEquivalence :=
  have : ((torsorWithMapForget (point G)).app a).toFunctor.IsEquivalence :=
    inferInstanceAs (TorsorWithMap.toTorsor (point G) a.as.unop).IsEquivalence
  StrongTrans.isEquivalence_comp_app _ _ a

/-- **The classifying stack is the stack of torsors**: for a sheaf of groups `G` with values in
`Type (max u v w)`, the classifying stack `BG = [pt/G]` is equivalent to the stack of `G`-torsors
`CategoryTheory.Sheaf.torsorPseudofunctor G`. This is the site-theoretic analogue of Stacks, Lemma
95.15.4 (0CQJ), which is for group algebraic spaces. -/
def torsorEquivalence : Bicategory.Equivalence (classifying J G) (torsorPseudofunctor G) :=
  (toTorsor J G).equivalenceOfIsEquivalence

/-- The equivalence `torsorEquivalence` is given by `toTorsor`. -/
@[simp]
lemma torsorEquivalence_hom : (torsorEquivalence J G).hom = toTorsor J G :=
  (rfl)

/-- An object over `U` is isomorphic to the point exactly when its torsor has a section
over the identity of `U` in the slice. -/
theorem nonempty_trivial_iso_iff {U : C} (A : (classifying J G).obj (.mk (op U))) :
    Nonempty (trivial J G U ≅ A) ↔
      Nonempty ((((toTorsor J G).app (.mk (op U))).toFunctor.obj A).sheaf.obj.obj
        (op (Over.mk (𝟙 U)))) := by
  let F := ((toTorsor J G).app (.mk (op U))).toFunctor
  constructor
  · rintro ⟨e⟩
    exact ⟨(F.obj A).trivialHomEquivOfIsTerminal Over.mkIdTerminal
      ((toTorsorObjTrivialIso J G U).symm ≪≫ F.mapIso e).hom⟩
  · rintro ⟨s⟩
    obtain ⟨i⟩ := (F.obj A).nonempty_trivial_iso_of_isTerminal_of_section Over.mkIdTerminal s
    exact ⟨F.preimageIso (toTorsorObjTrivialIso J G U ≪≫ i)⟩

/-- A nontrivial torsor gives an object in the global fibre of the classifying stack
outside the isomorphism class of the point. The comparison identifies it with the
restriction of the given torsor to the slice over the terminal object. -/
theorem exists_not_iso_trivial_of_mk_ne_one {T : C} (hT : IsTerminal T)
    (P : Torsor G) (hP : NonabelianH1.mk P ≠ 1) :
    ∃ A : (classifying J G).obj (.mk (op T)),
      Nonempty (((toTorsor J G).app (.mk (op T))).toFunctor.obj A ≅
        P.restrict (J.over T) (Over.forget T)) ∧
      ¬ Nonempty (trivial J G T ≅ A) := by
  let F := ((toTorsor J G).app (.mk (op T))).toFunctor
  let Q := P.restrict (J.over T) (Over.forget T)
  refine ⟨F.objPreimage Q, ⟨F.objObjPreimageIso Q⟩, ?_⟩
  rw [nonempty_trivial_iso_iff]
  rintro ⟨t⟩
  -- Evaluation on the identity in the slice is evaluation of P on T.
  have s := (F.objObjPreimageIso Q).hom.hom.hom.app (op (Over.mk (𝟙 T))) t
  exact hP ((NonabelianH1.mk_eq_one_iff P).mpr
    (P.sheaf.obj.nonempty_sections_of_isInitial (initialOpOfTerminal hT) s))

end TauCeti.Stack.classifying
