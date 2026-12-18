/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.Descent.Banding
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Automorphisms
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

/-!
# The canonical banding of the stack of torsors under an abelian sheaf

Let `A` be a sheaf of abelian groups on a site `(C, J)`, viewed as a sheaf of groups `G` by
`CategoryTheory.abelianSheafToGrpSheaf`. The stack of torsors `Sheaf.torsorPseudofunctor G` has
over `U` the torsors under the restriction `G.over U` of `G` to the slice site over `U`. This file
equips it with its canonical `A`-banding `Sheaf.torsorPseudofunctorAbelianBanding A`: a section
`a` of `A` over `U` acts on a torsor `P` over `U` by translation by the restrictions of `a`.

Since `A` is commutative, translation by a compatible family of sections of `G.over U` is an
equivariant automorphism of every torsor under `G.over U`, and every automorphism is of this form
(`CategoryTheory.Sheaf.Torsor.translationEquiv`). A compatible family of sections of `G.over U` is
a section of `G` over `U`, because `Over.mk (𝟙 U)` is a terminal object of the slice
(`CategoryTheory.Sheaf.overSectionsMulEquiv`). No local trivialization of the torsor is used.
Pullback of torsors along `V ⟶ U` and conjugation by isomorphisms of torsors commute with these
translations, which are the two laws of a banding.

## Main declarations

* `CategoryTheory.Sheaf.overSectionsMulEquiv`: the compatible sections of `G.over U` are the
  sections of `G` over `U`.
* `CategoryTheory.Sheaf.torsorPseudofunctorAbelianBanding`: the `A`-banding of the stack of
  torsors under `A`, with `torsorPseudofunctorAbelianBanding_mulEquiv_hom_hom_app` computing its
  band automorphisms as translations.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Lemma 31.4
* [The Stacks project, Lemma 78.27.2 (06PD)](https://stacks.math.columbia.edu/tag/06PD)
-/

public noncomputable section

open CategoryTheory Opposite Limits

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section OverSections

variable (G : Sheaf J GrpCat.{w}) (U : C)

/-- The compatible families of sections of the restriction `G.over U` of a sheaf of groups to the
slice site over `U` are the sections of `G` over `U`: a family is determined by its value at the
terminal object `Over.mk (𝟙 U)` of the slice, whose underlying object is `U`. -/
def overSectionsMulEquiv : ((G.over U).obj ⋙ forget GrpCat).sections ≃* G.obj.obj (op U) :=
  GrpCat.sectionsMulEquivOfIsInitial (initialOpOfTerminal Over.mkIdTerminal)

/-- The section of `G` over `U` attached to a compatible family is its value at the terminal
object `Over.mk (𝟙 U)` of the slice. -/
@[simp]
lemma overSectionsMulEquiv_apply (s : ((G.over U).obj ⋙ forget GrpCat).sections) :
    overSectionsMulEquiv G U s = s.val (op (Over.mk (𝟙 U))) :=
  GrpCat.sectionsMulEquivOfIsInitial_apply _ s

/-- The compatible family attached to a section `g` of `G` over `U` takes at `X : Over U` the
restriction of `g` along the structure arrow of `X`. -/
@[simp]
lemma overSectionsMulEquiv_symm_apply_val (g : G.obj.obj (op U)) (X : (Over U)ᵒᵖ) :
    ((overSectionsMulEquiv G U).symm g).val X = G.obj.map X.unop.hom.op g := by
  refine (GrpCat.sectionsMulEquivOfIsInitial_symm_apply_val
    (initialOpOfTerminal (Over.mkIdTerminal (X := U))) (F := (G.over U).obj) g X).trans ?_
  -- The arrow from `X` to the terminal object `Over.mk (𝟙 U)` lies over the structure arrow.
  have h : ((initialOpOfTerminal Over.mkIdTerminal).to X).unop.left = X.unop.hom := by
    simpa using Over.w ((initialOpOfTerminal (Over.mkIdTerminal (X := U))).to X).unop
  exact (over_obj_map_apply G ((initialOpOfTerminal Over.mkIdTerminal).to X) g).trans
    (congrArg (fun φ : X.unop.left ⟶ U ↦ G.obj.map φ.op g) h)

/-- Restricting along `Over.map f` the compatible family attached to a section `g` of `G` over
`U` gives the compatible family attached to the restriction of `g` to `V`. -/
@[simp]
lemma sectionsPrecomp_overSectionsMulEquiv_symm {V : C} (f : V ⟶ U) (g : G.obj.obj (op U)) :
    GrpCat.sectionsPrecomp (Over.map f).op ((overSectionsMulEquiv G U).symm g) =
      (overSectionsMulEquiv G V).symm (G.obj.map f.op g) := by
  ext X
  simp only [GrpCat.sectionsPrecomp_apply, overSectionsMulEquiv_symm_apply_val, Functor.op_obj,
    Over.map_obj_hom, op_comp, Functor.map_comp]
  -- Both sides restrict `g` along `f` and then along the structure arrow of `X`.
  rfl

end OverSections

variable (A : Sheaf J AddCommGrpCat.{w})

/-- The identification of `A(U)` with the automorphisms of a torsor `P` under the restriction of
`A` to the slice site over `U`, by translation by the restrictions of a section. -/
private def bandMulEquiv (U : C) (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U)) :
    Multiplicative (A.obj.obj (op U)) ≃* Aut P :=
  ((abelianSheafToGrpSheafObjEquiv A (op U)).trans
    (overSectionsMulEquiv ((abelianSheafToGrpSheaf J).obj A) U).symm).trans
      (Torsor.translationEquiv P)

private lemma bandMulEquiv_apply (U : C) (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) :
    bandMulEquiv A U P a =
      P.translation
        ((overSectionsMulEquiv _ U).symm (abelianSheafToGrpSheafObjEquiv A (op U) a)) := by
  rw [bandMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, Torsor.translationEquiv_apply]

private lemma mapAut_bandMulEquiv {U V : C} (f : V ⟶ U)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) :
    (Torsor.overMapPullback f).mapAut P (bandMulEquiv A U P a) =
      bandMulEquiv A V ((Torsor.overMapPullback f).obj P) (.ofAdd (A.obj.map f.op a.toAdd)) := by
  rw [bandMulEquiv_apply, bandMulEquiv_apply]
  refine Aut.ext (Iso.ext ?_)
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom, Torsor.translation_asIso_hom,
    Torsor.translation_asIso_hom]
  -- Pulling back a translation along `f` is the translation by the restricted family.
  exact (Torsor.overMapPullback_map_translationHom f P _).trans
    (congrArg (Torsor.translationHom _) (sectionsPrecomp_overSectionsMulEquiv_symm _ U f _))

private lemma autMulEquivOfIso_bandMulEquiv {U : C}
    {P Q : Torsor (((abelianSheafToGrpSheaf J).obj A).over U)} (e : P ≅ Q)
    (a : Multiplicative (A.obj.obj (op U))) :
    Aut.autMulEquivOfIso e (bandMulEquiv A U P a) = bandMulEquiv A U Q a := by
  rw [bandMulEquiv_apply, bandMulEquiv_apply, Torsor.autMulEquivOfIso_translation]

/-- **The canonical banding of the stack of torsors** under a sheaf of abelian groups `A`
(Olsson, Lemma 31.4): over `U`, a section `a` of `A` acts on a torsor `P` under the restriction of
`A` to the slice site over `U` by translation by the restrictions of `a`. This identifies `A(U)`
with `Aut P` (`Torsor.translationEquiv`), without a local trivialization of `P`. -/
def torsorPseudofunctorAbelianBanding :
    (torsorPseudofunctor ((abelianSheafToGrpSheaf J).obj A)).AbelianBanding J A where
  mulEquiv U P := bandMulEquiv A U P
  mapAut_mulEquiv f P a := mapAut_bandMulEquiv A f P a
  autMulEquivOfIso_mulEquiv e a := autMulEquivOfIso_bandMulEquiv A e a

variable {A}

/-- The band automorphism of a section `a` of `A` over `U` is the translation by the compatible
family of the restrictions of `a`. -/
lemma torsorPseudofunctorAbelianBanding_mulEquiv (U : C)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) :
    (torsorPseudofunctorAbelianBanding A).mulEquiv U P a =
      P.translation
        ((overSectionsMulEquiv _ U).symm (abelianSheafToGrpSheafObjEquiv A (op U) a)) :=
  bandMulEquiv_apply A U P a

/-- The arrow underlying the band automorphism of a section `a` of `A` over `U` is the translation
by the compatible family of the restrictions of `a`. -/
@[simp]
lemma torsorPseudofunctorAbelianBanding_mulEquiv_asIso_hom (U : C)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) :
    ((torsorPseudofunctorAbelianBanding A).mulEquiv U P a).asIso.hom =
      P.translationHom
        ((overSectionsMulEquiv _ U).symm (abelianSheafToGrpSheafObjEquiv A (op U) a)) :=
  (congrArg (fun g : Aut P ↦ g.asIso.hom) (torsorPseudofunctorAbelianBanding_mulEquiv U P a)).trans
    (Torsor.translation_asIso_hom _ _)

/-- The band automorphism of a section `a` of `A` over `U` acts on a section `p` of `P` over
`X : Over U` by the restriction of `a` to `X.left`. -/
lemma torsorPseudofunctorAbelianBanding_mulEquiv_hom_hom_app (U : C)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U))
    (a : Multiplicative (A.obj.obj (op U))) (X : (Over U)ᵒᵖ) (p : P.sheaf.obj.obj X) :
    ((torsorPseudofunctorAbelianBanding A).mulEquiv U P a).asIso.hom.hom.hom.app X p =
      HSMul.hSMul (α := (((abelianSheafToGrpSheaf J).obj A).over U).obj.obj X)
        (abelianSheafToGrpSheafObjEquiv A (op X.unop.left)
          (.ofAdd (A.obj.map X.unop.hom.op a.toAdd))) p := by
  rw [torsorPseudofunctorAbelianBanding_mulEquiv_asIso_hom, Torsor.translationHom_hom_app,
    GrpCat.sectionsπMonoidHom_apply, overSectionsMulEquiv_symm_apply_val]
  -- The restriction of `a` written multiplicatively is the multiplicative form of the restriction
  -- (`abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv`), up to the definitional
  -- identification of the sections of `G.over U` over `X` with those of `G` over `X.left`.
  rfl

/-- The band automorphism of the section `0` is the identity of the torsor. -/
lemma torsorPseudofunctorAbelianBanding_mulEquiv_ofAdd_zero_asIso_hom (U : C)
    (P : Torsor (((abelianSheafToGrpSheaf J).obj A).over U)) :
    ((torsorPseudofunctorAbelianBanding A).mulEquiv U P (.ofAdd 0)).asIso.hom = 𝟙 P := by
  simp only [torsorPseudofunctorAbelianBanding_mulEquiv_asIso_hom, ofAdd_zero, map_one,
    Torsor.translationHom_one]
  -- The identities of the fibre of the stack and of the category of torsors agree by definition.
  rfl

/-- On the trivial torsor, the band automorphism of a section `a` of `A` over `U` is the
translation of the sections of `A` by `a`: it adds the restriction of `a` to `X.left` to a section
of `A` over `X.left`, for `X : Over U`. -/
lemma torsorPseudofunctorAbelianBanding_mulEquiv_trivial_hom_hom_app (U : C)
    (a : Multiplicative (A.obj.obj (op U))) (X : (Over U)ᵒᵖ)
    (b : Multiplicative (A.obj.obj (op X.unop.left))) :
    ((torsorPseudofunctorAbelianBanding A).mulEquiv U (Torsor.trivial _) a).asIso.hom.hom.hom.app X
        (abelianSheafToGrpSheafObjEquiv A (op X.unop.left) b) =
      abelianSheafToGrpSheafObjEquiv A (op X.unop.left)
        (.ofAdd (A.obj.map X.unop.hom.op a.toAdd + b.toAdd)) := by
  refine (torsorPseudofunctorAbelianBanding_mulEquiv_hom_hom_app U (Torsor.trivial _) a X
    _).trans ?_
  -- `G` acts on its trivial torsor by multiplication, and `ofAdd x * b` is `ofAdd (x + b.toAdd)`.
  exact (map_mul (abelianSheafToGrpSheafObjEquiv A (op X.unop.left)) _ b).symm

end CategoryTheory.Sheaf
