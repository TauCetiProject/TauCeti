/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack

/-!
# The quotient by a trivial monoid

Let `G` be a monoid object acting on `X` whose sections over every object are trivial, for
instance the terminal monoid. Then the arrows of `[X/G]` between the points of two maps
`x, y : T ⟶ X` are the sections `g` of `G` with `g • x = y`; there is at most one, and there is
one exactly when `x = y` (`ModObj.actionQuotient.eq_of_hom_point`). So the projection
`π : X ⟶ [X/G]` has fully faithful components (`ModObj.actionQuotient.fullyFaithfulπApp`).
It is also locally essentially surjective (`ModObj.actionQuotient.isLocallyEssSurj_π`), and its
source, the discrete stack of `X`, is a stack when the topology is subcanonical. Hence `π` is an
equivalence of pseudofunctors: `[X/1] = X` (`ModObj.actionQuotient.equivalenceOfSubsingleton`).
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory Pseudofunctor.StrongTrans
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [MonObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] [hG : ∀ T : C, Subsingleton (T ⟶ G)]

include hG

/-- For a monoid with trivial sections, the points of two maps to `X` are connected by an arrow
of `[X/G]` only if the maps are equal: the arrow is a section `g` with `g • x = y`, and `g = 1`. -/
theorem eq_of_hom_point {T : C} {x y : T ⟶ X} (a : point J (G := G) x ⟶ point J y) : x = y := by
  obtain ⟨g, hg⟩ := homEquiv J x y a
  rw [← hg, Subsingleton.elim g 1, _root_.one_smul]

/-- For a monoid with trivial sections, there is at most one arrow between two points of
`[X/G]`. -/
instance subsingleton_hom_point {T : C} (x y : T ⟶ X) :
    Subsingleton (point J (G := G) x ⟶ point J y) :=
  (homEquiv J x y).subsingleton

/-- For a monoid with trivial sections, the projection `π : X ⟶ [X/G]` has fully faithful
components: the arrows between the points of `x` and `y` are a point when `x = y` and empty
otherwise, as in the discrete category of maps to `X`. -/
def fullyFaithfulπApp (U : C) :
    ((π J (G := G) (X := X)).app (.mk (op U))).toFunctor.FullyFaithful := by
  let e := Pseudofunctor.ofPresheaf.objEquiv.{max (v + 1) u} (P := yoneda.obj X) (op U)
  have hsub (M N : (Pseudofunctor.ofPresheaf.{max (v + 1) u} (yoneda.obj X)).obj (.mk (op U))) :
      Subsingleton (((π J (G := G)).app _).toFunctor.obj M ⟶ ((π J).app _).toFunctor.obj N) := by
    obtain ⟨x, rfl⟩ := e.symm.surjective M
    obtain ⟨y, rfl⟩ := e.symm.surjective N
    exact ((πAppIso J x).homCongr (πAppIso J y)).subsingleton
  have : ((π J (G := G) (X := X)).app (.mk (op U))).toFunctor.Full := ⟨fun {M N} a ↦ by
    obtain ⟨x, rfl⟩ := e.symm.surjective M
    obtain ⟨y, rfl⟩ := e.symm.surjective N
    have hxy : x = y :=
      eq_of_hom_point J ((πAppIso J x).inv ≫ a ≫ (πAppIso J y).hom)
    exact ⟨Pseudofunctor.ofPresheaf.homMk (by simp [hxy]), (hsub _ _).elim _ _⟩⟩
  have : ((π J (G := G) (X := X)).app (.mk (op U))).toFunctor.Faithful :=
    ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
  exact .ofFullyFaithful _

variable [J.Subcanonical]

/-- **The quotient by a trivial monoid is the space itself**, componentwise: for a monoid with
trivial sections and a subcanonical topology, the components of the projection
`π : X ⟶ [X/G]` are equivalences of categories. -/
instance isEquivalence_π_app (U : LocallyDiscrete Cᵒᵖ) :
    ((π J (G := G) (X := X)).app U).toFunctor.IsEquivalence :=
  have : (Pseudofunctor.ofPresheaf.{max (v + 1) u} (yoneda.obj X)).IsStack J :=
    (Pseudofunctor.isStack_ofPresheaf_iff (P := yoneda.obj X) J).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj X))
  isEquivalence_of_isLocallyEssSurj (J := J) (π J) (fullyFaithfulπApp J) U.as.unop

/-- **`[X/1] = X`.** For a monoid with trivial sections and a subcanonical topology, the
projection `π : X ⟶ [X/G]` from the discrete stack of `X` is an equivalence of pseudofunctors. -/
def equivalenceOfSubsingleton :
    Bicategory.Equivalence (Pseudofunctor.ofPresheaf.{max (v + 1) u} (yoneda.obj X))
      (actionQuotient G X J) :=
  (π J (G := G) (X := X)).equivalenceOfIsEquivalence

/-- The forward strong transformation of `equivalenceOfSubsingleton` is the projection `π`. -/
@[simp]
theorem equivalenceOfSubsingleton_hom :
    (equivalenceOfSubsingleton J (G := G) (X := X)).hom = π J := (rfl)

end CategoryTheory.ModObj.actionQuotient
