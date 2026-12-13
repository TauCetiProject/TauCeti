/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import TauCeti.CategoryTheory.Monoidal.Mod.Orbits

/-!
# Actions of simplicial monoids

Tensoring on the left preserves colimits of simplicial sets. The simplices of a
simplicial action satisfy the action axioms in each degree, and equivariant maps
and orbit projections respect the action.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
open CategoryTheory.Mod

universe u

namespace SSet

/-- Acting on simplicial sets on the left preserves colimits, by cartesian closure. -/
instance preservesColimits_actionLeft (G : SSet.{u}) :
    PreservesColimitsOfSize.{u,u} (actionLeft SSet G) :=
  inferInstanceAs (PreservesColimitsOfSize.{u,u} (tensorLeft G))

variable {G : SSet.{u}} [MonObj G] {Q X : Mod SSet G} {n : SimplexCategoryᵒᵖ}

/-- The unit acts trivially on every simplex. -/
@[simp]
lemma smul_app_one (X : Mod SSet G) (x : X.X.obj n) :
    γ[G,X.X].app n (η[G].app n PUnit.unit, x) = x := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (ModObj.one_smul_self G X.X) n)
  exact he (PUnit.unit, x)

/-- Multiplication acts by successive application of the two factors. -/
@[simp]
lemma smul_app_mul (X : Mod SSet G) (g k : G.obj n) (x : X.X.obj n) :
    γ[G,X.X].app n (μ[G].app n (g, k), x) = γ[G,X.X].app n (g, γ[G,X.X].app n (k, x)) := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (ModObj.mul_smul_self G X.X) n)
  exact he ((g, k), x)

/-- An equivariant map takes translates to translates in each degree. -/
@[simp]
lemma app_smul (q : Q ⟶ X) (g : G.obj n) (x : Q.X.obj n) :
    q.hom.app n (γ[G,Q.X].app n (g, x)) = γ[G,X.X].app n (g, q.hom.app n x) := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app q.isModHom.smul_hom n)
  exact he (g, x)

/-- A simplex and every translate have the same orbit. -/
@[simp]
lemma orbitπ_app_smul (X : Mod SSet G) (g : G.obj n) (x : X.X.obj n) :
    (orbitπ G X).app n (γ[G,X.X].app n (g, x)) = (orbitπ G X).app n x := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (smul_orbitπ G X) n)
  exact he (g, x)

end SSet
