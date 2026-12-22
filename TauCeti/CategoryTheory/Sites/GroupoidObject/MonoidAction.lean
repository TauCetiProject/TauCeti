/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.MonCat.Basic
public import TauCeti.CategoryTheory.Sites.GroupoidObject

/-!
# Actions of a presheaf of monoids on a groupoid object

Let `M` be a presheaf of monoids and `G = (X, R, s, t, e, c, i)` a groupoid object in presheaves of
sets on a category `C`. An action of `M` on `G` consists of actions of `M` on `X` and on `R` for
which the structure maps of `G` are equivariant: for every section `c` of `M` over `U`, the maps
`x ↦ c • x` and `r ↦ c • r` form an endofunctor of the groupoid of sections of `G` over `U`.

For example, if a monoid object acts on an object `X` and on a group object `E` acting on `X`, and
`c • (e • x) = (c • e) • (c • x)`, then it acts on the action groupoid of `E` on `X`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.MonoidAction M G`: an action of `M` on `G`.
* `TauCeti.CategoryTheory.GroupoidObject.MonoidAction.smulR_e`: it is compatible with identities.
* `TauCeti.CategoryTheory.GroupoidObject.MonoidAction.fiberFunctor`: the endofunctors of the
  groupoids of sections given by the action.
-/

public section

universe t w' w v u

open CategoryTheory Opposite

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C]

/-- An arrow from `x` to `x` which is equal to its square is the identity arrow of `x`. -/
lemma eq_e_of_c_self (G : GroupoidObject.{w} C) {U : Cᵒᵖ} {r : G.R.obj U} {x : G.X.obj U}
    (hs : G.s.app U r = x) (ht : G.t.app U r = x) (h : G.c r r (ht.trans hs.symm) = r) :
    r = G.e.app U x := by
  let φ : (⟨x⟩ : Fiber.{w} G U) ⟶ ⟨x⟩ := ⟨r, hs, ht⟩
  have hφ : φ ≫ φ = φ ≫ 𝟙 _ := (Fiber.hom_ext h).trans (Category.comp_id φ).symm
  exact congrArg Fiber.Hom.arr ((cancel_epi φ).1 hφ)

/-- An action of a presheaf of monoids `M` on a groupoid object `G = (X, R)`: actions of `M` on the
presheaves `X` and `R` which commute with the source, the target and the composition. -/
structure MonoidAction (M : Cᵒᵖ ⥤ MonCat.{t}) (G : GroupoidObject.{w} C) where
  /-- The action on objects. -/
  smulX ⦃U : Cᵒᵖ⦄ (c : M.obj U) (x : G.X.obj U) : G.X.obj U
  /-- The action on arrows. -/
  smulR ⦃U : Cᵒᵖ⦄ (c : M.obj U) (r : G.R.obj U) : G.R.obj U
  /-- The unit acts trivially on objects. -/
  one_smulX ⦃U : Cᵒᵖ⦄ (x : G.X.obj U) : smulX (1 : M.obj U) x = x
  /-- The unit acts trivially on arrows. -/
  one_smulR ⦃U : Cᵒᵖ⦄ (r : G.R.obj U) : smulR (1 : M.obj U) r = r
  /-- The action on objects is compatible with multiplication. -/
  mul_smulX ⦃U : Cᵒᵖ⦄ (a b : M.obj U) (x : G.X.obj U) : smulX (a * b) x = smulX a (smulX b x)
  /-- The action on arrows is compatible with multiplication. -/
  mul_smulR ⦃U : Cᵒᵖ⦄ (a b : M.obj U) (r : G.R.obj U) : smulR (a * b) r = smulR a (smulR b r)
  /-- The action on objects commutes with restriction. -/
  map_smulX ⦃U V : Cᵒᵖ⦄ (φ : U ⟶ V) (c : M.obj U) (x : G.X.obj U) :
    G.X.map φ (smulX c x) = smulX (M.map φ c) (G.X.map φ x)
  /-- The action on arrows commutes with restriction. -/
  map_smulR ⦃U V : Cᵒᵖ⦄ (φ : U ⟶ V) (c : M.obj U) (r : G.R.obj U) :
    G.R.map φ (smulR c r) = smulR (M.map φ c) (G.R.map φ r)
  /-- The source is equivariant. -/
  s_smulR ⦃U : Cᵒᵖ⦄ (c : M.obj U) (r : G.R.obj U) :
    G.s.app U (smulR c r) = smulX c (G.s.app U r)
  /-- The target is equivariant. -/
  t_smulR ⦃U : Cᵒᵖ⦄ (c : M.obj U) (r : G.R.obj U) :
    G.t.app U (smulR c r) = smulX c (G.t.app U r)
  /-- The composition is equivariant. -/
  smulR_c ⦃U : Cᵒᵖ⦄ (c : M.obj U) (r r' : G.R.obj U) (h : G.t.app U r = G.s.app U r') :
    smulR c (G.c r r' h) = G.c (smulR c r) (smulR c r') (by rw [t_smulR, s_smulR, h])

namespace MonoidAction

attribute [simp] one_smulX one_smulR map_smulX map_smulR s_smulR t_smulR

variable {M : Cᵒᵖ ⥤ MonCat.{t}} {G : GroupoidObject.{w} C} (α : MonoidAction M G)

/-- An action on a groupoid object is compatible with identity arrows. -/
@[simp]
lemma smulR_e {U : Cᵒᵖ} (c : M.obj U) (x : G.X.obj U) :
    α.smulR c (G.e.app U x) = G.e.app U (α.smulX c x) :=
  G.eq_e_of_c_self (by simp) (by simp) (by rw [← α.smulR_c _ _ _ (by simp), G.e_c'])

/-- A section `c` of `M` over `U` acts on the groupoid of sections of `G` over `U` by the functor
`x ↦ c • x`, `r ↦ c • r`. -/
@[expose, simps]
def fiberFunctor {U : Cᵒᵖ} (c : M.obj U) : Fiber.{w'} G U ⥤ Fiber.{w'} G U where
  obj x := ⟨α.smulX c x.as⟩
  map φ := ⟨α.smulR c φ.arr, by rw [α.s_smulR, φ.s_arr], by rw [α.t_smulR, φ.t_arr]⟩
  map_id x := Fiber.hom_ext (α.smulR_e c x.as)
  map_comp φ ψ := Fiber.hom_ext (α.smulR_c c φ.arr ψ.arr _)

end MonoidAction

end TauCeti.CategoryTheory.GroupoidObject

end
