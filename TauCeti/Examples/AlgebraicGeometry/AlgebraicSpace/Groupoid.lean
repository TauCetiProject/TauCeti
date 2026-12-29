/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Groupoid.Basic

/-!
# Examples for groupoids in algebraic spaces and their stabilizers

* A groupoid object has no idempotent arrows except the identities. So the one-object category with
  endomorphism monoid `{1, z}`, `z² = z ≠ 1`, does not define one.
* The pair groupoid `X ×_B X ⇉ X` has trivial stabilizer.
* The stabilizer of the action of a group algebraic space on itself by left translation is trivial,
  and so is the stabilizer of an action of the trivial group.
* The stabilizer of a trivial action is all of `G ×_S X`.

## References

* [Stacks Project, Definition 78.11.1](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Definition 78.16.2](https://stacks.math.columbia.edu/tag/0448)
-/

public section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry Groups Spaces

universe u

-- An idempotent arrow of a groupoid object is an identity.
example (G : GroupoidObject.{u} Scheme.{u}) {T : Scheme.{u}} (z : G.R.obj (op T))
    (h : G.t.app (op T) z = G.s.app (op T) z) (hz : G.c z z h = z) :
    z = G.e.app (op T) (G.s.app (op T) z) :=
  G.eq_e_of_c_self rfl h hz

-- In the pair groupoid `X ×_B X ⇉ X`, the only arrows with equal source and target are the
-- identities.
example {B X : SchemePresheaf.{u}} (hB : IsAlgebraicSpace B) (hX : IsAlgebraicSpace X)
    (π : X ⟶ B) :
    IsIso ((Groupoid.discrete hB (𝟙 B)).restrict hX π).stabilizer.hom := by
  refine (GroupoidObject.isIso_stabilizer_hom_iff _).2 ?_
  rintro U ⟨⟨⟨x, y⟩, b⟩, hx, hy⟩ h
  -- the source and the target of the arrow `(x, y, b)` are `x` and `y`
  have h : x = y := (GroupoidObject.restrict_s_app_apply _ _ _).symm.trans
    (h.trans (GroupoidObject.restrict_t_app_apply _ _ _))
  subst h
  exact Subtype.ext (Prod.ext rfl hx)

variable {S : Scheme.{u}}

attribute [local instance] ModObj.regular in
-- Left translation is free, so its stabilizer is trivial.
example (G : GroupSpace S) : IsIso (Groupoid.ofAction G G.obj G.isSpace).stabilizer.hom :=
  (Groupoid.free_iff_stabilizer_trivial G G.obj G.isSpace).1 (TauCeti.ModObj.isFree_regular G.obj)

-- The stabilizer of an action of the trivial group is trivial.
example (X : Over (yoneda.obj S)) [ModObj (GroupSpace.trivial S).obj X]
    (hX : IsAlgebraicSpace X.left) :
    IsIso (Groupoid.ofAction (GroupSpace.trivial S) X hX).stabilizer.hom :=
  (Groupoid.free_iff_stabilizer_trivial _ X hX).1 (TauCeti.ModObj.isFree_unit X)

attribute [local instance] ModObj.trivialAction in
-- The stabilizer of a trivial action consists of all arrows.
example (G : GroupSpace S) (X : Over (yoneda.obj S)) (hX : IsAlgebraicSpace X.left) :
    IsIso (Groupoid.ofAction G X hX).stabilizerι :=
  GroupoidObject.isIso_stabilizerι_ofModObj_iff.2 rfl
