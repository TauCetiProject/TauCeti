/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClassifyingStack
public import TauCeti.AlgebraicGeometry.Stack.Gerbe
public import TauCeti.CategoryTheory.Sites.Descent.IsGerbe.Transport
public import TauCeti.CategoryTheory.Sites.Descent.SigmaOver.Gerbe

/-!
# The classifying stack of a group scheme is a gerbe over the base

Let `G` be a group scheme affine over a scheme `S`. The classifying stack `BG` has a structure
morphism to `S`, which sends a pair of a morphism `a : T ⟶ S` and a torsor under `G_T` to `a`
(`TauCeti.GroupScheme.classifyingStack.toBase`). It makes `BG` a gerbe over `S`
(`TauCeti.GroupScheme.classifyingStack.isGerbeOver_toBase`): over every `T` there is the trivial
torsor, and two torsors are isomorphic fppf-locally. In particular `BG` is a gerbe over an algebraic
space.

## References

* Stacks Project, Morphisms of Stacks, Definition 101.28.1 and Lemma 101.28.6
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom]

/-- The stack of `G_T`-torsors on the big fppf site of `S` is a gerbe. -/
instance isGerbe_torsorPseudofunctor :
    (torsorPseudofunctor G).IsGerbe (Scheme.fppfTopology.over S) :=
  have := Sheaf.isGerbe_torsorPseudofunctor.{0}
    ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G)
  Pseudofunctor.isGerbe_transport _ _

namespace classifyingStack

open TauCeti.AlgebraicGeometry StackInGroupoids

/-- The structure morphism `BG ⟶ S` of the classifying stack of `G`, which sends a pair of a
morphism `a : T ⟶ S` and a `G_T`-torsor to `a`. -/
noncomputable def toBase : (classifyingStack G).Hom (ofScheme S) :=
  Pseudofunctor.sigmaOver.fst.{u, u + 1, u + 1} (torsorPseudofunctor G)

/-- The structure morphism of the classifying stack is the projection of the extension of the stack
of `G_T`-torsors on `Over S` to all schemes. -/
lemma toBase_def :
    toBase G = Pseudofunctor.sigmaOver.fst.{u, u + 1, u + 1} (torsorPseudofunctor G) :=
  (rfl)

/-- **The classifying stack `BG` of a group scheme `G` affine over `S` is a gerbe over `S`.** -/
theorem isGerbeOver_toBase : (toBase G).IsGerbeOver :=
  Pseudofunctor.sigmaOver.isRelativeGerbe_fst.{u, u + 1, u + 1} (torsorPseudofunctor G)

/-- The classifying stack of a group scheme affine over `S` is a gerbe over some algebraic space,
namely over `S`. -/
theorem isGerbeOverSomeSpace : (classifyingStack G).IsGerbeOverSomeSpace :=
  (isGerbeOverSomeSpace_iff _).2 ⟨_, toBase G, Spaces.IsAlgebraicSpace.yoneda_obj S,
    isGerbeOver_toBase G⟩

end classifyingStack

end TauCeti.GroupScheme
