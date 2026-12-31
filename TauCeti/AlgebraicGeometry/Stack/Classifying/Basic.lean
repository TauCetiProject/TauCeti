/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Gerbe.Over
public import TauCeti.AlgebraicGeometry.Stack.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying

/-!
# Classifying stacks

For an fppf sheaf of groups `G` on schemes, the classifying stack `BG` is the quotient stack
`[pt/G]` of the trivial action of `G` on the point
(`TauCeti.AlgebraicGeometry.StackInGroupoids.classifying`). It is a gerbe over the terminal stack
`Spec ℤ`. The fibre of `BG` over a scheme `T` contains the trivial torsor
(`TauCeti.Stack.classifying.trivial` for the fppf topology), whose endomorphisms are the sections of
`G` over `T` (`TauCeti.Stack.classifying.endTrivialEquiv`); so this fibre is not thin if `G` has a
nontrivial section over `T`.

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.classifying`: the classifying stack `BG` of an fppf
  sheaf of groups on schemes.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.classifying.isGerbeOver_terminal_lift`: `BG` is a
  gerbe over the terminal stack.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.classifying.not_isThin`: if `G` has a nontrivial
  section over `T`, then the fibre of `BG` over `T` is not thin.

## References

* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

variable (G : Sheaf Scheme.fppfTopology.{u} GrpCat.{u})

/-- The classifying stack `BG` of an fppf sheaf of groups on schemes: the quotient stack of the
trivial action of `G` on the point. -/
@[expose]
noncomputable def classifying : StackInGroupoids.{u} :=
  quotient (Sheaf.MulActionSheaf.point G).actionGroupoid

/-- The pseudofunctor underlying `BG` is the classifying stack of the general construction. -/
@[simp]
lemma classifying_toSchPseudofunctor :
    (classifying G).toSchPseudofunctor = Stack.classifying Scheme.fppfTopology G :=
  rfl

namespace classifying

/-- The classifying stack `BG` is a gerbe over the terminal stack `Spec ℤ`. -/
theorem isGerbeOver_terminal_lift :
    Hom.IsGerbeOver (X := classifying G) (Y := terminal)
      (Stack.terminal.lift.{u + 1, u} (classifying G).toSchPseudofunctor) :=
  Stack.classifying.isRelativeGerbe_terminal_lift Scheme.fppfTopology G

/-- If `G` has a nontrivial section over `T`, then the fibre of `BG` over `T` is not thin. -/
theorem not_isThin (T : Scheme.{u}) [Nontrivial (G.obj.obj (op T))] :
    ¬ Quiver.IsThin ((classifying G).toSchPseudofunctor.obj (.mk (op T))) :=
  Stack.classifying.not_isThin Scheme.fppfTopology G T

end classifying

end TauCeti.AlgebraicGeometry.StackInGroupoids
