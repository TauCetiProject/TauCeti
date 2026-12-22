/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Lift.Basic

/-!
# The action on lifts along the projection to an fppf quotient stack

Let a group object `G` of the big fppf site of a scheme `S` act on an `S`-scheme `X`. For an
object `a` of `[X/G]` over an `S`-scheme `T`, the `S`-morphisms `T ⟶ G` act simply transitively
on the lifts of `a` along `X → [X/G]` (`TauCeti.ActionQuotientTorsorExample.bijective_smul_prod`),
compatibly with restriction (`pullback_smul`), and lifts exist fppf locally on `T`
(`exists_covering_nonempty_lift`). These are the fppf instances of the site-level torsor
properties in `TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Lift.Basic`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.ActionQuotientTorsorExample

open ModObj.actionQuotient

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X] {T V : Over S}
  (a : (Over.actionQuotient G X).obj (.mk (op T)))

/-- The `S`-morphisms `T ⟶ G` act simply transitively on the lifts of an object of the fppf
quotient stack `[X/G]` over `T`. -/
theorem bijective_smul_prod :
    Function.Bijective fun p : (T ⟶ G) × Lift (Scheme.fppfTopology.over S) a ↦
      (p.1 • p.2, p.2) :=
  Lift.bijective_smul_prod

/-- Restricting lifts of an object of `[X/G]` along `f : V ⟶ T` is equivariant. -/
theorem pullback_smul (f : V ⟶ T) (g : T ⟶ G) (l : Lift (Scheme.fppfTopology.over S) a) :
    Lift.pullback f (g • l) = (f ≫ g) • Lift.pullback f l :=
  Lift.pullback_smul f g l

/-- Every object of the fppf quotient stack `[X/G]` over `T` lifts to `X` fppf locally on `T`. -/
theorem exists_covering_nonempty_lift :
    ∃ R ∈ Scheme.fppfTopology.over S T, ∀ ⦃V : Over S⦄ (f : V ⟶ T), R f →
      Nonempty (Lift (Scheme.fppfTopology.over S)
        (((Over.actionQuotient G X).map f.op.toLoc).toFunctor.obj a)) :=
  ModObj.actionQuotient.exists_covering_nonempty_lift _ a

end TauCeti.ActionQuotientTorsorExample
