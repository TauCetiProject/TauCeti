/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.FlatPullback
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.FlatPullback

/-!
# Flat pullback of intersections with a function

Let `f : Y ⟶ X` be a flat morphism of pure relative dimension between schemes locally of finite
type over a field, and let `g` be a global function on `X`. Then intersecting with `g` commutes
with flat pullback of cycles:

`f^* (g · α) = f^* g · f^* α`

as cycles, for every cycle `α` on `X` (`Chow.pullback_principalIntersection`). This is the cycle
level form of Fulton, *Intersection Theory*, Proposition 2.3 (d), for principal divisors.

The intersection `g · α` is the intersection of `α` with the family of the divisors of the
restrictions of `g` to the closures of the points of `X`
(`Chow.principalIntersection_eq_cartierIntersection`), and the restrictions of `f^* g` are the
pullbacks of those of `g` (`Chow.restrictDivisor_appTop`). So the identity follows from the flat
pullback of intersections with families of Cartier divisors (`Chow.pullback_cartierIntersection`).

## Main results

* `Chow.pullback_principalIntersection`: `f^* (g · α) = f^* g · f^* α` for `f` flat of pure
  relative dimension over a field.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 2.3 (d) and §1.7.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section General

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- **Flat pullback of an intersection with a function** (Fulton, *Intersection Theory*,
Proposition 2.3 (d), for principal divisors). For `f : Y ⟶ X` flat of pure relative dimension `n`
between schemes locally of finite type over a field `k`, a global function `g` on `X` and a cycle
`α` on `X`, `f^* (g · α) = f^* g · f^* α` as cycles. -/
theorem pullback_principalIntersection (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (n : ℕ)
    [PureRelativeDimension n f] (g : Γ(X, ⊤)) (α : AlgebraicCycle X ℤ) :
    AlgebraicCycle.pullback f (principalIntersection g α) =
      principalIntersection (f.appTop g) (AlgebraicCycle.pullback f α) := by
  rw [principalIntersection_eq_cartierIntersection, principalIntersection_eq_cartierIntersection,
    restrictDivisor_appTop, pullback_cartierIntersection k _ f n]

end General

end TauCeti.AlgebraicGeometry.Chow
