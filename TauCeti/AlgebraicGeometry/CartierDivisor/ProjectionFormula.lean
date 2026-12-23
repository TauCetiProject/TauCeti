/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.AlgebraicCycle
public import TauCeti.AlgebraicGeometry.CartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.GenericFiber

/-!
# The projection formula for Cartier divisors

Let `f : Y ⟶ X` be a proper dominant morphism of integral schemes, with `X` locally of finite type
over a field, and `D` a Cartier divisor on `X`. The pushforward of the cycle of `f^* D` is
`f_* [f^* D] = deg(f) • [D]`, where `deg(f) = [K(Y) : K(X)]`, or zero if this extension is infinite
(`Scheme.CartierDivisor.map_height_toAlgebraicCycle_pullback`).

Near a point `x` of `X`, `D` is the principal divisor of a local equation `g`, and `f^* D` is that
of `f^* g` near the fibre over `x`. So the coefficients at `x` are those of `f_* div(f^* g)` and
`deg(f) • div g`, which agree by
`AlgebraicGeometry.Scheme.Hom.map_height_div_functionFieldMap_of_isProper`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 2.3(c).
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable (κ : Type u) [Field κ] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- **The projection formula for a Cartier divisor**: `f_* [f^* D] = deg(f) • [D]` for a proper
dominant morphism `f` of integral schemes over a field. The degree of `f` is zero if its generic
fibre has positive dimension. -/
theorem map_height_toAlgebraicCycle_pullback (f : Y ⟶ X) [IsProper f] [IsDominant f]
    (D : CartierDivisor X) (hD : D.IsLocalEquationAt (f (genericPoint Y)) 1) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ X ↘ Spec (.of κ))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of κ))
    AlgebraicCycle.map f height height (D.pullback f hD).toAlgebraicCycle =
      f.toRationalMap.topologicalDegree • D.toAlgebraicCycle := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ X ↘ Spec (.of κ))
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of κ))
  ext x
  obtain ⟨g, hg⟩ := D.exists_isLocalEquationAt x
  have h := congrArg (fun c : AlgebraicCycle X ℤ ↦ c x)
    (f.map_height_div_functionFieldMap_of_isProper κ g)
  let _ : Y.Over (Spec (.of κ)) := ⟨f ≫ X ↘ Spec (.of κ)⟩
  have : f.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (Y ↘ Spec (.of κ)) :=
    inferInstanceAs (LocallyOfFiniteType (f ≫ X ↘ Spec (.of κ)))
  simp only [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, AlgebraicCycle.div_apply,
    AlgebraicCycle.map_height_apply κ] at h ⊢
  rw [toAlgebraicCycle_apply_eq_ord hg, ← h]
  refine finsum_mem_congr rfl fun y (hy : f y = x) ↦ ?_
  subst hy
  rw [toAlgebraicCycle_apply_eq_ord (isLocalEquationAt_pullback_of_isDominant hD hg)]

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
