/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.AlgebraicCycle
public import TauCeti.AlgebraicGeometry.CartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.FlatPullback
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
# Flat pullback of the cycle of a Cartier divisor

Let `f : X ⟶ W` be flat of pure relative dimension between schemes locally of finite type over a
field, with `W` integral. The flat pullback of the cycle of a Cartier divisor `D` on `W` is the
sum of the cycles of its pullbacks to the reduced irreducible components of `X`, counted with
the lengths of the generic local rings of `X`. Neither reducedness nor irreducibility of `X`
is assumed.

This is the cycle calculation needed to compare flat pullback with intersection by a line
bundle: the divisor on an integral support pulls back to these divisors on the components of
its inverse image. Local equations reduce the calculation to flat pullback of principal cycles.

For locally Noetherian integral schemes, without a base field or relative-dimension assumption,
flat pullback gives `f^* [D] = [f^* D]`
(`Scheme.CartierDivisor.pullback_toAlgebraicCycle`).

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 2.3(d) and its proof.
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {X W : Scheme.{u}} [IsIntegral W]

section OverField

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]

/-- **Flat pullback of a Cartier divisor cycle.** Its coefficient at `x` is the sum over the
irreducible components of `X` through `x` of the coefficients of the pulled-back divisors,
weighted by the lengths of the generic local rings. In particular the formula retains the
multiplicities when `X` is nonreduced (Fulton, *Intersection Theory*, Proposition 2.3(d)
and its proof). -/
theorem pullback_toAlgebraicCycle_apply (D : CartierDivisor W) (f : X ⟶ W) [Flat f]
    [f.IsOver (Spec (.of k))] (n : ℕ) [PureRelativeDimension n f] (x : X) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
    AlgebraicCycle.pullback f D.toAlgebraicCycle x =
      ∑ᶠ ξ : genericPoints X,
        haveI := f.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp
          (Flat.generalizingMap f) ξ.property
        haveI : IsLocallyNoetherian
            (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme :=
          LocallyOfFiniteType.isLocallyNoetherian
            (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
        ((Module.length (X.presheaf.stalk ξ.val) (X.presheaf.stalk ξ.val)).toNat : ℤ) *
          AlgebraicCycle.map (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
            height height (D.pullback
              ((vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι ≫ f)
              (isLocalEquationAt_one_of_isDominant _ D)).toAlgebraicCycle x := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  obtain ⟨r, hr⟩ := D.exists_isLocalEquationAt (f x)
  rw [AlgebraicCycle.pullback_apply, D.toAlgebraicCycle_apply_eq_ord hr]
  have h := f.pullback_div_apply k n r x
  rw [AlgebraicCycle.pullback_apply, AlgebraicCycle.div_apply] at h
  refine h.trans (finsum_congr fun ξ ↦ ?_)
  have := f.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp
    (Flat.generalizingMap f) ξ.property
  have : IsLocallyNoetherian
      (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian
      (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
  by_cases hx : x ∈ Set.range (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι
  · obtain ⟨y, rfl⟩ := hx
    have heq := isLocalEquationAt_pullback_of_isDominant
      (f := (vanishingIdeal ⟨closure {ξ.val}, isClosed_closure⟩).subschemeι ≫ f)
      (isLocalEquationAt_one_of_isDominant _ D) (y := y) hr
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
      AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
      toAlgebraicCycle_apply_eq_ord heq]
  · rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx,
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx]

end OverField

/-- On an integral source, flat pullback commutes with passing from a Cartier divisor to its
cycle: `f^* [D] = [f^* D]`. The condition `hD` supplies the pullback in the statement; a flat
morphism between integral schemes is dominant, so every divisor admits such a pullback. -/
theorem pullback_toAlgebraicCycle [IsIntegral X] [IsLocallyNoetherian X]
    [IsLocallyNoetherian W] (D : CartierDivisor W) (f : X ⟶ W) [Flat f]
    (hD : D.IsLocalEquationAt (f (genericPoint X)) 1) :
    AlgebraicCycle.pullback f D.toAlgebraicCycle = (D.pullback f hD).toAlgebraicCycle := by
  have : IsDominant f := f.isMaximallyDominating_iff_isDominant.mp f.isMaximallyDominating_of_flat
  ext x
  obtain ⟨r, hr⟩ := D.exists_isLocalEquationAt (f x)
  have hf := isLocalEquationAt_pullback_of_isDominant (f := f) hD hr
  have h := congrArg (fun α ↦ α x) (f.pullback_div r)
  rw [AlgebraicCycle.pullback_apply, AlgebraicCycle.div_apply, AlgebraicCycle.div_apply] at h
  rw [AlgebraicCycle.pullback_apply, D.toAlgebraicCycle_apply_eq_ord hr,
    toAlgebraicCycle_apply_eq_ord hf]
  exact h

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
