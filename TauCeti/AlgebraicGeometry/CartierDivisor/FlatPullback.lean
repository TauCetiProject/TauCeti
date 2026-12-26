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
import TauCeti.Topology.Sober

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

For integral `X`, the component formula gives `f^* [D] = [f^* D]`
(`Scheme.CartierDivisor.pullback_toAlgebraicCycle`).

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.3 and Proposition 2.5(d).
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {X W : Scheme.{u}} [IsIntegral W]
  (k : Type u) [Field k] [X.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]

/-- **Flat pullback of a Cartier divisor cycle.** Its coefficient at `x` is the sum over the
irreducible components of `X` through `x` of the coefficients of the pulled-back divisors,
weighted by the lengths of the generic local rings. In particular the formula retains the
multiplicities when `X` is nonreduced (Fulton, *Intersection Theory*, Proposition 2.5(d)). -/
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

/-- On an integral source, flat pullback commutes with passing from a Cartier divisor to its
cycle: `f^* [D] = [f^* D]`. The condition `hD` supplies the pullback in the statement; a flat
morphism between integral schemes is dominant, so every divisor admits such a pullback. -/
theorem pullback_toAlgebraicCycle [IsIntegral X] (D : CartierDivisor W) (f : X ⟶ W) [Flat f]
    [f.IsOver (Spec (.of k))] (n : ℕ) [PureRelativeDimension n f]
    (hD : D.IsLocalEquationAt (f (genericPoint X)) 1) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
    AlgebraicCycle.pullback f D.toAlgebraicCycle = (D.pullback f hD).toAlgebraicCycle := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  classical
  have : IsDominant f := isDominant_iff_genericPoint_eq.mpr <|
    (Flat.generalizingMap f).apply_eq_genericPoint_of_mem_genericPoints f.continuous
      (by simp [genericPoints_eq_singleton])
  let η : genericPoints X := ⟨genericPoint X, by simp [genericPoints_eq_singleton]⟩
  let i := (vanishingIdeal ⟨closure {genericPoint X}, isClosed_closure⟩).subschemeι
  have : IsLocallyNoetherian
      (vanishingIdeal ⟨closure {genericPoint X}, isClosed_closure⟩).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian i
  have hclosure : (⟨closure {genericPoint X}, isClosed_closure⟩ : Closeds X) = ⊤ :=
    Closeds.ext (genericPoint_closure X)
  have : IsIso i := by
    dsimp only [i]
    rw [hclosure, Scheme.isIso_subschemeι_iff_eq_bot, vanishingIdeal_top,
      Scheme.nilradical_eq_bot]
  ext x
  rw [pullback_toAlgebraicCycle_apply k D f n x, finsum_eq_single _ η]
  · simp only [η, Module.length_eq_one, ENat.toNat_one, Nat.cast_one, one_mul]
    obtain ⟨y, rfl⟩ := i.surjective x
    obtain ⟨r, hr⟩ := D.exists_isLocalEquationAt (f (i y))
    have hi := isLocalEquationAt_pullback_of_isDominant (f := i ≫ f)
      (isLocalEquationAt_one_of_isDominant _ D) (y := y) hr
    have hf := isLocalEquationAt_pullback_of_isDominant (f := f) hD hr
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, toAlgebraicCycle_apply_eq_ord hi,
      toAlgebraicCycle_apply_eq_ord hf]
    simpa only [Units.coe_map, RingHom.coe_toMonoidHom, Scheme.Hom.functionFieldMap_comp,
      CommRingCat.comp_apply] using
      i.ord_functionFieldMap_of_isIso_stalkMap (f.functionFieldMap r)
  · intro ξ hξη
    exact (hξη (Subtype.ext (by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using ξ.property))).elim

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
