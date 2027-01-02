/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward
import TauCeti.Topology.Sober

/-!
# The fundamental class of an integral scheme

An integral scheme `X` whose generic point has dimension `d` has a fundamental class
`[X] ∈ CH_d(X)`. This file defines it and computes its pushforward along a proper dominant morphism
to an integral scheme of the same dimension, and its flat pullback to an integral scheme.
The pullback adapts the integral case of the vector bundle formula in the GromovWitten
contributors’ [BundlePullbackFundamental](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/BundlePullbackFundamental.lean#L91-L121)
(Apache 2.0).

## Main declarations

* `Chow.fundamentalClass`: the class `[X] ∈ CH_d(X)`.
* `Chow.flatPullback_fundamentalClass`: flat pullback preserves the fundamental class.
* `Chow.properPushforward_fundamentalClass`: `f_* [X] = [K(X) : K(Y)] • [Y]`.
* `Chow.properPushforward_fundamentalClass_of_isClosedImmersion`: along a closed immersion `i`, the
  pushforward of `[X]` is the class of the cycle of the image of the generic point.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Theorem 1.4.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {d : ℤ}

open Classical in
/-- The **fundamental class** `[X] ∈ CH_d(X)` of an integral scheme `X` whose generic point has
dimension `d`: the class of the cycle `1 · [X]`. -/
noncomputable def fundamentalClass (hX : genericPoint X ∈ pointsOfDimension X d) : ChowGroup X d :=
  cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1,
    single_mem_cyclesOfDimension hX 1⟩

/-- The fundamental class is the class of the point cycle of the generic point. -/
theorem fundamentalClass_def [DecidableEq X] (hX : genericPoint X ∈ pointsOfDimension X d) :
    fundamentalClass hX = cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1,
      single_mem_cyclesOfDimension hX 1⟩ := by
  rw [fundamentalClass]
  congr!

variable (κ : Type u) [Field κ] {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
  [X.Over (Spec (.of κ))] [Y.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of κ))]

/-- For a flat morphism of integral schemes of pure relative dimension `n`, the pullback
of the fundamental class is the fundamental class of the source. -/
@[simp]
theorem flatPullback_fundamentalClass (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of κ))]
    (n : ℕ) [PureRelativeDimension n f] (hY : genericPoint Y ∈ pointsOfDimension Y d) :
    ChowGroup.flatPullback κ f n (fundamentalClass hY) =
      fundamentalClass (genericPoint_mem_pointsOfDimension_of_flat κ f n hY
        (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton (genericPoint X))) := by
  classical
  have : IsDominant f := f.isMaximallyDominating_iff_isDominant.mp f.isMaximallyDominating_of_flat
  rw [fundamentalClass_def, fundamentalClass_def, ChowGroup.flatPullback_cycleClass]
  refine congrArg cycleClass (Subtype.ext ?_)
  rw [coe_cyclesPullback, f.pullback_single_genericPoint]

/-- **Pushforward of the fundamental class.** For a proper dominant morphism `f : X ⟶ Y` of integral
schemes of the same dimension, `f_* [X] = [K(X) : K(Y)] • [Y]`. -/
theorem properPushforward_fundamentalClass (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    [IsDominant f] (hX : genericPoint X ∈ pointsOfDimension X d)
    (hY : genericPoint Y ∈ pointsOfDimension Y d) :
    ChowGroup.properPushforward κ f (fundamentalClass hX) =
      f.toRationalMap.topologicalDegree • fundamentalClass hY := by
  classical
  rw [fundamentalClass_def, fundamentalClass_def, ChowGroup.properPushforward_cycleClass,
    ← map_nsmul]
  refine congrArg cycleClass (Subtype.ext ?_)
  rw [coe_cyclesMap, f.map_height_single_genericPoint κ, AddSubgroup.coe_nsmul]
  ext y
  simp [Function.locallyFinsuppWithin.single_apply, Pi.single_apply]

omit [IsIntegral Y] in
/-- Along a closed immersion `i : X ⟶ Y`, the pushforward of the fundamental class of `X` is the
class of the cycle `[i(η)]`, for `η` the generic point of `X`. -/
theorem properPushforward_fundamentalClass_of_isClosedImmersion [DecidableEq Y] (i : X ⟶ Y)
    [i.IsOver (Spec (.of κ))] [IsClosedImmersion i] (hX : genericPoint X ∈ pointsOfDimension X d)
    (hi : i (genericPoint X) ∈ pointsOfDimension Y d) :
    ChowGroup.properPushforward κ i (fundamentalClass hX) = cycleClass
      ⟨Function.locallyFinsuppWithin.single (i (genericPoint X)) 1,
        single_mem_cyclesOfDimension hi 1⟩ := by
  classical
  rw [fundamentalClass_def, ChowGroup.properPushforward_cycleClass]
  refine congrArg cycleClass (Subtype.ext ?_)
  rw [coe_cyclesMap, AlgebraicCycle.map_height_single_of_isClosedImmersion]

end TauCeti.AlgebraicGeometry.Chow
