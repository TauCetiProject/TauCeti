/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# The ramification ideal sheaf cuts out the ramification locus

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R` whose sheaf of relative differentials
`cokernel (cotangentMap R f)` is of finite type, for instance a morphism locally of finite type.
The ramification ideal sheaf `ramificationIdealSheaf R f`, the zeroth Fitting ideal sheaf of the
relative differentials, cuts out exactly the ramification locus of `f`: at a point `x`, its stalk
is the zeroth Fitting ideal of the finite `𝒪_{X,x}`-module `Ω[𝒪_{X,x}⁄𝒪_{Y,f x}]`, which is the
unit ideal exactly when this module vanishes, that is, exactly when the stalk map at `x` is
formally unramified.

## Main results

* `TauCeti.AlgebraicGeometry.support_ramificationIdealSheaf`: the support of the ramification
  ideal sheaf is the ramification locus.

## References

* The Stacks Project, Section 29.36 (Tag 02G3), *Unramified morphisms*, and Tag 0C3C (Fitting
  ideals of finite-type quasi-coherent modules).
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- **The ramification ideal sheaf cuts out the ramification locus.** For `f : X ⟶ Y` over
`Spec R` with relative differentials of finite type, for instance for `f` locally of finite type,
a point `x` lies in the support of `ramificationIdealSheaf R f` exactly when the stalk map of `f`
at `x` is not formally unramified. -/
@[simp]
theorem support_ramificationIdealSheaf (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [(cokernel (cotangentMap R f)).IsFiniteType] :
    ((ramificationIdealSheaf R f).support : Set X) = f.ramificationLocus := by
  ext x
  let := f.stalkAlgebraOfApplyEq (rfl : f x = f x)
  have := finite_kaehlerDifferential_stalkAlgebraOfApplyEq R f (rfl : f x = f x)
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top,
    stalkIdeal_ramificationIdealSheaf R f rfl, Ne, fittingIdeal_zero_eq_top_iff,
    Scheme.Hom.mem_ramificationLocus_iff, ← f.algebraMap_stalkAlgebraOfApplyEq_rfl x,
    RingHom.formallyUnramified_algebraMap, Algebra.formallyUnramified_iff]

end TauCeti.AlgebraicGeometry
