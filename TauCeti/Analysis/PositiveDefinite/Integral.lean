/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Mixtures of positive definite functions

An integral `z ↦ ∫ F x z dμ(x)` of positive definite functions `F x` on an additive group is
positive definite as soon as it exists at every point: its quadratic forms are integrals of
nonnegative quadratic forms.

## Main results

* `TauCeti.isPositiveDefiniteSub_integral`: mixtures of positive definite functions.

The result follows `MSSS/RandomFields/SpaceTime.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).

## References

* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Proposition 1.1(5b).
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexOrder

namespace TauCeti

/-- **Mixtures** of positive definite functions: if every `F x` is positive definite and
`x ↦ F x z` is `μ`-integrable for every `z`, then `z ↦ ∫ F x z dμ(x)` is positive definite. -/
theorem isPositiveDefiniteSub_integral {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} {F : X → G → ℂ} (hp : ∀ x, IsPositiveDefiniteSub (F x))
    (hi : ∀ z, Integrable (fun x ↦ F x z) μ) :
    IsPositiveDefiniteSub fun z ↦ ∫ x, F x z ∂μ := by
  apply IsPositiveDefiniteSub.of_posSemidef
  refine Matrix.posSemidef_iff_forall_posSemidef_submatrix.mpr fun n v ↦ ?_
  exact posSemidef_integral (ae_of_all _ fun x ↦ (hp x).posSemidef.submatrix v)
    (fun i j ↦ hi (v i - v j))

end TauCeti
