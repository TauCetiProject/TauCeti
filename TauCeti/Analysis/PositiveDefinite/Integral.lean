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

An integral `z ↦ ∫ F x z dμ(x)` of positive definite functions `F x` is positive definite as
soon as it exists at every point: its quadratic forms are integrals of nonnegative quadratic
forms.

## Main results

* `TauCeti.isPositiveDefinite_integral`: mixtures of positive definite functions on an involutive
  additive monoid.
* `TauCeti.isPositiveDefiniteSub_integral`: mixtures of positive definite functions on an additive
  group.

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

/-- **Mixtures of positive definite functions on an involutive monoid.** If every `F x` is
positive definite on an involutive additive monoid and every `x ↦ F x z` is `μ`-integrable, then
the mixture `z ↦ ∫ F x z dμ(x)` is positive definite. -/
theorem isPositiveDefinite_integral {M X : Type*} [AddMonoid M] [StarAddMonoid M]
    [MeasurableSpace X] {μ : Measure X} {F : X → M → ℂ} (hp : ∀ x, IsPositiveDefinite (F x))
    (hi : ∀ z, Integrable (fun x ↦ F x z) μ) :
    IsPositiveDefinite fun z ↦ ∫ x, F x z ∂μ := by
  intro n c v
  -- The Hermitian form of the mixture is the integral of the Hermitian forms of the `F x`.
  have hform : ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * ∫ x, F x (v i + star (v j)) ∂μ =
      ∫ x, ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * F x (v i + star (v j)) ∂μ := by
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hi _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hi _).const_mul _]
    simp_rw [integral_const_mul]
  exact hform ▸ integral_nonneg fun x ↦ hp x n c v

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
