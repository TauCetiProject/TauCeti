/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Analysis.CStarAlgebra.GNS.VectorFunctional
import TauCeti.Analysis.CStarAlgebra.State.Pure

/-!
# Extreme points and the commutant of the GNS representation

Let `τ` be a positive functional of norm one on a possibly nonunital C⋆-algebra, and let `y` be an
operator in the commutant of its GNS representation with `0 ≤ y ≤ 1`. The vector functionals of `y`
and `1 - y` are positive with sum `τ`. If `τ` is an extreme point of a set `K` containing their
normalizations, then the vector functional of `y` is a multiple of `τ`
(`PositiveContinuousLinearMap.eq_nnNorm_smul_of_mem_extremePoints`). An operator in the commutant is
determined by its vector functional, so `y` is a scalar
(`PositiveContinuousLinearMap.exists_eq_smul_one_of_mem_extremePoints`).

For `K` the set of KMS states this gives that the GNS von Neumann algebra of an extreme KMS state is
a factor.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.4.
-/

public section

open scoped ComplexOrder

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Extremality forces commutant operators to be scalars.** Let `τ` be a positive functional of
norm one that is an extreme point of a set `K` of functionals, and let `y` be an operator in the
commutant of the GNS representation of `τ` with `0 ≤ y ≤ 1`. If the normalized vector functionals
of `y` and `1 - y` lie in `K` whenever they are nonzero, then `y` is a scalar. -/
theorem exists_eq_smul_one_of_mem_extremePoints (τ : A →P[ℂ] ℂ) (hτ₁ : ‖(τ : A →L[ℂ] ℂ)‖ = 1)
    {K : Set (WeakDual ℂ A)}
    (hτ : StrongDual.toWeakDual (τ : A →L[ℂ] ℂ) ∈ K.extremePoints ℝ) {y : τ.GNS →L[ℂ] τ.GNS}
    (hy : y ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom)) (hy₀ : y.IsPositive)
    (hy₁ : (1 - y).IsPositive)
    (hK : τ.gnsVectorFunctional y ≠ 0 →
      StrongDual.toWeakDual (‖τ.gnsVectorFunctional y‖⁻¹ • τ.gnsVectorFunctional y) ∈ K)
    (hK' : τ.gnsVectorFunctional (1 - y) ≠ 0 → StrongDual.toWeakDual
      (‖τ.gnsVectorFunctional (1 - y)‖⁻¹ • τ.gnsVectorFunctional (1 - y)) ∈ K) :
    ∃ t : ℝ, y = (t : ℂ) • (1 : τ.GNS →L[ℂ] τ.GNS) := by
  have hy' : 1 - y ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom) := by
    rw [sub_eq_add_neg]
    exact Set.add_mem_centralizer Set.one_mem_centralizer (Set.neg_mem_centralizer hy)
  have hsum : τ.gnsVectorPositiveFunctional hy hy₀ + τ.gnsVectorPositiveFunctional hy' hy₁ = τ :=
    PositiveContinuousLinearMap.ext fun a ↦ by
      rw [_root_.add_apply, gnsVectorPositiveFunctional_apply, gnsVectorPositiveFunctional_apply,
        gnsVectorFunctional_sub, _root_.sub_apply, add_sub_cancel, gnsVectorFunctional_one]
  have h := eq_nnNorm_smul_of_mem_extremePoints hτ₁ hτ hsum
    (by simpa only [toContinuousLinearMap_normalize,
      toContinuousLinearMap_gnsVectorPositiveFunctional] using hK)
    (by simpa only [toContinuousLinearMap_normalize,
      toContinuousLinearMap_gnsVectorPositiveFunctional] using hK')
  -- so `y` and the scalar `‖τ.gnsVectorFunctional y‖` have the same functional
  refine ⟨‖τ.gnsVectorFunctional y‖, τ.eq_of_gnsVectorFunctional_eq hy
    (Set.smul_mem_centralizer _ Set.one_mem_centralizer)
    (ContinuousLinearMap.ext fun a ↦ ?_)⟩
  rw [gnsVectorFunctional_smul, _root_.smul_apply, gnsVectorFunctional_one, smul_eq_mul]
  simpa only [gnsVectorPositiveFunctional_apply, toContinuousLinearMap_gnsVectorPositiveFunctional,
    _root_.smul_apply, NNReal.smul_def, coe_nnNorm, Complex.real_smul] using DFunLike.congr_fun h a

end PositiveContinuousLinearMap
