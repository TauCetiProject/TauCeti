/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Analysis.CStarAlgebra.GNS.VectorFunctional
import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Extreme points and the commutant of the GNS representation

Let `f` be a positive functional on a unital C⋆-algebra `B` with `f 1 = 1`, and let `y` be an
operator in the commutant of its GNS representation with `0 ≤ y ≤ 1`. The vector functionals of `y`
and `1 - y` are positive with sum `f`, so `f` is a convex combination of their normalizations. If
`f` is an extreme point of a set `K` containing these normalizations, then both are equal to `f`.
An operator in the commutant is determined by its vector functional, so `y` is a scalar
(`PositiveLinearMap.exists_eq_smul_one_of_mem_extremePoints`).

For `K` the state space this gives the irreducibility of the GNS representation of a pure state,
and for `K` the set of KMS states it gives that the GNS von Neumann algebra of an extreme KMS state
is a factor.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.4.
-/

public section

open scoped ComplexOrder

namespace PositiveLinearMap

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Extremality forces commutant operators to be scalars.** Let `f` be a positive functional with
`f 1 = 1` that is an extreme point of a set `K` of functionals, and let `y` be an operator in the
commutant of the GNS representation of `f` with `0 ≤ y ≤ 1`. If the normalized vector functionals
of `y` and `1 - y` lie in `K` whenever they are nonzero, then `y` is a scalar. -/
theorem exists_eq_smul_one_of_mem_extremePoints (f : B →ₚ[ℂ] ℂ) (hf : f 1 = 1)
    {K : Set (WeakDual ℂ B)} {φ : WeakDual ℂ B} (hφ : φ ∈ K.extremePoints ℝ)
    (hφf : ∀ a, φ a = f a) {y : f.GNS →L[ℂ] f.GNS}
    (hy : y ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (hy₀ : y.IsPositive)
    (hy₁ : (1 - y).IsPositive)
    (hK : f.gnsVectorFunctional y ≠ 0 →
      StrongDual.toWeakDual (‖f.gnsVectorFunctional y‖⁻¹ • f.gnsVectorFunctional y) ∈ K)
    (hK' : f.gnsVectorFunctional (1 - y) ≠ 0 → StrongDual.toWeakDual
      (‖f.gnsVectorFunctional (1 - y)‖⁻¹ • f.gnsVectorFunctional (1 - y)) ∈ K) :
    ∃ t : ℝ, y = (t : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) := by
  have hy' : 1 - y ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) :=
    fun x hx ↦ by rw [mul_sub, sub_mul, mul_one, one_mul, hy x hx]
  by_cases h₀ : f.gnsVectorFunctional y = 0
  · exact ⟨0, by rw [f.eq_zero_of_gnsVectorFunctional_eq_zero hy h₀]; simp⟩
  by_cases h₁ : f.gnsVectorFunctional (1 - y) = 0
  · exact ⟨1, by
      rw [← sub_eq_zero.mp (f.eq_zero_of_gnsVectorFunctional_eq_zero hy' h₁)]; simp⟩
  have hsum (a : B) : f.gnsVectorFunctional y a + f.gnsVectorFunctional (1 - y) a = φ a := by
    rw [f.gnsVectorFunctional_sub, _root_.sub_apply, add_sub_cancel, f.gnsVectorFunctional_one, hφf]
  have hnorm {T : f.GNS →L[ℂ] f.GNS}
      (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom)) (hT₀ : T.IsPositive) :
      ((‖f.gnsVectorFunctional T‖ : ℝ) : ℂ) = f.gnsVectorFunctional T 1 := by
    have h := (f.gnsVectorPositiveFunctional hT hT₀).ofReal_opNorm_eq_map_one
    rwa [toContinuousLinearMap_gnsVectorPositiveFunctional,
      gnsVectorPositiveFunctional_apply] at h
  have hadd : ‖f.gnsVectorFunctional y‖ + ‖f.gnsVectorFunctional (1 - y)‖ = 1 := by
    have h := hsum 1
    rw [← hnorm hy hy₀, ← hnorm hy' hy₁, hφf, hf] at h
    exact_mod_cast h
  have hseg : φ ∈ openSegment ℝ
      (StrongDual.toWeakDual (‖f.gnsVectorFunctional y‖⁻¹ • f.gnsVectorFunctional y))
      (StrongDual.toWeakDual
        (‖f.gnsVectorFunctional (1 - y)‖⁻¹ • f.gnsVectorFunctional (1 - y))) := by
    refine ⟨_, _, norm_pos_iff.mpr h₀, norm_pos_iff.mpr h₁, hadd, DFunLike.ext _ _ fun a ↦ ?_⟩
    simp only [_root_.add_apply, _root_.smul_apply, StrongDual.toWeakDual_apply]
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀), smul_inv_smul₀ (norm_ne_zero_iff.mpr h₁), hsum]
  have heq := (mem_extremePoints_iff_left.mp hφ).2 _ (hK h₀) _ (hK' h₁) hseg
  -- so `y` and the scalar `‖f.gnsVectorFunctional y‖` have the same functional
  refine ⟨‖f.gnsVectorFunctional y‖, f.eq_of_gnsVectorFunctional_eq hy
    (fun S _ ↦ by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
    (ContinuousLinearMap.ext fun a ↦ ?_)⟩
  rw [f.gnsVectorFunctional_smul, _root_.smul_apply, f.gnsVectorFunctional_one, ← hφf, ← heq,
    StrongDual.toWeakDual_apply, _root_.smul_apply, Complex.coe_smul,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀)]

end PositiveLinearMap
