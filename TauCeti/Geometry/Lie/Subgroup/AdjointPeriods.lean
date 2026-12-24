/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Algebra.Algebra.Unipotent
import TauCeti.Geometry.Lie.Exponential.Units.Trotter
import TauCeti.Algebra.Group.NormalizerQuotient.Basic

/-!
# Periods of exponentials modulo a normalized subgroup

If the adjoint action of a subgroup on its tangent space is trivial modulo
the Lie algebra of a second subgroup that it normalizes, products of
exponentials reduce to sums modulo the second subgroup.
-/

public section

open Filter Topology Set NormedSpace TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

open TauCeti

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {x y : A}

/-- If `x` is tangent to `N` and the line `exp(t y)` normalizes `N`, then
`exp(x + y)` agrees with `exp(y)` modulo `N`. -/
theorem expUnit_add_mul_inv_mem_of_normalizer (N : Subgroup Aˣ) (hN : IsClosed (N : Set Aˣ))
    (hx : x ∈ N.linearLieAlgebra)
    (hy : ∀ t : ℝ, TauCeti.expUnit (t • y) ∈ normalizer (N : Set Aˣ)) :
    TauCeti.expUnit (x + y) * (TauCeti.expUnit y)⁻¹ ∈ N := by
  apply hN.mem_of_tendsto ((TauCeti.tendsto_expUnit_smul_mul_expUnit_smul_pow x y).mul_const _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm := N.mul_pow_mul_inv_mem_of_mem_of_mem_normalizer
    (Subgroup.mem_linearLieAlgebra_iff.mp hx (1 / n)) (hy (1 / n)) n
  rwa [TauCeti.expUnit_one_div_smul_pow y hn] at hm

end

section

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {C N : Subgroup Rˣ} {v w : R}

/-- An element of a subgroup normalized by a flow acts trivially on
the generator modulo the subgroup tangent space. -/
theorem conjLinear_sub_mem_linearLieAlgebra_of_mem (N : Subgroup Rˣ) (hN : IsClosed (N : Set Rˣ))
    (hv : ∀ t : ℝ, expUnit (t • v) ∈ Subgroup.normalizer (N : Set Rˣ))
    {a : Rˣ} (ha : a ∈ N) : Units.conjLinear ℝ a v - v ∈ N.linearLieAlgebra := by
  rw [mem_linearLieAlgebra_iff]
  intro t
  rw [smul_sub, sub_eq_add_neg]
  apply hN.mem_of_tendsto (tendsto_expUnit_smul_mul_expUnit_smul_pow _ _)
  refine Eventually.of_forall fun n ↦ N.pow_mem ?_ _
  rw [smul_neg, expUnit_neg, smul_smul, smul_smul, ← map_smul, expUnit_conjLinear]
  simpa only [mul_assoc] using
    N.mul_mem ha ((Subgroup.mem_normalizer_iff.mp (hv (1 / (n : ℝ) * t)) _).mp (N.inv_mem ha))

variable (C : Subgroup Rˣ) (hN : IsClosed (N : Set Rˣ))
  (hn : C ≤ Subgroup.normalizer (N : Set Rˣ))
  (ht : ∀ a ∈ C, ∀ z ∈ C.linearLieAlgebra, Units.conjLinear ℝ a z - z ∈ N.linearLieAlgebra)

include hN hn ht

/-- Suppose `C` normalizes the closed subgroup `N` and acts trivially on its own Lie
algebra modulo that of `N`. For `v` and `w` tangent to `C`, the exponential of their sum
agrees with the product of their exponentials modulo `N`. -/
theorem expUnit_add_mul_mul_inv_mem (hv : v ∈ C.linearLieAlgebra)
    (hw : w ∈ C.linearLieAlgebra) :
    expUnit (v + w) * (expUnit v * expUnit w)⁻¹ ∈ N := by
  apply hN.mem_of_tendsto ((tendsto_expUnit_smul_mul_expUnit_smul_pow v w).mul_const _)
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hw' := Subgroup.mem_linearLieAlgebra_iff.mp hw (1 / n)
  have hv' := Subgroup.mem_linearLieAlgebra_iff.mp hv (1 / n)
  have h₂ := smul_mem_linearLieAlgebra (1 / (n : ℝ)) hv
  have h₃ := N.expUnit_add_mul_inv_mem_of_normalizer hN (ht _ hw' _ h₂)
    (fun t ↦ hn (Subgroup.mem_linearLieAlgebra_iff.mp h₂ t))
  rw [sub_add_cancel, expUnit_conjLinear] at h₃
  have h := N.mul_pow_mul_inv_mem_of_commute_mod (hn hv') (hn hw')
    (by simpa only [mul_inv_rev, mul_assoc] using h₃) n
  rwa [expUnit_one_div_smul_pow v hn', expUnit_one_div_smul_pow w hn'] at h

end

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {C N : Subgroup Rˣ} {v w : R}

variable (C : Subgroup Rˣ) (hN : IsClosed (N : Set Rˣ))
  (hn : C ≤ Subgroup.normalizer (N : Set Rˣ))
  (ht : ∀ a ∈ C, ∀ z ∈ C.linearLieSubalgebra, Units.conjLinear ℝ a z - z ∈ N.linearLieSubalgebra)

include hN hn ht

/-- Suppose `C` normalizes the closed subgroup `N` and acts trivially on its own Lie
algebra modulo that of `N`. If `u`, `v`, `w` are tangent to `C` and
`expUnit u * expUnit v * expUnit w ∈ N`, then `expUnit (u + v + w) ∈ N`. -/
theorem expUnit_add_add_mem_of_mul_mul_mem {u : R} (hu : u ∈ C.linearLieSubalgebra)
    (hv : v ∈ C.linearLieSubalgebra) (hw : w ∈ C.linearLieSubalgebra)
    (he : expUnit u * expUnit v * expUnit w ∈ N) :
    expUnit (u + v + w) ∈ N := by
  have := FiniteDimensional.completeSpace ℝ R
  have ht' : ∀ a ∈ C, ∀ z ∈ C.linearLieAlgebra, Units.conjLinear ℝ a z - z ∈ N.linearLieAlgebra :=
    fun a ha z hz ↦ mem_linearLieSubalgebra_iff.mp
      (ht a ha z (mem_linearLieSubalgebra_iff.mpr hz))
  have h₁ := expUnit_add_mul_mul_inv_mem C hN hn ht'
    (mem_linearLieSubalgebra_iff.mp (C.linearLieSubalgebra.add_mem hu hv))
    (mem_linearLieSubalgebra_iff.mp hw)
  have h₂ := expUnit_add_mul_mul_inv_mem C hN hn ht'
    (mem_linearLieSubalgebra_iff.mp hu) (mem_linearLieSubalgebra_iff.mp hv)
  have hm : expUnit (u + v) * expUnit w ∈ N := by
    have h := N.mul_mem h₂ he
    rwa [← mul_assoc _ (expUnit u * expUnit v), inv_mul_cancel_right] at h
  simpa only [inv_mul_cancel_right] using N.mul_mem h₁ hm

end Subgroup
