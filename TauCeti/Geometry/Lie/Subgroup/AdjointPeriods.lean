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

/-- Let `N` be a closed subgroup. If `x` is tangent to `N` and every `exp(t y)` normalizes
`N`, then `exp(x + y)` agrees with `exp(y)` modulo `N`. -/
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
  {N : Subgroup Rˣ} {v w : R}

/-- Let `N` be a closed subgroup that the exponential line of `v` normalizes.
Conjugation by an element of `N` fixes `v` modulo the Lie algebra of `N`. -/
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

/-- Suppose the exponential lines of `v` and `w` normalize a closed subgroup `N`.
If conjugation by the second line fixes `v` modulo the Lie algebra of `N`, then
the exponential of the sum agrees with the product of the exponentials modulo `N`. -/
theorem expUnit_add_mul_mul_inv_mem (hN : IsClosed (N : Set Rˣ))
    (hv : ∀ t : ℝ, expUnit (t • v) ∈ normalizer (N : Set Rˣ))
    (hw : ∀ t : ℝ, expUnit (t • w) ∈ normalizer (N : Set Rˣ))
    (ht : ∀ t : ℝ, Units.conjLinear ℝ (expUnit (t • w)) v - v ∈ N.linearLieAlgebra) :
    expUnit (v + w) * (expUnit v * expUnit w)⁻¹ ∈ N := by
  apply hN.mem_of_tendsto ((tendsto_expUnit_smul_mul_expUnit_smul_pow v w).mul_const _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsub := smul_mem_linearLieAlgebra (1 / (n : ℝ)) (ht (1 / n))
  rw [smul_sub, ← map_smul] at hsub
  have hcomm := N.expUnit_add_mul_inv_mem_of_normalizer (y := (1 / (n : ℝ)) • v) hN hsub
    (fun t ↦ by rw [smul_smul]; exact hv _)
  rw [sub_add_cancel, expUnit_conjLinear] at hcomm
  have h := N.mul_pow_mul_inv_mem_of_commute_mod (hv (1 / n)) (hw (1 / n))
    (by simpa only [mul_inv_rev, mul_assoc] using hcomm) n
  rwa [expUnit_one_div_smul_pow v hn, expUnit_one_div_smul_pow w hn] at h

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
  have hpair {a b : R} (ha : a ∈ C.linearLieSubalgebra) (hb : b ∈ C.linearLieSubalgebra) :
      expUnit (a + b) * (expUnit a * expUnit b)⁻¹ ∈ N := by
    have ha' := mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.mp ha
    have hb' := mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.mp hb
    exact expUnit_add_mul_mul_inv_mem hN (fun t ↦ hn (ha' t)) (fun t ↦ hn (hb' t))
      (fun t ↦ mem_linearLieSubalgebra_iff.mp (ht _ (hb' t) a ha))
  have h₁ := hpair (C.linearLieSubalgebra.add_mem hu hv) hw
  have h₂ := hpair hu hv
  have hm : expUnit (u + v) * expUnit w ∈ N := by
    have h := N.mul_mem h₂ he
    rwa [← mul_assoc _ (expUnit u * expUnit v), inv_mul_cancel_right] at h
  simpa only [inv_mul_cancel_right] using N.mul_mem h₁ hm

end Subgroup
