/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.NormalizerProduct
public import TauCeti.Algebra.Algebra.Unipotent
import TauCeti.Geometry.Lie.Exponential.Units.Trotter
import TauCeti.Algebra.Group.Subgroup.Normalizer

/-!
# Periods of exponentials modulo a normalized subgroup

If the adjoint action of a subgroup on its tangent space is trivial modulo
a second subgroup, products of exponentials reduce to sums modulo the
second subgroup.
-/

public section

open Filter Topology Set NormedSpace TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

open TauCeti

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {C N : Subgroup Rˣ} {v w : R}

/-- An element of a subgroup normalized by a flow acts trivially on
the generator modulo the subgroup tangent space. -/
theorem conjLinear_sub_mem_of_normalized (N : Subgroup Rˣ) (hN : IsClosed (N : Set Rˣ))
    (hv : ∀ t : ℝ, expUnit (t • v) ∈ Subgroup.normalizer (N : Set Rˣ))
    {a : Rˣ} (ha : a ∈ N) : Units.conjLinear ℝ a v - v ∈ N.linearLieSubalgebra := by
  rw [mem_linearLieSubalgebra_iff hN, mem_linearLieAlgebra_iff]
  intro t
  rw [smul_sub, sub_eq_add_neg]
  apply hN.mem_of_tendsto (tendsto_expUnit_smul_mul_pow _ _)
  refine Eventually.of_forall fun n ↦ N.pow_mem ?_ _
  rw [smul_neg, expUnit_neg, ← map_smul, ← map_smul, Units.conjLinear_apply,
    Units.inv_eq_val_inv, expUnit_units_conj, smul_smul]
  simpa only [mul_assoc] using
    N.mul_mem ha ((Subgroup.mem_normalizer_iff.mp (hv (1 / (n : ℝ) * t)) _).mp (N.inv_mem ha))

variable (C : Subgroup Rˣ) (hC : IsClosed (C : Set Rˣ)) (hN : IsClosed (N : Set Rˣ))
  (hn : C ≤ Subgroup.normalizer (N : Set Rˣ))
  (ht : ∀ a ∈ C, ∀ z ∈ C.linearLieSubalgebra, Units.conjLinear ℝ a z - z ∈ N.linearLieSubalgebra)

include hC hN hn ht

/-- If the adjoint action is trivial modulo the second tangent space, the exponential
of a sum agrees with the product of exponentials modulo the second subgroup. -/
theorem expUnit_add_mul_inv_mul_mem (hv : v ∈ C.linearLieSubalgebra)
    (hw : w ∈ C.linearLieSubalgebra) :
    expUnit (v + w) * (expUnit v * expUnit w)⁻¹ ∈ N := by
  apply hN.mem_of_tendsto ((tendsto_expUnit_smul_mul_pow v w).mul_const _)
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hw' := C.expUnit_smul_mem_of_mem_linearLieSubalgebra hC hw (1 / n)
  have hv' := C.expUnit_smul_mem_of_mem_linearLieSubalgebra hC hv (1 / n)
  have h₂ := C.linearLieSubalgebra.smul_mem (1 / (n : ℝ)) hv
  have h₃ := N.expUnit_add_mul_inv_mem_of_normalizer hN (ht _ hw' _ h₂)
    (fun t ↦ hn (C.expUnit_smul_mem_of_mem_linearLieSubalgebra hC h₂ t))
  rw [sub_add_cancel, Units.conjLinear_apply, Units.inv_eq_val_inv, expUnit_units_conj] at h₃
  have h := N.mul_pow_mul_inv_mem_of_commute_mod (hn hv') (hn hw')
    (by simpa only [mul_inv_rev, mul_assoc] using h₃) n
  rwa [expUnit_one_div_smul_pow v hn', expUnit_one_div_smul_pow w hn'] at h

/-- A product of three exponentials in the normalized subgroup gives a
period of the sum of their generators. -/
theorem expUnit_add_add_mem_of_mul_mul_mem {u : R} (hu : u ∈ C.linearLieSubalgebra)
    (hv : v ∈ C.linearLieSubalgebra) (hw : w ∈ C.linearLieSubalgebra)
    (he : expUnit u * expUnit v * expUnit w ∈ N) :
    expUnit (u + v + w) ∈ N := by
  have h₁ := expUnit_add_mul_inv_mul_mem C hC hN hn ht (C.linearLieSubalgebra.add_mem hu hv) hw
  have h₂ := expUnit_add_mul_inv_mul_mem C hC hN hn ht hu hv
  have hm : expUnit (u + v) * expUnit w ∈ N := by
    have h := N.mul_mem h₂ he
    rwa [← mul_assoc _ (expUnit u * expUnit v), inv_mul_cancel_right] at h
  simpa only [inv_mul_cancel_right] using N.mul_mem h₁ hm

end Subgroup
