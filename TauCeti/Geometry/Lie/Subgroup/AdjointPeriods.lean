/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Orbit
import TauCeti.Geometry.Lie.Subgroup.Radical.Product

/-!
# Periods of exponentials modulo a normalized subgroup

If the adjoint action of a subgroup on its tangent space is trivial modulo
a second subgroup, products of exponentials reduce to sums modulo the
second subgroup. A period of the sum that is close to the second tangent
space must belong to it.
-/

public section

open Filter Topology Set NormedSpace TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

section Group

variable {G : Type*} [Group G] {N : Subgroup G} {a b c d : G}

private theorem mul_rel (hn : a ∈ Subgroup.normalizer (N : Set G)) (ha : a * b⁻¹ ∈ N)
    (hc : c * d⁻¹ ∈ N) : a * c * (b * d)⁻¹ ∈ N := by
  have h := N.mul_mem ((Subgroup.mem_normalizer_iff.mp hn _).mp hc) ha
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h

private theorem trans_rel (ha : a * b⁻¹ ∈ N) (hb : b * c⁻¹ ∈ N) : a * c⁻¹ ∈ N := by
  simpa only [mul_assoc, inv_mul_cancel_left] using N.mul_mem ha hb

private theorem pow_rel (ha : a ∈ Subgroup.normalizer (N : Set G))
    (hb : b ∈ Subgroup.normalizer (N : Set G))
    (hc : ∀ n : ℕ, b ^ n * a * (a * b ^ n)⁻¹ ∈ N) (n : ℕ) :
    (a * b) ^ n * (a ^ n * b ^ n)⁻¹ ∈ N := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := (Subgroup.normalizer (N : Set G)).pow_mem
      ((Subgroup.normalizer (N : Set G)).mul_mem ha hb) n
    have hy := (Subgroup.normalizer (N : Set G)).pow_mem ha n
    rw [pow_succ, pow_succ, pow_succ]
    refine trans_rel (mul_rel hx ih (show a * b * (a * b)⁻¹ ∈ N by simp)) ?_
    simpa only [mul_assoc] using mul_rel hy (show a ^ n * (a ^ n)⁻¹ ∈ N by simp)
      (mul_rel ((Subgroup.normalizer (N : Set G)).mul_mem
        ((Subgroup.normalizer (N : Set G)).pow_mem hb n) ha) (hc n)
        (show b * b⁻¹ ∈ N by simp))

end Group

open Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {C N : Subgroup Rˣ} {v w : R}

private theorem tendsto_products (v w : R) :
    Tendsto (fun n : ℕ ↦ (expUnit ((1 / (n : ℝ)) • v) *
      expUnit ((1 / (n : ℝ)) • w)) ^ n) atTop (𝓝 (expUnit (v + w))) := by
  have := FiniteDimensional.completeSpace ℝ R
  have h := tendsto_lieExp_smul_mul_lieExp_smul_pow (I := 𝓘(ℝ, R)) (G := Rˣ)
    (unitsLieAlgebraEquiv.symm v) (unitsLieAlgebraEquiv.symm w) 1
  simpa only [lieExp_eq_expUnit, map_add, map_smul, LinearEquiv.apply_symm_apply, one_smul] using h

private theorem exp_mem (hC : IsClosed (C : Set Rˣ)) (hv : v ∈ C.linearLieSubalgebra)
    (t : ℝ) : expUnit (t • v) ∈ C :=
  mem_linearLieAlgebra_iff.mp ((mem_linearLieSubalgebra_iff hC).mp hv) t

/-- An element of a subgroup normalized by a flow acts trivially on
the generator modulo the subgroup tangent space. -/
theorem conjLinear_sub_mem_of_normalized (hN : IsClosed (N : Set Rˣ))
    (hv : ∀ t : ℝ, expUnit (t • v) ∈ Subgroup.normalizer (N : Set Rˣ))
    {a : Rˣ} (ha : a ∈ N) : Units.conjLinear ℝ a v - v ∈ N.linearLieSubalgebra := by
  rw [mem_linearLieSubalgebra_iff hN, mem_linearLieAlgebra_iff]
  intro t
  rw [smul_sub, sub_eq_add_neg]
  apply hN.mem_of_tendsto (tendsto_products _ _)
  refine Eventually.of_forall fun n ↦ N.pow_mem ?_ _
  rw [smul_neg, expUnit_neg, ← map_smul, ← map_smul, Units.conjLinear_apply,
    Units.inv_eq_val_inv, expUnit_units_conj, smul_smul]
  simpa only [mul_assoc] using
    N.mul_mem ha ((Subgroup.mem_normalizer_iff.mp (hv (1 / (n : ℝ) * t)) _).mp (N.inv_mem ha))

private theorem exp_div_pow (x : R) {n : ℕ} (hn : 0 < n) :
    expUnit ((1 / (n : ℝ)) • x) ^ n = expUnit x := by
  rw [← expUnitHom_apply, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), expUnitHom_apply, one_smul]

variable (hC : IsClosed (C : Set Rˣ)) (hN : IsClosed (N : Set Rˣ))
  (hn : C ≤ Subgroup.normalizer (N : Set Rˣ))
  (ht : ∀ a ∈ C, ∀ z ∈ C.linearLieSubalgebra, Units.conjLinear ℝ a z - z ∈ N.linearLieSubalgebra)

include hC hN hn ht

private theorem exp_add_rel (hv : v ∈ C.linearLieSubalgebra) (hw : w ∈ C.linearLieSubalgebra) :
    expUnit (v + w) * (expUnit v * expUnit w)⁻¹ ∈ N := by
  apply hN.mem_of_tendsto ((tendsto_products v w).mul_const _)
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have he : ∀ m : ℕ, expUnit ((1 / (n : ℝ)) • w) ^ m * expUnit ((1 / (n : ℝ)) • v) *
      (expUnit ((1 / (n : ℝ)) • v) * expUnit ((1 / (n : ℝ)) • w) ^ m)⁻¹ ∈ N := by
    intro m
    let a := expUnit ((1 / (n : ℝ)) • w) ^ m
    have h₁ := C.pow_mem (exp_mem hC hw (1 / n)) m
    have h₂ := C.linearLieSubalgebra.smul_mem (1 / (n : ℝ)) hv
    have h₃ := expUnit_add_mul_inv_mem_of_normalizer hN hC hn (ht a h₁ _ h₂) h₂
    rw [sub_add_cancel, Units.conjLinear_apply, Units.inv_eq_val_inv, expUnit_units_conj] at h₃
    simpa only [mul_inv_rev, mul_assoc] using h₃
  have h := pow_rel (hn (exp_mem hC hv (1 / n))) (hn (exp_mem hC hw (1 / n))) he n
  rwa [exp_div_pow v hn', exp_div_pow w hn'] at h

/-- A product of three exponentials in the normalized subgroup gives a
period of the sum of their generators. -/
theorem exp_sum_mem_of_prod_mem {u : R} (hu : u ∈ C.linearLieSubalgebra)
    (hv : v ∈ C.linearLieSubalgebra) (hw : w ∈ C.linearLieSubalgebra)
    (he : expUnit u * expUnit v * expUnit w ∈ N) :
    expUnit (u + v + w) ∈ N := by
  have h₁ := exp_add_rel hC hN hn ht (C.linearLieSubalgebra.add_mem hu hv) hw
  have h₂ := exp_add_rel hC hN hn ht hu hv
  have h₃ : expUnit (u + v) ∈ C := by
    simpa using exp_mem hC (C.linearLieSubalgebra.add_mem hu hv) 1
  have h₄ := trans_rel h₁ (mul_rel (hn h₃) h₂ (show expUnit w * (expUnit w)⁻¹ ∈ N by simp))
  simpa only [inv_mul_cancel_right] using N.mul_mem h₄ he

end TauCeti
