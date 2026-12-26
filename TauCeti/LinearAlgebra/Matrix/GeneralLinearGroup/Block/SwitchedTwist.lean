/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid

/-!
# The twisted Levi embedding of the switched Grassmannian convention

Let `M = ∏ᵢ GL (κ i) R` be a block Levi subgroup, with blocks in the order of `ι`, and let `r` be a
unit of `R` (in the application a fixed square root of the residue cardinality). The cocharacter
`2ρ_G - 2ρ_M` of the centre of `M` has on the block `i` the exponent `leviSlope κ i`: the total
size of the later blocks minus the total size of the earlier blocks. For a group `W` with a
continuous degree `deg : W → ℤ`, this file constructs the continuous homomorphism
`(m, w) ↦ (diag (r ^ (deg w * leviSlope κ i) • mᵢ), w)` from `M × W` to `GL (Σ i, κ i) R × W`.

The central twist does not change the determinant, because the exponents, weighted by the block
sizes, sum to zero.

## Main definitions

* `TauCeti.leviSlope`: the exponent of `2ρ_G - 2ρ_M` on a block.
* `TauCeti.switchedLeviEmbedding`: the twisted block-diagonal embedding.

## Main results

* `TauCeti.sum_card_mul_leviSlope`: the weighted exponents sum to zero.
* `TauCeti.det_blockCocharacter_leviSlope`: the central twist has determinant one.
* `TauCeti.det_switchedLeviEmbedding_fst`: the twisted embedding preserves the determinant.

## References

L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
Theorem IX.7.2: the twist `(m, w) ↦ (m (2ρ̂_G - 2ρ̂_M)(√q) ^ (-|w|), w)` of the Weil group.
Here `deg = -|·|`.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (κ : ι → Type*) [∀ i, Fintype (κ i)]

/-- The total size of the blocks after `i` minus the total size of the blocks before `i`. -/
def leviSlope (i : ι) : ℤ :=
  ∑ j, ((if i < j then (Fintype.card (κ j) : ℤ) else 0) -
    if j < i then (Fintype.card (κ j) : ℤ) else 0)

theorem leviSlope_def (i : ι) :
    leviSlope κ i = ∑ j, ((if i < j then (Fintype.card (κ j) : ℤ) else 0) -
      if j < i then (Fintype.card (κ j) : ℤ) else 0) :=
  (rfl)

/-- The exponents `leviSlope κ i`, weighted by the block sizes, sum to zero. -/
theorem sum_card_mul_leviSlope : ∑ i, (Fintype.card (κ i) : ℤ) * leviSlope κ i = 0 := by
  simp only [leviSlope_def, Finset.mul_sum, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  simp only [mul_comm]

variable [∀ i, DecidableEq (κ i)] {R : Type*} [CommRing R]

/-- A block-diagonal matrix commutes with every block-central diagonal matrix. -/
theorem commute_blockDiagonal'GL_blockCocharacter (m : ∀ i, GL (κ i) R) (r : Rˣ) (a : ι → ℤ) :
    Commute (blockDiagonal'GL R κ m) (blockCocharacter Sigma.fst r a) := by
  refine Units.ext ?_
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [Units.val_mul, Units.val_mul, coe_blockDiagonal'GL, coe_blockCocharacter, mul_diagonal,
    diagonal_mul, mul_comm]
  by_cases h : i = j
  · subst h
    rfl
  · simp [blockDiagonal'_apply_ne _ _ _ h]

/-- The central twist by `k * leviSlope κ` has determinant one. -/
@[simp]
theorem det_blockCocharacter_leviSlope (r : Rˣ) (k : ℤ) :
    GeneralLinearGroup.det
      (blockCocharacter (Sigma.fst : (Σ i, κ i) → ι) r fun i ↦ k * leviSlope κ i) = 1 := by
  have hsum : ∑ x : Σ i, κ i, k * leviSlope κ x.1 = 0 := by
    rw [Fintype.sum_sigma, ← mul_zero k, ← sum_card_mul_leviSlope κ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h : ∏ x : Σ i, κ i, r ^ (k * leviSlope κ x.1) = 1 := by
    refine (map_prod (zpowersHom Rˣ r) (fun x : Σ i, κ i ↦ .ofAdd (k * leviSlope κ x.1))
      Finset.univ).symm.trans ?_
    rw [← ofAdd_sum, hsum, ofAdd_zero, map_one]
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, coe_blockCocharacter, det_diagonal]
  simpa only [Units.ext_iff, Units.coe_prod] using h

variable [TopologicalSpace R] [IsTopologicalRing R]
  {W : Type*} [Monoid W] [TopologicalSpace W]

/-- The **twisted Levi embedding** `(m, w) ↦ (diag m * c (deg w), w)`, where `c k` is the
block-central diagonal matrix with entry `r ^ (k * leviSlope κ i)` on the block `i`. -/
def switchedLeviEmbedding (r : Rˣ) (deg : W →ₜ* Multiplicative ℤ) :
    (∀ i, GL (κ i) R) × W →ₜ* GL (Σ i, κ i) R × W where
  toFun x := (blockDiagonal'GL R κ x.1 *
    blockCocharacter Sigma.fst r (fun i ↦ (deg x.2).toAdd * leviSlope κ i), x.2)
  map_one' := by
    refine Prod.ext ?_ rfl
    have h : (fun i ↦ (deg (1 : (∀ i, GL (κ i) R) × W).2).toAdd * leviSlope κ i) = 0 :=
      funext fun i ↦ by simp
    simp only [h, blockCocharacter_zero, mul_one, Prod.fst_one, map_one]
  map_mul' x y := by
    refine Prod.ext ?_ rfl
    have h : (fun i ↦ (deg (x * y).2).toAdd * leviSlope κ i) =
        (fun i ↦ (deg x.2).toAdd * leviSlope κ i) + fun i ↦ (deg y.2).toAdd * leviSlope κ i :=
      funext fun i ↦ by simp [add_mul]
    simp only [h, blockCocharacter_add, Prod.fst_mul, map_mul]
    exact (commute_blockDiagonal'GL_blockCocharacter κ y.1 r _).mul_mul_mul_comm _ _
  continuous_toFun := by
    have hc : Continuous fun x : (∀ i, GL (κ i) R) × W ↦
        blockCocharacter (Sigma.fst : (Σ i, κ i) → ι) r
          fun i ↦ (deg x.2).toAdd * leviSlope κ i :=
      (continuous_of_discreteTopology (f := fun k : Multiplicative ℤ ↦
        blockCocharacter (Sigma.fst : (Σ i, κ i) → ι) r fun i ↦ k.toAdd * leviSlope κ i)).comp
        (deg.continuous_toFun.comp continuous_snd)
    have hb : Continuous (blockDiagonal'GL R κ) := by
      refine Units.continuous_iff.2 ⟨?_, ?_⟩
      · simp only [Function.comp_def, coe_blockDiagonal'GL]
        exact Continuous.matrix_blockDiagonal' (continuous_pi fun i ↦
          Units.continuous_val.comp (continuous_apply i))
      · simp only [coe_blockDiagonal'GL_inv]
        exact Continuous.matrix_blockDiagonal' (continuous_pi fun i ↦
          Units.continuous_coe_inv.comp (continuous_apply i))
    exact ((hb.comp continuous_fst).mul hc).prodMk continuous_snd

variable (r : Rˣ) (deg : W →ₜ* Multiplicative ℤ)

@[simp]
theorem switchedLeviEmbedding_apply (x : (∀ i, GL (κ i) R) × W) :
    switchedLeviEmbedding κ r deg x = (blockDiagonal'GL R κ x.1 *
      blockCocharacter Sigma.fst r (fun i ↦ (deg x.2).toAdd * leviSlope κ i), x.2) :=
  (rfl)

/-- The twisted Levi embedding preserves the determinant of the block-diagonal embedding. -/
theorem det_switchedLeviEmbedding_fst (x : (∀ i, GL (κ i) R) × W) :
    GeneralLinearGroup.det (switchedLeviEmbedding κ r deg x).1 =
      GeneralLinearGroup.det (blockDiagonal'GL R κ x.1) := by
  simp

end TauCeti
