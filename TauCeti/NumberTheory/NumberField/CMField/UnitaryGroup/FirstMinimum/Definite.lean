/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.ShortVectors
import Mathlib.Analysis.Normed.Ring.Int

/-!
# First minima for definite adelic frames

In a frame of constant sign, the absolute value of a vector's self-pairing at each infinite
place is the squared Euclidean length of its local coordinates. Short lattice vectors are
isotropic, so in a definite frame the only lattice vector of length less than one is zero.
At every adelic unitary point, distinct lattice vectors therefore have difference of length
at least one. The truncated first minimum is one, and height factors in growth bounds reduce
to one.

This is the definite first-minimum bound of `New.Space.one_le_firstMinimum` and
`New.Space.firstMinimum_move_eq_one` in `src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℤˣ}
  (V : FramedHermitianSpace E (fun _ : ι ↦ ε))

/-- For a definite frame the squared length is the sum of the absolute values of the
self-pairing at the infinite places. -/
theorem vectorLength_sq_eq_sum_infinitePlace (y : ι → E) :
    V.vectorLength y ^ 2 = ∑ w : InfinitePlace E, w (star y ⬝ᵥ (V.gram *ᵥ y)) := by
  rw [V.vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← w.norm_embedding_eq, V.embedding_dotProduct_gram_mulVec]
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ V.archCoords y (i, w))
  have hpair : (∑ i, star (V.archCoords y (i, w)) * ((ε : ℤ) : ℂ) * V.archCoords y (i, w)) =
      ((ε : ℤ) : ℂ) * ↑(‖x‖ ^ 2) := by
    have hx := x.star_dotProduct_self_eq_norm_sq
    rw [RCLike.ofReal_eq_complex_ofReal] at hx
    rw [← hx, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [x, Pi.star_apply]
    ac_rfl
  have hε : ‖((ε : ℤ) : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast, ← Int.norm_eq_abs, Int.norm_coe_units]
  rw [hpair, norm_mul, hε, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖x‖)]
  exact (EuclideanSpace.norm_sq_eq x).symm

/-- A nonzero lattice vector in a definite adelic frame has length at least one. -/
theorem one_le_vectorLength_of_definite {y : ι → E} (hy : y ∈ V.lattice) (hyn : y ≠ 0) :
    1 ≤ V.vectorLength y := by
  by_contra! hlt
  have hsq := V.vectorLength_sq_eq_sum_infinitePlace y
  rw [V.dotProduct_gram_mulVec_eq_zero_of_vectorLength_lt_one hy hlt,
    Finset.sum_eq_zero (fun w _ ↦ map_zero w)] at hsq
  exact (pow_pos (V.vectorLength_pos hyn) 2).ne' hsq

/-- The truncated first minimum of a definite adelic frame is one. -/
@[simp] theorem firstMinimum_eq_one_of_definite : V.firstMinimum = 1 :=
  V.firstMinimum_eq_one_iff.mpr fun _ ↦ V.one_le_vectorLength_of_definite

/-- At every adelic unitary point the height of a definite frame is one. -/
@[simp] theorem height_eq_one_of_definite (g : adelicUnitaryGroup E (fun _ : ι ↦ ε)) :
    V.height g = 1 := by
  rw [V.height_def, firstMinimum_eq_one_of_definite, inv_one]

end TauCeti.FramedHermitianSpace
