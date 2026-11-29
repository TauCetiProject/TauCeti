/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import Mathlib.Analysis.Normed.Ring.Int

/-!
# First minima for definite adelic frames

In a frame of constant sign, the absolute value of a vector's self-pairing at each infinite
place is the squared Euclidean length of its local coordinates. The self-pairing of a lattice
vector is integral, so the product formula rules out nonzero lattice vectors of length less
than one. The truncated first minimum, including at every translate of the frame, is one.

This is the definite first-minimum bound of `New.Space.one_le_firstMinimum` and
`New.Space.firstMinimum_move_eq_one` in `Lib/Adelic/Reduction/FirstMinimumShortBases.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open IsDedekindDomain Matrix NumberField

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
  have hpair : (∑ i, star (V.archCoords y (i, w)) * ((ε : ℤ) : ℂ) * V.archCoords y (i, w)) =
      ((ε : ℤ) : ℂ) * ↑(∑ i, ‖V.archCoords y (i, w)‖ ^ 2) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (star _), mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hε : ‖((ε : ℤ) : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast, ← Int.norm_eq_abs, Int.norm_coe_units]
  rw [hpair, norm_mul, hε, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- A nonzero lattice vector in a definite adelic frame has length at least one. -/
theorem one_le_vectorLength_of_definite {y : ι → E} (hy : y ∈ V.lattice) (hyn : y ≠ 0) :
    1 ≤ V.vectorLength y := by
  let a := star y ⬝ᵥ (V.gram *ᵥ y)
  have hsum : V.vectorLength y ^ 2 = ∑ w : InfinitePlace E, w a :=
    V.vectorLength_sq_eq_sum_infinitePlace y
  by_contra! hlt
  have hsq : V.vectorLength y ^ 2 < 1 := by
    rwa [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (V.vectorLength_nonneg y)]
  have ha : a = 0 := by
    apply GlobalNumberFields.eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles
    · intro w
      rw [AdeleRing.algebraMap_fst_apply, AbsoluteValue.Completion.norm_coe, WithAbs.ofAbs_toAbs]
      exact (Finset.single_le_sum (fun v _ ↦ apply_nonneg v a) (Finset.mem_univ w)).trans_lt
        (hsum ▸ hsq)
    · exact (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 E) a).mpr
        ⟨⟨a, V.isIntegral_dotProduct_gram_mulVec hy hy⟩, rfl⟩
  rw [ha] at hsum
  exact (pow_pos (V.vectorLength_pos hyn) 2).ne'
    (by simpa only [map_zero, Finset.sum_const_zero] using hsum)

/-- The truncated first minimum of a definite adelic frame is one. -/
@[simp] theorem firstMinimum_eq_one_of_definite : V.firstMinimum = 1 :=
  V.firstMinimum_eq_one_iff.mpr fun _ ↦ V.one_le_vectorLength_of_definite

/-- At every adelic unitary point the height of a definite frame is one. -/
@[simp] theorem height_eq_one_of_definite (g : adelicUnitaryGroup E (fun _ : ι ↦ ε)) :
    V.height g = 1 := by
  rw [V.height_def, firstMinimum_eq_one_of_definite, inv_one]

end TauCeti.FramedHermitianSpace
