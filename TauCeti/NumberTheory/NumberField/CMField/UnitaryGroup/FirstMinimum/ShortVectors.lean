/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.NumberTheory.NumberField.House

/-!
# Short lattice vectors in adelic frames

The squared Euclidean length bounds the sum of the absolute values of the Hermitian
self-pairing at the infinite places. A nonzero integral self-pairing must have absolute
value at least one at some place, so every lattice vector of length less than one is isotropic.
-/

public section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The sum of the absolute values of the rational self-pairing at the infinite places is
bounded by the squared Euclidean length, for any signature. -/
theorem sum_infinitePlace_selfPairing_le_vectorLength_sq (y : ι → E) :
    (∑ w : InfinitePlace E, w (star y ⬝ᵥ (V.gram *ᵥ y))) ≤ V.vectorLength y ^ 2 := by
  rw [V.vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [← w.norm_embedding_eq, V.embedding_dotProduct_gram_mulVec]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hs : ‖((s i : ℤ) : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast, ← Int.norm_eq_abs, Int.norm_coe_units]
  simp only [norm_mul, norm_star, hs, mul_one, sq, le_refl]

/-- A lattice vector of length less than one is isotropic, regardless of signature.
This is the short-vector step of `New.Space.exists_short_isotropic` in
[src/Lib/Weil/DualPair/ShortIsotropicVectors.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean).
-/
theorem dotProduct_gram_mulVec_eq_zero_of_vectorLength_lt_one {y : ι → E}
    (hy : y ∈ V.lattice) (hlt : V.vectorLength y < 1) : star y ⬝ᵥ (V.gram *ᵥ y) = 0 := by
  let a : 𝓞 E := ⟨_, V.isIntegral_dotProduct_gram_mulVec hy hy⟩
  by_contra hne
  have ha : a ≠ 0 := fun h ↦ hne (congrArg (fun b : 𝓞 E ↦ (b : E)) h)
  obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm ha
  have hsum : 1 ≤ ∑ w : InfinitePlace E, w (a : E) :=
    hσ.trans (Finset.single_le_sum (fun v _ ↦ apply_nonneg v (a : E))
      (Finset.mem_univ (InfinitePlace.mk σ)))
  exact hlt.not_ge ((one_le_sq_iff₀ (V.vectorLength_nonneg y)).1
    (hsum.trans (V.sum_infinitePlace_selfPairing_le_vectorLength_sq y)))

end TauCeti.FramedHermitianSpace
