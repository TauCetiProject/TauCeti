/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Control.Stabilizability
import TauCeti.Analysis.Complex.PiBall
import TauCeti.LinearAlgebra.Matrix.Control.DiscreteTime
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.Topology.Instances.Matrix

/-!
# Schur detectability through unobservable motions

In a real discrete-time system `x(k+1) = A x(k)` with output `C x(k)`, two initial states
give identical outputs exactly when their difference lies in the unobservable subspace.
`Matrix.isSchurDetectable_iff_tendsto` characterizes Schur detectability by decay of every
motion starting in that subspace. Thus in a detectable system, trajectories with identical
outputs approach each other even when neither trajectory tends to zero.

Replacing the output matrix `C` by the quadratic cost weight `Cᵀ * C` preserves
Schur detectability (`Matrix.isSchurDetectable_transpose_mul_self`), since the two matrices
have the same kernel.

## References

* B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, §4.4, Problem 4.1, p. 84
  (the free-motion criterion).
-/

public section

namespace Matrix

open Filter Topology

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- A real pair `(A, C)` is Schur detectable exactly when every free motion whose output
vanishes at all times tends to zero. -/
theorem isSchurDetectable_iff_tendsto (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsSchurDetectable A C ↔
      ∀ x₀ : n → ℝ, (∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x₀) = 0) →
        Tendsto (fun k : ℕ ↦ A ^ k *ᵥ x₀) atTop (𝓝 0) := by
  constructor
  · intro h x₀ hx
    obtain ⟨L, hL⟩ := (isSchurDetectable_iff_exists_isSchurStable_add_mul A C).mp h
    have hlim := hL.isTopologicallyNilpotent
    rw [IsTopologicallyNilpotent, tendsto_iff_forall_tendsto_mulVec] at hlim
    specialize hlim x₀
    rw [zero_mulVec] at hlim
    -- The zero input realizes feedback by C along the given free motion.
    refine hlim.congr fun k ↦ ?_
    rw [← TauCeti.ltvState_eq_pow_mulVec_of_feedback (u := 0)] <;>
      simp [TauCeti.ltvState_const, discreteState_eq, hx]
  · intro h
    rw [isSchurDetectable_iff_rank]
    intro μ hμ
    rw [← (rank_le_card_width _).not_lt_iff_eq, rank_fromRows_smul_one_sub_lt_card_iff]
    rintro ⟨v, hv, hA, hC⟩
    have hout (k : ℕ) : (C * A ^ k).map Complex.ofReal *ᵥ v = 0 := by
      rw [← Complex.coe_algebraMap, Matrix.map_mul, Matrix.map_pow]
      exact mem_unobservableSubspace.mp (mem_unobservableSubspace_of_mulVec_eq_smul hA hC) k
    have hlim : Tendsto (fun k : ℕ ↦ (A ^ k).map Complex.ofReal *ᵥ v) atTop (𝓝 0) := by
      apply Tendsto.pi_nhds_of_re_im
      · simpa only [mulVec_re, Pi.zero_def, Complex.zero_re] using h (fun j ↦ (v j).re) fun k ↦ by
          rw [mulVec_mulVec, mulVec_re, hout]
          simp [Pi.zero_def]
      · simpa only [mulVec_im, Pi.zero_def, Complex.zero_im] using h (fun j ↦ (v j).im) fun k ↦ by
          rw [mulVec_mulVec, mulVec_im, hout]
          simp [Pi.zero_def]
    apply hμ.not_gt
    rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one,
      (isClosedEmbedding_smul_left (𝕜 := ℂ) hv).tendsto_nhds_iff]
    simpa only [Function.comp_def, zero_smul, ← Complex.coe_algebraMap, Matrix.map_pow,
      pow_mulVec_eq_pow_smul hA] using hlim

-- Match before transposition distributes over a product such as a second Gram matrix.
/-- A real pair is Schur detectable with output matrix `C` exactly when it is Schur
detectable with output matrix `Cᵀ * C`. -/
@[simp↓] theorem isSchurDetectable_transpose_mul_self (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsSchurDetectable A (Cᵀ * C) ↔ IsSchurDetectable A C := by
  simp only [isSchurDetectable_iff_tendsto, ← mulVecLin_apply, ← LinearMap.mem_ker,
    ker_mulVecLin_transpose_mul_self]

end Matrix
