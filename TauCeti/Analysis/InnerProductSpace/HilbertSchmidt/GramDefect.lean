/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Rank bounds from the Hilbert–Schmidt Gram defect

For a map `A` out of a finite-dimensional inner product space, the squared Hilbert–Schmidt
norm of `A† A - 1` bounds the dimension of its kernel. Consequently the image of any
subspace loses at most that much dimension, and the map is nonzero on any subspace whose
dimension exceeds the defect. This strict criterion is the shape used to show that a
Poincaré-type map is nonzero on a subspace of new forms whose dimension exceeds the defect.

This nonvanishing argument follows Levent Alpöge's `Formalism.MainNotions.Lnk.dall_pos`
and `Formalism.MainNotions.Lnk.unfolding_constant_pos_of_diagonal` in
[`TopDensityNGeSixteen.lean`][formalproof].

[formalproof]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalSchurBounds/TopDensityNGeSixteen.lean
-/

public section

open Module

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The dimension of the kernel is at most the squared Hilbert–Schmidt Gram defect. -/
theorem finrank_ker_le_sq_hilbertSchmidtNorm_adjoint_comp_sub_one (A : E →L[𝕜] F) :
    letI := FiniteDimensional.completeSpace 𝕜 E
    (finrank 𝕜 A.ker : ℝ) ≤ (A.adjoint ∘L A - 1).hilbertSchmidtNorm ^ 2 := by
  let := FiniteDimensional.completeSpace 𝕜 E
  let D := A.adjoint ∘L A - 1
  have hker : D ∘L A.ker.subtypeL = -A.ker.subtypeL := by
    ext x
    have hx : A x = 0 := LinearMap.mem_ker.mp x.property
    simp [D, hx]
  have hnorm : (D ∘L A.ker.subtypeL).hilbertSchmidtNorm ≤ D.hilbertSchmidtNorm :=
    (hilbertSchmidtNorm_comp_le_right_of_finiteDimensional D A.ker.subtypeL).trans
      (mul_le_of_le_one_right (hilbertSchmidtNorm_nonneg D) A.ker.norm_subtypeL_le)
  calc
    (finrank 𝕜 A.ker : ℝ) = (D ∘L A.ker.subtypeL).hilbertSchmidtNorm ^ 2 := by
      rw [hker, sq_hilbertSchmidtNorm_eq_sum _ (stdOrthonormalBasis 𝕜 A.ker)]
      simp [Submodule.norm_coe, OrthonormalBasis.norm_eq_one]
    _ ≤ D.hilbertSchmidtNorm ^ 2 :=
      pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hnorm 2

/-- The dimension lost when mapping a subspace is at most the squared Hilbert–Schmidt Gram
defect of the ambient map. -/
theorem finrank_sub_sq_hilbertSchmidtNorm_adjoint_comp_sub_one_le_finrank_map
    (A : E →L[𝕜] F) (U : Submodule 𝕜 E) :
    letI := FiniteDimensional.completeSpace 𝕜 E
    (finrank 𝕜 U : ℝ) - (A.adjoint ∘L A - 1).hilbertSchmidtNorm ^ 2 ≤
      (finrank 𝕜 (U.map A.toLinearMap) : ℝ) := by
  let := FiniteDimensional.completeSpace 𝕜 E
  have hdim : (finrank 𝕜 (U.map A.toLinearMap) : ℝ) +
      finrank 𝕜 ↥(U ⊓ A.ker) = finrank 𝕜 U := by
    exact_mod_cast LinearMap.finrank_map_add_finrank_inf_ker A.toLinearMap U
  have hle : (finrank 𝕜 ↥(U ⊓ A.ker) : ℝ) ≤ finrank 𝕜 A.ker := by
    exact_mod_cast Submodule.finrank_mono (inf_le_right : U ⊓ A.ker ≤ A.ker)
  linarith [hle.trans A.finrank_ker_le_sq_hilbertSchmidtNorm_adjoint_comp_sub_one]

/-- A subspace has nonzero image when its dimension exceeds the squared Hilbert–Schmidt Gram
defect. -/
theorem map_ne_bot_of_sq_hilbertSchmidtNorm_adjoint_comp_sub_one_lt
    (A : E →L[𝕜] F) (U : Submodule 𝕜 E)
    (h : letI := FiniteDimensional.completeSpace 𝕜 E
      (A.adjoint ∘L A - 1).hilbertSchmidtNorm ^ 2 < (finrank 𝕜 U : ℝ)) :
    U.map A.toLinearMap ≠ ⊥ := by
  have hpos := (sub_pos.mpr h).trans_le
    (A.finrank_sub_sq_hilbertSchmidtNorm_adjoint_comp_sub_one_le_finrank_map U)
  refine fun hbot ↦ ?_
  have hzero : finrank 𝕜 (U.map A.toLinearMap) = 0 := Submodule.finrank_eq_zero.mpr hbot
  simp only [hzero, Nat.cast_zero, lt_irrefl] at hpos

end ContinuousLinearMap
