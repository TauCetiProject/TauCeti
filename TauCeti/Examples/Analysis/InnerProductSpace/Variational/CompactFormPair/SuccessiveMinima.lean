/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.WeightedPair.Sum

/-!
# Checks for the successive minima in finite dimension

For the pair `TauCeti.CompactFormPairExamples.diagPair d` on `𝕜ⁿ` with `j = id` and form
`diag(d₀, …, d_{n-1})`, the coordinate vectors, listed so that the `dᵢ` are nondecreasing, are
successive Rayleigh minimizers (`TauCeti.CompactFormPairExamples.isSuccessiveMinima_diagPair`).

* `diag(1, 1, 3)` on `𝕜³`: the family of minimizers is not canonical, since `(e₀, e₁, e₂)` and
  `(e₁, e₀, e₂)` are both successive minimizers
  (`TauCeti.CompactFormPairExamples.isSuccessiveMinima_diagPair_one_one_three` and
  `TauCeti.CompactFormPairExamples.isSuccessiveMinima_swap_diagPair_one_one_three`).
* `(-3)` on `𝕜` (`TauCeti.CompactFormPairExamples.isSuccessiveMinima_negThreePair`), the pair
  `TauCeti.Examples.WeightedPair.negThreePair`: the only successive minimum is `-3`.
-/

public section

noncomputable section

open RCLike TauCeti.VariationalExamples
open scoped InnerProductSpace

namespace TauCeti.CompactFormPairExamples

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- **Successive minimizers of a diagonal form**: the coordinate vectors, listed so that the
diagonal entries are nondecreasing. -/
theorem isSuccessiveMinima_diagPair (d : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hd : Monotone (d ∘ σ)) :
    (diagPair (𝕜 := 𝕜) d).IsSuccessiveMinima fun i ↦ EuclideanSpace.single (σ i) 1 := by
  refine CompactFormPair.isSuccessiveMinima_iff.2 fun i ↦
    ⟨CompactFormPair.mem_unitConstraint.2 ⟨?_, by simp⟩, ?_⟩
  · refine CompactFormPair.mem_successiveConstraint.2 fun k hk ↦ ?_
    simp [EuclideanSpace.inner_single_left, σ.injective.eq_iff, hk.ne]
  · refine CompactFormPair.isMinOn_energy_unitConstraint_iff.2 fun u hu ↦ ?_
    rw [CompactFormPair.mem_successiveConstraint] at hu
    have hi : (diagPair (𝕜 := 𝕜) d).energy (EuclideanSpace.single (σ i) 1) = d (σ i) := by
      rw [CompactFormPair.energy_eq_of_mem_formEigenspace
        (single_mem_formEigenspace_diagPair d (σ i))]
      simp
    rw [hi, CompactFormPair.energy_def, diagPair_form, re_diagForm_self_eq_sum, diagPair_inclusion,
      ContinuousLinearMap.id_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    obtain ⟨k, rfl⟩ := σ.surjective m
    rcases lt_or_ge k i with hk | hk
    · have h0 : u (σ k) = 0 := by simpa [EuclideanSpace.inner_single_left] using hu k hk
      simp [h0]
    · exact mul_le_mul_of_nonneg_right (hd hk) (sq_nonneg _)

/-- The coordinate vectors `(e₀, e₁, e₂)` are successive minimizers of `diag(1, 1, 3)`. -/
theorem isSuccessiveMinima_diagPair_one_one_three :
    (diagPair (𝕜 := 𝕜) ![1, 1, 3]).IsSuccessiveMinima fun i ↦ EuclideanSpace.single i 1 := by
  refine isSuccessiveMinima_diagPair _ (Equiv.refl _) (Fin.monotone_iff_le_succ.2 fun i ↦ ?_)
  fin_cases i <;> norm_num

/-- The vectors `(e₁, e₀, e₂)` are successive minimizers of `diag(1, 1, 3)` as well, so a family of
successive minimizers is not canonical. -/
theorem isSuccessiveMinima_swap_diagPair_one_one_three :
    (diagPair (𝕜 := 𝕜) ![1, 1, 3]).IsSuccessiveMinima
      fun i ↦ EuclideanSpace.single (Equiv.swap 0 1 i) 1 := by
  refine isSuccessiveMinima_diagPair _ _ (Fin.monotone_iff_le_succ.2 fun i ↦ ?_)
  fin_cases i <;> norm_num [Equiv.swap_apply_def]

/-- **`(-3)` on `𝕜`**: for the one-dimensional pair `TauCeti.Examples.WeightedPair.negThreePair`
with form `-3 conj(x) y`, the vector `1` is a successive minimizer, and the only successive minimum
is `λ₀ = -3`. -/
theorem isSuccessiveMinima_negThreePair :
    ((Examples.WeightedPair.negThreePair 𝕜).IsSuccessiveMinima fun _ : Fin 1 ↦ (1 : 𝕜)) ∧
      (Examples.WeightedPair.negThreePair 𝕜).energy 1 = -3 := by
  refine ⟨CompactFormPair.isSuccessiveMinima_iff.2 fun i ↦ ?_, by simp⟩
  rw [Subsingleton.elim i 0, CompactFormPair.successiveConstraint_fin_zero]
  refine ⟨CompactFormPair.mem_unitConstraint.2 ⟨Submodule.mem_top, by simp⟩,
    CompactFormPair.isMinOn_energy_unitConstraint_iff.2 fun u _ ↦ ?_⟩
  simp

end TauCeti.CompactFormPairExamples
