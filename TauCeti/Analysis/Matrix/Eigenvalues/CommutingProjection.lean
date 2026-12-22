/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Data.Finset.Fiber
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Projections commuting with a Hermitian matrix

Let `A` be a Hermitian matrix over `𝕜 = ℝ` or `ℂ` (any `RCLike` field) with eigenvalues
`λ_i`, counted with multiplicity. An idempotent matrix `P`, for instance an orthogonal
projection, that commutes with `A` maps each eigenspace of `A` into itself. Consequently
`tr (P A)` is the sum of `rank P` of the eigenvalues `λ_i`: there is a set `s` of indices with
`#s = rank P` and `tr (P A) = ∑ i ∈ s, λ_i`. Conversely, every such sum arises in this way, from
the orthogonal projection onto the span of the eigenvectors indexed by `s`.

These are the possible values of the compressed trace `tr (P A)` over the orthogonal projections
onto `A`-invariant subspaces. For the second-moment matrix `A = X Xᴴ` of data `X` they are the
variances captured by subspaces spanned by eigenvectors; the variances these subspaces leave
unexplained are the critical values of the square loss of a linear autoencoder.

The proof decomposes `P` along the spectral projections `Q_c = cfc ({c}.indicator 1) A` of `A`.
Each `Q_c P` is again idempotent, since `Q_c` commutes with `P`, so its trace is its rank `d_c`,
which is at most the multiplicity of `c`. Then `tr (P A) = ∑ c, c d_c` and `rank P = ∑ c, d_c`, and
`s` chooses `d_c` of the indices of each eigenvalue `c`.

## Main results

* `Matrix.IsHermitian.exists_trace_mul_eq_sum_eigenvalues`: for an idempotent `P` commuting
  with `A`, `tr (P A) = ∑ i ∈ s, λ_i` for some `s` with `#s = rank P`.
* `Matrix.IsHermitian.exists_isStarProjection_trace_mul_eq_sum_eigenvalues`: conversely, for every
  `s` there is a star projection `P` commuting with `A` with `rank P = #s` and
  `tr (P A) = ∑ i ∈ s, λ_i`.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  §2.5 (the spectral theorem and commuting normal matrices).
-/

public section

open Finset

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A P : Matrix n n 𝕜}

/-- **The trace of a commuting idempotent against a Hermitian matrix.** If an idempotent matrix
`P`, for instance a star projection, commutes with a Hermitian matrix `A`, then `tr (P A)` is the
sum of `rank P` of the eigenvalues of `A`, counted with multiplicity: `tr (P A) = ∑ i ∈ s, λ_i`
for a set `s` of indices with `#s = rank P`. -/
theorem IsHermitian.exists_trace_mul_eq_sum_eigenvalues (hA : A.IsHermitian)
    (hP : IsIdempotentElem P) (hPA : Commute P A) :
    ∃ s : Finset n, #s = P.rank ∧ (P * A).trace = ∑ i ∈ s, (hA.eigenvalues i : 𝕜) := by
  -- The spectral projections `Q c` of `A` commute with `P`, so each `Q c * P` is idempotent.
  set Q : ℝ → Matrix n n 𝕜 := fun c ↦ cfc (Set.indicator {c} (1 : ℝ → ℝ)) A
  have hcomm (c : ℝ) : Commute (Q c) P := Commute.cfc_real hPA.symm _
  have hidem (c : ℝ) : IsIdempotentElem (Q c * P) :=
    (TauCeti.isStarProjection_cfc_indicator A {c}).isIdempotentElem.mul_of_commute (hcomm c)
      hP
  -- `tr (P f(A)) = ∑ c, f c * rank (Q c * P)` for every `f`.
  have htr (f : ℝ → ℝ) : (P * cfc f A).trace =
      ∑ c ∈ univ.image hA.eigenvalues, (f c : 𝕜) * ((Q c * P).rank : 𝕜) := by
    rw [← hA.sum_smul_cfc_indicator_eq_cfc f, Matrix.mul_sum, trace_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [mul_smul_comm, trace_smul, trace_mul_comm, IsIdempotentElem.trace_eq_rank (hidem c),
      RCLike.real_smul_eq_coe_mul]
  -- `rank (Q c * P) ≤ rank (Q c)`, which is the multiplicity of `c`.
  have hrank (c : ℝ) : (Q c * P).rank ≤ #{i | hA.eigenvalues i = c} := by
    refine (rank_mul_le_left _ _).trans_eq ?_
    have h : ((Q c).rank : 𝕜) = #{i | hA.eigenvalues i = c} := by
      rw [← IsIdempotentElem.trace_eq_rank
        (TauCeti.isStarProjection_cfc_indicator A {c}).isIdempotentElem, hA.trace_cfc]
      simp [Set.indicator_apply, sum_boole]
    exact_mod_cast h
  -- Choose `rank (Q c * P)` indices of each eigenvalue `c`.
  obtain ⟨s, -, hfib⟩ := exists_subset_card_filter_eq (t := univ) hrank
  have hs (F : ℝ → 𝕜) :
      ∑ i ∈ s, F (hA.eigenvalues i) = ∑ c ∈ univ.image hA.eigenvalues, (Q c * P).rank • F c := by
    rw [← sum_fiberwise_of_maps_to' fun i _ ↦ mem_image_of_mem _ (mem_univ i)]
    exact sum_congr rfl fun c _ ↦ by rw [sum_const, hfib]
  refine ⟨s, ?_, ?_⟩
  · have hcard := hs fun _ ↦ 1
    have hP1 := htr fun _ ↦ 1
    rw [cfc_const_one ℝ A, Matrix.mul_one,
      IsIdempotentElem.trace_eq_rank hP] at hP1
    simp only [sum_const, nsmul_eq_mul, mul_one, RCLike.ofReal_one, one_mul] at hcard hP1
    exact_mod_cast hcard.trans hP1.symm
  · have hPA' : P * A = P * cfc (fun x : ℝ ↦ x) A := by rw [cfc_id' ℝ A hA.isSelfAdjoint]
    rw [hPA', htr, hs]
    exact sum_congr rfl fun c _ ↦ by rw [nsmul_eq_mul, mul_comm]

/-- **Every sum of eigenvalues is a compressed trace.** For every set `s` of indices of the
eigenvalues `λ_i` of a Hermitian matrix `A`, there is a star projection `P` commuting with `A`
with `rank P = #s` and `tr (P A) = ∑ i ∈ s, λ_i`. -/
theorem IsHermitian.exists_isStarProjection_trace_mul_eq_sum_eigenvalues (hA : A.IsHermitian)
    (s : Finset n) :
    ∃ P : Matrix n n 𝕜, IsStarProjection P ∧ Commute P A ∧ P.rank = #s ∧
      (P * A).trace = ∑ i ∈ s, (hA.eigenvalues i : 𝕜) := by
  set U := hA.eigenvectorUnitary
  set φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
  set D : Matrix n n 𝕜 := diagonal ((s : Set n).indicator 1)
  have htrace (M : Matrix n n 𝕜) : (φ M).trace = M.trace := by
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have hD : IsStarProjection D := isStarProjection_diagonal_indicator_one _
  have hφA : φ (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) = A := hA.spectral_theorem.symm
  have hPA : (φ D * A).trace = ∑ i ∈ s, (hA.eigenvalues i : 𝕜) := by
    calc (φ D * A).trace = (φ (D * diagonal (RCLike.ofReal ∘ hA.eigenvalues))).trace := by
          rw [map_mul, hφA]
      _ = ∑ i ∈ s, (hA.eigenvalues i : 𝕜) := by
          rw [htrace, diagonal_mul_diagonal, trace_diagonal]
          simp [Set.indicator_apply, ite_mul, sum_ite_mem]
  refine ⟨φ D, hD.map φ, hφA ▸ (commute_diagonal _ _).map φ, ?_, hPA⟩
  refine IsIdempotentElem.rank_eq_of_trace_eq (hD.map φ).isIdempotentElem ?_
  rw [htrace, trace_diagonal]
  simp [Set.indicator_apply, sum_ite_mem]

end Matrix
