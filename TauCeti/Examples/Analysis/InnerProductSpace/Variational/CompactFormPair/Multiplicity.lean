/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Multiplicity
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima

/-!
# Checks for the ordered eigenbasis in finite dimension

For real `d₀, …, d_{n-1}`, `TauCeti.CompactFormPairExamples.diagPair d` is the compact form pair on
`𝕜ⁿ` with `j = id` and form `a = diag(d₀, …, d_{n-1})`. The coordinate vector `eᵢ` is a variational
eigenvector with eigenvalue `dᵢ`, and the coordinate vectors, listed so that the `dᵢ` are
nondecreasing, are successive Rayleigh minimizers
(`TauCeti.CompactFormPairExamples.isSuccessiveMinima_diagPair`).

* `diag(1, 1, 3)` on `𝕜³` (`TauCeti.CompactFormPairExamples.diagPair_one_one_three`): the
  successive minima are `1, 1, 3`, and the eigenspace at `1` is the plane `x₂ = 0`. The family of
  minimizers is not canonical: `(e₀, e₁, e₂)` and `(e₁, e₀, e₂)` are both successive minimizers.
* `(-3)` on `𝕜¹` (`TauCeti.CompactFormPairExamples.diagPair_neg_three`): `λ₀ = -3`.
* `diag(1, 3)` on `ℝ²` (`TauCeti.CompactFormPairExamples.formSolutionOperator_diagPair_one_three`):
  the solution operator has eigenvalues `1` and `1/3`, the inverses of `λ₀ = 1` and `λ₁ = 3`.
-/

public section

noncomputable section

open RCLike Set
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.CompactFormPairExamples

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The compact form pair on `𝕜ⁿ` with `j = id` and the diagonal form `diag(d₀, …, d_{n-1})`. -/
def diagPair (d : Fin n → ℝ) :
    CompactFormPair 𝕜 (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n)) :=
  .ofFiniteDimensional
    (ContinuousLinearMap.toSesqForm
      (Matrix.toEuclideanCLM (𝕜 := 𝕜) (Matrix.diagonal fun i ↦ (d i : 𝕜)))) fun u v ↦ by
    simp [PiLp.inner_apply, Matrix.mulVec_diagonal, mul_comm, mul_left_comm]

@[simp]
theorem diagPair_inclusion (d : Fin n → ℝ) :
    (diagPair (𝕜 := 𝕜) d).inclusion = ContinuousLinearMap.id 𝕜 _ :=
  CompactFormPair.ofFiniteDimensional_inclusion _ _

/-- The values of the diagonal form. -/
theorem diagPair_form_apply (d : Fin n → ℝ) (u v : EuclideanSpace 𝕜 (Fin n)) :
    (diagPair d).form u v = ∑ i, d i * (conj (u i) * v i) := by
  simp only [diagPair, CompactFormPair.ofFiniteDimensional_form,
    ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.comp_apply, coe_innerSL_apply,
    PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.mulVec_diagonal, mul_comm, mul_left_comm, mul_assoc]

/-- The energy is `q(u) = ∑ dᵢ |uᵢ|²`. -/
theorem diagPair_energy (d : Fin n → ℝ) (u : EuclideanSpace 𝕜 (Fin n)) :
    (diagPair d).energy u = ∑ i, d i * ‖u i‖ ^ 2 := by
  rw [CompactFormPair.energy_def, diagPair_form_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.conj_mul]
  norm_cast

/-- The coordinate vector `eᵢ` is a variational eigenvector with eigenvalue `dᵢ`. -/
theorem single_mem_formEigenspace_diagPair (d : Fin n → ℝ) (i : Fin n) :
    EuclideanSpace.single i 1 ∈ (diagPair (𝕜 := 𝕜) d).formEigenspace (d i) := by
  refine CompactFormPair.mem_formEigenspace.2 fun v ↦ ?_
  rw [diagPair_form_apply, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [EuclideanSpace.inner_single_left]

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
    rw [hi, diagPair_energy, diagPair_inclusion, ContinuousLinearMap.id_apply,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    obtain ⟨k, rfl⟩ := σ.surjective m
    rcases lt_or_ge k i with hk | hk
    · have h0 : u (σ k) = 0 := by simpa [EuclideanSpace.inner_single_left] using hu k hk
      simp [h0]
    · exact mul_le_mul_of_nonneg_right (hd hk) (sq_nonneg _)

/-- **`diag(1, 1, 3)` on `𝕜³`**: `(e₀, e₁, e₂)` and `(e₁, e₀, e₂)` are both successive minimizers,
so the family is not canonical; the eigenvalue `1` is double, the eigenvalue `3` is simple, and
the eigenspace at `1` is the plane `x₂ = 0`. -/
theorem diagPair_one_one_three :
    ((diagPair (𝕜 := 𝕜) ![1, 1, 3]).IsSuccessiveMinima fun i ↦ EuclideanSpace.single i 1) ∧
      ((diagPair (𝕜 := 𝕜) ![1, 1, 3]).IsSuccessiveMinima
        fun i ↦ EuclideanSpace.single (Equiv.swap 0 1 i) 1) ∧
      Module.finrank 𝕜 ((diagPair (𝕜 := 𝕜) ![1, 1, 3]).formEigenspace 1) = 2 ∧
      Module.finrank 𝕜 ((diagPair (𝕜 := 𝕜) ![1, 1, 3]).formEigenspace 3) = 1 ∧
      ∀ v, v ∈ (diagPair (𝕜 := 𝕜) ![1, 1, 3]).formEigenspace 1 ↔ v 2 = 0 := by
  have hb (k : Fin 3) : (diagPair (𝕜 := 𝕜) ![1, 1, 3]).inclusion (EuclideanSpace.single k 1) =
      (EuclideanSpace.basisFun (Fin 3) 𝕜).toHilbertBasis k := by simp
  have heq := single_mem_formEigenspace_diagPair (𝕜 := 𝕜) ![1, 1, 3]
  refine ⟨isSuccessiveMinima_diagPair _ (Equiv.refl _) ?_, isSuccessiveMinima_diagPair _ _ ?_,
    ?_, ?_, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
  · refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
    fin_cases i <;> norm_num
  · refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
    fin_cases i <;> norm_num [Equiv.swap_apply_def]
  · have h : {k | (![1, 1, 3] : Fin 3 → ℝ) k = 1} = {0, 1} := by
      ext k
      fin_cases k <;> norm_num
    rw [CompactFormPair.finrank_formEigenspace_eq_ncard hb heq, h, ncard_pair (by decide)]
  · have h : {k | (![1, 1, 3] : Fin 3 → ℝ) k = 3} = {2} := by
      ext k
      fin_cases k <;> norm_num
    rw [CompactFormPair.finrank_formEigenspace_eq_ncard hb heq, h, ncard_singleton]
  · have h := CompactFormPair.inner_inclusion_eq_zero_of_mem_formEigenspace
      (lam := (![1, 1, 3] : Fin 3 → ℝ) 2) (by norm_num) (heq 2) hv
    simpa [EuclideanSpace.inner_single_left] using h
  · refine CompactFormPair.mem_formEigenspace.2 fun w ↦ ?_
    rw [diagPair_form_apply]
    simp [Fin.sum_univ_three, hv, PiLp.inner_apply, mul_comm]

/-- **`(-3)` on `𝕜¹`**: the only successive minimum is `λ₀ = -3`. -/
theorem diagPair_neg_three :
    ((diagPair (𝕜 := 𝕜) ![-3]).IsSuccessiveMinima fun i ↦ EuclideanSpace.single i 1) ∧
      (diagPair (𝕜 := 𝕜) ![-3]).energy (EuclideanSpace.single 0 1) = -3 :=
  ⟨isSuccessiveMinima_diagPair _ (Equiv.refl _) (Subsingleton.monotone _),
    by simp [diagPair_energy]⟩

/-- The form `diag(1, 3)` on `ℝ²` is coercive; it is the shifted form with `α = 0`. -/
theorem isCoercive_diagPair_one_three :
    IsCoercive ((diagPair (𝕜 := ℝ) ![1, 3]).shift 0).form := by
  refine ⟨1, one_pos, fun u ↦ ?_⟩
  rw [CompactFormPair.shift_zero, diagPair_form_apply, one_mul, ← sq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    conj_trivial, ofReal_real_eq_id, id]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-- **The solution operator of `diag(1, 3)` on `ℝ²`** has eigenvalue `1` at `e₀` and `1/3` at `e₁`,
the inverses of the successive minima `1` and `3`. -/
theorem formSolutionOperator_diagPair_one_three :
    isCoercive_diagPair_one_three.formSolutionOperator (diagPair ![1, 3]).inclusion
        (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
      isCoercive_diagPair_one_three.formSolutionOperator (diagPair ![1, 3]).inclusion
        (EuclideanSpace.single 1 1) = (3 : ℝ)⁻¹ • EuclideanSpace.single 1 1 := by
  have h (i : Fin 2) : isCoercive_diagPair_one_three.formSolutionOperator
      (diagPair ![1, 3]).inclusion (EuclideanSpace.single i 1) =
        ((![1, 3] : Fin 2 → ℝ) i + 0)⁻¹ • EuclideanSpace.single i 1 := by
    rw [← ContinuousLinearMap.coe_coe, ← Module.End.mem_eigenspace_iff,
      CompactFormPair.eigenspace_formSolutionOperator_shift]
    exact ⟨_, single_mem_formEigenspace_diagPair _ i, by simp⟩
  exact ⟨by simpa using h 0, by simpa using h 1⟩

end TauCeti.CompactFormPairExamples
