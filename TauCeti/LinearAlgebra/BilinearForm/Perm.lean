/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Permutation-invariant bilinear forms on the coordinate-sum-zero subspace

A real bilinear form invariant under coordinate permutations is a multiple of the dot product
on the coordinate-sum-zero subspace. The proof uses the projected coordinate vectors: the matrix
of the form has one value on the diagonal and one off the diagonal.

This is the linear-algebra step in Čencov's theorem; see N. N. Čencov,
*Statistical Decision Rules and Optimal Inference* (1982), pp. 160–161.
-/

public section

noncomputable section

open Finset TauCeti

namespace LinearMap.BilinForm

variable {ι : Type*} [Fintype ι]

/-- **Permutation-invariant bilinear forms on the vectors of coordinate sum zero.** A bilinear
form `B` on `ι → ℝ` with `B (u ∘ σ) (v ∘ σ) = B u v` for every permutation `σ` of `ι` and all
`u`, `v` of coordinate sum `0` is, on these vectors, a multiple of `∑ i, u i * v i`. No symmetry
of `B` is assumed. -/
theorem exists_eq_mul_sum_mul_of_forall_comp_perm (B : LinearMap.BilinForm ℝ (ι → ℝ))
    (hB : ∀ σ : Equiv.Perm ι, ∀ u ∈ singleParityCheckCode ℝ ι, ∀ v ∈ singleParityCheckCode ℝ ι,
      B (u ∘ σ) (v ∘ σ) = B u v) :
    ∃ a : ℝ, ∀ u ∈ singleParityCheckCode ℝ ι, ∀ v ∈ singleParityCheckCode ℝ ι,
      B u v = a * ∑ i, u i * v i := by
  classical
  -- The coordinate vectors, projected to coordinate sum `0`, are permuted by the permutations.
  let f : ι → ι → ℝ := fun i ↦ Pi.single i 1 - fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hf (i : ι) : f i ∈ singleParityCheckCode ℝ ι := by
    have : Nonempty ι := ⟨i⟩
    simp [f, mem_singleParityCheckCode, sum_sub_distrib]
  have hfσ (σ : Equiv.Perm ι) (i : ι) : f (σ i) ∘ σ = f i := by
    ext j
    simp [f, Pi.single_apply]
  have hg (σ : Equiv.Perm ι) (i j : ι) : B (f (σ i)) (f (σ j)) = B (f i) (f j) := by
    rw [← hB σ _ (hf _) _ (hf _), hfσ, hfσ]
  have hu (u : ι → ℝ) (hu : u ∈ singleParityCheckCode ℝ ι) : u = ∑ i, u i • f i := by
    ext j
    rw [mem_singleParityCheckCode] at hu
    simp [f, Pi.single_apply, mul_sub, sum_sub_distrib, ← sum_mul, hu]
  have hexp (u v : ι → ℝ) (hu' : u ∈ singleParityCheckCode ℝ ι)
      (hv' : v ∈ singleParityCheckCode ℝ ι) :
      B u v = ∑ i, ∑ j, u i * v j * B (f i) (f j) := by
    conv_lhs => rw [hu u hu', hu v hv']
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  by_cases hne : ∃ i₀ j₀ : ι, i₀ ≠ j₀
  · -- The matrix of `B` in the vectors `f i` has one value on and one value off the diagonal.
    obtain ⟨i₀, j₀, h₀⟩ := hne
    have hdiag (i : ι) : B (f i) (f i) = B (f i₀) (f i₀) := by
      have := hg (Equiv.swap i₀ i) i₀ i₀
      rwa [Equiv.swap_apply_left] at this
    have hoff (i j : ι) (hij : i ≠ j) : B (f i) (f j) = B (f i₀) (f j₀) := by
      obtain ⟨σ, hσi, hσj⟩ := MulAction.is_two_pretransitive_iff.1
        (Equiv.Perm.isMultiplyPretransitive ι 2) h₀ hij
      rw [Equiv.Perm.smul_def] at hσi hσj
      subst hσi hσj
      exact hg σ i₀ j₀
    exact ⟨B (f i₀) (f i₀) - B (f i₀) (f j₀), fun u hu' v hv' ↦ by
      rw [hexp u v hu' hv', sum_sum_mul_mul_eq_sub_mul_sum
        ((mem_singleParityCheckCode ℝ ι).1 hv') hdiag hoff]⟩
  · -- With at most one coordinate, a vector of coordinate sum `0` is `0`.
    refine ⟨0, fun u hu' v _ ↦ ?_⟩
    have : Subsingleton ι := ⟨fun i j ↦ by_contra fun h ↦ hne ⟨i, j, h⟩⟩
    have hu0 : u = 0 := by
      simpa only [singleParityCheckCode_eq_bot_of_subsingleton, Submodule.mem_bot] using hu'
    simp [hu0]

end LinearMap.BilinForm
