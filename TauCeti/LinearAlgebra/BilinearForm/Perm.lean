/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.BilinearMap.Sum
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Permutation-invariant bilinear forms on the coordinate-sum-zero subspace

Suppose the number of coordinates is zero or is invertible in the commutative ring of scalars.
Then a bilinear form invariant under coordinate permutations is
a multiple of the dot product on the coordinate-sum-zero subspace. The proof uses the projected
coordinate vectors: the matrix of the form has one value on the diagonal and one off the
diagonal.

This is the linear-algebra step in Čencov's theorem; see N. N. Čencov,
*Statistical Decision Rules and Optimal Inference* (1982), pp. 160–161.
-/

public section

noncomputable section

open Finset TauCeti

namespace LinearMap.BilinForm

variable {K ι : Type*} [CommRing K] [Fintype ι]

/-- **Permutation-invariant bilinear forms on the vectors of coordinate sum zero.** Suppose
`ι` is empty or its cardinality is a unit in the commutative ring `K`. A bilinear form `B` on
`ι → K` with `B (u ∘ σ) (v ∘ σ) = B u v` for
every permutation `σ` of `ι` and all `u`, `v` of coordinate sum `0` is, on these vectors, a
multiple of `∑ i, u i * v i`. No symmetry of `B` is assumed. -/
theorem exists_eq_mul_sum_mul_of_forall_comp_perm (B : LinearMap.BilinForm K (ι → K))
    (hcard : Nonempty ι → IsUnit (Fintype.card ι : K))
    (hB : ∀ σ : Equiv.Perm ι, ∀ u ∈ singleParityCheckCode K ι, ∀ v ∈ singleParityCheckCode K ι,
      B (u ∘ σ) (v ∘ σ) = B u v) :
    ∃ a : K, ∀ u ∈ singleParityCheckCode K ι, ∀ v ∈ singleParityCheckCode K ι,
      B u v = a * ∑ i, u i * v i := by
  classical
  obtain ⟨f, hf, hfσ, hu⟩ := exists_smul_eq_sum_smul_singleParityCheckCode
    K ι 1 (Ring.inverse (Fintype.card ι : K)) (fun h ↦ Ring.mul_inverse_cancel _ (hcard h))
  simp only [one_smul] at hu
  have hg (σ : Equiv.Perm ι) (i j : ι) : B (f (σ i)) (f (σ j)) = B (f i) (f j) := by
    rw [← hB σ _ (hf _) _ (hf _), hfσ, hfσ]
  have hexp (u v : ι → K) (hu' : u ∈ singleParityCheckCode K ι)
      (hv' : v ∈ singleParityCheckCode K ι) :
      B u v = ∑ i, ∑ j, u i * v j * B (f i) (f j) := by
    conv_lhs => rw [hu u hu', hu v hv']
    simpa only [smul_eq_mul, mul_assoc] using LinearMap.apply_sum_smul_sum_smul B univ univ u f v f
  -- The matrix of `B` in the vectors `f i` has one value on and one value off the diagonal.
  obtain ⟨a, b, hab⟩ := Matrix.forall_commute_permMatrix_iff.mp fun σ ↦
    (Matrix.commute_permMatrix_iff (M := Matrix.of fun i j ↦ B (f i) (f j))).mpr (hg σ)
  refine ⟨a - b, fun u hu' v hv' ↦ ?_⟩
  rw [hexp u v hu' hv', Finset.univ.sum_sum_mul_mul_eq_sum_mul_sub
    ((mem_singleParityCheckCode K ι).1 hv') (fun i _ ↦ by simpa using Matrix.ext_iff.mpr hab i i)
    (fun i _ j _ hij ↦ by simpa [hij] using Matrix.ext_iff.mpr hab i j), mul_comm]

end LinearMap.BilinForm
