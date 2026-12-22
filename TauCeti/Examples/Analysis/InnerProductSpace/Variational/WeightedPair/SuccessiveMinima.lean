/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.WeightedPair.EigenExpansion
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Examples: successive minima of the weighted pair

For the weighted pair `TauCeti.Examples.WeightedPair.weightedPair`, in its diagonal form
`V = H = ℓ²`, `(j u)ₙ = uₙ / (n+1)`, `q(u) = ‖u‖²`, the eigenvectors `(n+1) eₙ` with image `eₙ` are
successive Rayleigh minimizers (`TauCeti.Examples.WeightedPair.isSuccessiveMinima_eigenvector`),
with the strictly increasing minima `(n+1)²`.

* Completeness of the successive minimizers uses the construction, not only the divergence of the
  eigenvalues: the subfamily of even index has orthonormal images and eigenvalues `(2n+1)² → ∞`,
  but every image is orthogonal to `e₁`
  (`TauCeti.Examples.WeightedPair.even_eigenvector_not_complete`). It is not a family of
  successive minimizers (`TauCeti.Examples.WeightedPair.not_isSuccessiveMinima_even`).
* The constraints of the construction are orthogonality in `H`, not in the energy: for the sum `u`
  of the first two eigenvectors, `a(u, v) = 0` does not give `⟪j u, j v⟫ = 0`
  (`TauCeti.Examples.WeightedPair.exists_form_eq_zero_inner_ne_zero`). For an eigenvector `u`
  the two conditions agree.
-/

public section

noncomputable section

open Filter RCLike
open scoped lp ENNReal InnerProductSpace

namespace TauCeti.Examples.WeightedPair

open HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The energy of the eigenvector `(n + 1) eₙ` is its eigenvalue `(n + 1)²`. -/
theorem energy_eigenvector (n : ℕ) :
    (weightedPair 𝕜).energy (eigenvector 𝕜 n) = ((n : ℝ) + 1) ^ 2 := by
  rw [CompactFormPair.energy_eq_of_mem_formEigenspace (eigenvector_mem_formEigenspace n),
    weightedPair_inclusion, j_eigenvector, norm_e, one_pow, mul_one]

/-- The eigenvalues `(n + 1)²` are strictly increasing. -/
theorem strictMono_eigenvalue : StrictMono fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 := by
  intro m n hmn
  have : (m : ℝ) < n := by exact_mod_cast hmn
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  dsimp only
  gcongr

/-- **The successive minimizers of the weighted pair** are the eigenvectors `(n + 1) eₙ`, with
images `eₙ`. -/
theorem isSuccessiveMinima_eigenvector : (weightedPair 𝕜).IsSuccessiveMinima (eigenvector 𝕜) := by
  have hb (k : ℕ) : (weightedPair 𝕜).inclusion (eigenvector 𝕜 k) =
      (default : HilbertBasis ℕ 𝕜 (L2 𝕜)) k := by
    rw [weightedPair_inclusion, j_eigenvector, HilbertBasis.default_apply]
  refine CompactFormPair.isSuccessiveMinima_iff.2 fun n ↦
    ⟨CompactFormPair.mem_unitConstraint.2 ⟨?_, ?_⟩, ?_⟩
  · refine CompactFormPair.mem_successiveConstraint.2 fun k hk ↦ ?_
    rw [hb, hb]
    exact (default : HilbertBasis ℕ 𝕜 (L2 𝕜)).orthonormal.inner_eq_zero hk.ne
  · rw [weightedPair_inclusion, j_eigenvector, norm_e]
  · refine CompactFormPair.isMinOn_energy_unitConstraint_iff.2 fun u hu ↦ ?_
    rw [energy_eigenvector]
    refine CompactFormPair.mul_norm_sq_le_energy_of_forall_inner_eq_zero default hb
      (lam := fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) (fun k hk ↦ strictMono_eigenvalue.monotone hk)
      eigenvector_mem_formEigenspace fun k hk ↦ ?_
    rw [← hb]
    exact CompactFormPair.mem_successiveConstraint.1 hu k hk

/-- **Divergence of the eigenvalues does not give completeness**: the eigenvectors of even index
have orthonormal images and eigenvalues `(2n + 1)²` tending to infinity, but their images are all
orthogonal to `e₁ = j (2 e₁)`. -/
theorem even_eigenvector_not_complete :
    (Orthonormal 𝕜 fun n ↦ (weightedPair 𝕜).inclusion (eigenvector 𝕜 (2 * n))) ∧
      (∀ n : ℕ, eigenvector 𝕜 (2 * n) ∈
        (weightedPair 𝕜).formEigenspace ((((2 * n : ℕ) : ℝ) + 1) ^ 2)) ∧
      Tendsto (fun n : ℕ ↦ (((2 * n : ℕ) : ℝ) + 1) ^ 2) atTop atTop ∧
      ∀ n, ⟪(weightedPair 𝕜).inclusion (eigenvector 𝕜 (2 * n)),
        (weightedPair 𝕜).inclusion (eigenvector 𝕜 1)⟫_𝕜 = 0 := by
  have hinj : Function.Injective fun n : ℕ ↦ 2 * n := fun m n h ↦ by simpa using h
  have hon := isSuccessiveMinima_eigenvector (𝕜 := 𝕜) |>.orthonormal
  refine ⟨hon.comp _ hinj, fun n ↦ eigenvector_mem_formEigenspace (2 * n), ?_,
    fun n ↦ hon.inner_eq_zero (by lia)⟩
  have h := isSuccessiveMinima_eigenvector (𝕜 := ℝ) |>.tendsto_energy_atTop
  simp only [energy_eigenvector] at h
  exact h.comp (tendsto_id.const_mul_atTop' two_pos)

/-- The eigenvectors of even index are not successive minimizers: at the step `n = 1` the vector
`2 e₁`, of energy `4`, competes with `3 e₂`, of energy `9`. -/
theorem not_isSuccessiveMinima_even :
    ¬ (weightedPair 𝕜).IsSuccessiveMinima fun n ↦ eigenvector 𝕜 (2 * n) := by
  intro h
  have hon := isSuccessiveMinima_eigenvector (𝕜 := 𝕜)
  have hmem : eigenvector 𝕜 1 ∈ (weightedPair 𝕜).unitConstraint
      ((weightedPair 𝕜).successiveConstraint (fun n ↦ eigenvector 𝕜 (2 * n)) 1) :=
    CompactFormPair.mem_unitConstraint.2 ⟨CompactFormPair.mem_successiveConstraint.2
      fun k _ ↦ hon.orthonormal.inner_eq_zero (by lia), hon.norm_inclusion 1⟩
  have h1 : (weightedPair 𝕜).energy (eigenvector 𝕜 (2 * 1)) ≤
      (weightedPair 𝕜).energy (eigenvector 𝕜 1) := h.isMinOn 1 hmem
  rw [energy_eigenvector, energy_eigenvector] at h1
  norm_num at h1

/-- **Energy-orthogonality is not orthogonality in `H`**: for `u` the sum of the first two
eigenvectors there is `v` with `a(u, v) = 0` and `⟪j u, j v⟫ ≠ 0`. In diagonal coordinates
`a(u, v) = v₀ + 2 v₁` and `⟪j u, j v⟫ = v₀ + v₁ / 2`, and `v = (2, -1, 0, …)`. -/
theorem exists_form_eq_zero_inner_ne_zero :
    ∃ v, (weightedPair 𝕜).form (eigenvector 𝕜 0 + eigenvector 𝕜 1) v = 0 ∧
      ⟪(weightedPair 𝕜).inclusion (eigenvector 𝕜 0 + eigenvector 𝕜 1),
        (weightedPair 𝕜).inclusion v⟫_𝕜 ≠ 0 := by
  refine ⟨(2 : 𝕜) • e 𝕜 0 - e 𝕜 1, ?_, ?_⟩
  · simp [lp.inner_single_left]
    norm_num
  · rw [weightedPair_inclusion, map_add, j_eigenvector, j_eigenvector]
    simp [inner_add_left, lp.inner_single_left]
    norm_num

end TauCeti.Examples.WeightedPair
