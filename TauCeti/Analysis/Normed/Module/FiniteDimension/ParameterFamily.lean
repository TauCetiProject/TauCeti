/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-dimensional families of vectors near a base point

For a vector `v₀` and finitely many vectors `v i` of a real vector space `E`, the vectors
`v₀ + ∑ i, a i • v i` form a family parametrized by `a : Fin k → ℝ`. No topology on `E` is needed
to say that a property holds for all small parameters `a`. This file proves two such properties.

## Main results

* `LinearMap.eventually_norm_apply_add_sum_smul_sub_lt`: a linear map to a seminormed space is
  continuous along the family at `a = 0`.
* `AffineSubspace.eventually_add_sum_smul_notMem`: if `v₀` is not in an affine subspace, then
  neither is `v₀ + ∑ i, a i • v i` for small `a`.
-/

public section

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **A linear map is continuous along finite-dimensional families**: for small parameters `a`, the
value of `S` at `v₀ + ∑ i, a i • v i` is close to its value at `v₀`. -/
theorem LinearMap.eventually_norm_apply_add_sum_smul_sub_lt {N : Type*}
    [SeminormedAddCommGroup N] [NormedSpace ℝ N] (S : E →ₗ[ℝ] N) (v₀ : E) {k : ℕ}
    (v : Fin k → E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : Fin k → ℝ in 𝓝 0, ‖S (v₀ + ∑ i, a i • v i) - S v₀‖ < ε := by
  have hcont : Continuous fun a : Fin k → ℝ ↦ ‖∑ i, a i • S (v i)‖ := by fun_prop
  have h := hcont.tendsto 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, norm_zero] at h
  filter_upwards [h.eventually_lt_const hε] with a ha
  simpa only [map_add, map_sum, map_smul, add_sub_cancel_left] using ha

/-- An affine subspace which does not contain `v₀` avoids `v₀ + ∑ i, a i • v i` for small `a`. -/
theorem AffineSubspace.eventually_add_sum_smul_notMem (S : AffineSubspace ℝ E) {v₀ : E}
    (hv₀ : v₀ ∉ S) {k : ℕ} (v : Fin k → E) :
    ∀ᶠ a : Fin k → ℝ in 𝓝 0, v₀ + ∑ i, a i • v i ∉ S := by
  let φ : (Fin k → ℝ) →ᵃ[ℝ] E :=
    AffineMap.const ℝ _ v₀ + (Fintype.linearCombination ℝ v).toAffineMap
  have hφ (a) : φ a = v₀ + ∑ i, a i • v i := by simp [φ, Fintype.linearCombination_apply]
  have h₀ : (0 : Fin k → ℝ) ∈ ((S.comap φ : Set (Fin k → ℝ)))ᶜ := by simpa [hφ] using hv₀
  filter_upwards [(S.comap φ).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds h₀] with a ha
  rw [← hφ]
  exact ha
