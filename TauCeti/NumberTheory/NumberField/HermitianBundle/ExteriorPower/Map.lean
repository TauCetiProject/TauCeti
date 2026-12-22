/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower

import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily

/-!
# Exterior powers of a map of hermitian bundles

Let `f : E → F` be a map of `𝓞 K`-modules with hermitian metrics and `σ` a complex embedding such
that `‖f_σ u‖_σ ≤ C ‖u‖_σ` on the complex fibre of `E`. Then the norm of `f x₁ ∧ ⋯ ∧ f xₙ` at `σ` is
at most `Cⁿ` times the norm of `x₁ ∧ ⋯ ∧ xₙ`. This is the estimate at the infinite places in the
comparison of the Arakelov degrees of `E` and `F` along `f`.

## Main results

* `TauCeti.HermitianMetric.norm_exteriorPower_tmul_ιMulti_comp_le`: the bound on decomposable
  vectors.

## References

* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.2–A.3.
-/

public section

open scoped TensorProduct
open NumberField NumberField.ComplexEmbedding

namespace TauCeti.HermitianMetric

variable {K : Type*} [Field K] {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E]
  [AddCommGroup F] [Module (𝓞 K) F] (h : HermitianMetric K E)

/-- If `‖f_σ u‖_σ ≤ C ‖u‖_σ` on the complex fibre of `E` at `σ`, then the norm of
`f x₁ ∧ ⋯ ∧ f xₙ` at `σ` is at most `Cⁿ` times the norm of `x₁ ∧ ⋯ ∧ xₙ`. -/
theorem norm_exteriorPower_tmul_ιMulti_comp_le {g : HermitianMetric K F} (f : E →ₗ[𝓞 K] F)
    {σ : K →+* ℂ} {C : ℝ}
    (hC : ∀ u, g.norm σ (f.baseChange (Codomain σ) u) ≤ C * h.norm σ u) {n : ℕ} (x : Fin n → E) :
    (g.exteriorPower n).norm σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n (f ∘ x)) ≤
      C ^ n * (h.exteriorPower n).norm σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x) := by
  let _ : NormedAddCommGroup (Codomain σ ⊗[𝓞 K] E) := (h.toCore σ).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Codomain σ ⊗[𝓞 K] E) := .ofCore (h.toCore σ).toCore
  let _ : NormedAddCommGroup (Codomain σ ⊗[𝓞 K] F) := (g.toCore σ).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Codomain σ ⊗[𝓞 K] F) := .ofCore (g.toCore σ).toCore
  have hE (u : Codomain σ ⊗[𝓞 K] E) : ‖u‖ = h.norm σ u := by
    rw [norm_def, ← h.inner_toCore]
    exact norm_eq_sqrt_re_inner (𝕜 := ℂ) u
  have hF (u : Codomain σ ⊗[𝓞 K] F) : ‖u‖ = g.norm σ u := by
    rw [norm_def, ← g.inner_toCore]
    exact norm_eq_sqrt_re_inner (𝕜 := ℂ) u
  have key := Matrix.det_gram_le_of_norm_sum_smul_le (𝕜 := ℂ) (C := C)
    (v := fun i ↦ (1 : Codomain σ) ⊗ₜ[𝓞 K] x i) (w := fun i ↦ (1 : Codomain σ) ⊗ₜ[𝓞 K] f (x i))
    fun c ↦ by
      have hc := hC (∑ i, c i • (1 : Codomain σ) ⊗ₜ[𝓞 K] x i)
      simp only [map_sum, LinearMap.map_smul_of_tower, LinearMap.baseChange_tmul] at hc
      rwa [← hE, ← hF] at hc
  have hre := (Complex.le_def.1 key).1
  rw [Fintype.card_fin, RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul] at hre
  have hnonneg : 0 ≤ C ^ n * (h.exteriorPower n).norm σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x) := by
    obtain hC₀ | hC₀ := le_or_gt 0 C
    · exact mul_nonneg (pow_nonneg hC₀ n) (norm_nonneg _ _ _)
    obtain rfl | hn := n.eq_zero_or_pos
    · simpa only [pow_zero, one_mul] using norm_nonneg _ _ _
    -- For `C < 0` the complex fibre of `E` is zero.
    have hx i : (1 : Codomain σ) ⊗ₜ[𝓞 K] x i = 0 := (h.norm_eq_zero_iff).1 <| le_antisymm
      (nonpos_of_mul_nonneg_right ((norm_nonneg _ _ _).trans (hC _)) hC₀) (norm_nonneg _ _ _)
    have h0 : (h.exteriorPower n).norm σ (1 ⊗ₜ exteriorPower.ιMulti (𝓞 K) n x) = 0 := by
      rw [← sq_eq_zero_iff, norm_exteriorPower_tmul_ιMulti_sq,
        Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ (by simp [hx]), Complex.zero_re]
    rw [h0, mul_zero]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _ _ _) hnonneg two_ne_zero).mp ?_
  rw [mul_pow, norm_exteriorPower_tmul_ιMulti_sq, norm_exteriorPower_tmul_ιMulti_sq, ← pow_mul,
    mul_comm n 2]
  simpa only [Matrix.gram, Function.comp_apply, ← h.inner_toCore, ← g.inner_toCore] using hre
end TauCeti.HermitianMetric
