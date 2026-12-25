/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.AdditiveSchwarz
public import TauCeti.Analysis.Matrix.IterativeMethods.PreconditionedConjugateGradient
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.IterativeMethods.PreconditionedConjugateGradient.Convergence
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Conjugate gradients with the additive Schwarz preconditioner

Let `B = ∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ` be the additive Schwarz preconditioner `TauCeti.additiveSchwarz I B` of a
symmetric matrix `A`. Stable decompositions with constants `K₀`, `K₁` give
`K₀⁻¹ B⁻¹ ≤ A ≤ K₁ B⁻¹` (`TauCeti.additiveSchwarz_spectral_bounds`), so the conjugate gradient
method preconditioned by `B` converges at a rate that depends only on `K₀ K₁`.

## Main results

* `Matrix.IsPCGIterate.energyNorm_sub_le_additiveSchwarz`: the convergence bound for conjugate
  gradients with the additive Schwarz preconditioner.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.1, Theorem 7.1.20, pp. 176–178.
-/

public section

open TauCeti

namespace Matrix

variable {n : ℕ} {κ : Type*} [Fintype κ] {m : κ → ℕ}

/-- **Schwarz-preconditioned conjugate gradients** (Brenner–Scott, §7.1 with Theorem 7.1.20). Let
`B = ∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ` be the additive Schwarz preconditioner of the symmetric matrix `A`. If every
`v` has a decomposition with `∑ⱼ vⱼᵀ Bⱼ vⱼ ≤ K₀ vᵀ A v` and every decomposition satisfies
`vᵀ A v ≤ K₁ ∑ⱼ vⱼᵀ Bⱼ vⱼ`, then the energy norm of the error after `k` steps of the conjugate
gradient method with preconditioner matrix `M = B⁻¹` is at most `2 ((√κ − 1)/(√κ + 1))ᵏ` times the
initial energy error, where `κ = K₀ K₁`. -/
theorem IsPCGIterate.energyNorm_sub_le_additiveSchwarz {A : Matrix (Fin n) (Fin n) ℝ}
    {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ} {B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ}
    (hA : A.IsHermitian) (hB : ∀ j, (B j).PosDef) {K₀ K₁ : ℝ}
    (h₀ : ∀ v : Fin n → ℝ, ∃ w : ∀ j, Fin (m j) → ℝ, v = ∑ j, I j *ᵥ w j ∧
      ∑ j, w j ⬝ᵥ (B j *ᵥ w j) ≤ K₀ * (v ⬝ᵥ (A *ᵥ v)))
    (h₁ : ∀ w : ∀ j, Fin (m j) → ℝ, (∑ j, I j *ᵥ w j) ⬝ᵥ (A *ᵥ ∑ j, I j *ᵥ w j) ≤
      K₁ * ∑ j, w j ⬝ᵥ (B j *ᵥ w j))
    {b x₀ x : Fin n → ℝ} {k : ℕ} (hx : IsPCGIterate A (additiveSchwarz I B)⁻¹ b x₀ k x) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤
      2 * ((√(K₀ * K₁) - 1) / (√(K₀ * K₁) + 1)) ^ k * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  have hterm (j : κ) (w : Fin (m j) → ℝ) : 0 ≤ w ⬝ᵥ (B j *ᵥ w) := by
    simpa only [star_trivial] using (hB j).posSemidef.dotProduct_mulVec_nonneg w
  rcases lt_or_ge 0 K₀ with hK | hK
  · have hApsd : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hA fun v ↦ by
      obtain ⟨w, -, hw⟩ := h₀ v
      rw [star_trivial]
      exact nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun j _ ↦ hterm j (w j)).trans hw) hK
    obtain ⟨hlo, hhi, -⟩ := additiveSchwarz_spectral_bounds hApsd hB h₀ h₁
    have hI : SpansSpace I := spansSpace_iff.2 fun v ↦ (h₀ v).imp fun _ h ↦ h.1
    have hS := (additiveSchwarz_posDef hB hI).inv
    simpa only [div_inv_eq_mul, mul_comm K₁] using
      hx.energyNorm_sub_le hS (inv_pos.2 hK) hlo hhi
  · -- if `K₀ ≤ 0`, the form of `A` is nowhere positive, and all energy norms are zero
    have hzero (v : Fin n → ℝ) : energyNorm A v = 0 := by
      rw [energyNorm_def, star_trivial]
      refine Real.sqrt_eq_zero_of_nonpos (not_lt.1 fun hv ↦ hv.ne' ?_)
      obtain ⟨w, rfl, hw⟩ := h₀ v
      have hsum := (hw.trans (mul_nonpos_of_nonpos_of_nonneg hK hv.le)).antisymm
        (Finset.sum_nonneg fun j _ ↦ hterm j (w j))
      have hw0 := (PosDef.sum_dotProduct_mulVec_eq_zero_iff fun j _ ↦ hB j).1
        (by simpa only [star_trivial] using hsum)
      simp [fun j ↦ hw0 j (Finset.mem_univ j)]
    rw [hzero, hzero, mul_zero]

end Matrix
