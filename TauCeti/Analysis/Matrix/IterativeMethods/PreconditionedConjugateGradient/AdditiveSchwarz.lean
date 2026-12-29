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
# Conjugate gradients preconditioned by additive Schwarz

The additive Schwarz preconditioner `B = ∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ` is used as the approximate inverse of `A`
in the preconditioned conjugate gradient method, so the preconditioner matrix of
`Matrix.IsPCGIterate` (the matrix `M` approximating `A`) is `B⁻¹`. When every vector has a
decomposition `v = ∑ⱼ Iⱼ vⱼ` of local energy `∑ⱼ vⱼᵀ Bⱼ vⱼ ≤ K₀ vᵀ A v` and every decomposition
satisfies `vᵀ A v ≤ K₁ ∑ⱼ vⱼᵀ Bⱼ vⱼ`, the Loewner bounds `K₀⁻¹ B⁻¹ ≤ A ≤ K₁ B⁻¹`
(`TauCeti.additiveSchwarz_spectral_bounds`) feed the convergence bound of preconditioned conjugate
gradients (`Matrix.IsPCGIterate.energyNorm_sub_le`) with condition number `κ = K₀ K₁`. The error
of the `k`-th iterate in the energy norm of `A` thus decays like `((√κ - 1)/(√κ + 1))^k`, at a rate
controlled by the two stability constants of the space decomposition alone.

## Main results

* `Matrix.IsPCGIterate.energyNorm_sub_le_additiveSchwarz`: under the stable decomposition bounds
  with constants `K₀` and `K₁`, every `k`-th preconditioned conjugate gradient iterate with
  preconditioner matrix `B⁻¹` satisfies
  `‖x - A⁻¹ b‖_A ≤ 2 ((√κ - 1)/(√κ + 1))^k ‖x₀ - A⁻¹ b‖_A` with `κ = K₀ K₁`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.1, p. 176, and Theorem 7.1.20, p. 178.
-/

public section

open scoped Matrix

namespace Matrix

variable {n : ℕ} {κ : Type*} [Fintype κ] {m : κ → ℕ}

/-- **Conjugate gradients with an additive Schwarz preconditioner** (Brenner–Scott, Section 7.1,
p. 176, with Theorem 7.1.20). For symmetric `A` and positive definite local matrices `Bⱼ`, if
every `v` has a decomposition `v = ∑ⱼ Iⱼ vⱼ` with `∑ⱼ vⱼᵀ Bⱼ vⱼ ≤ K₀ vᵀ A v` and every
decomposition satisfies `vᵀ A v ≤ K₁ ∑ⱼ vⱼᵀ Bⱼ vⱼ`, then every `k`-th preconditioned conjugate
gradient iterate whose preconditioner matrix is the inverse of `B = ∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ` satisfies
`‖x - A⁻¹ b‖_A ≤ 2 ((√κ - 1)/(√κ + 1))^k ‖x₀ - A⁻¹ b‖_A` with `κ = K₀ K₁`.

Neither positive semidefiniteness of `A` nor a sign condition on `K₀` is needed: if `K₀ > 0`, the
first hypothesis makes `A` positive semidefinite, and if `K₀ ≤ 0`, it makes `vᵀ A v ≤ 0` for all
`v`, so both energy norms vanish. -/
theorem IsPCGIterate.energyNorm_sub_le_additiveSchwarz {A : Matrix (Fin n) (Fin n) ℝ}
    {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ} {B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ}
    (hA : A.IsHermitian) (hB : ∀ j, (B j).PosDef) {K₀ K₁ : ℝ}
    (h₀ : ∀ v : Fin n → ℝ, ∃ w : ∀ j, Fin (m j) → ℝ, v = ∑ j, I j *ᵥ w j ∧
      ∑ j, w j ⬝ᵥ (B j *ᵥ w j) ≤ K₀ * (v ⬝ᵥ (A *ᵥ v)))
    (h₁ : ∀ w : ∀ j, Fin (m j) → ℝ, (∑ j, I j *ᵥ w j) ⬝ᵥ (A *ᵥ ∑ j, I j *ᵥ w j) ≤
      K₁ * ∑ j, w j ⬝ᵥ (B j *ᵥ w j))
    {b x₀ x : Fin n → ℝ} {k : ℕ}
    (hx : IsPCGIterate A (TauCeti.additiveSchwarz I B)⁻¹ b x₀ k x) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤
      2 * ((√(K₀ * K₁) - 1) / (√(K₀ * K₁) + 1)) ^ k * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  have hterm (j : κ) (w : Fin (m j) → ℝ) : 0 ≤ w ⬝ᵥ (B j *ᵥ w) := by
    simpa only [star_trivial] using (hB j).posSemidef.dotProduct_mulVec_nonneg w
  rcases le_or_gt K₀ 0 with hK | hK
  · -- If `K₀ ≤ 0`, the form of `A` is nowhere positive, so both energy errors vanish.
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
  · have hApsd : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hA fun v ↦ by
      obtain ⟨w, -, hw⟩ := h₀ v
      rw [star_trivial]
      exact nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun j _ ↦ hterm j (w j)).trans hw) hK
    have hI : TauCeti.SpansSpace I :=
      TauCeti.spansSpace_iff.2 fun v ↦ (h₀ v).imp fun _ h ↦ h.1
    have hSinv := (TauCeti.additiveSchwarz_posDef hB hI).inv
    obtain ⟨hlo, hhi, -⟩ := TauCeti.additiveSchwarz_spectral_bounds hApsd hB h₀ h₁
    simpa only [div_inv_eq_mul, mul_comm K₁] using
      hx.energyNorm_sub_le hSinv (inv_pos.2 hK) hlo hhi

end Matrix
