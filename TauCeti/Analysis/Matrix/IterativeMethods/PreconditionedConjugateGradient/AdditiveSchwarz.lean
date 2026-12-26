/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.AdditiveSchwarz
public import TauCeti.Analysis.Matrix.IterativeMethods.PreconditionedConjugateGradient
import TauCeti.Analysis.Matrix.IterativeMethods.PreconditionedConjugateGradient.Convergence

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
p. 176, with Theorem 7.1.20). For positive semidefinite `A` and positive definite local matrices
`Bⱼ`, if every `v` has a decomposition `v = ∑ⱼ Iⱼ vⱼ` with `∑ⱼ vⱼᵀ Bⱼ vⱼ ≤ K₀ vᵀ A v` and every
decomposition satisfies `vᵀ A v ≤ K₁ ∑ⱼ vⱼᵀ Bⱼ vⱼ`, then every `k`-th preconditioned conjugate
gradient iterate whose preconditioner matrix is the inverse of `B = ∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ` satisfies
`‖x - A⁻¹ b‖_A ≤ 2 ((√κ - 1)/(√κ + 1))^k ‖x₀ - A⁻¹ b‖_A` with `κ = K₀ K₁`.

No sign condition on `K₀` is needed: on a nonzero space the first hypothesis forces `K₀ > 0`, and
on the zero space both sides vanish. -/
theorem IsPCGIterate.energyNorm_sub_le_additiveSchwarz {A : Matrix (Fin n) (Fin n) ℝ}
    {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ} {B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ}
    (hA : A.PosSemidef) (hB : ∀ j, (B j).PosDef) {K₀ K₁ : ℝ}
    (h₀ : ∀ v : Fin n → ℝ, ∃ w : ∀ j, Fin (m j) → ℝ, v = ∑ j, I j *ᵥ w j ∧
      ∑ j, w j ⬝ᵥ (B j *ᵥ w j) ≤ K₀ * (v ⬝ᵥ (A *ᵥ v)))
    (h₁ : ∀ w : ∀ j, Fin (m j) → ℝ, (∑ j, I j *ᵥ w j) ⬝ᵥ (A *ᵥ ∑ j, I j *ᵥ w j) ≤
      K₁ * ∑ j, w j ⬝ᵥ (B j *ᵥ w j))
    {b x₀ x : Fin n → ℝ} {k : ℕ}
    (hx : IsPCGIterate A (TauCeti.additiveSchwarz I B)⁻¹ b x₀ k x) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤
      2 * ((√(K₀ * K₁) - 1) / (√(K₀ * K₁) + 1)) ^ k * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  have hI : TauCeti.SpansSpace I :=
    TauCeti.spansSpace_iff.2 fun v ↦ (h₀ v).imp fun _ h ↦ h.1
  have hSinv := (TauCeti.additiveSchwarz_posDef hB hI).inv
  obtain ⟨hlo, hhi, -⟩ := TauCeti.additiveSchwarz_spectral_bounds hA hB h₀ h₁
  rcases le_or_gt K₀ 0 with hK | hK
  · -- A nonpositive `K₀` leaves no room for a nonzero vector, whose least local energy
    -- `vᵀ B⁻¹ v` is positive, so both energy errors vanish.
    have hzero (v : Fin n → ℝ) : v = 0 := by
      by_contra hv
      obtain ⟨w, hw, hE⟩ := h₀ v
      have hmin := (TauCeti.isLeast_inv_additiveSchwarz hB hI v).1.2 ⟨w, hw, rfl⟩
      have hpos := hSinv.dotProduct_mulVec_pos hv
      have hAv := hA.dotProduct_mulVec_nonneg v
      rw [star_trivial] at hpos hAv
      nlinarith
    rw [hzero (x - _), hzero (x₀ - _), energyNorm_zero, mul_zero]
  · simpa only [div_inv_eq_mul, mul_comm K₁] using
      hx.energyNorm_sub_le hSinv (inv_pos.2 hK) hlo hhi

end Matrix
