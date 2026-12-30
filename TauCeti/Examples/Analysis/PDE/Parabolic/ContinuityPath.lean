/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.SeparatedSolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave

/-!
# Separated solutions along the method-of-continuity path from `Δ` to `2 Δ`

The Cauchy problem `∂ₜu - aⁱʲ ∂ᵢ∂ⱼu - bⁱ ∂ᵢu - c u = f`, `u(·, 0) = g` on `ℝⁿ × [0, T]` is solved
in `C_b^{2+α,1+α/2}` by the method of continuity, starting from the heat operator `∂ₜ - Δ`
(`TauCeti.ParabolicC2HolderSpace.euclideanInitialDataCLE`). This file follows the simplest such
path, the scalar coefficients `a = θ I`, `1 ≤ θ ≤ 2`, from the heat operator to `∂ₜ - 2 Δ`, on
explicit solutions.

The solutions are separated maps `(x, t) ↦ exp (-μ t) g x`: when `θ Δg = -μ g`, the solution of
`∂ₜu - θ Δu = 0`, `u(·, 0) = g` is the separated map
(`TauCeti.ParabolicC2HolderSpace.euclideanInitialDataCLE_symm_zero_eq_separatedMap`), whose norm is
bounded through `max (1, μ)` alone (`TauCeti.ParabolicC2HolderSpace.norm_separatedMap_le`).

For the plane wave `g = cos ⟪ξ, ·⟫`, with `Δg = -‖ξ‖² g`, this gives the solutions
`u_θ(x, t) = exp (-θ ‖ξ‖² t) cos ⟪ξ, x⟫` of `∂ₜu - θ Δu = 0`, `u(·, 0) = cos ⟪ξ, ·⟫`, along the
whole path `1 ≤ θ ≤ 2`, and their norms are bounded uniformly in `θ` (in the namespace
`TauCeti.Examples.ParabolicContinuityPath`,
`exists_forall_euclideanInitialDataCLE_symm_apply_eq_and_norm_le`).
On the line with `ξ = 1` these are `e^{-θ t} cos x`, and at `θ = 2` the solution of
`∂ₜu - 2 ∂ₓ²u = 0`, `u(·, 0) = cos`, is `e^{-2t} cos x`. A uniform bound along the path is what
the a priori estimate of the method of continuity provides
(`TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanInitialDataCLE_symm_le`); here it is computed
directly on the solutions.

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004,
  Corollary 4.2.10 (the Cauchy problem in parabolic Hölder spaces by the method of continuity).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity).
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicContinuityPath

open Set Real ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal RealInnerProductSpace Laplacian

variable {α T : ℝ≥0} {hT : (0 : ℝ) < T}

section Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The plane waves along the method-of-continuity path.** Let `ξ ∈ ℝⁿ` and let
`g ∈ C_b^{2,α}(ℝⁿ)` be the plane wave `cos ⟪ξ, ·⟫`. Along the path of coefficients `a = θ I`,
`1 ≤ θ ≤ 2`, from the heat operator `∂ₜ - Δ` to `∂ₜ - 2 Δ`, the solution of `∂ₜu - θ Δu = 0`,
`u(·, 0) = g` is `exp (-θ ‖ξ‖² t) cos ⟪ξ, x⟫`, and the norms of these solutions in
`C_b^{2+α,1+α/2}(ℝⁿ × [0, T])` are bounded by one constant. -/
theorem exists_forall_euclideanInitialDataCLE_symm_apply_eq_and_norm_le (hα₀ : 0 < α)
    (hα₁ : α < 1) (ξ : EuclideanSpace ℝ ι) {g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ}
    (hg : ⇑g = fun x ↦ cos ⟪ξ, x⟫) :
    ∃ C : ℝ, ∀ (θ : ℝ) (hθ : θ ∈ Icc (1 : ℝ) 2),
      (∀ p : slab (E := EuclideanSpace ℝ ι) 0 T,
        (euclideanInitialDataCLE hα₀ hα₁ hT
            (fun i j ↦ HolderSpace.const ((θ • (1 : Matrix ι ι ℝ)) i j)) 0 0
            ⟨θ, one_pos.trans_le hθ.1,
              fun p ξ ↦ (HolderSpace.toQuadraticForm'_const_smul_one θ p ξ).ge⟩).symm (0, g) p =
          exp (-(θ * ‖ξ‖ ^ 2) * (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time) *
            cos ⟪ξ, (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space⟫) ∧
      ‖(euclideanInitialDataCLE hα₀ hα₁ hT
          (fun i j ↦ HolderSpace.const ((θ • (1 : Matrix ι ι ℝ)) i j)) 0 0
          ⟨θ, one_pos.trans_le hθ.1,
            fun p ξ ↦ (HolderSpace.toQuadraticForm'_const_smul_one θ p ξ).ge⟩).symm (0, g)‖ ≤
        C := by
  refine ⟨122472 * max 1 (2 * ‖ξ‖ ^ 2) ^ 2 * ‖g‖, fun θ hθ ↦ ?_⟩
  -- The plane wave is an eigenfunction: `θ Δg = -(θ ‖ξ‖²) g`.
  have hΔ : ∀ x, θ * Δ (⇑g) x = -(θ * ‖ξ‖ ^ 2) * g x := fun x ↦ by
    rw [hg, laplacian_cos_inner]
    ring
  rw [euclideanInitialDataCLE_symm_zero_eq_separatedMap hα₀ hα₁ (one_pos.trans_le hθ.1) hΔ]
  refine ⟨fun p ↦ by rw [separatedMap_apply, hg], ?_⟩
  have hμ : 0 ≤ θ * ‖ξ‖ ^ 2 := mul_nonneg (zero_le_one.trans hθ.1) (sq_nonneg _)
  refine (norm_separatedMap_le hα₁.le hμ g).trans ?_
  gcongr
  exact hθ.2

end Euclidean

end TauCeti.Examples.ParabolicContinuityPath
