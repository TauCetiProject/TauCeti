/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Diagonal
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Real Cauchy–Riemann operators on the disc with a diagonal boundary condition

Let `D` be the open unit disc, `0 < α < 1`, `ι` a finite index type and `k : ι → ℤ`. On the
closed subspace `X_k` of `C^{1,α}(D, ι → ℂ)` of the maps whose boundary values lie in the diagonal
totally real subspaces `⊕ᵢ e^{i kᵢ θ/2} ℝ` (`TauCeti.rotatingLinePiSubspace`), consider, for a
coefficient `B ∈ C^{0,α}(D, ℂ^ι →L[ℝ] ℂ^ι)`, the operator

`u ↦ ∂u/∂(conj z) + B u : X_k → C^{0,α}(D, ι → ℂ)`
(`TauCeti.rotatingLinePiRealCauchyRiemannL`).

In the trivialization `D × ℂ^ι`, a real linear Cauchy–Riemann operator on the trivial bundle is the
Cauchy–Riemann operator plus a real-linear zero-order term, so these are the real linear
Cauchy–Riemann operators on `D × ℂ^ι` with Hölder coefficients and the boundary loop
`⊕ᵢ e^{i kᵢ θ/2} ℝ` of Maslov index `μ = ∑ i, k i`. The coefficient `B` is arbitrary: it need not be
small, nor complex linear.

**The Riemann–Roch formula.** Each such operator is Fredholm
(`TauCeti.isFredholm_rotatingLinePiRealCauchyRiemannL`) of index `n + ∑ i, k i = n χ(D) + μ`, for
`n` the cardinality of `ι` (`TauCeti.index_rotatingLinePiRealCauchyRiemannL`). The zero-order term
`u ↦ B u` is a compact operator from `C^{1,α}(D, ι → ℂ)` to `C^{0,α}(D, ι → ℂ)`
(`TauCeti.CkHolderSpaceOn.isCompactOperator_wirtingerPerturbationL_zero_left`), because the
inclusion `C^{1,α}(D) → C^{0,α}(D)` is compact. So the operator is a compact perturbation of the
Cauchy–Riemann operator on `X_k`, whose Fredholm property and index
(`TauCeti.index_rotatingLinePiConjWirtingerDerivL`) it inherits.

The kernel and the cokernel themselves depend on `B`; only their difference is fixed. For `ι` a
singleton, `k = 0` and the constant coefficient `B = -c • id` with `c ≠ 0` real, the operator
`u ↦ ∂u/∂(conj z) - c u` has the solution `u = exp (c (z + conj z))`, which is real on the boundary
circle. It is not constant, unlike the solutions of `∂u/∂(conj z) = 0` with real boundary values.

## Main declarations

* `TauCeti.rotatingLinePiRealCauchyRiemannL`: the operator `u ↦ ∂u/∂(conj z) + B u` on `X_k`.
* `TauCeti.isFredholm_rotatingLinePiRealCauchyRiemannL`,
  `TauCeti.index_rotatingLinePiRealCauchyRiemannL`: it is Fredholm of index `n + ∑ i, k i`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix C (Theorem C.1.10, the Riemann–Roch theorem for
  real linear Cauchy–Riemann operators on the disc).
-/

public section

noncomputable section

namespace TauCeti

open Metric CkHolderSpaceOn
open scoped NNReal

variable {ι : Type*} [Fintype ι] {k : ι → ℤ} {α : ℝ≥0}

/-! ### The operator -/

variable (k α) in
/-- The real Cauchy–Riemann operator `u ↦ ∂u/∂(conj z) + B u` on the closed subspace `X_k` of
`C^{1,α}(D, ι → ℂ)` of the maps with boundary values in `⊕ᵢ e^{i kᵢ θ/2} ℝ`, with values in
`C^{0,α}(D, ι → ℂ)`, for the open unit disc `D`, a real-linear coefficient
`B ∈ C^{0,α}(D, ℂ^ι →L[ℝ] ℂ^ι)` and `α ≤ 1`. -/
def rotatingLinePiRealCauchyRiemannL (hα : α ≤ 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) :
    rotatingLinePiSubspace k α →L[ℝ] HolderSpace α (unitBallOpens ℂ) (ι → ℂ) :=
  rotatingLinePiConjWirtingerDerivL k α +
    wirtingerPerturbationL (unitBallOpens ℂ) (ι → ℂ) (convex_unitBallOpens ℂ) hα 0 B ∘L
      (rotatingLinePiSubspace k α).subtypeL

/-- The values of the real Cauchy–Riemann operator: `∂u/∂(conj z) + B u` at each point of the
disc. -/
@[simp]
theorem rotatingLinePiRealCauchyRiemannL_apply (hα : α ≤ 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) (u : rotatingLinePiSubspace k α)
    (z : unitBallOpens ℂ) :
    rotatingLinePiRealCauchyRiemannL k α hα B u z =
      conjWirtingerDerivL α (unitBallOpens ℂ) (ι → ℂ) u z +
        B z ((u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ)) z) := by
  simp [rotatingLinePiRealCauchyRiemannL]

/-- Without a zero-order term the real Cauchy–Riemann operator is the Cauchy–Riemann operator. -/
@[simp]
theorem rotatingLinePiRealCauchyRiemannL_zero (hα : α ≤ 1) :
    rotatingLinePiRealCauchyRiemannL k α hα 0 = rotatingLinePiConjWirtingerDerivL k α :=
  ContinuousLinearMap.ext fun u ↦ HolderSpace.ext fun z ↦ by simp

/-! ### The Riemann–Roch formula on the disc -/

/-- The real Cauchy–Riemann operator differs from the Cauchy–Riemann operator by the compact
zero-order term `u ↦ B u`. -/
private theorem isCompactOperator_rotatingLinePiRealCauchyRiemannL_sub (hα1 : α < 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) :
    IsCompactOperator (rotatingLinePiRealCauchyRiemannL k α hα1.le B -
      rotatingLinePiConjWirtingerDerivL k α) := by
  have hD : TotallyBounded (unitBallOpens ℂ : Set ℂ) := by
    rw [coe_unitBallOpens]
    exact (isCompact_closedBall (0 : ℂ) 1).totallyBounded.subset ball_subset_closedBall
  rw [rotatingLinePiRealCauchyRiemannL, add_sub_cancel_left, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_wirtingerPerturbationL_zero_left (convex_unitBallOpens ℂ) hD hα1
    B).comp_clm _

/-- **Real Cauchy–Riemann operators with a diagonal boundary condition are Fredholm.** For every
`k : ι → ℤ`, `0 < α < 1` and every coefficient `B ∈ C^{0,α}(D, ℂ^ι →L[ℝ] ℂ^ι)`, the operator
`u ↦ ∂u/∂(conj z) + B u : X_k → C^{0,α}(D, ι → ℂ)` is a Fredholm operator. -/
theorem isFredholm_rotatingLinePiRealCauchyRiemannL (hα0 : 0 < α) (hα1 : α < 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) :
    (rotatingLinePiRealCauchyRiemannL k α hα1.le B).IsFredholm := by
  rw [← add_sub_cancel (rotatingLinePiConjWirtingerDerivL k α)
    (rotatingLinePiRealCauchyRiemannL k α hα1.le B)]
  exact (isFredholm_rotatingLinePiConjWirtingerDerivL hα0 hα1).add_of_isCompactOperator
    (isCompactOperator_rotatingLinePiRealCauchyRiemannL_sub hα1 B)

/-- **The Riemann–Roch formula on the disc for real Cauchy–Riemann operators.** For every
`k : ι → ℤ`, `0 < α < 1` and every coefficient `B ∈ C^{0,α}(D, ℂ^ι →L[ℝ] ℂ^ι)`, the Fredholm index
of `u ↦ ∂u/∂(conj z) + B u : X_k → C^{0,α}(D, ι → ℂ)` is `n + ∑ i, k i = n χ(D) + μ`, for the rank
`n` of `ℂ^ι`, the Euler characteristic `χ(D) = 1` and the Maslov index `μ = ∑ i, k i` of the
boundary loop `⊕ᵢ e^{i kᵢ θ/2} ℝ`. -/
theorem index_rotatingLinePiRealCauchyRiemannL (hα0 : 0 < α) (hα1 : α < 1)
    (B : HolderSpace α (unitBallOpens ℂ) ((ι → ℂ) →L[ℝ] ι → ℂ)) :
    (rotatingLinePiRealCauchyRiemannL k α hα1.le B).index = Fintype.card ι + ∑ i, k i := by
  rw [← index_rotatingLinePiConjWirtingerDerivL (k := k) hα0 hα1, ← add_sub_cancel
    (rotatingLinePiConjWirtingerDerivL k α) (rotatingLinePiRealCauchyRiemannL k α hα1.le B)]
  exact ContinuousLinearMap.index_add_of_isCompactOperator
    (isFredholm_rotatingLinePiConjWirtingerDerivL hα0 hα1)
    (isCompactOperator_rotatingLinePiRealCauchyRiemannL_sub hα1 B)

end TauCeti
