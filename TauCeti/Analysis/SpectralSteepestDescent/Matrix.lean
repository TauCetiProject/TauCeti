/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.MeanValue.DescentDirection
public import TauCeti.Analysis.Matrix.Nuclear

/-!
# Steepest descent for real matrices under the spectral norm

This file states spectral steepest descent in matrix coordinates. A real function `f` on
`Matrix m n ℝ` is differentiated for the `ℓ²` operator norm (the spectral norm, the scoped
instance `Matrix.Norms.L2Operator`), which is the norm in which the Muon optimizer takes its
steps. Its gradient at `W` for the trace pairing is a matrix `G` with
`fderiv ℝ f W Z = tr (Gᵀ Z)` for every `Z`. As in
`TauCeti.Analysis.Matrix.Nuclear`, the nuclear norm `‖G‖₁` of `G` is the nuclear seminorm of
`G.toEuclideanLin`.

* `Matrix.norm_fderiv_eq_nuclear`: the dual norm of the derivative is `‖G‖₁`, the case of a real
  derivative of `Matrix.norm_eq_nuclear_of_forall_apply_eq_trace_conjTranspose_mul`.
* `Matrix.spectral_descent`: if the derivative of `f` is `L`-Lipschitz, with `L ≥ 0`, along the
  segment from `W` to `W - η D`, then every `D` with `‖D‖ ≤ ρ` and `κ ‖G‖₁ ≤ tr (Gᵀ D)`
  satisfies `f (W - η D) ≤ f W - η κ ‖G‖₁ + (L / 2) η² ρ²` for every step size `η ≥ 0`.

These are the matrix forms of `TauCeti.norm_fderiv_eq_nuclear` and `TauCeti.spectral_descent`,
for maps between Euclidean spaces.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, arXiv:2409.20325,
  Proposition 5.
-/

public section

open TauCeti.UnitarilyInvariantSeminorm
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {f : Matrix m n ℝ → ℝ} {L η : ℝ}

/-- **The dual norm of the derivative is the nuclear norm.** If `G` is the gradient of `f` at `W`
for the trace pairing, `fderiv ℝ f W Z = tr (Gᵀ Z)`, then the norm of `fderiv ℝ f W`, dual to
the `ℓ²` operator norm, is the nuclear norm `‖G‖₁`. -/
theorem norm_fderiv_eq_nuclear (G : Matrix m n ℝ) {W : Matrix m n ℝ}
    (hG : ∀ Z, fderiv ℝ f W Z = (Gᵀ * Z).trace) :
    ‖fderiv ℝ f W‖ =
      nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin :=
  G.norm_eq_nuclear_of_forall_apply_eq_trace_conjTranspose_mul fun Z ↦ by
    rw [hG, conjTranspose_eq_transpose_of_trivial]

/-- **Spectral steepest descent for matrices.** Let `G` be the gradient of `f` at `W` for the
trace pairing, `fderiv ℝ f W Z = tr (Gᵀ Z)`, and let the derivative of `f` be `L`-Lipschitz, with
`L ≥ 0`, along the segment from `W` to `W - η D`, for a step size `η ≥ 0`. If the `ℓ²` operator
norm of `D` is at most `ρ` and `κ ‖G‖₁ ≤ tr (Gᵀ D)`, then
`f (W - η D) ≤ f W - η κ ‖G‖₁ + (L / 2) η² ρ²`. -/
theorem spectral_descent (G : Matrix m n ℝ) {W D : Matrix m n ℝ} {κ ρ : ℝ} (hη : 0 ≤ η)
    (hL₀ : 0 ≤ L) (hG : ∀ Z, fderiv ℝ f W Z = (Gᵀ * Z).trace) (hD : ‖D‖ ≤ ρ)
    (hκ : κ * nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin ≤
      (Gᵀ * D).trace)
    (hf : ∀ y ∈ segment ℝ W (W - η • D), DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • D), ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • D) ≤
      f W - η * κ * nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin +
        L / 2 * η ^ 2 * ρ ^ 2 := by
  have h := TauCeti.apply_sub_smul_le_of_le_fderiv_apply
    (c := κ * nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin)
    hη hL₀ hD (by rwa [hG]) hf hL
  linarith

end Matrix
