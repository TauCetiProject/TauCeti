/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.MeanValue.DescentDirection
public import TauCeti.Analysis.Matrix.Nuclear
public import TauCeti.Analysis.Matrix.Polar.Rectangular
import TauCeti.Analysis.Matrix.L2OpNorm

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
* `Matrix.spectral_descent_polarFactor`: the canonical polar factor `Matrix.polarFactor G` is
  such a direction with `κ = ρ = 1`, and `Matrix.spectral_descent_polarFactor_nuclear_div`: the
  step size `η = ‖G‖₁ / L` decreases `f` by at least `‖G‖₁² / (2 L)`, where both the step and the
  claimed decrease are `0` if `L = 0`.

These are the matrix forms of `TauCeti.norm_fderiv_eq_nuclear`, `TauCeti.spectral_descent` and
its polar-factor instances, for maps between Euclidean spaces.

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

/-- The polar factor of a real matrix has `ℓ²` operator norm at most `1`. -/
private theorem norm_polarFactor_le_one (G : Matrix m n ℝ) : ‖G.polarFactor‖ ≤ 1 := by
  rw [← opNorm_toEuclideanLin, toEuclideanLin_polarFactor]
  exact G.toEuclideanLin.opNorm_polarFactor_le_one

/-- The trace pairing of a real matrix with its polar factor is its nuclear norm. -/
private theorem trace_transpose_mul_polarFactor (G : Matrix m n ℝ) :
    (Gᵀ * G.polarFactor).trace =
      nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin := by
  have h := G.toEuclideanLin.trace_adjoint_comp_polarFactor
  rwa [← toEuclideanLin_polarFactor, trace_adjoint_comp_toEuclideanLin,
    conjTranspose_eq_transpose_of_trivial] at h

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

/-- **Steepest descent along the polar factor of a matrix.** Let `G` be the gradient of `f` at
`W` for the trace pairing, `fderiv ℝ f W Z = tr (Gᵀ Z)`, and let the derivative of `f` be
`L`-Lipschitz, with `L ≥ 0`, along the segment from `W` to `W - η U_G`, where
`U_G = Matrix.polarFactor G` and `η ≥ 0`. Then `f (W - η U_G) ≤ f W - η ‖G‖₁ + (L / 2) η²`. -/
theorem spectral_descent_polarFactor (G : Matrix m n ℝ) {W : Matrix m n ℝ} (hη : 0 ≤ η)
    (hL₀ : 0 ≤ L) (hG : ∀ Z, fderiv ℝ f W Z = (Gᵀ * Z).trace)
    (hf : ∀ y ∈ segment ℝ W (W - η • G.polarFactor), DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • G.polarFactor),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • G.polarFactor) ≤
      f W - η * nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin +
        L / 2 * η ^ 2 := by
  have hκ : 1 * nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin ≤
      (Gᵀ * G.polarFactor).trace := by
    rw [one_mul, trace_transpose_mul_polarFactor]
  simpa using G.spectral_descent hη hL₀ hG (norm_polarFactor_le_one G) hκ hf hL

/-- **Steepest descent for matrices with step size `‖G‖₁ / L`.** Let `G` be the gradient of `f`
at `W` for the trace pairing, `fderiv ℝ f W Z = tr (Gᵀ Z)`, and let the derivative of `f` be
`L`-Lipschitz, with `L ≥ 0`, along the segment from `W` to `W - (‖G‖₁ / L) U_G`, where
`U_G = Matrix.polarFactor G`. Then this step decreases `f` by at least `‖G‖₁² / (2 L)`. When
`L = 0`, both the step and the claimed decrease are `0`. -/
theorem spectral_descent_polarFactor_nuclear_div (G : Matrix m n ℝ) {W : Matrix m n ℝ}
    (hL₀ : 0 ≤ L)
    (hG : ∀ Z, fderiv ℝ f W Z = (Gᵀ * Z).trace)
    (hf : ∀ y ∈ segment ℝ W
        (W - (nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin / L) •
          G.polarFactor),
      DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W
        (W - (nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin / L) •
          G.polarFactor),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - (nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin / L) •
        G.polarFactor) ≤
      f W - nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin ^ 2 / (2 * L) := by
  have hc : nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin ≤
      fderiv ℝ f W G.polarFactor := by
    rw [hG, trace_transpose_mul_polarFactor]
  simpa using TauCeti.apply_sub_div_smul_le_of_le_fderiv_apply hL₀ (apply_nonneg _ _)
    (norm_polarFactor_le_one G) hc (by simpa using hf) (by simpa using hL)

end Matrix
