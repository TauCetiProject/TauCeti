/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.MeanValue.DescentDirection
public import TauCeti.Analysis.Matrix.Nuclear
public import TauCeti.Analysis.Matrix.Polar.NewtonSchulz
import TauCeti.Analysis.Matrix.Polar.TraceDuality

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
* `Matrix.spectral_descent_polarFactor`: the polar factor attains the full nuclear norm in
  the trace pairing. The bound with `κ = ρ = 1` holds for any real step size.
* `Matrix.spectral_descent_polarFactor_nuclear_div`: choosing `η = ‖G‖₁ / L` guarantees a
  decrease of at least `‖G‖₁² / (2 L)` for `L > 0`.
* `Matrix.spectral_descent_muonDirection_five`: when every nonzero singular value of `G` is
  at least `‖G‖_F / 270`, five Muon steps give the bound with `κ = 17/25` and `ρ = 5/4`.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, arXiv:2409.20325,
  Proposition 5, for the polar direction.
* K. Jordan et al., *Muon: an optimizer for hidden layers in neural networks*, 2024,
  <https://kellerjordan.github.io/posts/muon/>, for the Muon direction.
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

variable {W G : Matrix m n ℝ}

/-- **Descent along the polar factor.** The trace pairing with the polar factor is exactly
`‖G‖₁`, so the quadratic upper bound holds even for a signed step size. -/
theorem spectral_descent_polarFactor (hL₀ : 0 ≤ L)
    (hG : ∀ Z, fderiv ℝ f W Z = (Gᵀ * Z).trace)
    (hf : ∀ y ∈ segment ℝ W (W - η • G.polarFactor), DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • G.polarFactor),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • G.polarFactor) ≤
      f W - η * nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin +
        L / 2 * η ^ 2 := by
  rw [sub_eq_add_neg] at hf hL ⊢
  refine (TauCeti.le_add_fderiv_add_of_lipschitz hf hL).trans ?_
  rw [map_neg, map_smul, smul_eq_mul, hG, ← conjTranspose_eq_transpose_of_trivial,
    trace_conjTranspose_mul_polarFactor, RCLike.ofReal_real_eq_id, id_eq, ← sub_eq_add_neg]
  gcongr _ + _ * ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg η)
    (pow_le_one₀ (norm_nonneg _) G.l2_opNorm_polarFactor_le_one)

/-- **Polar descent with step size `‖G‖₁ / L`.** For positive `L` the guaranteed decrease is
`‖G‖₁² / (2 L)`. For `L = 0` both the step and the claimed decrease vanish. -/
theorem spectral_descent_polarFactor_nuclear_div
    (hG : ∀ Z, fderiv ℝ f W Z = (Gᵀ * Z).trace)
    (hf : ∀ y ∈ segment ℝ W
      (W - (nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin / L) •
        G.polarFactor), DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W
      (W - (nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin / L) •
        G.polarFactor), ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - (nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin / L) •
      G.polarFactor) ≤ f W -
        nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin ^ 2 / (2 * L) := by
  rcases le_or_gt 0 L with hL₀ | hneg
  · have hc : nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin ≤
        fderiv ℝ f W G.polarFactor := by
      rw [hG, ← conjTranspose_eq_transpose_of_trivial, trace_conjTranspose_mul_polarFactor]
      exact le_rfl
    simpa using TauCeti.apply_sub_div_smul_le_of_le_fderiv_apply hL₀ (apply_nonneg _ _)
      G.l2_opNorm_polarFactor_le_one hc (by simpa using hf) (by simpa using hL)
  -- A negative bound forces the two endpoints to coincide.
  have hend := hL _ (right_mem_segment ℝ _ _)
  have he := hend.trans' (norm_nonneg (_ : Matrix m n ℝ →L[ℝ] ℝ))
  have hz := nonpos_of_mul_nonneg_right he hneg
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp hz)]
  exact (le_sub_self_iff _).mpr (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))

/-- **Descent along the five-step Muon direction.** When the nonzero singular values are at
least `‖G‖_F / 270`, the direction captures at least `17/25` of the nuclear norm and has spectral
norm at most `5/4`. -/
theorem spectral_descent_muonDirection_five (hη : 0 ≤ η) (hL₀ : 0 ≤ L)
    (hG : ∀ Z, fderiv ℝ f W Z = (Gᵀ * Z).trace)
    (hσ : ∀ i, G.toEuclideanLin.singularValues i ≠ 0 →
      (open scoped Matrix.Norms.Frobenius in ‖G‖) / 270 ≤ G.toEuclideanLin.singularValues i)
    (hf : ∀ y ∈ segment ℝ W (W - η • muonDirection 5 G), DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • muonDirection 5 G),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • muonDirection 5 G) ≤
      f W - η * (17 / 25) * nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) G.toEuclideanLin +
        L / 2 * η ^ 2 * (5 / 4) ^ 2 := by
  refine spectral_descent G hη hL₀ hG (opNorm_muonDirection_le 5 G) ?_ hf hL
  simpa only [RCLike.re_to_real, conjTranspose_eq_transpose_of_trivial] using
    mul_nuclear_le_re_trace_conjTranspose_mul_muonDirection_five hσ

end Matrix
