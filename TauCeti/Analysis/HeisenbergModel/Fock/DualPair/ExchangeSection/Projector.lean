/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.ExchangeSection
public import TauCeti.LinearAlgebra.Matrix.Hermitian.FrameProjector

/-!
# The exchange section at projected frames

The exchange section `TauCeti.Fock.exchangeSection` at a family `x` of frames is used at the frames
`y_w = P(x_w) X`, where `P(Y) = Matrix.frameProjectorWith g J Y` is the projection to the span of
`Y`, orthogonal for the sign matrix `J`, with a function `g` in the place of the inversion of the
Gram matrix. If `g` inverts the Gram matrices of the frames at which the bump function `σ` does not
vanish, then the frames `y_w` may be computed from any other frames `x_w` with the same spans at
which `g` inverts the Gram matrices.

## Main results

* `TauCeti.Fock.exchangeSection_frameProjectorWith_mul_right`: the projections along `x_w c_w` may
  be replaced by those along `x_w`, for invertible `c_w`.

## Provenance

Adapted from `New.Exchange.exchangeSection_frameProjection_mul` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which is the case of the frame `X = (1, 0)`.
-/

public section

open Matrix

namespace TauCeti.Fock

variable {R C Q T : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] [Fintype Q]
  [DecidableEq Q] [Fintype T] [DecidableEq T] {ε : R → ℤˣ} {ε' : C → ℤˣ}

/-- **The exchange section depends on the frames defining the projections only through their
spans.** Let `g` invert the Gram matrices of the frames at which `σ` does not vanish, and those of
the frames `x_w`. For invertible `c_w`, the exchange section at the frames `x_w c_w` does not change
when the projections of `X` along `x_w c_w` are replaced by those along `x_w`. -/
theorem exchangeSection_frameProjectorWith_mul_right (γ γ' : T → ℤ) {σ : Matrix R Q ℂ → ℝ}
    {g : Matrix Q Q ℂ → Matrix Q Q ℂ}
    (hσ : ∀ Y, σ Y ≠ 0 → g (Yᴴ * signMatrix ε * Y) = (Yᴴ * signMatrix ε * Y)⁻¹)
    (k : Matrix R Q ℂ → unitaryGroup ε) (φ : T → Matrix R Q ℂ → ℂ)
    (ξ : FockSpace (blockSign T (pairSigns ε ε'))) (X : Matrix R Q ℂ) {x : T → Matrix R Q ℂ}
    (hx : ∀ w, g ((x w)ᴴ * signMatrix ε * x w) = ((x w)ᴴ * signMatrix ε * x w)⁻¹)
    {c : T → Matrix Q Q ℂ} (hc : ∀ w, IsUnit (c w)) :
    exchangeSection γ γ' σ k φ ξ
        (fun w ↦ frameProjectorWith g (signMatrix ε) (x w * c w) * X) (fun w ↦ x w * c w) =
      exchangeSection γ γ' σ k φ ξ
        (fun w ↦ frameProjectorWith g (signMatrix ε) (x w) * X) (fun w ↦ x w * c w) := by
  by_cases h : ∀ w, g ((x w * c w)ᴴ * signMatrix ε * (x w * c w)) =
      ((x w * c w)ᴴ * signMatrix ε * (x w * c w))⁻¹
  · congr 1
    funext w
    rw [frameProjectorWith_mul_right (hx w) (by simpa only [conjTranspose_mul] using h w) (hc w)]
  -- Otherwise `σ` vanishes at all unitary translates of one frame `x_w c_w`, as they have the same
  -- Gram matrix, and both sides are zero.
  push Not at h
  obtain ⟨w, hw⟩ := h
  have h_zero (u : unitaryGroup ε) :
      σ ((((u⁻¹ : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ) * (x w * c w)) = 0 := by
    by_contra h_ne
    refine hw ?_
    simpa only [conjTranspose_mul, Matrix.mul_assoc,
      unitaryGroupOf.conjTranspose_mul_mul_mul_cancel] using hσ _ h_ne
  simp only [exchangeSection_def]
  rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h_zero]; simp),
    Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h_zero]; simp), zero_smul, zero_smul]

end TauCeti.Fock
