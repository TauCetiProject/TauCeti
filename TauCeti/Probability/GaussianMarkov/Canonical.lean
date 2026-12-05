/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Canonical
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Coordinate
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Precision

import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Conditioning Gaussian vectors in canonical parametrization

The **canonical parametrization** `TauCeti.Probability.gaussianCanonical b Q = N(Q⁻¹ b, Q⁻¹)` of
a Gaussian vector on `ι → ℝ`, by a precision matrix `Q` and a linear term `b`, is the
parametrization in which Gaussian Markov random fields are naturally described: conditioning on a
block of coordinates keeps the canonical form, with parameters read off the blocks of `Q`.

## Main results

* `TauCeti.Probability.condDistrib_gaussianCanonical` — for `x ~ N_C(b, Q)` on `ι ⊕ ι'`, the
  conditional law of the `ι`-block given the `ι'`-block `y` is `N_C(b_ι - Q_{ιι'} y, Q_{ιι})`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.5, p. 26, and Lemma 2.1, p. 27.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The regression mean of `N(Q⁻¹ b, Q⁻¹)` given the second block `y`, written in the canonical
parameters: `v_ι - (Q_{ιι})⁻¹ Q_{ιι'} (y - v_{ι'}) = (Q_{ιι})⁻¹ (b_ι - Q_{ιι'} y)` for
`v = Q⁻¹ b`. -/
private theorem inv_mulVec_comp_inl_sub (b : ι ⊕ ι' → ℝ) {Q : Matrix (ι ⊕ ι') (ι ⊕ ι') ℝ}
    (hQ : Q.PosDef) (y : ι' → ℝ) :
    (Q⁻¹ *ᵥ b) ∘ Sum.inl - ((Q.toBlocks₁₁)⁻¹ * Q.toBlocks₁₂) *ᵥ (y - (Q⁻¹ *ᵥ b) ∘ Sum.inr) =
      (Q.toBlocks₁₁)⁻¹ *ᵥ (b ∘ Sum.inl - Q.toBlocks₁₂ *ᵥ y) := by
  -- the `ι`-block of `b = Q (Q⁻¹ b)`
  have hb : b ∘ Sum.inl = Q.toBlocks₁₁ *ᵥ ((Q⁻¹ *ᵥ b) ∘ Sum.inl) +
      Q.toBlocks₁₂ *ᵥ ((Q⁻¹ *ᵥ b) ∘ Sum.inr) := by
    rw [← Matrix.mulVec_comp_inl, Matrix.mulVec_nonsing_inv_mulVec hQ.det_pos.ne'.isUnit]
  rw [hb]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.nonsing_inv_mulVec_mulVec hQ.isUnit_det_toBlocks₁₁, ← Matrix.mulVec_mulVec]
  abel

/-- **Conditioning in canonical form.** For `x ~ N_C(b, Q)` on the split index set `ι ⊕ ι'` with
`Q` positive definite, the conditional law of the `ι`-block given the `ι'`-block `y` is
`N_C(b_ι - Q_{ιι'} y, Q_{ιι})`, almost everywhere for the law of the `ι'`-block. Either block may
be empty. -/
theorem condDistrib_gaussianCanonical (b : ι ⊕ ι' → ℝ) {Q : Matrix (ι ⊕ ι') (ι ⊕ ι') ℝ}
    (hQ : Q.PosDef) :
    ∀ᵐ y ∂(gaussianCanonical b Q).map (fun x ↦ x ∘ Sum.inr),
      condDistrib (fun x ↦ x ∘ Sum.inl) (fun x ↦ x ∘ Sum.inr) (gaussianCanonical b Q) y =
        gaussianCanonical (b ∘ Sum.inl - Q.toBlocks₁₂ *ᵥ y) Q.toBlocks₁₁ := by
  simp only [gaussianCanonical_eq_gaussianLaw]
  filter_upwards [condDistrib_gaussianLaw (Q⁻¹ *ᵥ b) hQ.inv.posSemidef] with y hy
  refine hy.trans ?_
  rw [EuclideanSpace.gaussianCondMean_inv _ hQ, Matrix.gaussianCondCov_inv hQ]
  congr 1
  rw [← inv_mulVec_comp_inl_sub b hQ y]
  ext i
  simp [Matrix.toLpLin_apply, Function.comp_def]

end TauCeti.Probability
