/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Precision
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.HasCondDistrib
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.SchurComplement
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Gaussian vectors in canonical parametrization

A Gaussian vector indexed by a finite type `ι` is a random point of `ι → ℝ`. This file reads
Mathlib's `multivariateGaussian` on `EuclideanSpace ℝ ι` in coordinates, as the law
`TauCeti.Probability.gaussianLaw μ S` with mean `μ` and covariance `S`, and introduces the
**canonical parametrization** `N_C(b, Q) = N(Q⁻¹ b, Q⁻¹)` by a precision matrix `Q` and a linear
term `b`, the parametrization in which Gaussian Markov random fields are naturally described: the
density is proportional to `exp (-xᵀ Q x / 2 + bᵀ x)`, and conditioning on a block of coordinates
keeps the canonical form, with parameters read off the blocks of `Q`.

## Main definitions

* `TauCeti.Probability.gaussianLaw μ S` — the Gaussian law `N(μ, S)` on `ι → ℝ`;
* `TauCeti.Probability.gaussianCanonical b Q` — the law `N_C(b, Q) = N(Q⁻¹ b, Q⁻¹)`.

## Main results

* `TauCeti.Probability.integral_eval_gaussianLaw`,
  `TauCeti.Probability.covariance_eval_gaussianLaw` and
  `TauCeti.Probability.integral_eval_gaussianCanonical` — the coordinate means and covariances
  of `N(μ, S)`, and the coordinate means `Q⁻¹ b` of `N_C(b, Q)`;
* `TauCeti.Probability.gaussianLaw_zero_right` — `N(μ, 0)` is the point mass at `μ`;
* `TauCeti.Probability.gaussianLaw_eq_withDensity` — the density of `N(μ, S)` on `ι → ℝ` for
  positive definite `S`;
* `TauCeti.Probability.gaussianCanonical_eq_withDensity` — the canonical density
  `(2π)^{-n/2} (det Q)^{1/2} exp(-bᵀQ⁻¹b/2) exp(-xᵀQx/2 + bᵀx)`;
* `TauCeti.Probability.condDistrib_gaussianCanonical` — for `x ~ N_C(b, Q)` on `ι ⊕ ι'`, the
  conditional law of the `ι`-block given the `ι'`-block `y` is `N_C(b_ι - Q_{ιι'} y, Q_{ιι})`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Definition 2.2, p. 27, Theorem 2.5, p. 26, and Lemma 2.1, p. 27.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Gaussian law** `N(μ, S)` on `ι → ℝ`: Mathlib's `multivariateGaussian` on
`EuclideanSpace ℝ ι`, read in coordinates. As for `multivariateGaussian`, it is the point mass at
`μ` when `S` is not positive semidefinite. -/
def gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp

/-- The defining formula of `TauCeti.Probability.gaussianLaw`. -/
theorem gaussianLaw_def (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    gaussianLaw μ S = (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp :=
  (rfl)

instance (μ : ι → ℝ) (S : Matrix ι ι ℝ) : IsGaussian (gaussianLaw μ S) :=
  isGaussian_map_equiv (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ)

/-- Reading a vector of law `N(μ, S)` on `ι → ℝ` in `EuclideanSpace ℝ ι` gives
`multivariateGaussian`. -/
@[simp]
theorem map_toLp_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    (gaussianLaw μ S).map (WithLp.toLp 2) = multivariateGaussian (WithLp.toLp 2 μ) S := by
  rw [gaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop),
    show WithLp.toLp 2 ∘ WithLp.ofLp = id from funext (WithLp.toLp_ofLp 2), Measure.map_id]

/-- Each coordinate of `N(μ, S)` has as mean the matching coordinate of `μ`. No hypothesis on
`S` is needed. -/
@[simp]
theorem integral_eval_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂gaussianLaw μ S = μ i := by
  rw [gaussianLaw_def, integral_map (by fun_prop) (continuous_apply i).aestronglyMeasurable]
  exact integral_eval_multivariateGaussian _ S i

/-- For positive semidefinite `S`, the coordinates `x i` and `x j` of `N(μ, S)` have covariance
`S i j`. -/
theorem covariance_eval_gaussianLaw (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i j : ι) : cov[fun x ↦ x i, fun x ↦ x j; gaussianLaw μ S] = S i j := by
  rw [gaussianLaw_def, covariance_map (continuous_apply i).aestronglyMeasurable
    (continuous_apply j).aestronglyMeasurable (by fun_prop)]
  exact covariance_eval_multivariateGaussian hS i j

/-- The Gaussian law with zero covariance is the point mass at its mean. -/
@[simp]
theorem gaussianLaw_zero_right (μ : ι → ℝ) : gaussianLaw μ 0 = Measure.dirac μ := by
  rw [gaussianLaw_def, multivariateGaussian_zero_right, Measure.map_dirac' (by fun_prop)]

/-- **The density of a nondegenerate Gaussian law on `ι → ℝ`.** For positive definite `S`,
`N(μ, S)` is Lebesgue measure with density
`(2π)^{-n/2} (det S)^{-1/2} exp(-(x - μ)ᵀ S⁻¹ (x - μ) / 2)`, where `n = card ι`. -/
theorem gaussianLaw_eq_withDensity (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianLaw μ S = volume.withDensity fun x ↦ ENNReal.ofReal
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        exp (-((x - μ) ⬝ᵥ S⁻¹ *ᵥ (x - μ)) / 2)) := by
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)).map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm =
      volume :=
    (PiLp.volume_preserving_ofLp ι).map_eq
  rw [gaussianLaw_def, multivariateGaussian_eq_withDensity hS, ← MeasurableEquiv.coe_toLp_symm,
    MeasurableEquiv.map_withDensity, hvol]
  congr 1
  funext x
  have hinner : ⟪WithLp.toLp 2 x - WithLp.toLp 2 μ,
      S⁻¹.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 μ)⟫ = (x - μ) ⬝ᵥ S⁻¹ *ᵥ (x - μ) := by
    rw [← WithLp.toLp_sub, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.toLpLin_apply, dotProduct_comm]
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply, multivariateGaussianPDF_def,
    multivariateGaussianPDFReal_def, hinner]

/-- The Gaussian law in **canonical parametrization**, `N_C(b, Q) = N(Q⁻¹ b, Q⁻¹)`, with precision
matrix `Q` and linear term `b`. It is meant for positive definite `Q`; at a singular `Q` Mathlib's
junk value `Q⁻¹ = 0` makes it the point mass at `0`. -/
def gaussianCanonical (b : ι → ℝ) (Q : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  gaussianLaw (Q⁻¹ *ᵥ b) Q⁻¹

/-- The defining formula of `TauCeti.Probability.gaussianCanonical`. -/
theorem gaussianCanonical_def (b : ι → ℝ) (Q : Matrix ι ι ℝ) :
    gaussianCanonical b Q = gaussianLaw (Q⁻¹ *ᵥ b) Q⁻¹ :=
  (rfl)

instance (b : ι → ℝ) (Q : Matrix ι ι ℝ) : IsGaussian (gaussianCanonical b Q) := by
  rw [gaussianCanonical_def]
  infer_instance

/-- Each coordinate of `N_C(b, Q)` has as mean the matching coordinate of `Q⁻¹ b`. -/
@[simp]
theorem integral_eval_gaussianCanonical (b : ι → ℝ) (Q : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂gaussianCanonical b Q = (Q⁻¹ *ᵥ b) i := by
  rw [gaussianCanonical_def, integral_eval_gaussianLaw]

/-- A Gaussian law with invertible precision `Q` is in canonical form with linear term `Q μ`. -/
theorem gaussianLaw_inv_eq_gaussianCanonical (μ : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : IsUnit Q.det) :
    gaussianLaw μ Q⁻¹ = gaussianCanonical (Q *ᵥ μ) Q := by
  rw [gaussianCanonical_def, Matrix.nonsing_inv_mulVec_mulVec hQ]

/-- **The canonical density.** For positive definite `Q`, `N_C(b, Q)` is Lebesgue measure with
density `(2π)^{-n/2} (det Q)^{1/2} exp(-bᵀQ⁻¹b/2) exp(-xᵀQx/2 + bᵀx)`, where `n = card ι`. -/
theorem gaussianCanonical_eq_withDensity (b : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    gaussianCanonical b Q = volume.withDensity fun x ↦ ENNReal.ofReal
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * √Q.det *
        exp (-(b ⬝ᵥ Q⁻¹ *ᵥ b) / 2) * exp (-(x ⬝ᵥ Q *ᵥ x) / 2 + b ⬝ᵥ x)) := by
  have hdet : IsUnit Q.det := hQ.det_pos.ne'.isUnit
  rw [gaussianCanonical_def, gaussianLaw_eq_withDensity _ hQ.inv]
  congr 1
  funext x
  congr 1
  have hsym : Qᵀ = Q := hQ.isHermitian.eq
  have hQm : Q *ᵥ (Q⁻¹ *ᵥ b) = b := Matrix.mulVec_nonsing_inv_mulVec hdet b
  have hquad : (x - Q⁻¹ *ᵥ b) ⬝ᵥ Q *ᵥ (x - Q⁻¹ *ᵥ b) =
      x ⬝ᵥ Q *ᵥ x - 2 * b ⬝ᵥ x + b ⬝ᵥ Q⁻¹ *ᵥ b := by
    have hcross : (Q⁻¹ *ᵥ b) ⬝ᵥ Q *ᵥ x = b ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hQm]
    rw [Matrix.mulVec_sub, hQm, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, hcross, dotProduct_comm x b, dotProduct_comm (Q⁻¹ *ᵥ b) b]
    ring
  have hdetinv : (Q⁻¹).det ^ (-(1 : ℝ) / 2) = √Q.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hQ.det_pos.le,
      ← Real.rpow_neg hQ.det_pos.le, Real.sqrt_eq_rpow]
    norm_num
  rw [Matrix.nonsing_inv_nonsing_inv _ hdet, hquad, hdetinv, mul_assoc _ (exp _), ← exp_add]
  congr 2
  ring

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- **Conditioning a Gaussian vector on a block.** For `x ~ N(μ, S)` on the split index set
`ι ⊕ ι'` with `S` positive semidefinite, the conditional law of the `ι`-block given the
`ι'`-block `y` is Gaussian with the regression mean `EuclideanSpace.gaussianCondMean` and the
Schur complement `Matrix.gaussianCondCov`, almost everywhere for the law of the `ι'`-block. -/
theorem condDistrib_gaussianLaw (μ : ι ⊕ ι' → ℝ) {S : Matrix (ι ⊕ ι') (ι ⊕ ι') ℝ}
    (hS : S.PosSemidef) :
    ∀ᵐ y ∂(gaussianLaw μ S).map (fun x ↦ x ∘ Sum.inr),
      condDistrib (fun x ↦ x ∘ Sum.inl) (fun x ↦ x ∘ Sum.inr) (gaussianLaw μ S) y =
        gaussianLaw
          (WithLp.ofLp (EuclideanSpace.gaussianCondMean (WithLp.toLp 2 μ) S (WithLp.toLp 2 y)))
          S.gaussianCondCov := by
  -- Tau Ceti's conditioning of `multivariateGaussian` on `EuclideanSpace ℝ (ι ⊕ ι')`, as a
  -- `HasCondDistrib` statement, is transported to coordinates on both sides.
  have hX : HasLaw (WithLp.toLp 2) (multivariateGaussian (WithLp.toLp 2 μ) S) (gaussianLaw μ S) :=
    ⟨by fun_prop, map_toLp_gaussianLaw _ _⟩
  have hC : HasCondDistrib (fun x ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)).2)
      (EuclideanSpace.gaussianCondKernel (WithLp.toLp 2 μ) S) (gaussianLaw μ S) :=
    ⟨by fun_prop, (condDistrib_ae_eq_iff_measure_eq_compProd (by fun_prop) (by fun_prop) _).mp
      (condDistrib_multivariateGaussian _ _ hX hS)⟩
  have hC' := (hC.comp_left (WithLp.measurable_ofLp 2 (ι → ℝ))).measurableEquiv_comp_right
    (MeasurableEquiv.toLp 2 (ι' → ℝ)).symm
  have hfst : (WithLp.ofLp ∘ fun x : ι ⊕ ι' → ℝ ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)).1)
      = fun x ↦ x ∘ Sum.inl := by
    funext x i
    exact EuclideanSpace.sumEquivProd_apply_fst _ i
  have hsnd : ((MeasurableEquiv.toLp 2 (ι' → ℝ)).symm ∘
      fun x : ι ⊕ ι' → ℝ ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)).2)
      = fun x ↦ x ∘ Sum.inr := by
    funext x k
    exact EuclideanSpace.sumEquivProd_apply_snd _ k
  rw [hfst, hsnd] at hC'
  have hinl : Measurable fun x : ι ⊕ ι' → ℝ ↦ x ∘ Sum.inl :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hinr : Measurable fun x : ι ⊕ ι' → ℝ ↦ x ∘ Sum.inr :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hinr.aemeasurable hinl.aemeasurable
    hC'.map_eq] with y hy
  rw [hy]
  simp [Kernel.map_apply _ (WithLp.measurable_ofLp 2 (ι → ℝ)),
    EuclideanSpace.gaussianCondKernel_apply, gaussianLaw_def]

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
    have hblock (v : ι ⊕ ι' → ℝ) :
        (Q *ᵥ v) ∘ Sum.inl = Q.toBlocks₁₁ *ᵥ (v ∘ Sum.inl) + Q.toBlocks₁₂ *ᵥ (v ∘ Sum.inr) := by
      conv_lhs => rw [← Q.fromBlocks_toBlocks, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl]
    rw [← hblock, Matrix.mulVec_nonsing_inv_mulVec hQ.det_pos.ne'.isUnit]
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
  filter_upwards [condDistrib_gaussianLaw (Q⁻¹ *ᵥ b) hQ.inv.posSemidef] with y hy
  refine hy.trans ?_
  rw [EuclideanSpace.gaussianCondMean_inv _ hQ, Matrix.gaussianCondCov_inv hQ,
    gaussianCanonical_def]
  congr 1
  rw [← inv_mulVec_comp_inl_sub b hQ y]
  ext i
  simp [Matrix.toLpLin_apply, Function.comp_def]

end TauCeti.Probability
