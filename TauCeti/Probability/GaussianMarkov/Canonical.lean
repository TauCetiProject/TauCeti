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

instance (μ : ι → ℝ) (S : Matrix ι ι ℝ) : IsProbabilityMeasure (gaussianLaw μ S) := by
  rw [gaussianLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Reading a vector of law `N(μ, S)` on `ι → ℝ` in `EuclideanSpace ℝ ι` gives
`multivariateGaussian`. -/
theorem map_toLp_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    (gaussianLaw μ S).map (WithLp.toLp 2) = multivariateGaussian (WithLp.toLp 2 μ) S := by
  rw [gaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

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

instance (b : ι → ℝ) (Q : Matrix ι ι ℝ) : IsProbabilityMeasure (gaussianCanonical b Q) := by
  rw [gaussianCanonical_def]
  infer_instance

/-- A Gaussian law with invertible precision `Q` is in canonical form with linear term `Q μ`. -/
theorem gaussianLaw_inv_eq_gaussianCanonical (μ : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : IsUnit Q.det) :
    gaussianLaw μ Q⁻¹ = gaussianCanonical (Q *ᵥ μ) Q := by
  rw [gaussianCanonical_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ,
    Matrix.one_mulVec]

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
  have hQm : Q *ᵥ (Q⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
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
  rw [hy, Kernel.comap_apply, Kernel.map_apply _ (WithLp.measurable_ofLp 2 (ι → ℝ)),
    MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply,
    EuclideanSpace.gaussianCondKernel_apply, gaussianLaw_def, WithLp.toLp_ofLp]

/-- The regression mean of `N(Q⁻¹ b, Q⁻¹)` given the second block `y`, written in the canonical
parameters: `v_ι - (Q_{ιι})⁻¹ Q_{ιι'} (y - v_{ι'}) = (Q_{ιι})⁻¹ (b_ι - Q_{ιι'} y)` for
`v = Q⁻¹ b`. -/
private theorem inv_mulVec_comp_inl_sub (b : ι ⊕ ι' → ℝ) {Q : Matrix (ι ⊕ ι') (ι ⊕ ι') ℝ}
    (hQ : Q.PosDef) (y : ι' → ℝ) :
    (Q⁻¹ *ᵥ b) ∘ Sum.inl - ((Q.toBlocks₁₁)⁻¹ * Q.toBlocks₁₂) *ᵥ (y - (Q⁻¹ *ᵥ b) ∘ Sum.inr) =
      (Q.toBlocks₁₁)⁻¹ *ᵥ (b ∘ Sum.inl - Q.toBlocks₁₂ *ᵥ y) := by
  have hQ₁₁ : IsUnit Q.toBlocks₁₁.det := (hQ.submatrix Sum.inl_injective).det_pos.ne'.isUnit
  have hcancel : ∀ w, (Q.toBlocks₁₁)⁻¹ *ᵥ (Q.toBlocks₁₁ *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ₁₁, Matrix.one_mulVec]
  -- the `ι`-block of `b = Q (Q⁻¹ b)`
  have hb : b ∘ Sum.inl = Q.toBlocks₁₁ *ᵥ ((Q⁻¹ *ᵥ b) ∘ Sum.inl) +
      Q.toBlocks₁₂ *ᵥ ((Q⁻¹ *ᵥ b) ∘ Sum.inr) := by
    have hQv : Q *ᵥ (Q⁻¹ *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, Matrix.one_mulVec]
    generalize Q⁻¹ *ᵥ b = v at hQv ⊢
    rw [← hQv]
    funext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
  rw [hb]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, hcancel, ← Matrix.mulVec_mulVec]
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
