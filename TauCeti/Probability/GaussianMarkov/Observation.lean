/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaussianMarkov.Canonical

import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Gaussian conditioning on additive noise in canonical form

With independent Gaussian noise of precision `R`, observing `X + E = y` updates the prior
precision `Q` to `Q + R` and the canonical linear term `b` to `b + R *ᵥ y`.
The update follows from `condDistrib_gaussianCanonical` for the joint Gaussian vector
`(X, X + E)`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Lemma 2.2, p. 28.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace TauCeti.Probability

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {X E : Ω → ι → ℝ} {Q R : Matrix ι ι ℝ}

/-- Assemble the independent prior and noise as a Gaussian vector with block-diagonal
covariance. -/
private theorem hasLaw_prior_noise (b : ι → ℝ)
    (hQ : (Q⁻¹).PosSemidef) (hR : (R⁻¹).PosSemidef)
    (hX : HasLaw X (gaussianCanonical b Q) P) (hE : HasLaw E (gaussianLaw 0 R⁻¹) P)
    (hXE : IndepFun X E P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Sum.elim (X ω) (E ω)))
      (multivariateGaussian (WithLp.toLp 2 (Sum.elim (Q⁻¹ *ᵥ b) 0))
        (fromBlocks Q⁻¹ 0 0 R⁻¹)) P := by
  let m : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (Sum.elim (Q⁻¹ *ᵥ b) 0)
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks Q⁻¹ 0 0 R⁻¹
  let e : EuclideanSpace ℝ (ι ⊕ ι) ≃ᵐ EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv.trans MeasurableEquiv.prodComm
  have hm₁ : (EuclideanSpace.sumEquivProd m).1 = WithLp.toLp 2 (Q⁻¹ *ᵥ b) := by
    ext i
    rw [EuclideanSpace.sumEquivProd_apply_fst]
    rfl
  have hm₂ : (EuclideanSpace.sumEquivProd m).2 = WithLp.toLp 2 (0 : ι → ℝ) := by
    ext i
    rw [EuclideanSpace.sumEquivProd_apply_snd]
    rfl
  have hk : m.gaussianCondKernel S =
      Kernel.const _ (multivariateGaussian (WithLp.toLp 2 (Q⁻¹ *ᵥ b)) Q⁻¹) := by
    ext y : 1
    rw [Kernel.const_apply, EuclideanSpace.gaussianCondKernel_apply,
      EuclideanSpace.gaussianCondMean_def, gaussianCondCov_def, hm₁]
    simp [S, ← toBlocks₁₁_eq_submatrix, ← toBlocks₁₂_eq_submatrix]
  have hmap : (multivariateGaussian m S).map e =
      (multivariateGaussian (WithLp.toLp 2 (0 : ι → ℝ)) R⁻¹).prod
        (multivariateGaussian (WithLp.toLp 2 (Q⁻¹ *ᵥ b)) Q⁻¹) := by
    have h := m.map_snd_fst_multivariateGaussian (hQ.fromBlocks_zero_zero hR)
    rw [hk, Measure.compProd_const, hm₂] at h
    have he : ⇑e = fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1) :=
      rfl
    simpa only [he, S, ← toBlocks₂₂_eq_submatrix, toBlocks_fromBlocks₂₂] using h
  rw [gaussianCanonical_eq_gaussianLaw] at hX
  let : IsFiniteMeasure P := hX.isFiniteMeasure
  have hXE' := (hXE.symm.comp (φ := WithLp.toLp 2) (ψ := WithLp.toLp 2)
    (by fun_prop) (by fun_prop)).hasLaw_prod
      ((hasLaw_toLp_gaussianLaw 0 R⁻¹).comp hE) ((hasLaw_toLp_gaussianLaw _ Q⁻¹).comp hX)
  let Z : Ω → EuclideanSpace ℝ (ι ⊕ ι) := fun ω ↦ WithLp.toLp 2 (Sum.elim (X ω) (E ω))
  have hZ : AEMeasurable Z P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ ℝ)).symm.measurable.comp_aemeasurable
        (hX.aemeasurable.prodMk hE.aemeasurable))
  refine ⟨hZ, e.measurableEmbedding.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hZ, hmap]
  exact hXE'.map_eq

/-- The joint law of the prior and its noisy observation, expressed in canonical parameters. -/
private theorem hasLaw_prior_observation (b : ι → ℝ) (hQ : Q.PosDef) (hR : R.PosDef)
    (hX : HasLaw X (gaussianCanonical b Q) P) (hE : HasLaw E (gaussianLaw 0 R⁻¹) P)
    (hXE : IndepFun X E P) :
    HasLaw (fun ω ↦ Sum.elim (X ω) ((X + E) ω))
      (gaussianCanonical (Sum.elim b 0) (fromBlocks (Q + R) (-R) (-R) R)) P := by
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 1 1
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks Q⁻¹ 0 0 R⁻¹
  let K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks (Q + R) (-R) (-R) R
  have hQS : Q⁻¹ * Q = 1 := nonsing_inv_mul _ hQ.det_pos.ne'.isUnit
  have hRS : R⁻¹ * R = 1 := nonsing_inv_mul _ hR.det_pos.ne'.isUnit
  -- The observation map sends (x, e) to (x, x + e).
  have hcov : K⁻¹ = L * S * Lᵀ := by
    apply inv_eq_left_inv
    simp [L, S, K, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_add, Matrix.add_mul,
      hQS, hRS, ← fromBlocks_one]
    abel
  have hmean : K⁻¹ *ᵥ Sum.elim b 0 = Sum.elim (Q⁻¹ *ᵥ b) (Q⁻¹ *ᵥ b) := by
    rw [hcov]
    simp [L, S, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_mulVec, Function.comp_def,
      ← Pi.zero_def]
  have hprior := hasLaw_prior_noise b hQ.inv.posSemidef hR.inv.posSemidef hX hE hXE
  have h := hprior.affine_multivariateGaussian
    (hQ.inv.posSemidef.fromBlocks_zero_zero hR.inv.posSemidef) L 0
  rw [add_zero] at h
  have hμ : L.toEuclideanLin (WithLp.toLp 2 (Sum.elim (Q⁻¹ *ᵥ b) 0)) =
      WithLp.toLp 2 (K⁻¹ *ᵥ Sum.elim b 0) := by
    rw [hmean, Matrix.toLpLin_toLp]
    simp [L, fromBlocks_mulVec, Function.comp_def, ← Pi.zero_def]
  rw [hμ, ← hcov] at h
  rw [gaussianCanonical_eq_gaussianLaw, gaussianLaw_def]
  convert ((hasLaw_map (WithLp.measurable_ofLp 2 _).aemeasurable).fun_comp h) using 1
  funext ω
  simp [L, Matrix.toLpLin_toLp, fromBlocks_mulVec, Function.comp_def, Pi.add_apply]

/-- If `X` has canonical parameters `(b, Q)` and `E` is independent centered Gaussian noise
with precision `R`, the conditional law of `X` given `X + E = y` has canonical parameters
`(b + R *ᵥ y, Q + R)`, almost everywhere for the law of `X + E`. -/
theorem condDistrib_add_gaussianCanonical [IsFiniteMeasure P] (b : ι → ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hX : HasLaw X (gaussianCanonical b Q) P) (hE : HasLaw E (gaussianLaw 0 R⁻¹) P)
    (hXE : IndepFun X E P) :
    ∀ᵐ y ∂(P.map (X + E)), condDistrib X (X + E) P y =
      gaussianCanonical (b + R *ᵥ y) (Q + R) := by
  let K : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks (Q + R) (-R) (-R) R
  let := hR.isUnit.invertible
  have hRT : (-R)ᴴ = -R := by rw [Matrix.conjTranspose_neg, hR.isHermitian.eq]
  have hSchur : Q + R - (-R) * R⁻¹ * (-R)ᴴ = Q := by
    rw [hRT]
    simp
  have hK : K.PosDef := by
    simpa only [hRT, K] using
      (posDef_fromBlocks₂₂_iff (Q + R) (-R) hR).mpr (by rwa [hSchur])
  have h := hasLaw_prior_observation b hQ hR hX hE hXE
  let f : (ι ⊕ ι → ℝ) → ι → ℝ := fun x ↦ x ∘ Sum.inl
  let g : (ι ⊕ ι → ℝ) → ι → ℝ := fun x ↦ x ∘ Sum.inr
  have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hm := condDistrib_map (X := g) (Y := f) hg.aemeasurable hf.aemeasurable h.aemeasurable
  simp only [h.map_eq] at hm
  have hy := (hasLaw_map hg.aemeasurable).comp h
  have hc := condDistrib_gaussianCanonical (Sum.elim b 0) hK
  rw [← hy.map_eq] at hc
  filter_upwards [hm, hc] with y hmy hcy
  refine hmy.symm.trans (hcy.trans ?_)
  simp [K, Matrix.neg_mulVec, Function.comp_def, sub_neg_eq_add]

end TauCeti.Probability
