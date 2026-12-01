/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
public import TauCeti.Probability.RandomMatrix.CircularLaw.SelfConsistency
public import TauCeti.Probability.RandomMatrix.ShiftedMatrix
import TauCeti.Analysis.Matrix.Resolvent.DilationTrace
import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation
import TauCeti.Analysis.Matrix.Resolvent.Integrable
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.RandomMatrices.Ginibre.Resolvent
import TauCeti.Probability.RandomMatrix.Concentration.Resolvent

/-!
# Limits of shifted complex Ginibre resolvent traces

Let `G` be an `(n + 1) × (n + 1)` complex Ginibre matrix and `z ∈ ℂ`. At each fixed height
`η > 0`, the normalized resolvent trace at `iη` of the Hermitian dilation of
`G / √(n + 1) - z` tends to `i u`, in expectation and almost surely. Here `u` is
`TauCeti.shiftedSingularValueResolventIm ‖z‖ η`, the positive solution of
`u ((η + u) ^ 2 + ‖z‖ ^ 2) = η + u`.

These fixed-height limits identify the Gaussian weak limit in the replacement argument for the
shifted singular-value laws. Through
`TauCeti.exists_tendsto_of_tendsto_resolventTransform_im_mul_sub`, limits of this form single
out the deterministic limit law of the spectral measures of the Gaussian Hermitian dilations.
Almost-sure weak convergence of these Gaussian spectral measures is the hypothesis of
the replacement theorem
`TauCeti.Probability.ae_tendsto_spectralMeasure_fromBlocks_of_hasLaw_of_ae_tendsto`, which
transfers it to i.i.d. entry laws with the same mean, complex second moment and absolute second
moment. The almost-sure limit is therefore stated for arrays of independent standard complex
Gaussian entries in the shifted form `Matrix.addInvSqrtCardSmulEntries` and the dilation
orientation used by that theorem.

## References

* C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, §4.5,
  proof of Corollary 4.10.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology

namespace TauCeti.Probability

/-- At a fixed height `η > 0`, the expected normalized resolvent trace at `iη` of the
Hermitian dilation of `G / √(n + 1) - z • 1`, for an `(n + 1) × (n + 1)` complex Ginibre matrix
`G`, tends to `i` times `TauCeti.shiftedSingularValueResolventIm ‖z‖ η`. -/
theorem tendsto_integral_normalizedResolventTrace_ginibreComplex {z : ℂ} {η : ℝ} (hη : 0 < η) :
    let X (n : ℕ) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
      (Real.sqrt (n + 1))⁻¹ • G - z • 1
    Tendsto (fun n ↦ ∫ G, (fromBlocks 0 (X n G)ᴴ (X n G) 0).normalizedResolventTrace
        ((η : ℂ) * I) ∂ginibreComplex (n + 1) (n + 1)) atTop
      (𝓝 (shiftedSingularValueResolventIm ‖z‖ η * I)) := by
  intro X
  set m : ℕ → ℂ := fun n ↦ ∫ G, (fromBlocks 0 (X n G)ᴴ (X n G) 0).normalizedResolventTrace
    ((η : ℂ) * I) ∂ginibreComplex (n + 1) (n + 1)
  have hre (n : ℕ) : (m n).re = 0 :=
    re_integral_normalizedResolventTrace_fromBlocks_zero_conjTranspose (X n) η _
  have hsqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1))⁻¹) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, Pi.inv_def] using
      TauCeti.tendsto_sqrt_natCast_add_one_atTop.inv_tendsto_atTop
  have hres : Tendsto (fun n ↦ (m n).im * ((η + (m n).im) ^ 2 + ‖z‖ ^ 2) - (η + (m n).im))
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦ (‖z‖ + η + η⁻¹) * (Real.sqrt (n + 1))⁻¹ * η⁻¹ ^ 3)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hsqrt.const_mul (‖z‖ + η + η⁻¹)).mul_const (η⁻¹ ^ 3)
    refine squeeze_zero_norm (fun n ↦ ?_) hbound
    rw [Real.norm_eq_abs]
    exact (ginibreComplex_normalizedResolventTrace_im_pos_and_le_and_abs_cubic_sub_le n z hη).2.2
  have him : Tendsto (fun n ↦ (m n).im) atTop (𝓝 (shiftedSingularValueResolventIm ‖z‖ η)) :=
    tendsto_nhds_shiftedSingularValueResolventIm_of_tendsto_mul_sub ‖z‖ hη
      (.of_forall fun n ↦
        (ginibreComplex_normalizedResolventTrace_im_pos_and_le_and_abs_cubic_sub_le n z hη).1.le)
      hres
  refine (((continuous_ofReal.tendsto _).comp him).mul_const I).congr fun n ↦ ?_
  rw [Function.comp_apply]
  conv_rhs => rw [← re_add_im (m n), hre n, ofReal_zero, zero_add]

/-- Along arrays of independent standard proper complex Gaussian entries, scaled by
`1 / √(k + 1)` and shifted by `-z • 1` as in `Matrix.addInvSqrtCardSmulEntries`, the
normalized resolvent trace at `iη` of the Hermitian dilation tends almost surely to `i` times
`TauCeti.shiftedSingularValueResolventIm ‖z‖ η`, for each fixed height `η > 0`. The arrays of
different sizes may be dependent. -/
theorem ae_tendsto_normalizedResolventTrace_fromBlocks_of_hasLaw_properComplexGaussianScalar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : (k : ℕ) → Ω → (Fin (k + 1) × Fin (k + 1) → ℂ)}
    (hY : ∀ k, HasLaw (Y k) (Measure.pi fun _ ↦ properComplexGaussianScalar) P) (z : ℂ)
    {η : ℝ} (hη : 0 < η) :
    let Z (k : ℕ) := (-(z • 1) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).addInvSqrtCardSmulEntries
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ (fromBlocks 0 (Z k (Y k ω)) (Z k (Y k ω))ᴴ 0).normalizedResolventTrace
      ((η : ℂ) * I)) atTop (𝓝 (shiftedSingularValueResolventIm ‖z‖ η * I)) := by
  intro Z
  let X (k : ℕ) (G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := (Real.sqrt (k + 1))⁻¹ • G - z • 1
  let g (k : ℕ) (G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :=
    (fromBlocks 0 (X k G)ᴴ (X k G) 0).normalizedResolventTrace ((η : ℂ) * I)
  let e (k : ℕ) (x : Fin (k + 1) × Fin (k + 1) → ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    Matrix.of fun i j ↦ x (i, j)
  have hZ (k : ℕ) (x : Fin (k + 1) × Fin (k + 1) → ℂ) :
      (fromBlocks 0 (Z k x) (Z k x)ᴴ 0).normalizedResolventTrace ((η : ℂ) * I) = g k (e k x) := by
    have hX : Z k x = X k (e k x) := by
      simp only [Z, X, e, addInvSqrtCardSmulEntries_def, Fintype.card_fin, Nat.cast_add,
        Nat.cast_one]
      abel
    rw [hX]
    exact (normalizedResolventTrace_fromBlocks_comm 0 _ _ 0 _).symm
  have hmean (k : ℕ) : ∫ ω, (fromBlocks 0 (Z k (Y k ω)) (Z k (Y k ω))ᴴ 0).normalizedResolventTrace
      ((η : ℂ) * I) ∂P = ∫ G, g k G ∂ginibreComplex (k + 1) (k + 1) := by
    have hlaw : HasLaw (e k ∘ Y k) (ginibreComplex (k + 1) (k + 1)) P :=
      HasLaw.comp ⟨(by fun_prop : Measurable (e k)).aemeasurable, (ginibreComplex_def _ _).symm⟩
        (hY k)
    have hcont : Continuous (g k) := by
      refine Continuous.matrix_normalizedResolventTrace_of_isHermitian (by fun_prop)
        (fun G ↦ isHermitian_fromBlocks_zero_conjTranspose _) ?_
      simp [hη.ne']
    simp only [hZ]
    exact hlaw.integral_comp hcont.aestronglyMeasurable
  have hconc := ae_tendsto_normalized_trace_inv_fromBlocks_sub_smul_one_sub_integral_of_hasLaw hY
    (fun k ↦ -(z • 1)) (z := (η : ℂ) * I) (by simp [hη.ne'])
  filter_upwards [hconc] with ω hω
  have hlim := hω.add (tendsto_integral_normalizedResolventTrace_ginibreComplex (z := z) hη)
  rw [zero_add] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [hmean k]
  exact sub_add_cancel _ _

end TauCeti.Probability
