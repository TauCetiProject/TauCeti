/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.FormalSerreExpansion
public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.SerreJet

/-!
# Analytic realization of formal changing-weight Serre expansions

This file identifies the actual Serre derivative on the upper half-plane with the formal
coefficient recurrence, under the normal-convergence hypotheses of the supplied shifted
expansions.
-/

public noncomputable section

open Complex Filter ModularForm PowerSeries Set UpperHalfPlane

namespace TauCeti.EchelonWronskian

/-- The upper-half-plane function represented by a normally convergent shifted expansion. -/
@[expose]
public def shiftedExpansion (width alpha : ℂ) (B : PowerSeries ℂ) : ℍ → ℂ :=
  fun τ ↦ ∑' m, shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m τ

/-- The width-normalized cusp parameter, defined on the ambient complex plane. -/
@[expose]
public def complexCuspParameter (width z : ℂ) : ℂ :=
  Complex.exp ((2 * Real.pi * Complex.I / width) * z)

/-- The exponential prefactor belonging to a complex shifted order. -/
@[expose]
public def shiftExponential (width alpha z : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi * Complex.I / width) * z) * alpha)

/-- A shifted exponential term is its common shift factor times an ordinary power-series term. -/
theorem shiftedExponentialTerm_eq_shift_mul_powerSeriesTerm (width alpha : ℂ)
    (B : PowerSeries ℂ) (m : ℕ) (z : ℂ) :
    shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z =
      shiftExponential width alpha z * powerSeriesTerm B (complexCuspParameter width z) m := by
  simp only [shiftedExponentialTerm, shiftExponential, powerSeriesTerm, complexCuspParameter]
  rw [← Complex.exp_mul_natCast]
  rw [show 2 * Real.pi * Complex.I * ((alpha + (m : ℂ)) / width) * z =
    (2 * Real.pi * Complex.I / width * z) * alpha +
      (2 * Real.pi * Complex.I / width * z) * (m : ℂ) by ring]
  rw [Complex.exp_add]
  ring

/-- Hence an absolutely convergent shifted expansion factors into its common shift and the
ordinary realization of its residual power series. -/
theorem shiftedExpansion_eq_shift_mul_tsum (width alpha : ℂ) (B : PowerSeries ℂ) (τ : ℍ)
    (hB : Summable fun m ↦
      ‖powerSeriesTerm B (complexCuspParameter width τ) m‖) :
    shiftedExpansion width alpha B τ = shiftExponential width alpha τ *
      ∑' m, powerSeriesTerm B (complexCuspParameter width τ) m := by
  rw [← hB.of_norm.tsum_mul_left (shiftExponential width alpha τ)]
  apply tsum_congr
  intro m
  exact shiftedExponentialTerm_eq_shift_mul_powerSeriesTerm width alpha B m τ

/-- Absolute convergence of a shifted expansion implies absolute convergence of its residual
power series because the common exponential factor never vanishes. -/
theorem summable_norm_powerSeriesTerm_of_shifted (width alpha : ℂ)
    (B : PowerSeries ℂ) (z : ℂ)
    (hB : Summable fun m ↦
      ‖shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z‖) :
    Summable fun m ↦ ‖powerSeriesTerm B (complexCuspParameter width z) m‖ := by
  have hs : ‖shiftExponential width alpha z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (by simp [shiftExponential])
  apply (summable_mul_left_iff hs).mp
  apply hB.congr
  intro m
  rw [shiftedExponentialTerm_eq_shift_mul_powerSeriesTerm, norm_mul]

/-- A finite product of absolutely convergent power-series realizations realizes the formal
finite product, and remains absolutely convergent. -/
theorem summable_norm_and_tsum_powerSeriesTerm_prod {ι : Type*} (s : Finset ι)
    (B : ι → PowerSeries ℂ) (q : ℂ)
    (hB : ∀ i ∈ s, Summable fun m ↦ ‖powerSeriesTerm (B i) q m‖) :
    Summable (fun m ↦ ‖powerSeriesTerm (∏ i ∈ s, B i) q m‖) ∧
      (∏ i ∈ s, ∑' m, powerSeriesTerm (B i) q m) =
        ∑' m, powerSeriesTerm (∏ i ∈ s, B i) q m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hone : Summable (fun m ↦ ‖powerSeriesTerm (1 : PowerSeries ℂ) q m‖) := by
        apply summable_of_ne_finset_zero (s := {0})
        intro m hm
        simp only [Finset.mem_singleton] at hm
        simp [powerSeriesTerm, hm]
      refine ⟨by simpa using hone, ?_⟩
      simp [powerSeriesTerm]
  | @insert i s hi ih =>
      have hiB : Summable fun m ↦ ‖powerSeriesTerm (B i) q m‖ :=
        hB i (Finset.mem_insert_self i s)
      have hsB : ∀ j ∈ s, Summable fun m ↦ ‖powerSeriesTerm (B j) q m‖ :=
        fun j hj ↦ hB j (Finset.mem_insert_of_mem hj)
      obtain ⟨hsNorm, hsEval⟩ := ih hsB
      have hprodNorm := summable_norm_powerSeriesTerm_mul (B i) (∏ j ∈ s, B j) q
        hiB hsNorm
      constructor
      · simpa [Finset.prod_insert hi] using hprodNorm
      · rw [Finset.prod_insert hi, Finset.prod_insert hi, hsEval,
          tsum_powerSeriesTerm_mul (B i) (∏ j ∈ s, B j) q hiB hsNorm]

/-- A finite sum of absolutely convergent power-series realizations realizes the formal finite
sum, and remains absolutely convergent. -/
theorem summable_norm_and_tsum_powerSeriesTerm_sum {ι : Type*} (s : Finset ι)
    (B : ι → PowerSeries ℂ) (q : ℂ)
    (hB : ∀ i ∈ s, Summable fun m ↦ ‖powerSeriesTerm (B i) q m‖) :
    Summable (fun m ↦ ‖powerSeriesTerm (∑ i ∈ s, B i) q m‖) ∧
      (∑' m, powerSeriesTerm (∑ i ∈ s, B i) q m) =
        ∑ i ∈ s, ∑' m, powerSeriesTerm (B i) q m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      constructor
      · simpa [powerSeriesTerm] using (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
      · simp [powerSeriesTerm]
  | @insert i s hi ih =>
      have hiB : Summable fun m ↦ ‖powerSeriesTerm (B i) q m‖ :=
        hB i (Finset.mem_insert_self i s)
      have hsB : ∀ j ∈ s, Summable fun m ↦ ‖powerSeriesTerm (B j) q m‖ :=
        fun j hj ↦ hB j (Finset.mem_insert_of_mem hj)
      obtain ⟨hsNorm, hsEval⟩ := ih hsB
      have hadd := summable_norm_and_tsum_powerSeriesTerm_add (B i) (∑ j ∈ s, B j) q
        hiB hsNorm
      constructor
      · simpa [Finset.sum_insert hi] using hadd.1
      · rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd.2, hsEval]

/-- Entrywise absolute convergence lets evaluation commute with a finite determinant. -/
theorem tsum_powerSeriesTerm_det {n : ℕ} (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ))
    (q : ℂ) (hB : ∀ i j, Summable fun m ↦ ‖powerSeriesTerm (B i j) q m‖) :
    (Matrix.of fun i j ↦ ∑' m, powerSeriesTerm (B i j) q m).det =
      ∑' m, powerSeriesTerm B.det q m := by
  classical
  let P : Equiv.Perm (Fin n) → PowerSeries ℂ := fun σ ↦
    (Equiv.Perm.sign σ : ℂ) • ∏ i, B (σ i) i
  have hprod (σ : Equiv.Perm (Fin n)) :=
    summable_norm_and_tsum_powerSeriesTerm_prod (Finset.univ : Finset (Fin n))
      (fun i ↦ B (σ i) i) q (fun i _ ↦ hB (σ i) i)
  have hPNorm (σ : Equiv.Perm (Fin n)) :
      Summable fun m ↦ ‖powerSeriesTerm (P σ) q m‖ := by
    exact (summable_norm_and_tsum_powerSeriesTerm_smul (Equiv.Perm.sign σ : ℂ)
      (∏ i, B (σ i) i) q (hprod σ).1).1
  have hsum := summable_norm_and_tsum_powerSeriesTerm_sum
    (Finset.univ : Finset (Equiv.Perm (Fin n))) P q (fun σ _ ↦ hPNorm σ)
  have hdet : B.det = ∑ σ, P σ := by
    rw [Matrix.det_apply']
    simp [P, Algebra.smul_def]
  rw [Matrix.det_apply', hdet, hsum.2]
  apply Finset.sum_congr rfl
  intro σ _hσ
  have hscalar := (summable_norm_and_tsum_powerSeriesTerm_smul
    (Equiv.Perm.sign σ : ℂ) (∏ i, B (σ i) i) q (hprod σ).1).2
  change (Equiv.Perm.sign σ : ℂ) *
      (∏ i, ∑' m, powerSeriesTerm (B (σ i) i) q m) =
    ∑' m, powerSeriesTerm (P σ) q m
  rw [hscalar, (hprod σ).2]

/-- A determinant of shifted expansions has the common total shift and the residual formal
power-series determinant as its normally convergent expansion. -/
theorem functionMatrixDet_shiftedExpansion {n : ℕ} (width : ℂ) (alpha : Fin n → ℂ)
    (B : Matrix (Fin n) (Fin n) (PowerSeries ℂ)) (τ : ℍ)
    (hB : ∀ i j, Summable fun m ↦
      ‖powerSeriesTerm (B i j) (complexCuspParameter width τ) m‖) :
    functionMatrixDet
        (Matrix.of fun i j ↦ shiftedExpansion width (alpha i) (B i j)) τ =
      shiftExponential width (∑ i, alpha i) τ *
        ∑' m, powerSeriesTerm B.det (complexCuspParameter width τ) m := by
  let q := complexCuspParameter width τ
  let v : Fin n → ℂ := fun i ↦ shiftExponential width (alpha i) τ
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ ∑' m, powerSeriesTerm (B i j) q m
  have hmatrix :
      Matrix.of (fun i j ↦ shiftedExpansion width (alpha i) (B i j) τ) =
        Matrix.of fun i j ↦ v i * A i j := by
    ext i j
    exact shiftedExpansion_eq_shift_mul_tsum width (alpha i) (B i j) τ (hB i j)
  have hshift : (∏ i, v i) = shiftExponential width (∑ i, alpha i) τ := by
    simp only [v, shiftExponential]
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
  change (Matrix.of (fun i j ↦ shiftedExpansion width (alpha i) (B i j) τ)).det = _
  rw [hmatrix]
  calc
    (Matrix.of fun i j ↦ v i * A i j).det = (∏ i, v i) * A.det :=
      Matrix.det_mul_column v A
    _ = shiftExponential width (∑ i, alpha i) τ * A.det := by rw [hshift]
    _ = shiftExponential width (∑ i, alpha i) τ *
        ∑' m, powerSeriesTerm B.det q m := by
      rw [tsum_powerSeriesTerm_det B q hB]

/-- Mathlib's normalized derivative on `ℍ` is the normalized within-derivative of the same
shifted sum on the open upper half-plane. -/
theorem normalizedDeriv_shiftedExpansion_eq_derivWithin (width alpha : ℂ)
    (B : PowerSeries ℂ) (τ : ℍ) :
    Derivative.normalizedDerivOfComplex (shiftedExpansion width alpha B) τ =
      (2 * Real.pi * Complex.I)⁻¹ *
        derivWithin (fun z ↦ ∑' m,
          shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z)
          upperHalfPlaneSet τ := by
  rw [derivWithin_of_isOpen isOpen_upperHalfPlaneSet τ.im_pos]
  unfold Derivative.normalizedDerivOfComplex
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  simp [shiftedExpansion, Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- One actual changing-weight Serre derivative realizes one formal Serre step. -/
theorem serreDerivative_shiftedExpansion (width currentWeight alpha : ℂ)
    (E B : PowerSeries ℂ)
    (hE2 : ∀ τ, EisensteinSeries.E2 τ = shiftedExpansion width 0 E τ)
    (hderiv : SummableLocallyUniformlyOn
      (fun m z ↦ (2 * Real.pi * Complex.I * ((alpha + m) / width)) *
        shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z) upperHalfPlaneSet)
    (hE : ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z‖)
    (hB : ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm width alpha (fun r ↦ B.coeff r) m z‖) :
    Derivative.serreDerivative currentWeight (shiftedExpansion width alpha B) =
      shiftedExpansion width alpha (formalSerreStep width currentWeight alpha E B) := by
  funext τ
  rw [Derivative.serreDerivative_apply,
    normalizedDeriv_shiftedExpansion_eq_derivWithin width alpha B τ, hE2 τ]
  simpa [shiftedExpansion, div_eq_mul_inv, mul_assoc] using
    serreStep_tsum_shiftedExponentialTerm width currentWeight alpha E B τ.im_pos
      (fun z hz ↦ (hB z hz).of_norm) hderiv (hE τ τ.im_pos) (hB τ τ.im_pos)

/-- Consequently the actual Serre-jet matrix has exactly the supplied formal shifted
expansion in every entry. -/
theorem serreJetMatrix_shiftedExpansion {n : ℕ} (width weight : ℂ)
    (alpha : Fin n → ℂ) (E : PowerSeries ℂ) (B : Fin n → PowerSeries ℂ)
    (hE2 : ∀ τ, EisensteinSeries.E2 τ = shiftedExpansion width 0 E τ)
    (hE : ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z‖)
    (hB : ∀ i j, ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm width (alpha i)
        (fun r ↦ (formalSerreIterate width weight (alpha i) E j (B i)).coeff r) m z‖)
    (hderiv : ∀ i j, SummableLocallyUniformlyOn
      (fun m z ↦ (2 * Real.pi * Complex.I * ((alpha i + m) / width)) *
        shiftedExponentialTerm width (alpha i)
          (fun r ↦ (formalSerreIterate width weight (alpha i) E j (B i)).coeff r) m z)
      upperHalfPlaneSet) :
    serreJetMatrix weight (fun i ↦ shiftedExpansion width (alpha i) (B i)) =
      Matrix.of fun i j ↦ shiftedExpansion width (alpha i)
        (formalSerreMatrix width weight alpha E B i j) := by
  ext i j τ
  let step : ℕ × (ℍ → ℂ) → ℕ × (ℍ → ℂ) := fun p =>
    (p.1 + 1, Derivative.serreDerivative (weight + 2 * p.1) p.2)
  have hfst (m : ℕ) (G : ℍ → ℂ) : (step^[m] (0, G)).1 = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        change (step^[m] (0, G)).1 + 1 = m + 1
        exact congrArg (· + 1) ih
  have hiterate (m : ℕ) :
      (step^[m] (0, shiftedExpansion width (alpha i) (B i))).2 =
        shiftedExpansion width (alpha i)
          (formalSerreIterate width weight (alpha i) E m (B i)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        simp only [step, hfst]
        rw [ih, formalSerreIterate_succ]
        exact serreDerivative_shiftedExpansion width (weight + 2 * m) (alpha i) E
          (formalSerreIterate width weight (alpha i) E m (B i)) hE2 (hderiv i m) hE (hB i m)
  simpa [serreJetMatrix, formalSerreMatrix, step] using congrFun (hiterate j.1) τ

/-- The actual changing-weight Serre Wronskian therefore has the normally convergent residual
determinant series predicted by `formalSerreMatrix`, with the total complex shift factored out. -/
theorem serreWronskian_shiftedExpansion {n : ℕ} (width weight : ℂ)
    (alpha : Fin n → ℂ) (E : PowerSeries ℂ) (B : Fin n → PowerSeries ℂ)
    (hE2 : ∀ τ, EisensteinSeries.E2 τ = shiftedExpansion width 0 E τ)
    (hE : ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z‖)
    (hB : ∀ i j, ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm width (alpha i)
        (fun r ↦ (formalSerreIterate width weight (alpha i) E j (B i)).coeff r) m z‖)
    (hderiv : ∀ i j, SummableLocallyUniformlyOn
      (fun m z ↦ (2 * Real.pi * Complex.I * ((alpha i + m) / width)) *
        shiftedExponentialTerm width (alpha i)
          (fun r ↦ (formalSerreIterate width weight (alpha i) E j (B i)).coeff r) m z)
      upperHalfPlaneSet) (τ : ℍ) :
    serreWronskian weight (fun i ↦ shiftedExpansion width (alpha i) (B i)) τ =
      shiftExponential width (∑ i, alpha i) τ *
        ∑' m, powerSeriesTerm (formalSerreMatrix width weight alpha E B).det
          (complexCuspParameter width τ) m := by
  have hpow (i j : Fin n) : Summable fun m ↦
      ‖powerSeriesTerm (formalSerreMatrix width weight alpha E B i j)
        (complexCuspParameter width τ) m‖ := by
    exact summable_norm_powerSeriesTerm_of_shifted width (alpha i)
      (formalSerreMatrix width weight alpha E B i j) τ (hB i j τ τ.im_pos)
  rw [serreWronskian, serreJetMatrix_shiftedExpansion width weight alpha E B
    hE2 hE hB hderiv]
  exact functionMatrixDet_shiftedExpansion width alpha
    (formalSerreMatrix width weight alpha E B) τ hpow

/-- Complete analytic/formal exact-order result for an actual Serre Wronskian whose component
expansions and all required differentiated expansions are supplied with normal convergence. -/
theorem analytic_and_exact_serreWronskian_shiftedExpansion {n : ℕ}
    (width weight : ℂ) (nu : Fin n → ℤ) (alpha : Fin n → ℂ)
    (E : PowerSeries ℂ) (B : Fin n → PowerSeries ℂ)
    (hE2 : ∀ τ, EisensteinSeries.E2 τ = shiftedExpansion width 0 E τ)
    (hE : ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm width 0 (fun r ↦ E.coeff r) m z‖)
    (hBconv : ∀ i j, ∀ z ∈ upperHalfPlaneSet, Summable fun m ↦
      ‖shiftedExponentialTerm width (alpha i)
        (fun r ↦ (formalSerreIterate width weight (alpha i) E j (B i)).coeff r) m z‖)
    (hderiv : ∀ i j, SummableLocallyUniformlyOn
      (fun m z ↦ (2 * Real.pi * Complex.I * ((alpha i + m) / width)) *
        shiftedExponentialTerm width (alpha i)
          (fun r ↦ (formalSerreIterate width weight (alpha i) E j (B i)).coeff r) m z)
      upperHalfPlaneSet)
    (hEconst : E.constantCoeff = 1) (hwidth : width ≠ 0)
    (halpha : Function.Injective alpha) (hBconst : ∀ i, (B i).constantCoeff ≠ 0) :
    (∀ τ, serreWronskian weight (fun i ↦ shiftedExpansion width (alpha i) (B i)) τ =
      shiftExponential width (∑ i, alpha i) τ *
        ∑' m, powerSeriesTerm (formalSerreMatrix width weight alpha E B).det
          (complexCuspParameter width τ) m) ∧
    (shiftedLaurentMatrix nu (formalSerreMatrix width weight alpha E B)).det.order =
        ∑ i, nu i ∧
    (shiftedLaurentMatrix nu (formalSerreMatrix width weight alpha E B)).det.coeff
        (∑ i, nu i) =
      width⁻¹ ^ n.choose 2 * (∏ i, (B i).constantCoeff) *
        ∏ i, ∏ j ∈ Finset.Ioi i, (alpha j - alpha i) := by
  refine ⟨fun τ ↦ serreWronskian_shiftedExpansion width weight alpha E B
    hE2 hE hBconv hderiv τ, ?_⟩
  exact exact_det_shiftedLaurentMatrix_of_serreLeading nu
    (formalSerreMatrix width weight alpha E B) width weight alpha
    (fun i ↦ (B i).constantCoeff)
    (fun i j ↦ constantCoeff_formalSerreMatrix width weight alpha E B hEconst i j)
    hwidth halpha hBconst

end TauCeti.EchelonWronskian

end
