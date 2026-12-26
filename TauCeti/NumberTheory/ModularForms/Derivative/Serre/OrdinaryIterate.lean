/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95@gmail.com
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Ordinary derivative coefficients of Serre iterates

The changing-weight Serre iterates of a holomorphic function on the upper half-plane
are triangular combinations of its ordinary complex derivatives. The coefficients
are holomorphic and independent of the function. Their diagonal is `(2πi)⁻ʲ`, so they
give the invertible coordinate change from ordinary derivative jets to Serre jets.
-/

public noncomputable section
open UpperHalfPlane
open scoped Manifold Topology
namespace TauCeti

/-- The coefficient of the `m`-th ordinary derivative in the `j`-th Serre iterate. -/
def serreOrdinaryCoeff (k : ℂ) : ℕ → ℕ → ℍ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 =>
      Derivative.normalizedDerivOfComplex (serreOrdinaryCoeff k j 0) -
        fun τ ↦ (k + 2 * j) * 12⁻¹ * EisensteinSeries.E2 τ *
          serreOrdinaryCoeff k j 0 τ
  | j + 1, m + 1 =>
      Derivative.normalizedDerivOfComplex (serreOrdinaryCoeff k j (m + 1)) -
        (fun τ ↦ (k + 2 * j) * 12⁻¹ * EisensteinSeries.E2 τ *
          serreOrdinaryCoeff k j (m + 1) τ) +
        fun τ ↦ (2 * Real.pi * Complex.I)⁻¹ * serreOrdinaryCoeff k j m τ

/-- The constant coefficient of the zeroth Serre iterate is one. -/
theorem serreOrdinaryCoeff_zero_zero (k : ℂ) : serreOrdinaryCoeff k 0 0 = 1 :=
  (rfl)

/-- The zeroth Serre iterate has no positive-order ordinary derivatives. -/
@[simp] theorem serreOrdinaryCoeff_zero_succ (k : ℂ) (m : ℕ) :
    serreOrdinaryCoeff k 0 (m + 1) = 0 :=
  (rfl)

/-- Recursion for the constant coefficient of a successor Serre iterate. -/
theorem serreOrdinaryCoeff_succ_zero (k : ℂ) (j : ℕ) :
    serreOrdinaryCoeff k (j + 1) 0 =
      Derivative.normalizedDerivOfComplex (serreOrdinaryCoeff k j 0) -
        fun τ ↦ (k + 2 * j) * 12⁻¹ * EisensteinSeries.E2 τ *
          serreOrdinaryCoeff k j 0 τ :=
  (rfl)

/-- Recursion for a positive-order coefficient of a successor Serre iterate. -/
theorem serreOrdinaryCoeff_succ_succ (k : ℂ) (j m : ℕ) :
    serreOrdinaryCoeff k (j + 1) (m + 1) =
      Derivative.normalizedDerivOfComplex (serreOrdinaryCoeff k j (m + 1)) -
        (fun τ ↦ (k + 2 * j) * 12⁻¹ * EisensteinSeries.E2 τ *
          serreOrdinaryCoeff k j (m + 1) τ) +
        fun τ ↦ (2 * Real.pi * Complex.I)⁻¹ * serreOrdinaryCoeff k j m τ :=
  (rfl)

/-- No ordinary derivative above the Serre order occurs. -/
theorem serreOrdinaryCoeff_eq_zero (k : ℂ) {j m : ℕ} (h : j < m) :
    serreOrdinaryCoeff k j m = 0 := by
  induction j generalizing m with
  | zero => cases m <;> simp_all [serreOrdinaryCoeff]
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hm : j < m := by omega
      have hm' : j < m + 1 := by omega
      ext τ
      simp [serreOrdinaryCoeff, ih hm, ih hm', Derivative.normalizedDerivOfComplex]

/-- All ordinary coefficient functions are holomorphic on the upper half-plane. -/
theorem mdifferentiable_serreOrdinaryCoeff (k : ℂ) (j m : ℕ) :
    MDiff (serreOrdinaryCoeff k j m) := by
  induction j generalizing m with
  | zero => cases m <;> exact mdifferentiable_const
  | succ j ih =>
    have hmul (m : ℕ) : MDiff (fun τ : ℍ ↦
        (k + 2 * j) * 12⁻¹ * EisensteinSeries.E2 τ *
          serreOrdinaryCoeff k j m τ) :=
      (mdifferentiable_const.mul E2_mdifferentiable).mul (ih m)
    cases m with
    | zero => exact (Derivative.normalizedDerivOfComplex_mdifferentiable (ih 0)).sub (hmul 0)
    | succ m => exact
        ((Derivative.normalizedDerivOfComplex_mdifferentiable (ih (m + 1))).sub
          (hmul (m + 1))).add (mdifferentiable_const.mul (ih m))

/-- The highest ordinary derivative has the nonzero constant normalized coefficient. -/
@[simp] theorem serreOrdinaryCoeff_self (k : ℂ) (j : ℕ) :
    serreOrdinaryCoeff k j j = fun _ ↦ ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [serreOrdinaryCoeff, serreOrdinaryCoeff_eq_zero k (Nat.lt_succ_self j)]
    ext τ
    simp [Derivative.normalizedDerivOfComplex, ih, pow_succ, mul_comm]

private theorem serreOrdinaryCoeff_sum_step (k : ℂ) (j : ℕ) (τ : ℍ) (J : ℕ → ℂ) :
    ∑ m ∈ Finset.range (j + 2), serreOrdinaryCoeff k (j + 1) m τ * J m =
      (∑ m ∈ Finset.range (j + 1),
        (Derivative.normalizedDerivOfComplex (serreOrdinaryCoeff k j m) τ -
          (k + 2 * j) * 12⁻¹ * EisensteinSeries.E2 τ *
            serreOrdinaryCoeff k j m τ) * J m) +
      ∑ m ∈ Finset.range (j + 1),
        (2 * Real.pi * Complex.I)⁻¹ * serreOrdinaryCoeff k j m τ * J (m + 1) := by
  let A (m : ℕ) :=
    (Derivative.normalizedDerivOfComplex (serreOrdinaryCoeff k j m) τ -
      (k + 2 * j) * 12⁻¹ * EisensteinSeries.E2 τ *
        serreOrdinaryCoeff k j m τ) * J m
  let B (m : ℕ) :=
    (2 * Real.pi * Complex.I)⁻¹ * serreOrdinaryCoeff k j m τ * J (m + 1)
  have hz : A (j + 1) = 0 := by
    simp [A, serreOrdinaryCoeff_eq_zero k (Nat.lt_succ_self j),
      Derivative.normalizedDerivOfComplex]
  have hshift : (∑ m ∈ Finset.range (j + 1), A (m + 1)) + A 0 =
      ∑ m ∈ Finset.range (j + 1), A m := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, hz, add_zero]
  calc
    _ = (∑ m ∈ Finset.range (j + 1), (A (m + 1) + B m)) + A 0 := by
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro m _
        simp only [serreOrdinaryCoeff, Pi.add_apply, Pi.sub_apply]
        dsimp [A, B]
        ring
    _ = ((∑ m ∈ Finset.range (j + 1), A (m + 1)) + A 0) +
        ∑ m ∈ Finset.range (j + 1), B m := by rw [Finset.sum_add_distrib]; ring
    _ = _ := by rw [hshift]

/-- At every holomorphic germ, the Serre iterate is a triangular ordinary jet sum.
Only analyticity near the given upper-half-plane point is required. -/
theorem serreIter_eq_sum_ordinary (k : ℂ) (j : ℕ) (f : ℍ → ℂ) (τ : ℍ)
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) :
    serreIter k j f τ = ∑ m ∈ Finset.range (j + 1),
      serreOrdinaryCoeff k j m τ * iteratedDeriv m (f ∘ ofComplex) (τ : ℂ) := by
  induction j generalizing τ with
  | zero => simp [serreOrdinaryCoeff, Function.comp_apply]
  | succ j ih =>
    let G : ℂ → ℂ := ∑ m ∈ Finset.range (j + 1),
      (serreOrdinaryCoeff k j m ∘ ofComplex) * iteratedDeriv m (f ∘ ofComplex)
    have he : serreIter k j f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] G := by
      filter_upwards [hf.eventually_analyticAt,
        isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz hpos
      have hi := ih (ofComplex z) (by simpa [ofComplex_apply_of_im_pos hpos] using hz)
      simpa [G, Function.comp_apply, ofComplex_apply_of_im_pos hpos] using hi
    have hD (m : ℕ) : DifferentiableAt ℂ
        (serreOrdinaryCoeff k j m ∘ ofComplex) (τ : ℂ) :=
      UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_serreOrdinaryCoeff k j m τ)
    have hJ (m : ℕ) : DifferentiableAt ℂ
        (iteratedDeriv m (f ∘ ofComplex)) (τ : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hf.iterated_deriv m).differentiableAt
    have hg : HasDerivAt G
        (∑ m ∈ Finset.range (j + 1),
          (deriv (serreOrdinaryCoeff k j m ∘ ofComplex) (τ : ℂ) *
              iteratedDeriv m (f ∘ ofComplex) (τ : ℂ) +
            serreOrdinaryCoeff k j m τ *
              deriv (iteratedDeriv m (f ∘ ofComplex)) (τ : ℂ))) (τ : ℂ) := by
      simpa [G, Function.comp_apply] using
        HasDerivAt.sum (fun m (_ : m ∈ Finset.range (j + 1)) ↦
          (hD m).hasDerivAt.mul (hJ m).hasDerivAt)
    rw [serreIter_succ, Derivative.serreDerivative_apply,
      Derivative.normalizedDerivOfComplex, he.deriv_eq, hg.deriv, ih τ hf]
    rw [serreOrdinaryCoeff_sum_step]
    simp only [Derivative.normalizedDerivOfComplex, ← iteratedDeriv_succ,
      Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_mul, mul_add]
    simp_rw [mul_assoc]
    ring

/-- The ordinary expansion may be padded to any range strictly larger than the Serre order. -/
theorem serreIter_eq_sum_range_ordinary (k : ℂ) (j n : ℕ) (f : ℍ → ℂ) (τ : ℍ)
    (hjn : j < n) (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) :
    serreIter k j f τ = ∑ m ∈ Finset.range n,
      serreOrdinaryCoeff k j m τ * iteratedDeriv m (f ∘ ofComplex) (τ : ℂ) := by
  rw [serreIter_eq_sum_ordinary k j f τ hf]
  apply Finset.sum_subset (Finset.range_mono hjn)
  intro m _ hnot
  have hjm : j < m := by
    have hmj : j + 1 ≤ m := by simpa only [Finset.mem_range, not_lt] using hnot
    omega
  rw [congrFun (serreOrdinaryCoeff_eq_zero k hjm) τ, Pi.zero_apply, zero_mul]

/-- The change from ordinary initial jets to covariant initial jets. -/
def covariantJetMatrix (k : ℂ) (s : ℕ) (τ : ℍ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ serreOrdinaryCoeff k i j τ

/-- Entries of the ordinary-to-covariant jet matrix. -/
@[simp] theorem covariantJetMatrix_apply (k : ℂ) (s : ℕ) (τ : ℍ) (i j : Fin s) :
    covariantJetMatrix k s τ i j = serreOrdinaryCoeff k i j τ :=
  (rfl)

/-- The determinant of the jet matrix is `∏ j, (2πi)⁻ʲ`, the product of its diagonal entries. -/
theorem covariantJetMatrix_det (k : ℂ) (s : ℕ) (τ : ℍ) :
    (covariantJetMatrix k s τ).det =
      ∏ j : Fin s, ((2 * Real.pi * Complex.I)⁻¹ : ℂ) ^ (j : ℕ) := by
  calc
    _ = ∏ j : Fin s, covariantJetMatrix k s τ j j :=
      Matrix.det_of_isLowerTriangular _ (fun i j hij ↦
        congrFun (serreOrdinaryCoeff_eq_zero k (Fin.lt_def.mp hij)) τ)
    _ = _ := Finset.prod_congr rfl fun j _ ↦ congrFun (serreOrdinaryCoeff_self k j) τ

/-- Covariant initial jets and ordinary initial jets have an invertible coordinate change. -/
theorem covariantJetMatrix_det_ne_zero (k : ℂ) (s : ℕ) (τ : ℍ) :
    (covariantJetMatrix k s τ).det ≠ 0 := by
  rw [covariantJetMatrix_det]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    pow_ne_zero _ (inv_ne_zero Complex.two_pi_I_ne_zero)

/-- The exact linear equivalence from ordinary to covariant initial jets. -/
def covariantJetEquiv (k : ℂ) (s : ℕ) (τ : ℍ) : (Fin s → ℂ) ≃ₗ[ℂ] (Fin s → ℂ) :=
  Matrix.toLinearEquiv (Pi.basisFun ℂ (Fin s)) (covariantJetMatrix k s τ)
    (isUnit_iff_ne_zero.mpr (covariantJetMatrix_det_ne_zero k s τ))

/-- Application of the ordinary-to-covariant jet equivalence. -/
@[simp] theorem covariantJetEquiv_apply (k : ℂ) (s : ℕ) (τ : ℍ) (v : Fin s → ℂ) :
    covariantJetEquiv k s τ v = (covariantJetMatrix k s τ).mulVec v := by
  rw [covariantJetEquiv, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin',
    Matrix.toLin'_apply', Matrix.mulVecLin_apply]

/-- The triangular coordinate equivalence gives exactly the covariant initial jets. -/
theorem covariantJetEquiv_apply_ordinaryJet (k : ℂ) (s : ℕ) (f : ℍ → ℂ) (τ : ℍ)
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) :
    covariantJetEquiv k s τ (fun m ↦ iteratedDeriv m (f ∘ ofComplex) (τ : ℂ)) =
      fun (j : Fin s) ↦ serreIter k j f τ := by
  rw [covariantJetEquiv_apply]
  ext j
  simp only [Matrix.mulVec, dotProduct, covariantJetMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦
    serreOrdinaryCoeff k j m τ * iteratedDeriv m (f ∘ ofComplex) (τ : ℂ)) s]
  exact (serreIter_eq_sum_range_ordinary k j s f τ j.isLt hf).symm

/-- For an analytic complex germ at a point with positive imaginary part, the coordinate
equivalence records the covariant jets at that point. -/
theorem covariantJetEquiv_apply_ofComplex (k : ℂ) (s : ℕ) (y : ℂ → ℂ)
    {z : ℂ} (hz : 0 < z.im) (hy : AnalyticAt ℂ y z) :
    covariantJetEquiv k s (ofComplex z) (fun m ↦ iteratedDeriv m y z) =
      fun (j : Fin s) ↦ serreIter k j (fun τ ↦ y τ) (ofComplex z) := by
  have hf := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex_of_im_pos y hz hy
  have he : ((fun τ : ℍ ↦ y τ) ∘ ofComplex) =ᶠ[𝓝 z] y :=
    (eventuallyEq_coe_comp_ofComplex hz).fun_comp y
  simpa only [ofComplex_apply_of_im_pos hz, he.iteratedDeriv_eq] using
    covariantJetEquiv_apply_ordinaryJet k s (fun τ ↦ y τ) (ofComplex z) hf

end TauCeti
