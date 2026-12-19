/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.NumberTheory.Modular
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm

/-!
# Analytic dual frames and polynomial weak forms

This file isolates the algebraic and convergent-series core of the contragredient-frame
construction.  The dual frame is the inverse transpose, never the conjugate transpose.  The
inverse coefficients and their common disc of normal convergence are derived from analytic
matrix inversion at the invertible constant term; they are not extra cusp assumptions.
-/

public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup Polynomial
open scoped BigOperators ENNReal Manifold Matrix Matrix.Norms.Operator Topology

namespace TauCeti.Terry

/-- A square complex matrix of dimension `d`. -/
abbrev CMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- A complex column vector of dimension `d`. -/
abbrev CVector (d : ℕ) := Fin d → ℂ

/-- The integral modular group. -/
abbrev ModularGroup := Matrix.SpecialLinearGroup (Fin 2) ℤ

private theorem mdifferentiable_finsetSum {ι : Type*} (s : Finset ι)
    (f : ι → UpperHalfPlane → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) :
    MDiff fun τ ↦ ∑ i ∈ s, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mdifferentiable_const : MDiff fun _ : UpperHalfPlane ↦ (0 : ℂ))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem mdifferentiable_finsetProd {ι : Type*} (s : Finset ι)
    (f : ι → UpperHalfPlane → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) :
    MDiff fun τ ↦ ∏ i ∈ s, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mdifferentiable_const : MDiff fun _ : UpperHalfPlane ↦ (1 : ℂ))
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem mdifferentiable_det {d : ℕ} (A : UpperHalfPlane → CMatrix d)
    (hA : ∀ i j, MDiff fun τ ↦ A τ i j) : MDiff fun τ ↦ (A τ).det := by
  rw [show (fun τ ↦ (A τ).det) = fun τ ↦
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A τ (σ i) i by
    funext τ
    exact Matrix.det_apply' (A τ)]
  apply mdifferentiable_finsetSum Finset.univ
  intro σ _
  exact (mdifferentiable_const : MDiff fun _ : UpperHalfPlane ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul
    (mdifferentiable_finsetProd Finset.univ (fun i τ ↦ A τ (σ i) i)
      fun i _ ↦ hA (σ i) i)

private theorem pairing_contragredient {d : ℕ} (c : ℂ) (R A : CMatrix d) (v : CVector d)
    (hc : c ≠ 0) (hR : IsUnit R.det) :
    (c • (R * A))ᵀ *ᵥ (c⁻¹ • (R⁻¹)ᵀ *ᵥ v) = Aᵀ *ᵥ v := by
  have hRT : Rᵀ * (R⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    simpa using congrArg Matrix.transpose (Matrix.nonsing_inv_mul R hR)
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mulVec_smul,
    Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [Matrix.mulVec_mulVec, mul_assoc, hRT, mul_one]

private theorem pairing_covariant {d : ℕ} (c : ℂ) (R D : CMatrix d) (v : CVector d)
    (hc : c ≠ 0) (hR : IsUnit R.det) :
    (c⁻¹ • ((R⁻¹)ᵀ * D))ᵀ *ᵥ (c • (R *ᵥ v)) = Dᵀ *ᵥ v := by
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mulVec_mulVec, mul_assoc,
    Matrix.nonsing_inv_mul R hR, mul_one]

/-- Pointwise inverse transpose.  This is the contragredient operation; it contains no complex
conjugation. -/
def inverseTranspose {d : ℕ} (Φ : UpperHalfPlane → CMatrix d) (τ : UpperHalfPlane) : CMatrix d :=
  (Φ τ)⁻¹ᵀ

/-- Entrywise holomorphy and nowhere-vanishing determinant are the precise upper-half-plane
hypotheses needed by the inverse-transpose construction. -/
structure HolomorphicFrame (d : ℕ) where
  /-- The actual matrix-valued frame. -/
  toFun : UpperHalfPlane → CMatrix d
  /-- Every matrix entry is holomorphic on the upper half-plane. -/
  mdifferentiable_entry : ∀ i j, MDiff fun τ ↦ toFun τ i j
  /-- The determinant has no zero in the upper half-plane. -/
  det_ne_zero : ∀ τ, (toFun τ).det ≠ 0

namespace HolomorphicFrame

variable {d : ℕ} (Φ : HolomorphicFrame d)

/-- The actual contragredient frame. -/
def dual (τ : UpperHalfPlane) : CMatrix d := inverseTranspose Φ.toFun τ

/-- Every entry of the inverse-transpose is holomorphic; the determinant hypothesis removes the
only possible denominator zeros in the adjugate formula. -/
theorem dual_mdifferentiable_entry (i j : Fin d) : MDiff fun τ ↦ Φ.dual τ i j := by
  have hdet : MDiff fun τ ↦ (Φ.toFun τ).det :=
    mdifferentiable_det Φ.toFun Φ.mdifferentiable_entry
  have hadj : MDiff fun τ ↦ (Φ.toFun τ).adjugate j i := by
    rw [show (fun τ ↦ (Φ.toFun τ).adjugate j i) = fun τ ↦
        (Matrix.updateRow (Φ.toFun τ) i (Pi.single j 1)).det by
      funext τ
      exact Matrix.adjugate_apply (Φ.toFun τ) j i]
    apply mdifferentiable_det
    intro a b
    by_cases h : a = i
    · subst a
      simp only [Matrix.updateRow_self]
      exact mdifferentiable_const
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]
      exact Φ.mdifferentiable_entry a b
  rw [show (fun τ ↦ Φ.dual τ i j) =
      (fun τ ↦ (Φ.toFun τ).det)⁻¹ * fun τ ↦ (Φ.toFun τ).adjugate j i by
    funext τ
    simp only [dual, inverseTranspose, Matrix.transpose_apply, Matrix.inv_def,
      Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, Pi.inv_apply, Pi.mul_apply]]
  exact (hdet.inv Φ.det_ne_zero).mul hadj

/-- The original transpose followed by the dual frame is the identity. -/
theorem transpose_mul_dual (τ : UpperHalfPlane) : (Φ.toFun τ)ᵀ * Φ.dual τ = 1 := by
  rw [dual, inverseTranspose, ← transpose_mul]
  simpa using congrArg Matrix.transpose
    (Matrix.nonsing_inv_mul (Φ.toFun τ) (isUnit_iff_ne_zero.mpr (Φ.det_ne_zero τ)))

/-- The dual frame followed by the original transpose is the identity. -/
theorem dual_mul_transpose (τ : UpperHalfPlane) : Φ.dual τ * (Φ.toFun τ)ᵀ = 1 := by
  rw [dual, inverseTranspose, ← transpose_mul]
  simpa using congrArg Matrix.transpose
    (Matrix.mul_nonsing_inv (Φ.toFun τ) (isUnit_iff_ne_zero.mpr (Φ.det_ne_zero τ)))

/-- Applying the dual after taking the frame pairing recovers the original column. -/
theorem dual_mulVec_pairing (G : UpperHalfPlane → CVector d) (τ : UpperHalfPlane) :
    Φ.dual τ *ᵥ ((Φ.toFun τ)ᵀ *ᵥ G τ) = G τ := by
  rw [Matrix.mulVec_mulVec, Φ.dual_mul_transpose, Matrix.one_mulVec]

/-- Pairing a dual-frame linear combination with the original frame recovers its coordinates. -/
theorem pairing_dual_mulVec (v : CVector d) (τ : UpperHalfPlane) :
    (Φ.toFun τ)ᵀ *ᵥ (Φ.dual τ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Φ.transpose_mul_dual, Matrix.one_mulVec]

end HolomorphicFrame

/-- An actual weight-`k`, `ρ`-covariant frame on the modular group.  Growth is recorded after
every modular translate, componentwise, so the columns are genuine weak vector-valued forms. -/
structure WeakFrame (d : ℕ) (k : ℤ) extends HolomorphicFrame d where
  /-- The matrix representation. -/
  rho : ModularGroup → CMatrix d
  /-- The actual frame covariance law. -/
  transform : ∀ (γ : ModularGroup) (τ : UpperHalfPlane),
    toFun (γ • τ) = UpperHalfPlane.denom γ τ ^ k • (rho γ * toFun τ)
  /-- Native weight-`k` slash-normalized cusp growth for every translated component. -/
  translated_growth : ∀ (g : ModularGroup) (i j : Fin d), ∃ C : ℝ,
    (fun τ ↦ ‖UpperHalfPlane.denom g τ ^ (-k) * toFun (g • τ) i j‖) =O[
      Filter.atTop.comap UpperHalfPlane.im] fun τ ↦ Real.exp (C * τ.im)

namespace WeakFrame

variable {d : ℕ} {k : ℤ} (Φ : WeakFrame d k)

/-- Every representation matrix is invertible; this follows from covariance because both frame
determinants and the scalar automorphy factor are nonzero. -/
theorem rho_det_ne_zero (γ : ModularGroup) (τ : UpperHalfPlane) :
    (Φ.rho γ).det ≠ 0 := by
  intro hρ
  have hdet := congrArg Matrix.det (Φ.transform γ τ)
  rw [Matrix.det_smul, Matrix.det_mul, hρ, zero_mul, mul_zero] at hdet
  exact Φ.det_ne_zero (γ • τ) hdet

/-- The inverse-transpose frame transforms with reciprocal weight and the contragredient
representation. -/
theorem dual_transform_native (γ : ModularGroup) (τ : UpperHalfPlane) :
    Φ.toHolomorphicFrame.dual (γ • τ) =
      UpperHalfPlane.denom γ τ ^ (-k) •
        ((Φ.rho γ)⁻¹ᵀ * Φ.toHolomorphicFrame.dual τ) := by
  rw [HolomorphicFrame.dual, inverseTranspose, Φ.transform]
  have hρ : IsUnit (Φ.rho γ).det := isUnit_iff_ne_zero.mpr (Φ.rho_det_ne_zero γ τ)
  have hΦ : IsUnit (Φ.toFun τ).det := isUnit_iff_ne_zero.mpr (Φ.det_ne_zero τ)
  have hprod : IsUnit (Φ.rho γ * Φ.toFun τ).det := by
    simpa [Matrix.det_mul] using hρ.mul hΦ
  let _ : Invertible (UpperHalfPlane.denom γ τ ^ k) :=
    invertibleOfNonzero (zpow_ne_zero k (UpperHalfPlane.denom_ne_zero γ τ))
  rw [Matrix.inv_smul _ _ hprod]
  rw [Matrix.mul_inv_rev]
  simp [HolomorphicFrame.dual, inverseTranspose, Matrix.transpose_mul, _root_.zpow_neg]

end WeakFrame

/-- An actual vector-valued weak form on the contragredient side of a frame. -/
structure DualWeakForm {d : ℕ} {k : ℤ} (Φ : WeakFrame d k) where
  /-- The vector-valued function. -/
  toFun : UpperHalfPlane → CVector d
  /-- Componentwise holomorphy on the upper half-plane. -/
  mdifferentiable_entry : ∀ i, MDiff fun τ ↦ toFun τ i
  /-- Actual weight `-k`, contragredient transformation law. -/
  transform : ∀ (γ : ModularGroup) (τ : UpperHalfPlane), toFun (γ • τ) =
    UpperHalfPlane.denom γ τ ^ (-k) • ((Φ.rho γ)⁻¹ᵀ *ᵥ toFun τ)
  /-- Native weight-`-k` slash-normalized exponential growth at every cusp. -/
  translated_growth : ∀ (g : ModularGroup) (i : Fin d), ∃ C : ℝ,
    (fun τ ↦ ‖UpperHalfPlane.denom g τ ^ k * toFun (g • τ) i‖) =O[
      Filter.atTop.comap UpperHalfPlane.im] fun τ ↦ Real.exp (C * τ.im)

namespace DualWeakForm

variable {d : ℕ} {k : ℤ} {Φ : WeakFrame d k} (G : DualWeakForm Φ)

@[ext]
public theorem ext {G H : DualWeakForm Φ} (h : G.toFun = H.toFun) : G = H := by
  cases G
  cases H
  cases h
  rfl

/-- The scalar vector of bilinear frame pairings. -/
@[expose] public def pairing (τ : UpperHalfPlane) : CVector d := (Φ.toFun τ)ᵀ *ᵥ G.toFun τ

/-- Frame pairings are holomorphic componentwise. -/
theorem pairing_mdifferentiable (i : Fin d) : MDiff fun τ ↦ G.pairing τ i := by
  rw [show (fun τ ↦ G.pairing τ i) = fun τ ↦ ∑ a, Φ.toFun τ a i * G.toFun τ a by
    funext τ
    simp only [pairing, Matrix.mulVec, dotProduct, Matrix.transpose_apply]]
  apply mdifferentiable_finsetSum Finset.univ
  intro a _
  exact (Φ.mdifferentiable_entry a i).mul (G.mdifferentiable_entry a)

/-- The frame representation and its contragredient cancel in every bilinear pairing. -/
theorem pairing_transform (γ : ModularGroup) (τ : UpperHalfPlane) :
    G.pairing (γ • τ) = G.pairing τ := by
  rw [pairing, pairing, Φ.transform, G.transform]
  simpa only [_root_.zpow_neg] using pairing_contragredient
    (UpperHalfPlane.denom γ τ ^ k) (Φ.rho γ) (Φ.toFun τ) (G.toFun τ)
      (zpow_ne_zero k (UpperHalfPlane.denom_ne_zero γ τ))
      (isUnit_iff_ne_zero.mpr (Φ.rho_det_ne_zero γ τ))

/-- Every translated scalar pairing has an explicit exponential bound, obtained by multiplying
the component bounds and taking a finite common exponent. -/
theorem pairing_growth (g : ModularGroup) (i : Fin d) : ∃ C : ℝ,
    (fun τ ↦ G.pairing (g • τ) i) =O[Filter.atTop.comap UpperHalfPlane.im]
      fun τ ↦ Real.exp (C * τ.im) := by
  choose CΦ hΦ using fun a : Fin d ↦ Φ.translated_growth 1 a i
  choose CG hG using G.translated_growth 1
  let C : ℝ := ∑ a : Fin d, |CΦ a + CG a|
  refine ⟨C, ?_⟩
  have hsum :
      (∑ a : Fin d, fun τ ↦ Φ.toFun τ a i * G.toFun τ a) =O[
        Filter.atTop.comap UpperHalfPlane.im] fun τ ↦ Real.exp (C * τ.im) := by
    apply Asymptotics.IsBigO.sum
    intro a _
    have hnorm :
        (fun τ ↦ ‖Φ.toFun τ a i * G.toFun τ a‖) =O[
          Filter.atTop.comap UpperHalfPlane.im]
          fun τ ↦ Real.exp ((CΦ a + CG a) * τ.im) := by
      simpa only [map_one, one_smul, UpperHalfPlane.denom_one, _root_.one_zpow, one_mul, norm_mul,
        ← Real.exp_add, add_mul] using (hΦ a).mul (hG a)
    apply UpperHalfPlane.isBigO_exp_mul_im_of_le _ hnorm.of_norm_left
    exact (le_abs_self (CΦ a + CG a)).trans
      (Finset.single_le_sum (fun b _ ↦ abs_nonneg (CΦ b + CG b)) (Finset.mem_univ a))
  apply hsum.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl
  simp only [pairing, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply]
  exact (congrFun (G.pairing_transform g τ) i).symm

/-- Each bilinear frame pairing of an actual contragredient weak vector is a native weight-zero
weak form on the full modular group. -/
theorem pairing_isWeakForm (i : Fin d) : IsWeakForm ⊤ 0 (fun τ ↦ G.pairing τ i) where
  mdifferentiable := G.pairing_mdifferentiable i
  slash_eq γ _ := by
    rw [ModularForm.SL_slash_zero]
    funext τ
    exact congrFun (G.pairing_transform γ τ) i
  exists_isBigO_exp g := by
    obtain ⟨C, hC⟩ := G.pairing_growth g i
    refine ⟨C, ?_⟩
    rw [ModularForm.SL_slash_zero]
    exact hC

end DualWeakForm

/-- An actual vector-valued weak form on the original `ρ`-covariant side. -/
public structure CovariantWeakForm {d : ℕ} {k : ℤ} (Φ : WeakFrame d k) where
  /-- The vector-valued function. -/
  toFun : UpperHalfPlane → CVector d
  /-- Componentwise holomorphy on the upper half-plane. -/
  mdifferentiable_entry : ∀ i, MDiff fun τ ↦ toFun τ i
  /-- Actual weight `k`, `ρ`-covariant transformation law. -/
  transform : ∀ (γ : ModularGroup) (τ : UpperHalfPlane),
    toFun (γ • τ) = UpperHalfPlane.denom γ τ ^ k • (Φ.rho γ *ᵥ toFun τ)
  /-- Native weight-`k` slash-normalized exponential growth at every cusp. -/
  translated_growth : ∀ (g : ModularGroup) (i : Fin d), ∃ C : ℝ,
    (fun τ ↦ ‖UpperHalfPlane.denom g τ ^ (-k) * toFun (g • τ) i‖) =O[
      Filter.atTop.comap UpperHalfPlane.im] fun τ ↦ Real.exp (C * τ.im)

namespace CovariantWeakForm

variable {d : ℕ} {k : ℤ} {Φ : WeakFrame d k} (F : CovariantWeakForm Φ)

@[ext]
public theorem ext {F G : CovariantWeakForm Φ} (h : F.toFun = G.toFun) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- Scalar coordinates obtained by pairing with the actual inverse-transpose frame. -/
@[expose] public def pairing (τ : UpperHalfPlane) : CVector d :=
  (Φ.toHolomorphicFrame.dual τ)ᵀ *ᵥ F.toFun τ

/-- The rho-side scalar coordinates are holomorphic. -/
public theorem pairing_mdifferentiable (i : Fin d) : MDiff fun τ ↦ F.pairing τ i := by
  rw [show (fun τ ↦ F.pairing τ i) = fun τ ↦
      ∑ a, Φ.toHolomorphicFrame.dual τ a i * F.toFun τ a by
    funext τ
    simp only [pairing, Matrix.mulVec, dotProduct, Matrix.transpose_apply]]
  apply mdifferentiable_finsetSum Finset.univ
  intro a _
  exact (Φ.toHolomorphicFrame.dual_mdifferentiable_entry a i).mul
    (F.mdifferentiable_entry a)

/-- The covariant representation cancels its inverse in every dual-frame pairing. -/
public theorem pairing_transform (γ : ModularGroup) (τ : UpperHalfPlane) :
    F.pairing (γ • τ) = F.pairing τ := by
  rw [pairing, pairing, Φ.dual_transform_native, F.transform]
  simpa only [_root_.zpow_neg] using pairing_covariant
    (UpperHalfPlane.denom γ τ ^ k) (Φ.rho γ) (Φ.dual τ) (F.toFun τ)
      (zpow_ne_zero k (UpperHalfPlane.denom_ne_zero γ τ))
      (isUnit_iff_ne_zero.mpr (Φ.rho_det_ne_zero γ τ))

end CovariantWeakForm

/-- An actual analytic cusp gauge `H`, with the one necessary local hypothesis `H(0)` invertible.
All Taylor coefficients, including those of `H⁻¹`, are derived below. -/
public structure CuspGauge (d : ℕ) where
  /-- The actual matrix-valued cusp gauge. -/
  gauge : ℂ → CMatrix d
  /-- Analyticity at the cusp coordinate `q = 0`. -/
  analyticAt_gauge : AnalyticAt ℂ gauge 0
  /-- The constant matrix is invertible. -/
  gauge_zero_isUnit : IsUnit (gauge 0)

namespace CuspGauge

variable {d : ℕ} (g : CuspGauge d)

private theorem series_apply_const (p : FormalMultilinearSeries ℂ ℂ (CMatrix d))
    (n : ℕ) (q : ℂ) : p n (fun _ ↦ q) = q ^ n • p n (fun _ ↦ 1) := by
  simpa using (p n).map_smul_univ (fun _ ↦ q) (fun _ ↦ 1)

private theorem series_zero_eq {f : ℂ → CMatrix d}
    {p : FormalMultilinearSeries ℂ ℂ (CMatrix d)}
    (h : HasFPowerSeriesAt f p 0) : p 0 (fun _ ↦ 1) = f 0 := by
  obtain ⟨r, hr⟩ := h
  have hzero : ∀ n, n ≠ 0 → p n (fun _ ↦ (0 : ℂ)) = 0 := by
    intro n hn
    have hnpos : 0 < n := pos_iff_ne_zero.2 hn
    exact ContinuousMultilinearMap.map_coord_zero (p n) (⟨0, hnpos⟩ : Fin n) rfl
  have hs := (hr.hasSum (by simp [hr.r_pos])).unique (hasSum_single 0 hzero)
  calc
    p 0 (fun _ ↦ 1) = p 0 (fun _ ↦ 0) :=
      congrArg (p 0) (Subsingleton.elim _ _)
    _ = f 0 := by simpa only [zero_add] using hs.symm

/-- The Taylor series of the actual gauge, selected from its analytic germ. -/
public def gaugeSeries : FormalMultilinearSeries ℂ ℂ (CMatrix d) :=
  Classical.choose g.analyticAt_gauge

public theorem hasFPowerSeriesAt_gauge :
    HasFPowerSeriesAt g.gauge g.gaugeSeries 0 :=
  Classical.choose_spec g.analyticAt_gauge

/-- The Taylor coefficients of the actual gauge. -/
public def A (n : ℕ) : CMatrix d := g.gaugeSeries n (fun _ ↦ 1)

/-- Evaluating the selected gauge series in the constant direction gives its actual Taylor
coefficient multiplied by the corresponding power. -/
public theorem gaugeSeries_apply (n : ℕ) (q : ℂ) :
    g.gaugeSeries n (fun _ ↦ q) = q ^ n • g.A n :=
  series_apply_const g.gaugeSeries n q

/-- The analytic matrix inverse of the gauge. -/
public def inverseGauge (q : ℂ) : CMatrix d := Ring.inverse (g.gauge q)

/-- Analytic matrix inversion gives an analytic inverse germ at the cusp. -/
public theorem analyticAt_inverseGauge : AnalyticAt ℂ g.inverseGauge 0 := by
  rw [show g.inverseGauge = Ring.inverse ∘ g.gauge by rfl]
  have hinv : AnalyticAt ℂ (Ring.inverse : CMatrix d → CMatrix d) (g.gauge 0) :=
    analyticAt_inverse (𝕜 := ℂ) (IsUnit.unit g.gauge_zero_isUnit)
  exact hinv.comp g.analyticAt_gauge

/-- The Taylor series of the analytically derived inverse gauge. -/
public def inverseSeries : FormalMultilinearSeries ℂ ℂ (CMatrix d) :=
  Classical.choose g.analyticAt_inverseGauge

public theorem hasFPowerSeriesAt_inverseGauge :
    HasFPowerSeriesAt g.inverseGauge g.inverseSeries 0 :=
  Classical.choose_spec g.analyticAt_inverseGauge

/-- The inverse-gauge coefficients; these are outputs of analytic inversion, not structure
fields. -/
public def B (n : ℕ) : CMatrix d := g.inverseSeries n (fun _ ↦ 1)

/-- Evaluating the selected inverse series in the constant direction gives its derived Taylor
coefficient multiplied by the corresponding power. -/
public theorem inverseSeries_apply (n : ℕ) (q : ℂ) :
    g.inverseSeries n (fun _ ↦ q) = q ^ n • g.B n :=
  series_apply_const g.inverseSeries n q

/-- The analytic germs of `H` and `H⁻¹` have a common positive convergence ball. -/
public theorem exists_common_ball :
    ∃ r : ℝ≥0∞, 0 < r ∧
      HasFPowerSeriesOnBall g.gauge g.gaugeSeries 0 r ∧
      HasFPowerSeriesOnBall g.inverseGauge g.inverseSeries 0 r ∧
      ∀ q ∈ Metric.eball (0 : ℂ) r, IsUnit (g.gauge q) := by
  obtain ⟨rA, hA⟩ := g.hasFPowerSeriesAt_gauge
  obtain ⟨rB, hB⟩ := g.hasFPowerSeriesAt_inverseGauge
  have hunit_nhds : {M : CMatrix d | IsUnit M} ∈ 𝓝 (g.gauge 0) :=
    Units.nhds (IsUnit.unit g.gauge_zero_isUnit)
  have hpre : g.gauge ⁻¹' {M : CMatrix d | IsUnit M} ∈ 𝓝 0 :=
    g.analyticAt_gauge.continuousAt hunit_nhds
  obtain ⟨rU, hrU, hU⟩ := EMetric.mem_nhds_iff.mp hpre
  refine ⟨min rA (min rB rU), by simp [hA.r_pos, hB.r_pos, hrU],
    hA.mono (by simp [hA.r_pos, hB.r_pos, hrU]) (by simp),
    hB.mono (by simp [hA.r_pos, hB.r_pos, hrU]) (by simp), ?_⟩
  intro q hq
  exact hU (Metric.eball_subset_eball (min_le_right _ _ |>.trans (min_le_right _ _)) hq)

/-- The actual gauge coefficients normally converge on a positive analytic neighborhood. -/
public theorem exists_hasSum_gauge :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ q ∈ Metric.eball (0 : ℂ) r,
      @HasSum (CMatrix d) ℕ Matrix.linftyOpNormedAddCommGroup.toAddCommMonoid
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun n : ℕ ↦ g.gaugeSeries n (fun _ ↦ q - 0)) (g.gauge q)
        (SummationFilter.unconditional ℕ) := by
  obtain ⟨r, hr, hA, -, -⟩ := g.exists_common_ball
  exact ⟨r, hr, fun q hq ↦ hA.hasSum_sub hq⟩

/-- Normal convergence of the analytically derived inverse coefficients on the same positive
neighborhood. -/
public theorem exists_hasSum_inverseGauge :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ q ∈ Metric.eball (0 : ℂ) r,
      @HasSum (CMatrix d) ℕ Matrix.linftyOpNormedAddCommGroup.toAddCommMonoid
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun n : ℕ ↦ g.inverseSeries n (fun _ ↦ q - 0)) (g.inverseGauge q)
        (SummationFilter.unconditional ℕ) := by
  obtain ⟨r, hr, -, hB, -⟩ := g.exists_common_ball
  exact ⟨r, hr, fun q hq ↦ hB.hasSum_sub hq⟩

/-- The inverse expansion starts with the genuine inverse of the constant coefficient. -/
@[simp]
public theorem B_zero : g.B 0 = Ring.inverse (g.A 0) := by
  rw [B, A, series_zero_eq g.hasFPowerSeriesAt_inverseGauge,
    series_zero_eq g.hasFPowerSeriesAt_gauge]
  rfl

private theorem iteratedDeriv_gauge (n : ℕ) :
    iteratedDeriv n g.gauge 0 = n.factorial • g.A n := by
  obtain ⟨r, hr⟩ := g.hasFPowerSeriesAt_gauge
  rw [iteratedDeriv_eq_iteratedFDeriv, A]
  exact (hr.factorial_smul (1 : ℂ) n).symm

private theorem iteratedDeriv_inverseGauge (n : ℕ) :
    iteratedDeriv n g.inverseGauge 0 = n.factorial • g.B n := by
  obtain ⟨r, hr⟩ := g.hasFPowerSeriesAt_inverseGauge
  rw [iteratedDeriv_eq_iteratedFDeriv, B]
  exact (hr.factorial_smul (1 : ℂ) n).symm

/-- The Taylor coefficients of the actual gauge and its analytically derived inverse satisfy the
full finite Cauchy convolution identity. -/
public theorem A_mul_B_convolution (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), g.A i * g.B (n - i) = if n = 0 then 1 else 0 := by
  obtain ⟨r, hr, -, -, hunit⟩ := g.exists_common_ball
  have heball : Metric.eball (0 : ℂ) r ∈ 𝓝 0 := Metric.eball_mem_nhds 0 hr
  have hprod : (fun q ↦ g.gauge q * g.inverseGauge q) =ᶠ[𝓝 0]
      fun _ ↦ (1 : CMatrix d) := by
    filter_upwards [heball] with q hq
    exact Ring.mul_inverse_cancel _ (hunit q hq)
  have hderiv := hprod.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_mul g.analyticAt_gauge.contDiffAt
    g.analyticAt_inverseGauge.contDiffAt] at hderiv
  simp_rw [g.iteratedDeriv_gauge, g.iteratedDeriv_inverseGauge] at hderiv
  rw [iteratedDeriv_const] at hderiv
  have hscaled :
      (∑ i ∈ Finset.range (n + 1),
        n.choose i * (i.factorial • g.A i) *
          ((n - i).factorial • g.B (n - i))) =
        n.factorial •
          ∑ i ∈ Finset.range (n + 1), g.A i * g.B (n - i) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← nsmul_eq_mul]
    simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_comm (n - i).factorial,
      Nat.choose_mul_factorial_mul_factorial hin]
  rw [hscaled] at hderiv
  have hrhs : (if n = 0 then (1 : CMatrix d) else 0) =
      n.factorial • (if n = 0 then (1 : CMatrix d) else 0) := by
    split_ifs with hn
    · subst n
      simp
    · simp
  rw [hrhs] at hderiv
  ext a b
  have hab := congrFun (congrFun hderiv a) b
  exact nsmul_right_injective n.factorial_ne_zero hab

/-- The constant Taylor coefficient is invertible because it is the value of the gauge at zero. -/
public theorem A_zero_isUnit : IsUnit (g.A 0) := by
  rw [A, series_zero_eq g.hasFPowerSeriesAt_gauge]
  exact g.gauge_zero_isUnit

/-- In every positive degree the full convolution splits into its constant-left term and a finite
tail. -/
public theorem positive_convolution (n : ℕ) :
    g.A 0 * g.B (n + 1) +
      ∑ r ∈ Finset.range (n + 1), g.A (r + 1) * g.B (n - r) = 0 := by
  have h := g.A_mul_B_convolution (n + 1)
  simpa [Finset.sum_range_succ', Nat.succ_sub_succ_eq_sub, add_comm, add_left_comm, add_assoc]
    using h

/-- The complete recursive inverse-coefficient formula, derived from the analytic product
identity rather than imposed as cusp data. -/
public theorem B_succ (n : ℕ) :
    g.B (n + 1) = -Ring.inverse (g.A 0) *
      ∑ r ∈ Finset.range (n + 1), g.A (r + 1) * g.B (n - r) := by
  let S := ∑ r ∈ Finset.range (n + 1), g.A (r + 1) * g.B (n - r)
  have h := congrArg (fun M : CMatrix d ↦ Ring.inverse (g.A 0) * M)
    (g.positive_convolution n)
  have h' : g.B (n + 1) + Ring.inverse (g.A 0) * S = 0 := by
    simpa only [mul_add, ← mul_assoc, Ring.inverse_mul_cancel _ g.A_zero_isUnit, one_mul,
      mul_zero] using h
  exact (eq_neg_of_add_eq_zero_left h').trans (by simp [S])

/-- The inverse-transpose gauge has coefficients `B n` transposed. -/
public def dualCoeff (n : ℕ) : CMatrix d := (g.B n)ᵀ

@[simp]
theorem dualCoeff_zero : g.dualCoeff 0 = (Ring.inverse (g.A 0))ᵀ := by
  rw [dualCoeff, g.B_zero]

/-- A finite lower cut of the actual gauge series. -/
public def partialGauge (N : ℕ) (q : ℂ) : CMatrix d :=
  ∑ n ∈ Finset.range (N + 1), q ^ n • g.A n

/-- A finite lower cut of the inverse-transpose gauge series. -/
public def partialDualGauge (N : ℕ) (q : ℂ) : CMatrix d :=
  ∑ n ∈ Finset.range (N + 1), q ^ n • g.dualCoeff n

/-- Through every degree supplied by a finite cut, multiplying the cut of the gauge by the
transpose of the dual-gauge cut has exactly the coefficient of the identity series.  The two
cutoff inequalities in the filtered sum record that both factors really occur in the supplied
cuts; no cutoff is assumed as cusp data. -/
public theorem partialGauge_mul_partialDualGauge_coeff (N n : ℕ) (hn : n ≤ N) :
    ∑ i ∈ (Finset.range (N + 1)).filter (fun i ↦ i ≤ n ∧ n - i ≤ N),
        g.A i * (g.dualCoeff (n - i))ᵀ = if n = 0 then 1 else 0 := by
  have hfilter :
      (Finset.range (N + 1)).filter (fun i ↦ i ≤ n ∧ n - i ≤ N) =
        Finset.range (n + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h ↦ Nat.lt_succ_of_le h.2.1
    · intro hi
      have hin : i ≤ n := Nat.le_of_lt_succ hi
      exact ⟨Nat.lt_succ_of_le (hin.trans hn), hin, (Nat.sub_le n i).trans hn⟩
  rw [hfilter]
  simpa only [dualCoeff, Matrix.transpose_transpose] using g.A_mul_B_convolution n

/-- The actual contragredient cusp gauge is the transpose of the analytic inverse. -/
public def dualGauge (q : ℂ) : CMatrix d := (g.inverseGauge q)ᵀ

/-- The transposed inverse coefficients normally converge on a positive neighborhood to the
actual contragredient gauge. -/
public theorem exists_hasSum_dualGauge :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ q ∈ Metric.eball (0 : ℂ) r,
      @HasSum (CMatrix d) ℕ addCommMonoid instTopologicalSpaceMatrix
        (fun n : ℕ ↦ (g.inverseSeries n (fun _ ↦ q - 0))ᵀ) (g.dualGauge q)
        (SummationFilter.unconditional ℕ) := by
  obtain ⟨r, hr, hsum⟩ := g.exists_hasSum_inverseGauge
  exact ⟨r, hr, fun q hq ↦ by
    simpa only [dualGauge] using (hsum q hq).matrix_transpose⟩

end CuspGauge

/-- The standard cusp coordinate `q(τ) = exp(2πiτ)`. -/
public def cuspQ (τ : UpperHalfPlane) : ℂ :=
  Function.Periodic.qParam 1 (τ : ℂ)

/-- The genuine cusp coordinate tends to zero at `i∞`. -/
public theorem cuspQ_tendsto : Tendsto cuspQ UpperHalfPlane.atImInfty (𝓝 0) := by
  exact (UpperHalfPlane.tendsto_qParam_atImInfty (w := (1 : ℝ)) one_pos).mono_right inf_le_left

/-- The diagonal exponential determined by the exponent vector `λ`. -/
public def diagonalExponential {d : ℕ} (lam : Fin d → ℝ) (τ : UpperHalfPlane) : CMatrix d :=
  Matrix.diagonal fun i ↦ Complex.exp (2 * Real.pi * Complex.I * (lam i : ℂ) * (τ : ℂ))

/-- A cusp realization of an actual weak frame: the global frame factors as the diagonal
exponential times an analytic gauge evaluated at the genuine cusp coordinate. -/
public structure CuspFactorization {d : ℕ} {k : ℤ} (Φ : WeakFrame d k) where
  /-- The exponent vector of the representation at the cusp. -/
  lambda : Fin d → ℝ
  /-- The analytic residual gauge. -/
  gauge : CuspGauge d
  /-- The actual frame factorization, not merely a formal coefficient identity. -/
  factorization : ∀ τ, Φ.toFun τ =
    diagonalExponential lambda τ * gauge.gauge (cuspQ τ)

namespace CuspFactorization

variable {d : ℕ} {k : ℤ} {Φ : WeakFrame d k} (c : CuspFactorization Φ)

/-- Every diagonal exponential is invertible. -/
public theorem diagonalExponential_det_ne_zero (τ : UpperHalfPlane) :
    (diagonalExponential c.lambda τ).det ≠ 0 := by
  rw [diagonalExponential, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.exp_ne_zero _

/-- On the analytic inverse neighborhood, the actual contragredient frame factors through the
inverse diagonal exponential and the analytically derived inverse gauge. -/
public theorem dual_factorization (τ : UpperHalfPlane) :
    Φ.toHolomorphicFrame.dual τ =
      (diagonalExponential c.lambda τ)⁻¹ᵀ * (c.gauge.gauge (cuspQ τ))⁻¹ᵀ := by
  rw [HolomorphicFrame.dual, inverseTranspose, c.factorization]
  rw [Matrix.mul_inv_rev, Matrix.transpose_mul]

/-- The supplied finite gauge cut is exactly the corresponding finite part of the actual frame
series. -/
public theorem partialFrame_eq (N : ℕ) (τ : UpperHalfPlane) :
    diagonalExponential c.lambda τ * c.gauge.partialGauge N (cuspQ τ) =
      ∑ n ∈ Finset.range (N + 1),
        diagonalExponential c.lambda τ * (cuspQ τ ^ n • c.gauge.A n) := by
  simp only [CuspGauge.partialGauge, Finset.mul_sum]

/-- The supplied finite dual-gauge cut is exactly the corresponding finite part of the actual
contragredient-frame series. -/
public theorem partialDualFrame_eq (N : ℕ) (τ : UpperHalfPlane) :
    (diagonalExponential c.lambda τ)⁻¹ᵀ *
        c.gauge.partialDualGauge N (cuspQ τ) =
      ∑ n ∈ Finset.range (N + 1),
        (diagonalExponential c.lambda τ)⁻¹ᵀ *
          (cuspQ τ ^ n • c.gauge.dualCoeff n) := by
  simp only [CuspGauge.partialDualGauge, Finset.mul_sum]

/-- The actual frame is the normally convergent limit of its supplied finite gauge cuts on a
positive common analytic neighborhood. -/
public theorem exists_hasSum_actualFrame :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ, cuspQ τ ∈ Metric.eball (0 : ℂ) r →
      HasSum (fun n : ℕ ↦ diagonalExponential c.lambda τ *
        (cuspQ τ ^ n • c.gauge.A n)) (Φ.toFun τ) := by
  obtain ⟨r, hr, hA, -, -⟩ := c.gauge.exists_common_ball
  refine ⟨r, hr, fun τ hτ ↦ ?_⟩
  have hsum := (hA.hasSum_sub hτ).mul_left (diagonalExponential c.lambda τ)
  rw [c.factorization]
  apply hsum.congr_fun
  intro n
  change diagonalExponential c.lambda τ * (cuspQ τ ^ n • c.gauge.A n) =
    diagonalExponential c.lambda τ *
      (c.gauge.gaugeSeries n (fun _ ↦ cuspQ τ - 0))
  rw [sub_zero, c.gauge.gaugeSeries_apply]

/-- The actual dual frame is the normally convergent limit of its supplied finite dual-gauge
cuts on the same positive inverse neighborhood. -/
public theorem exists_hasSum_actualDualFrame :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ τ, cuspQ τ ∈ Metric.eball (0 : ℂ) r →
      HasSum (fun n : ℕ ↦ (diagonalExponential c.lambda τ)⁻¹ᵀ *
        (cuspQ τ ^ n • c.gauge.dualCoeff n))
        (Φ.toHolomorphicFrame.dual τ) := by
  obtain ⟨r, hr, -, hB, -⟩ := c.gauge.exists_common_ball
  refine ⟨r, hr, fun τ hτ ↦ ?_⟩
  have hdual := (hB.hasSum_sub hτ).matrix_transpose
  have hsum := hdual.mul_left
    (diagonalExponential c.lambda τ)⁻¹ᵀ
  have hres := hsum.congr_fun fun n ↦ by
    change (diagonalExponential c.lambda τ)⁻¹ᵀ *
        (cuspQ τ ^ n • c.gauge.dualCoeff n) =
      (diagonalExponential c.lambda τ)⁻¹ᵀ *
        (c.gauge.inverseSeries n (fun _ ↦ cuspQ τ - 0))ᵀ
    rw [sub_zero, c.gauge.inverseSeries_apply, Matrix.transpose_smul]
    rfl
  rw [c.dual_factorization τ]
  simpa only [CuspGauge.dualGauge, Matrix.nonsing_inv_eq_ringInverse,
    CuspGauge.inverseGauge] using hres

/-- At sufficiently large height, the global dual frame is the diagonal inverse exponential
times the actual analytic inverse gauge. -/
public theorem dual_entry_eventuallyEq (i j : Fin d) :
    (fun τ ↦ Φ.toHolomorphicFrame.dual τ i j) =ᶠ[UpperHalfPlane.atImInfty]
      fun τ ↦ Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ)) *
        c.gauge.inverseGauge (cuspQ τ) j i := by
  obtain ⟨r, hr, -, -, -⟩ := c.gauge.exists_common_ball
  have heball : Metric.eball (0 : ℂ) r ∈ 𝓝 0 := Metric.eball_mem_nhds 0 hr
  filter_upwards [cuspQ_tendsto.eventually heball] with τ _
  have hfac := congrFun (congrFun (c.dual_factorization τ) i) j
  have hdiag (a : Fin d) : (diagonalExponential c.lambda τ)⁻¹ᵀ i a =
      if i = a then Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ))
      else 0 := by
    by_cases hia : i = a
    · subst a
      simp only [Matrix.transpose_apply, diagonalExponential, Matrix.inv_diagonal,
        Matrix.diagonal_apply]
      let v : Fin d → ℂ := fun b ↦
        Complex.exp (2 * Real.pi * Complex.I * (c.lambda b : ℂ) * (τ : ℂ))
      change Ring.inverse v i = _
      have hv : IsUnit v := Pi.isUnit_iff.mpr fun b ↦
        isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)
      have hi := congrFun (Ring.inverse_mul_cancel v hv) i
      calc
        Ring.inverse v i = (Complex.exp
            (2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ)))⁻¹ :=
          eq_inv_of_mul_eq_one_left hi
        _ = Complex.exp (-(2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ))) :=
          (Complex.exp_neg _).symm
        _ = Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ)) := by
          congr 1
          ring
    · simp [diagonalExponential, Matrix.inv_diagonal, hia, Ne.symm hia]
  rw [Matrix.mul_apply] at hfac
  simp_rw [hdiag] at hfac
  have hsum : (∑ a : Fin d,
      (if i = a then
        Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ)) else 0) *
          (c.gauge.gauge (cuspQ τ))⁻¹ᵀ a j) =
      Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ)) *
        (c.gauge.gauge (cuspQ τ))⁻¹ᵀ i j := by
    calc
      _ = (if i = i then
          Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ)) else 0) *
            (c.gauge.gauge (cuspQ τ))⁻¹ᵀ i j := by
        apply Fintype.sum_eq_single i
        intro a hai
        simp [Ne.symm hai]
      _ = _ := by simp
  rw [hsum] at hfac
  simp only [Matrix.transpose_apply] at hfac
  simpa only [CuspGauge.inverseGauge, Matrix.nonsing_inv_eq_ringInverse] using hfac

/-- The identity-cusp growth of the inverse frame is a consequence of the real diagonal
exponents and local boundedness of the analytic inverse gauge. -/
public theorem dual_growth (c : CuspFactorization Φ) (i j : Fin d) : ∃ C : ℝ,
    (fun τ ↦ Φ.toHolomorphicFrame.dual τ i j) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  let C : ℝ := 2 * Real.pi * c.lambda i
  have hinv_tendsto : Tendsto (fun τ ↦ c.gauge.inverseGauge (cuspQ τ))
      UpperHalfPlane.atImInfty (𝓝 (c.gauge.inverseGauge 0)) :=
    c.gauge.analyticAt_inverseGauge.continuousAt.tendsto.comp cuspQ_tendsto
  have hnorm_tendsto : Tendsto (fun τ ↦ ‖c.gauge.inverseGauge (cuspQ τ)‖)
      UpperHalfPlane.atImInfty (𝓝 ‖c.gauge.inverseGauge 0‖) :=
    continuous_norm.tendsto _ |>.comp hinv_tendsto
  have hlt : ∀ᶠ τ in UpperHalfPlane.atImInfty,
      ‖c.gauge.inverseGauge (cuspQ τ)‖ < ‖c.gauge.inverseGauge 0‖ + 1 :=
    hnorm_tendsto.eventually (Iio_mem_nhds (lt_add_one _))
  have hinv_entry : (fun τ ↦ c.gauge.inverseGauge (cuspQ τ) j i) =O[
      UpperHalfPlane.atImInfty] fun _ ↦ (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound (‖c.gauge.inverseGauge 0‖ + 1)
    filter_upwards [hlt] with τ hτ
    rw [norm_one, mul_one]
    exact (Matrix.norm_apply_le_linfty_opNorm _ j i).trans hτ.le
  have hexp : (fun τ : UpperHalfPlane ↦
      Complex.exp (-2 * Real.pi * Complex.I * (c.lambda i : ℂ) * (τ : ℂ))) =O[
        UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with τ
    rw [one_mul, Complex.norm_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    norm_num [C, Complex.mul_re]
  refine ⟨C, ?_⟩
  apply (hexp.mul hinv_entry).congr'
  · filter_upwards [c.dual_entry_eventuallyEq i j] with τ hτ
    rw [hτ]
  · filter_upwards [] with τ
    simp only [mul_one]

/-- Every native slash translate of the dual frame has exponential growth.  No inverse-growth
hypothesis is stored in `WeakFrame`: covariance reduces this to `dual_growth`. -/
public theorem dual_translated_growth (c : CuspFactorization Φ)
    (g : ModularGroup) (i j : Fin d) : ∃ C : ℝ,
    (fun τ ↦ ‖UpperHalfPlane.denom g τ ^ k *
      Φ.toHolomorphicFrame.dual (g • τ) i j‖) =O[UpperHalfPlane.atImInfty]
        fun τ ↦ Real.exp (C * τ.im) := by
  choose Ca ha using fun a : Fin d ↦ c.dual_growth a j
  let C : ℝ := ∑ a : Fin d, |Ca a|
  refine ⟨C, ?_⟩
  have hsum :
      (∑ a : Fin d, fun τ ↦ (Φ.rho g)⁻¹ᵀ i a * Φ.toHolomorphicFrame.dual τ a j) =O[
        UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
    apply Asymptotics.IsBigO.sum
    intro a _
    have hterm : (fun τ ↦ ‖(Φ.rho g)⁻¹ᵀ i a *
        Φ.toHolomorphicFrame.dual τ a j‖) =O[UpperHalfPlane.atImInfty]
          fun τ ↦ Real.exp (Ca a * τ.im) := by
      simpa only [norm_mul] using (ha a).norm_left.const_mul_left ‖(Φ.rho g)⁻¹ᵀ i a‖
    apply UpperHalfPlane.isBigO_exp_mul_im_of_le _ hterm.of_norm_left
    exact (le_abs_self (Ca a)).trans
      (Finset.single_le_sum (fun b _ ↦ abs_nonneg (Ca b)) (Finset.mem_univ a))
  apply hsum.norm_left.congr'
  · filter_upwards [] with τ
    rw [Φ.dual_transform_native g τ]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      ← mul_assoc, ← _root_.zpow_add₀ (UpperHalfPlane.denom_ne_zero g τ),
      add_neg_cancel, zpow_zero, one_mul, Finset.sum_apply]
  · exact Filter.EventuallyEq.rfl

end CuspFactorization

/-- Evaluate a polynomial coordinate vector at a scalar function. -/
@[expose] public def evalCoordinates {d : ℕ} (j : UpperHalfPlane → ℂ) (P : Fin d → ℂ[X])
    (τ : UpperHalfPlane) : CVector d :=
  fun i ↦ aeval (j τ) (P i)

/-- The global column obtained from the dual frame and polynomial coordinates. -/
@[expose] public def dualCombination {d : ℕ} (Φ : HolomorphicFrame d) (j : UpperHalfPlane → ℂ)
    (P : Fin d → ℂ[X]) (τ : UpperHalfPlane) : CVector d :=
  Φ.dual τ *ᵥ evalCoordinates j P τ

/-- The global column on the original representation side obtained from the frame and polynomial
coordinates. -/
@[expose] public def covariantCombination {d : ℕ} (Φ : HolomorphicFrame d) (j : UpperHalfPlane → ℂ)
    (P : Fin d → ℂ[X]) (τ : UpperHalfPlane) : CVector d :=
  Φ.toFun τ *ᵥ evalCoordinates j P τ

/-- A polynomial in the modular invariant is an actual native weight-zero weak form. -/
public theorem polynomialJ_isWeakForm (P : ℂ[X]) :
    IsWeakForm ⊤ 0 (fun τ : UpperHalfPlane ↦ aeval (ModularForm.j τ) P) where
  mdifferentiable := Polynomial.mdifferentiable_aeval_j P
  slash_eq γ _ := by
    rw [ModularForm.SL_slash_zero]
    funext τ
    simp only [ModularForm.j_smul_SL2Z]
  exists_isBigO_exp g := by
    have hper : Periodic (((fun τ : UpperHalfPlane ↦ aeval (ModularForm.j τ) P) ∘
        UpperHalfPlane.ofComplex)) 1 := by
      intro z
      simp only [Function.comp_apply]
      exact congrArg (fun w ↦ aeval w P) (ModularForm.periodic_j_comp_ofComplex z)
    obtain ⟨C, hC⟩ := UpperHalfPlane.exists_isBigO_exp_of_meromorphicAt_cuspFunction
      one_pos hper (Polynomial.meromorphicAt_cuspFunction_aeval_j P)
    refine ⟨C, ?_⟩
    rw [ModularForm.SL_slash_zero]
    simpa only [ModularForm.j_smul_SL2Z] using hC

public theorem polynomialJ_translated_growth (P : ℂ[X]) (g : ModularGroup) : ∃ C : ℝ,
    (fun τ : UpperHalfPlane ↦ ‖aeval (ModularForm.j (g • τ)) P‖) =O[
      Filter.atTop.comap UpperHalfPlane.im] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ := (polynomialJ_isWeakForm P).exists_isBigO_exp g
  refine ⟨C, ?_⟩
  rw [ModularForm.SL_slash_zero] at hC
  rw [UpperHalfPlane.atImInfty] at hC
  simpa only [ModularForm.j_smul_SL2Z, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    hC.norm_left

namespace WeakFrame

variable {d : ℕ} {k : ℤ} (Φ : WeakFrame d k)

/-- Every polynomial coordinate vector gives an actual contragredient weak vector. -/
@[expose] public def dualPolynomialWeakForm (c : CuspFactorization Φ) (P : Fin d → ℂ[X]) :
    DualWeakForm Φ where
  toFun := dualCombination Φ.toHolomorphicFrame ModularForm.j P
  mdifferentiable_entry i := by
    rw [show (fun τ ↦ dualCombination Φ.toHolomorphicFrame ModularForm.j P τ i) =
        fun τ ↦ ∑ a, Φ.toHolomorphicFrame.dual τ i a * aeval (ModularForm.j τ) (P a) by
      funext τ
      simp only [dualCombination, Matrix.mulVec, dotProduct, evalCoordinates]]
    apply mdifferentiable_finsetSum Finset.univ
    intro a _
    exact (Φ.toHolomorphicFrame.dual_mdifferentiable_entry i a).mul
      (polynomialJ_isWeakForm (P a)).mdifferentiable
  transform γ τ := by
    have hcoords : evalCoordinates ModularForm.j P (γ • τ) =
        evalCoordinates ModularForm.j P τ := by
      funext a
      simp only [evalCoordinates, ModularForm.j_smul_SL2Z]
    rw [dualCombination, Φ.dual_transform_native, hcoords, dualCombination,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  translated_growth g i := by
    choose CΦ hΦ using fun a : Fin d ↦ c.dual_translated_growth g i a
    rw [UpperHalfPlane.atImInfty] at hΦ
    choose CP hP using fun a : Fin d ↦ polynomialJ_translated_growth (P a) g
    let C : ℝ := ∑ a : Fin d, |CΦ a + CP a|
    refine ⟨C, ?_⟩
    have hsum :
        (∑ a : Fin d, fun τ ↦ UpperHalfPlane.denom g τ ^ k *
          Φ.toHolomorphicFrame.dual (g • τ) i a *
          aeval (ModularForm.j (g • τ)) (P a)) =O[Filter.atTop.comap UpperHalfPlane.im]
            fun τ ↦ Real.exp (C * τ.im) := by
      apply Asymptotics.IsBigO.sum
      intro a _
      have hnorm :
          (fun τ ↦ ‖UpperHalfPlane.denom g τ ^ k *
            Φ.toHolomorphicFrame.dual (g • τ) i a *
            aeval (ModularForm.j (g • τ)) (P a)‖) =O[
              Filter.atTop.comap UpperHalfPlane.im]
                fun τ ↦ Real.exp ((CΦ a + CP a) * τ.im) := by
        simpa only [norm_mul, ← Real.exp_add, add_mul, mul_assoc] using (hΦ a).mul (hP a)
      apply UpperHalfPlane.isBigO_exp_mul_im_of_le _ hnorm.of_norm_left
      exact (le_abs_self (CΦ a + CP a)).trans
        (Finset.single_le_sum (fun b _ ↦ abs_nonneg (CΦ b + CP b)) (Finset.mem_univ a))
    simpa only [dualCombination, Matrix.mulVec, dotProduct, evalCoordinates, Finset.sum_apply,
      Finset.mul_sum, mul_assoc, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hsum.norm_left

/-- Every polynomial coordinate vector gives an actual rho-covariant weak vector. -/
@[expose] public def covariantPolynomialWeakForm (P : Fin d → ℂ[X]) : CovariantWeakForm Φ where
  toFun := covariantCombination Φ.toHolomorphicFrame ModularForm.j P
  mdifferentiable_entry i := by
    rw [show (fun τ ↦ covariantCombination Φ.toHolomorphicFrame ModularForm.j P τ i) =
        fun τ ↦ ∑ a, Φ.toFun τ i a * aeval (ModularForm.j τ) (P a) by
      funext τ
      simp only [covariantCombination, Matrix.mulVec, dotProduct, evalCoordinates]]
    apply mdifferentiable_finsetSum Finset.univ
    intro a _
    exact (Φ.mdifferentiable_entry i a).mul (polynomialJ_isWeakForm (P a)).mdifferentiable
  transform γ τ := by
    have hcoords : evalCoordinates ModularForm.j P (γ • τ) =
        evalCoordinates ModularForm.j P τ := by
      funext a
      simp only [evalCoordinates, ModularForm.j_smul_SL2Z]
    rw [covariantCombination, Φ.transform, hcoords, covariantCombination,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  translated_growth g i := by
    choose CΦ hΦ using fun a : Fin d ↦ Φ.translated_growth g i a
    choose CP hP using fun a : Fin d ↦ polynomialJ_translated_growth (P a) g
    let C : ℝ := ∑ a : Fin d, |CΦ a + CP a|
    refine ⟨C, ?_⟩
    have hsum :
        (∑ a : Fin d, fun τ ↦ UpperHalfPlane.denom g τ ^ (-k) *
          Φ.toFun (g • τ) i a *
          aeval (ModularForm.j (g • τ)) (P a)) =O[Filter.atTop.comap UpperHalfPlane.im]
            fun τ ↦ Real.exp (C * τ.im) := by
      apply Asymptotics.IsBigO.sum
      intro a _
      have hnorm :
          (fun τ ↦ ‖UpperHalfPlane.denom g τ ^ (-k) * Φ.toFun (g • τ) i a *
            aeval (ModularForm.j (g • τ)) (P a)‖) =O[
            Filter.atTop.comap UpperHalfPlane.im]
              fun τ ↦ Real.exp ((CΦ a + CP a) * τ.im) := by
        simpa only [norm_mul, ← Real.exp_add, add_mul, mul_assoc] using (hΦ a).mul (hP a)
      apply UpperHalfPlane.isBigO_exp_mul_im_of_le _ hnorm.of_norm_left
      exact (le_abs_self (CΦ a + CP a)).trans
        (Finset.single_le_sum (fun b _ ↦ abs_nonneg (CΦ b + CP b)) (Finset.mem_univ a))
    simpa only [covariantCombination, Matrix.mulVec, dotProduct, evalCoordinates,
      Finset.sum_apply, Finset.mul_sum, mul_assoc, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hsum.norm_left

end WeakFrame

namespace CovariantWeakForm

variable {d : ℕ} {k : ℤ} {Φ : WeakFrame d k} (F : CovariantWeakForm Φ)

/-- Coordinate growth follows from the cusp-factorized analytic inverse frame and the native
growth of the covariant vector; it is not an extra field of either structure. -/
public theorem pairing_growth (c : CuspFactorization Φ) (g : ModularGroup) (i : Fin d) :
    ∃ C : ℝ, (fun τ ↦ F.pairing (g • τ) i) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  choose CΦ hΦ using fun a : Fin d ↦ c.dual_growth a i
  choose CF hF using F.translated_growth 1
  let C : ℝ := ∑ a : Fin d, |CΦ a + CF a|
  refine ⟨C, ?_⟩
  have hsum :
      (∑ a : Fin d, fun τ ↦ Φ.toHolomorphicFrame.dual τ a i * F.toFun τ a) =O[
        UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
    apply Asymptotics.IsBigO.sum
    intro a _
    have hnorm : (fun τ ↦ ‖Φ.toHolomorphicFrame.dual τ a i * F.toFun τ a‖) =O[
        UpperHalfPlane.atImInfty] fun τ ↦ Real.exp ((CΦ a + CF a) * τ.im) := by
      simpa only [map_one, one_smul, UpperHalfPlane.denom_one, _root_.one_zpow, one_mul, norm_mul,
        ← Real.exp_add, add_mul] using (hΦ a).norm_left.mul (hF a)
    apply UpperHalfPlane.isBigO_exp_mul_im_of_le _ hnorm.of_norm_left
    exact (le_abs_self (CΦ a + CF a)).trans
      (Finset.single_le_sum (fun b _ ↦ abs_nonneg (CΦ b + CF b)) (Finset.mem_univ a))
  apply hsum.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl
  rw [show F.pairing (g • τ) i = F.pairing τ i from congrFun (F.pairing_transform g τ) i]
  simp only [pairing, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply]

/-- Each coordinate of an actual covariant vector is a native weight-zero weak form, with cusp
growth supplied by the actual factorized inverse. -/
public theorem pairing_isWeakForm (c : CuspFactorization Φ) (i : Fin d) :
    IsWeakForm ⊤ 0 (fun τ ↦ F.pairing τ i) where
  mdifferentiable := F.pairing_mdifferentiable i
  slash_eq γ _ := by
    rw [ModularForm.SL_slash_zero]
    funext τ
    exact congrFun (F.pairing_transform γ τ) i
  exists_isBigO_exp g := by
    obtain ⟨C, hC⟩ := F.pairing_growth c g i
    exact ⟨C, by simpa only [ModularForm.SL_slash_zero] using hC⟩

end CovariantWeakForm

namespace HolomorphicFrame

variable {d : ℕ} (Φ : HolomorphicFrame d) (j : UpperHalfPlane → ℂ)

/-- Pairing a dual combination with the frame gives exactly its polynomial coordinates. -/
theorem pairing_dualCombination (P : Fin d → ℂ[X]) (τ : UpperHalfPlane) :
    (Φ.toFun τ)ᵀ *ᵥ dualCombination Φ j P τ = evalCoordinates j P τ :=
  Φ.pairing_dual_mulVec _ _

/-- Pairing a frame combination with the dual frame gives exactly its polynomial coordinates. -/
public theorem pairing_covariantCombination (P : Fin d → ℂ[X]) (τ : UpperHalfPlane) :
    (Φ.dual τ)ᵀ *ᵥ covariantCombination Φ j P τ = evalCoordinates j P τ := by
  rw [covariantCombination, Matrix.mulVec_mulVec]
  have h : (Φ.dual τ)ᵀ * Φ.toFun τ = 1 := by
    simpa using congrArg Matrix.transpose (Φ.transpose_mul_dual τ)
  rw [h, Matrix.one_mulVec]

/-- Every actual dual column is reconstructed from its frame pairings. -/
theorem reconstruct (G : UpperHalfPlane → CVector d) :
    G = fun τ ↦ Φ.dual τ *ᵥ ((Φ.toFun τ)ᵀ *ᵥ G τ) := by
  funext τ
  exact (Φ.dual_mulVec_pairing G τ).symm

/-- Every actual covariant column is reconstructed from its dual-frame coordinates. -/
public theorem reconstruct_covariant (F : UpperHalfPlane → CVector d) :
    F = fun τ ↦ Φ.toFun τ *ᵥ ((Φ.dual τ)ᵀ *ᵥ F τ) := by
  funext τ
  rw [Matrix.mulVec_mulVec]
  have h : Φ.toFun τ * (Φ.dual τ)ᵀ = 1 := by
    simpa using congrArg Matrix.transpose (Φ.dual_mul_transpose τ)
  rw [h, Matrix.one_mulVec]

/-- If all scalar frame pairings are polynomials in `j`, the dual column is globally a unique
dual-frame polynomial combination.  The injectivity premise is supplied by the native scalar
`j`-classification endpoint. -/
theorem existsUnique_polynomial_coordinates
    (hj : Function.Injective fun P : ℂ[X] ↦ fun τ : UpperHalfPlane ↦ aeval (j τ) P)
    (G : UpperHalfPlane → CVector d)
    (hscalar : ∀ i : Fin d, ∃ P : ℂ[X], ∀ τ, aeval (j τ) P = ((Φ.toFun τ)ᵀ *ᵥ G τ) i) :
    ∃! P : Fin d → ℂ[X], G = dualCombination Φ j P := by
  choose P hP using hscalar
  refine ⟨P, ?_, ?_⟩
  · funext τ
    refine (Φ.dual_mulVec_pairing G τ).symm.trans (congrArg (Φ.dual τ *ᵥ ·) ?_)
    funext i
    exact (hP i τ).symm
  · intro Q hQ
    funext i
    apply hj
    funext τ
    have hpair := congrFun (congrArg (fun F ↦ fun τ ↦ (Φ.toFun τ)ᵀ *ᵥ F τ) hQ) τ
    have hQeval : ((Φ.toFun τ)ᵀ *ᵥ G τ) i = aeval (j τ) (Q i) := by
      simpa [Φ.pairing_dualCombination, evalCoordinates] using congrFun hpair i
    exact hQeval.symm.trans (hP i τ).symm

/-- If all dual-frame coordinates are polynomials in `j`, a covariant column is globally a
unique frame-polynomial combination. -/
public theorem existsUnique_covariant_polynomial_coordinates
    (hj : Function.Injective fun P : ℂ[X] ↦ fun τ : UpperHalfPlane ↦ aeval (j τ) P)
    (F : UpperHalfPlane → CVector d)
    (hscalar : ∀ i : Fin d, ∃ P : ℂ[X], ∀ τ, aeval (j τ) P = ((Φ.dual τ)ᵀ *ᵥ F τ) i) :
    ∃! P : Fin d → ℂ[X], F = covariantCombination Φ j P := by
  choose P hP using hscalar
  refine ⟨P, ?_, ?_⟩
  · funext τ
    calc
      F τ = Φ.toFun τ *ᵥ ((Φ.dual τ)ᵀ *ᵥ F τ) := congrFun (Φ.reconstruct_covariant F) τ
      _ = Φ.toFun τ *ᵥ evalCoordinates j P τ :=
        congrArg (Φ.toFun τ *ᵥ ·) (funext fun i ↦ (hP i τ).symm)
      _ = covariantCombination Φ j P τ := rfl
  · intro Q hQ
    funext i
    apply hj
    funext τ
    have hpair := congrFun (congrArg (fun H ↦ fun τ ↦ (Φ.dual τ)ᵀ *ᵥ H τ) hQ) τ
    have hQeval : ((Φ.dual τ)ᵀ *ᵥ F τ) i = aeval (j τ) (Q i) := by
      simpa [Φ.pairing_covariantCombination, evalCoordinates] using congrFun hpair i
    exact hQeval.symm.trans (hP i τ).symm

/-- Native level-one endpoint: if every scalar frame pairing is a weight-zero weak form, its
coordinates are uniquely polynomials in the modular invariant `j`.  Meromorphy at the cusp and
injectivity are supplied by TauCeti's weak-form and level-one classification theorems. -/
theorem existsUnique_polynomial_coordinates_of_isWeakForm
    (G : UpperHalfPlane → CVector d)
    (hpair : ∀ i : Fin d, IsWeakForm ⊤ 0 (fun τ ↦ ((Φ.toFun τ)ᵀ *ᵥ G τ) i)) :
    ∃! P : Fin d → ℂ[X], G = dualCombination Φ ModularForm.j P := by
  apply Φ.existsUnique_polynomial_coordinates ModularForm.j
  · simpa [aeval_def] using
      (ModularForm.aeval_j_injective (R := ℂ) (RingHom.injective (algebraMap ℂ ℂ)))
  · intro i
    let f : UpperHalfPlane → ℂ := fun τ ↦ ((Φ.toFun τ)ᵀ *ᵥ G τ) i
    have hf : IsWeakForm ⊤ 0 f := hpair i
    have hinv : ∀ (γ : ModularGroup) (τ : UpperHalfPlane), f (γ • τ) = f τ := by
      intro γ τ
      have hslash := congrFun (hf.slash_eq γ (Subgroup.mem_top γ)) τ
      simpa only [ModularForm.SL_slash_zero] using hslash
    have hmer : MeromorphicAt (UpperHalfPlane.cuspFunction 1 f) 0 := by
      simpa [Subgroup.strictLevel_top] using
        hf.meromorphicAt_cuspFunction_slash 1
    obtain ⟨P, hP⟩ := ModularForm.exists_aeval_j_eq (R := ℂ) hf.mdifferentiable hinv hmer
      (fun n _ ↦ ⟨(UpperHalfPlane.laurentQExpansion 1 f).coeff n, by simp⟩)
    exact ⟨P, fun τ ↦ by simpa [f, aeval_def] using hP τ⟩

/-- Native level-one endpoint on the original representation side. -/
public theorem existsUnique_covariant_polynomial_coordinates_of_isWeakForm
    (F : UpperHalfPlane → CVector d)
    (hpair : ∀ i : Fin d, IsWeakForm ⊤ 0 (fun τ ↦ ((Φ.dual τ)ᵀ *ᵥ F τ) i)) :
    ∃! P : Fin d → ℂ[X], F = covariantCombination Φ ModularForm.j P := by
  apply Φ.existsUnique_covariant_polynomial_coordinates ModularForm.j
  · simpa [aeval_def] using
      (ModularForm.aeval_j_injective (R := ℂ) (RingHom.injective (algebraMap ℂ ℂ)))
  · intro i
    let f : UpperHalfPlane → ℂ := fun τ ↦ ((Φ.dual τ)ᵀ *ᵥ F τ) i
    have hf : IsWeakForm ⊤ 0 f := hpair i
    have hinv : ∀ (γ : ModularGroup) (τ : UpperHalfPlane), f (γ • τ) = f τ := by
      intro γ τ
      have hslash := congrFun (hf.slash_eq γ (Subgroup.mem_top γ)) τ
      simpa only [ModularForm.SL_slash_zero] using hslash
    have hmer : MeromorphicAt (UpperHalfPlane.cuspFunction 1 f) 0 := by
      simpa [Subgroup.strictLevel_top] using hf.meromorphicAt_cuspFunction_slash 1
    obtain ⟨P, hP⟩ := ModularForm.exists_aeval_j_eq (R := ℂ) hf.mdifferentiable hinv hmer
      (fun n _ ↦ ⟨(UpperHalfPlane.laurentQExpansion 1 f).coeff n, by simp⟩)
    exact ⟨P, fun τ ↦ by simpa [f, aeval_def] using hP τ⟩

/-- The dual module pairing is perfect in the concrete coordinate sense: both composites are
identity maps. -/
theorem perfect_pairing (τ : UpperHalfPlane) :
    (Φ.toFun τ)ᵀ * Φ.dual τ = 1 ∧ Φ.dual τ * (Φ.toFun τ)ᵀ = 1 :=
  ⟨Φ.transpose_mul_dual τ, Φ.dual_mul_transpose τ⟩

end HolomorphicFrame

/-- Dimension zero is included: there is exactly one column-valued function. -/
theorem subsingleton_zero_columns : Subsingleton (UpperHalfPlane → CVector 0) := inferInstance

/-- A zero frame in positive dimension exhibits why the nowhere-zero determinant hypothesis is
necessary; it cannot have a two-sided dual. -/
theorem zero_frame_has_no_dual {d : ℕ} (hd : 0 < d) :
    ¬ ∃ Ψ : CMatrix d, (0 : CMatrix d) * Ψ = 1 := by
  rintro ⟨Ψ, hΨ⟩
  have hzero : (0 : CMatrix d) = 1 := by simpa using hΨ
  have hne : (0 : CMatrix d) ≠ 1 := by
    intro h
    have := congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩
    simp at this
  exact hne hzero

end TauCeti.Terry
