/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Componentwise Serre differentiation

Finite-source rectangular matrix transport, scalar-vector Leibniz rules,
coordinatewise holomorphy, integral-weight slash covariance and preservation
of each real exponential growth rate.

The growth argument adapts the Cauchy estimate and E₂ correction in Seewoo Lee's
`Derivative.isBoundedAtImInfty_serreDerivative` from Mathlib's modular-forms derivative file.
The covariance normalization follows Gannon, *The theory of vector-valued modular forms
for the modular group*, arXiv:1310.4458v1, §2.4, equation (15), p.7; the paper assumes
semisimple translation on p.6, while the finite-coordinate transport here is algebraic.
-/

open Complex Filter Real UpperHalfPlane
open scoped Manifold Matrix MatrixGroups ModularForm
namespace TauCeti
public noncomputable section
variable {ι : Type*}

/-- Apply the native scalar Serre derivative to each coordinate of an indexed complex function. -/
def componentwiseSerreDerivative (k : ℂ) (F : UpperHalfPlane → ι → ℂ) :
    UpperHalfPlane → ι → ℂ :=
  fun z i ↦ Derivative.serreDerivative k (fun τ ↦ F τ i) z

/-- A coordinate of the componentwise operator is the native scalar Serre derivative. -/
@[simp] theorem componentwiseSerreDerivative_apply (k : ℂ) (F : UpperHalfPlane → ι → ℂ)
    (z : UpperHalfPlane) (i : ι) :
    componentwiseSerreDerivative k F z i = Derivative.serreDerivative k (fun τ ↦ F τ i) z := (rfl)

/-- Componentwise Serre differentiation preserves sums of holomorphic functions. -/
theorem componentwiseSerreDerivative_add (k : ℂ) (F G : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) (hG : ∀ i, MDiff fun z ↦ G z i) :
    componentwiseSerreDerivative k (F + G) =
      componentwiseSerreDerivative k F + componentwiseSerreDerivative k G := by
  ext z i
  exact congrFun (Derivative.serreDerivative_add k (hF i) (hG i)) z

/-- Constant complex scaling commutes with componentwise Serre differentiation. -/
theorem componentwiseSerreDerivative_smul (k c : ℂ) (F : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) :
    componentwiseSerreDerivative k (c • F) = c • componentwiseSerreDerivative k F := by
  ext z i
  exact congrFun (Derivative.serreDerivative_smul k c (hF i)) z

/-- The scalar-vector product obeys the Serre Leibniz rule with additive weights. -/
theorem componentwiseSerreDerivative_mul (k₁ k₂ : ℂ) (f : UpperHalfPlane → ℂ)
    (F : UpperHalfPlane → ι → ℂ) (hf : MDiff f) (hF : ∀ i, MDiff fun z ↦ F z i) :
    componentwiseSerreDerivative (k₁ + k₂) (fun z i ↦ f z * F z i) =
      fun z i ↦ Derivative.serreDerivative k₁ f z * F z i +
        f z * componentwiseSerreDerivative k₂ F z i := by
  ext z i
  exact congrFun (Derivative.serreDerivative_mul k₁ k₂ hf (hF i)) z

/-- Each differentiated coordinate remains holomorphic. -/
theorem componentwiseSerreDerivative_mdifferentiable (k : ℂ) (F : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) :
    ∀ i, MDiff fun z ↦ componentwiseSerreDerivative k F z i :=
  fun i ↦ Derivative.serreDerivative_mdifferentiable k (hF i)

private theorem abs_im_sub_le_one {z : UpperHalfPlane} {y : ℂ}
    (hy : y ∈ Metric.closedBall (z : ℂ) 1) : |y.im - z.im| ≤ 1 := by
  have h := (abs_im_le_norm (y - (z : ℂ))).trans
    (by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hy)
  simpa using h

private theorem closedBall_one_subset_upperHalfPlane {z : UpperHalfPlane} (hz : 1 < z.im) :
    Metric.closedBall (z : ℂ) 1 ⊆ upperHalfPlaneSet := by
  intro y hy
  have habs := abs_le.mp (abs_im_sub_le_one hy)
  rw [Set.mem_ofPred_eq]
  linarith [habs.1]

private theorem norm_comp_ofComplex_le_exp_on_sphere {f : UpperHalfPlane → ℂ}
    {r B C : ℝ}
    (hA : ∀ z : UpperHalfPlane, r ≤ z.im → ‖f z‖ ≤ B * ‖Real.exp (C * z.im)‖)
    {z : UpperHalfPlane} (hzA : r + 1 ≤ z.im) (hz2 : 1 < z.im)
    {y : ℂ} (hy : y ∈ Metric.sphere (z : ℂ) 1) :
    ‖(f ∘ UpperHalfPlane.ofComplex) y‖ ≤ B * Real.exp (C * z.im + |C|) := by
  have hB : 0 ≤ B := by
    have hprod : 0 ≤ B * Real.exp (C * z.im) := (norm_nonneg (f z)).trans
      (by simpa [Real.norm_eq_abs, abs_exp] using hA z (by linarith))
    exact nonneg_of_mul_nonneg_left hprod (Real.exp_pos _)
  have hyball := Metric.sphere_subset_closedBall hy
  have hdelta := abs_im_sub_le_one hyball
  have habs := abs_le.mp hdelta
  have hyim_lower : r ≤ y.im := by linarith [habs.1]
  have hypos : 0 < y.im := by
    simpa only [Set.mem_ofPred_eq] using closedBall_one_subset_upperHalfPlane hz2 hyball
  rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hypos]
  have hAy := hA (UpperHalfPlane.ofComplex y) (by
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hypos] using hyim_lower)
  have hnorm : ‖f (UpperHalfPlane.ofComplex y)‖ ≤ B * Real.exp (C * y.im) := by
    simpa [Real.norm_eq_abs, abs_exp,
      UpperHalfPlane.ofComplex_apply_of_im_pos hypos] using hAy
  have hCd : C * (y.im - z.im) ≤ |C| := calc
    _ ≤ |C * (y.im - z.im)| := le_abs_self _
    _ = |C| * |y.im - z.im| := abs_mul _ _
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hdelta (abs_nonneg _)
    _ = |C| := mul_one _
  have hrate : C * y.im ≤ C * z.im + |C| := by linarith
  simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hypos] using
    hnorm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hB)

/-- The native normalized derivative preserves each real exponential growth rate.

The unit-radius Cauchy estimate is adapted from Mathlib’s bounded-at-infinity proof. -/
theorem isBigO_exp_normalizedDerivOfComplex {f : UpperHalfPlane → ℂ} (hf : MDiff f)
    {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z ↦ Real.exp (C * z.im)) :
    Derivative.normalizedDerivOfComplex f =O[UpperHalfPlane.atImInfty]
      fun z ↦ Real.exp (C * z.im) := by
  obtain ⟨B₀, hB₀⟩ := hgrowth.bound
  let B := max B₀ 0
  have hB : ∀ᶠ z in UpperHalfPlane.atImInfty,
      ‖f z‖ ≤ B * ‖Real.exp (C * z.im)‖ := hB₀.mono fun z hz ↦
    hz.trans (mul_le_mul_of_nonneg_right (le_max_left B₀ 0) (norm_nonneg _))
  obtain ⟨r, hA⟩ := UpperHalfPlane.atImInfty_mem _ |>.mp hB
  rw [UpperHalfPlane.mdifferentiable_iff] at hf
  refine Asymptotics.IsBigO.of_bound (‖(2 * π * Complex.I)⁻¹‖ * B * Real.exp |C|) ?_
  apply UpperHalfPlane.atImInfty_mem _ |>.mpr
  refine ⟨max (r + 1) 2, fun z hz ↦ ?_⟩
  have hzA : r + 1 ≤ z.im := (le_max_left _ _).trans hz
  have hz2 : 1 < z.im := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    ((le_max_right _ _).trans hz)
  have hsubset := closedBall_one_subset_upperHalfPlane hz2
  have hcircle (y : ℂ) (hy : y ∈ Metric.sphere (z : ℂ) 1) :
      ‖(f ∘ UpperHalfPlane.ofComplex) y‖ ≤ B * Real.exp (C * z.im + |C|) :=
    norm_comp_ofComplex_le_exp_on_sphere hA hzA hz2 hy
  have hderiv := Complex.norm_cderiv_le (z := (z : ℂ)) (f := f ∘ UpperHalfPlane.ofComplex)
    (M := B * Real.exp (C * z.im + |C|)) zero_lt_one hcircle
  rw [Complex.cderiv_eq_deriv isOpen_upperHalfPlaneSet hf zero_lt_one hsubset] at hderiv
  simp only [Real.norm_eq_abs, abs_exp]
  rw [Set.mem_ofPred_eq]
  dsimp only [Derivative.normalizedDerivOfComplex]
  rw [norm_mul]
  calc
    _ ≤ ‖(2 * π * Complex.I)⁻¹‖ * (B * Real.exp (C * z.im + |C|)) :=
      mul_le_mul_of_nonneg_left (by simpa using hderiv) (norm_nonneg _)
    _ = ‖(2 * π * Complex.I)⁻¹‖ * B * Real.exp |C| * Real.exp (C * z.im) := by
      rw [Real.exp_add]
      ring

/-- Componentwise Serre differentiation commutes with a constant complex matrix.

This is the finite-coordinate form of basis independence; no invertibility or unitarity of the
matrix is required. -/
theorem componentwiseSerreDerivative_mulVec [Fintype ι] {ο : Type*} (k : ℂ)
    (M : Matrix ο ι ℂ) (F : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) :
    componentwiseSerreDerivative k (fun z ↦ M.mulVec (F z)) =
      fun z ↦ M.mulVec (componentwiseSerreDerivative k F z) := by
  funext z i
  simp only [componentwiseSerreDerivative, Matrix.mulVec_apply_eq_sum]
  have hsum := TauCeti.serreDerivative_sum (s := Finset.univ)
    (F := fun j ↦ M i j • (fun y ↦ F y j))
    (fun j _ ↦ (hF j).const_smul (M i j)) k
  have hsumFun : (fun y ↦ ∑ j, M i j * F y j) =
      ∑ j, M i j • (fun y ↦ F y j) := by ext y; simp [smul_eq_mul]
  rw [hsumFun, hsum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simpa [smul_eq_mul] using
    congrFun (Derivative.serreDerivative_smul (k : ℂ) (M i j) (hF j)) z

/-- Native slash covariance, coordinatewise, preserves a constant matrix representation.

If the coordinates of `F` transform at weight `k` by `ρ`, then their componentwise Serre
derivative transforms at weight `k + 2` by the same matrix `ρ`. The matrix need not be
semisimple or unitary. -/
theorem componentwiseSerreDerivative_slash_equivariant [Fintype ι] (k : ℤ)
    (ρ : Matrix ι ι ℂ) (F : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) (γ : SL(2, ℤ))
    (hslash : ∀ i, (fun z ↦ F z i) ∣[k] γ = fun z ↦ (ρ.mulVec (F z)) i) :
    ∀ i, (fun z ↦ componentwiseSerreDerivative k F z i) ∣[k + 2] γ =
      fun z ↦ (ρ.mulVec (componentwiseSerreDerivative k F z)) i := by
  intro i
  calc
    (fun z ↦ componentwiseSerreDerivative k F z i) ∣[k + 2] γ =
        Derivative.serreDerivative k ((fun z ↦ F z i) ∣[k] γ) :=
      Derivative.serreDerivative_slash_equivariant (hF i)
    _ = Derivative.serreDerivative k (fun z ↦ (ρ.mulVec (F z)) i) := by rw [hslash i]
    _ = fun z ↦ (ρ.mulVec (componentwiseSerreDerivative k F z)) i := by
      exact congrArg (fun G : UpperHalfPlane → ι → ℂ ↦ fun z ↦ G z i)
        (componentwiseSerreDerivative_mulVec k ρ F hF)

/-- The scalar Serre derivative preserves every supplied real exponential growth rate.

The Cauchy estimate and the bounded E₂ correction adapt Seewoo Lee's
`Derivative.isBoundedAtImInfty_serreDerivative` in Mathlib. -/
theorem isBigO_exp_serreDerivative {F : UpperHalfPlane → ℂ} (k : ℂ) (hF : MDiff F)
    {C : ℝ} (hgrowth : F =O[UpperHalfPlane.atImInfty] fun z ↦ Real.exp (C * z.im)) :
    Derivative.serreDerivative k F =O[UpperHalfPlane.atImInfty]
      fun z ↦ Real.exp (C * z.im) := by
  apply Asymptotics.IsBigO.sub (isBigO_exp_normalizedDerivOfComplex hF hgrowth)
  have hcorr := Asymptotics.IsBigO.mul
    ((Filter.const_boundedAtFilter UpperHalfPlane.atImInfty (k * 12⁻¹)).mul
      EisensteinSeries.isBoundedAtImInfty_E2) hgrowth
  simpa [Pi.mul_apply, one_mul] using hcorr

/-- Each component retains its own supplied exponential growth rate at i∞. -/
theorem isBigO_exp_componentwiseSerreDerivative (k : ℂ) (F : UpperHalfPlane → ι → ℂ)
    (hF : ∀ i, MDiff fun z ↦ F z i) (C : ι → ℝ)
    (hgrowth : ∀ i, (fun z ↦ F z i) =O[UpperHalfPlane.atImInfty]
      fun z ↦ Real.exp (C i * z.im)) :
    ∀ i, (fun z ↦ componentwiseSerreDerivative k F z i) =O[UpperHalfPlane.atImInfty]
      fun z ↦ Real.exp (C i * z.im) :=
  fun i ↦ isBigO_exp_serreDerivative k (hF i) (hgrowth i)

end
end TauCeti
