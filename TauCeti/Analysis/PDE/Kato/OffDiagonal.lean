/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.Gradient.Exp
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

/-!
# Auxiliary inequalities and weighted energy estimate for Davies–Gaffney bounds

This file develops the explicit decay rate `c = √λ / (4 Λ)` (`TauCeti.PDE.daviesGaffneyRate`),
the AM-GM cross-term bound, the pointwise weighted coercivity lower bound intended for
`w = A(x) ∇u(x)` against an exponential weight `ψ = exp (2 α φ)`, and the resulting integrated
Davies–Gaffney weighted energy estimate. Companion exponential-weight gradient identities live in
`TauCeti.Analysis.Calculus.Gradient.Exp`.

## References

* P. Auscher et al., *The solution of the Kato square root problem for second order elliptic
  operators on `ℝⁿ`*, Ann. of Math. 156 (2002), 633–654, §2.
* E. B. Davies, *Uniformly elliptic operators with measurable coefficients*, J. Funct. Anal. 132
  (1995), 141–169.
-/

public section

noncomputable section

open scoped Gradient InnerProductSpace

namespace TauCeti.PDE

/-- The Davies–Gaffney exponential decay rate `c = √λ / (4 Λ)` associated with ellipticity
(accretivity) constant `lam` and boundedness constant `Lam`, where `c / t` is the exponential
weight parameter in the Davies–Gaffney bound at scale `t`. -/
def daviesGaffneyRate (lam Lam : ℝ) : ℝ := Real.sqrt lam / (4 * Lam)

/-- Unfolding lemma for `daviesGaffneyRate`. -/
theorem daviesGaffneyRate_def (lam Lam : ℝ) :
    daviesGaffneyRate lam Lam = Real.sqrt lam / (4 * Lam) := (rfl)

/-- Positivity of the Davies–Gaffney decay rate `c = √λ / (4 Λ)` when `0 < lam` and
`0 < Lam`. -/
theorem daviesGaffneyRate_pos {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) :
    0 < daviesGaffneyRate lam Lam := by
  rw [daviesGaffneyRate_def]
  positivity

/-- Cancellation of the boundedness constant `Lam` in `daviesGaffneyRate lam Lam * Lam`:
when `Lam ≠ 0`, `daviesGaffneyRate lam Lam * Lam = √lam / 4`. -/
theorem daviesGaffneyRate_mul {lam Lam : ℝ} (hLam : Lam ≠ 0) :
    daviesGaffneyRate lam Lam * Lam = Real.sqrt lam / 4 := by
  rw [daviesGaffneyRate_def]
  field_simp

/-- AM-GM bound for the Davies–Gaffney cross term with `α = daviesGaffneyRate lam Lam / t`:
for `0 ≤ lam`, `2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b ≤
(lam / 4) * t ^ 2 * a ^ 2 + (1 / 4) * b ^ 2`. -/
theorem two_mul_daviesGaffneyRate_div_le {lam Lam t a b : ℝ} (hlam : 0 ≤ lam) :
    2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b ≤
      (lam / 4) * t ^ 2 * a ^ 2 + (1 / 4) * b ^ 2 := by
  by_cases h0 : Lam = 0 ∨ t = 0
  · rcases h0 with rfl | rfl <;>
      simp only [daviesGaffneyRate_def, mul_zero, div_zero, zero_mul] <;> positivity
  · push Not at h0
    have hmul : 2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b =
        2 * (Real.sqrt lam / 2 * t * a) * (b / 2) := by
      rw [show 2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b =
          2 * (daviesGaffneyRate lam Lam * Lam) * (t ^ 2 / t) * a * b by ring,
        daviesGaffneyRate_mul h0.1, sq, mul_div_cancel_right₀ _ h0.2]
      ring
    have hamgm := two_mul_le_add_sq (Real.sqrt lam / 2 * t * a) (b / 2)
    have hsq : (Real.sqrt lam / 2 * t * a) ^ 2 = (lam / 4) * t ^ 2 * a ^ 2 := by
      rw [show (Real.sqrt lam / 2 * t * a) ^ 2 = Real.sqrt lam ^ 2 / 4 * t ^ 2 * a ^ 2 by ring,
        Real.sq_sqrt hlam]
    linarith

/-- Pointwise weighted coercivity lower bound in a complex inner product space `F`:
if `0 ≤ ψ`, `lam * ‖gu‖ ^ 2 ≤ (⟪w, gu⟫_ℂ).re`, and `‖w‖ ≤ Lam * ‖gu‖`, then
`lam * ψ * ‖gu‖ ^ 2 - Lam * ‖gu‖ * ‖v‖ ≤ (⟪w, (ψ : ℂ) • gu + v⟫_ℂ).re`.
In the Davies–Gaffney application, `w = A(x) ∇u(x)`, `gu = ∇u(x)`, `ψ` is the weight, and
`v = u(x) • ∇ψ(x)` is the cross-term vector. -/
theorem sub_le_re_inner_smul_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {lam Lam ψ : ℝ} (hψ : 0 ≤ ψ) {w gu v : F}
    (hacc : lam * ‖gu‖ ^ 2 ≤ (⟪w, gu⟫_ℂ).re)
    (hw : ‖w‖ ≤ Lam * ‖gu‖) :
    lam * ψ * ‖gu‖ ^ 2 - Lam * ‖gu‖ * ‖v‖ ≤ (⟪w, (ψ : ℂ) • gu + v⟫_ℂ).re := by
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have hmain := mul_le_mul_of_nonneg_left hacc hψ
  have hle : ‖⟪w, v⟫_ℂ‖ ≤ Lam * ‖gu‖ * ‖v‖ :=
    (norm_inner_le_norm w v).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg v))
  linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hle)).1]

/-- Pointwise weighted coercivity lower bound against the Davies–Gaffney test vector
`(ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)`:
if `0 ≤ ψ`, `0 ≤ α`, `‖g‖ ≤ 1`, `lam * ‖gu‖ ^ 2 ≤ (⟪w, gu⟫_ℂ).re`, and `‖w‖ ≤ Lam * ‖gu‖`,
then `lam * ψ * ‖gu‖ ^ 2 - 2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ ≤
(⟪w, (ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ).re`.
In the Davies–Gaffney application, `w = A(x) ∇u(x)`, `gu = ∇u(x)`, `ux = u(x)`, `ψ` is the
exponential weight `exp (2 α φ(x))`, and `g = ∇φ(x)`. -/
theorem sub_le_re_inner_smul_add_ofRealCLM {ι : Type*} [Fintype ι] {lam Lam ψ α : ℝ}
    (hψ : 0 ≤ ψ) (hα : 0 ≤ α) {w gu : EuclideanSpace ℂ ι}
    (hacc : lam * ‖gu‖ ^ 2 ≤ (⟪w, gu⟫_ℂ).re)
    (hw : ‖w‖ ≤ Lam * ‖gu‖)
    {g : EuclideanSpace ℝ ι} (hg : ‖g‖ ≤ 1) (ux : ℂ) :
    lam * ψ * ‖gu‖ ^ 2 - 2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ ≤
      (⟪w, (ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ).re := by
  have hbase := sub_le_re_inner_smul_add hψ hacc hw
    (v := ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g))
  by_cases hgu : gu = 0
  · subst hgu; simpa using hbase
  have hLam : 0 ≤ Lam := by
    nlinarith [hw, norm_nonneg w, norm_pos_iff.mpr hgu]
  have hnorm_vec : ‖ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)‖ ≤ 2 * α * ψ * ‖ux‖ := by
    rw [norm_smul, EuclideanSpace.norm_ofRealCLM, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact (by gcongr : ‖ux‖ * (2 * α * ψ * ‖g‖) ≤ ‖ux‖ * (2 * α * ψ * 1)).trans_eq (by ring)
  have hcross : Lam * ‖gu‖ * ‖ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)‖ ≤
      2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ :=
    (by gcongr : Lam * ‖gu‖ * _ ≤ Lam * ‖gu‖ * (2 * α * ψ * ‖ux‖)).trans_eq (by ring)
  linarith

/-- Integrated Davies–Gaffney weighted energy estimate for `ψ(x) = exp (2 * (c / t) * φ(x))`
with `c = daviesGaffneyRate lam Lam`: if `0 ≤ lam`, `lam * ‖gu x‖ ^ 2 ≤ (⟪w x, gu x⟫_ℂ).re`
a.e., `‖w x‖ ≤ Lam * ‖gu x‖` a.e., `‖∇ φ x‖ ≤ 1` a.e., and the weighted `L²` norms and
weighted form integrand are integrable with respect to `μ`, then
`(3 / 4) * ∫ ψ ‖u‖² + (3 * lam / 4) * t² * ∫ ψ ‖gu‖² ≤ ∫ ψ ‖u‖² + t² * ∫ Re ⟪w, ψ • gu + u • ∇ψ⟫`.
In the §12.1 off-diagonal argument, `w = A ∇u` and `gu = ∇u`, so the right-hand side is
`Re (⟨u, ψ u⟩ + t² J(u, ψ u))`. -/
theorem daviesGaffney_weighted_energy_le {ι : Type*} [Fintype ι]
    [MeasurableSpace (EuclideanSpace ℝ ι)]
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ ι)}
    {lam Lam t : ℝ} (hlam : 0 ≤ lam)
    {u : EuclideanSpace ℝ ι → ℂ} {w gu : EuclideanSpace ℝ ι → EuclideanSpace ℂ ι}
    {φ : EuclideanSpace ℝ ι → ℝ}
    (hacc : ∀ᵐ x ∂μ, lam * ‖gu x‖ ^ 2 ≤ (⟪w x, gu x⟫_ℂ).re)
    (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ Lam * ‖gu x‖)
    (hφ : ∀ᵐ x ∂μ, ‖∇ φ x‖ ≤ 1)
    (hu_int : MeasureTheory.Integrable
      (fun x ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) * ‖u x‖ ^ 2) μ)
    (hgu_int : MeasureTheory.Integrable
      (fun x ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) * ‖gu x‖ ^ 2) μ)
    (hform_int : MeasureTheory.Integrable (fun x ↦ (⟪w x,
      (Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) : ℂ) • gu x +
      u x • EuclideanSpace.ofRealCLM
        (∇ (fun y ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ y)) x)⟫_ℂ).re) μ) :
    (3 / 4) * ∫ x, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) * ‖u x‖ ^ 2 ∂μ +
      (3 * lam / 4) * t ^ 2 *
        ∫ x, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) * ‖gu x‖ ^ 2 ∂μ ≤
      ∫ x, Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) * ‖u x‖ ^ 2 ∂μ +
        t ^ 2 * ∫ x, (⟪w x,
          (Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) : ℂ) • gu x +
          u x • EuclideanSpace.ofRealCLM
            (∇ (fun y ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ y)) x)⟫_ℂ).re ∂μ := by
  set α := daviesGaffneyRate lam Lam / t
  set ψ : EuclideanSpace ℝ ι → ℝ := fun x ↦ Real.exp (2 * α * φ x)
  have hpt : ∀ᵐ x ∂μ, (3 / 4) * (ψ x * ‖u x‖ ^ 2) + (3 * lam / 4) * t ^ 2 * (ψ x * ‖gu x‖ ^ 2) ≤
      ψ x * ‖u x‖ ^ 2 + t ^ 2 * (⟪w x,
        (ψ x : ℂ) • gu x + u x • EuclideanSpace.ofRealCLM (∇ ψ x)⟫_ℂ).re := by
    filter_upwards [hacc, hw, hφ] with x haccx hwx hφx
    have hψ : 0 ≤ ψ x := Real.exp_nonneg _
    rw [gradient_exp_const_mul φ (2 * α) x]
    have hcoerc : lam * ψ x * ‖gu x‖ ^ 2 - 2 * |α| * Lam * ψ x * ‖gu x‖ * ‖u x‖ ≤
        (⟪w x, (ψ x : ℂ) • gu x +
          u x • EuclideanSpace.ofRealCLM ((2 * α * ψ x) • ∇ φ x)⟫_ℂ).re := by
      rcases le_total 0 α with hα | hα
      · rw [abs_of_nonneg hα]; exact sub_le_re_inner_smul_add_ofRealCLM hψ hα haccx hwx hφx (u x)
      · have hneg : (2 * α * ψ x) • ∇ φ x = (2 * (-α) * ψ x) • (-∇ φ x) := by
          rw [smul_neg, ← neg_smul]; congr 1; ring
        rw [abs_of_nonpos hα, hneg]
        exact sub_le_re_inner_smul_add_ofRealCLM hψ (neg_nonneg.mpr hα) haccx hwx
          (by simpa using hφx) (u x)
    have hamgm : 2 * |α| * Lam * t ^ 2 * ‖gu x‖ * ‖u x‖ ≤
        (lam / 4) * t ^ 2 * ‖gu x‖ ^ 2 + (1 / 4) * ‖u x‖ ^ 2 := by
      by_cases hgu0 : gu x = 0
      · simp only [hgu0, norm_zero, mul_zero, zero_mul]; positivity
      have hLam : 0 ≤ Lam := by nlinarith [hwx, norm_nonneg (w x), norm_pos_iff.mpr hgu0]
      have hrate : 0 ≤ daviesGaffneyRate lam Lam := by rw [daviesGaffneyRate_def]; positivity
      rw [abs_div, abs_of_nonneg hrate, ← sq_abs t]
      exact two_mul_daviesGaffneyRate_div_le hlam
    linarith [mul_le_mul_of_nonneg_left hamgm hψ, mul_le_mul_of_nonneg_left hcoerc (sq_nonneg t)]
  have hint := MeasureTheory.integral_mono_ae
    ((hu_int.const_mul (3 / 4)).add (hgu_int.const_mul ((3 * lam / 4) * t ^ 2)))
    (hu_int.add (hform_int.const_mul (t ^ 2))) hpt
  simpa only [Pi.add_apply, MeasureTheory.integral_add (hu_int.const_mul _) (hgu_int.const_mul _),
    MeasureTheory.integral_add hu_int (hform_int.const_mul _),
    MeasureTheory.integral_const_mul] using hint

end TauCeti.PDE
