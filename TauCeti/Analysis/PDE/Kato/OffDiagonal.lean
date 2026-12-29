/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.Gradient.Exp
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Analysis.InnerProductSpace.ReInner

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

/-- Nonnegativity of the Davies–Gaffney decay rate `c = √λ / (4 Λ)` when `0 ≤ Lam`
(no hypothesis on `lam` is needed, since `Real.sqrt` is nonnegative). -/
theorem daviesGaffneyRate_nonneg (lam : ℝ) {Lam : ℝ} (hLam : 0 ≤ Lam) :
    0 ≤ daviesGaffneyRate lam Lam := by
  rw [daviesGaffneyRate_def]
  positivity

/-- Positivity of the Davies–Gaffney decay rate `c = √λ / (4 Λ)` when `0 < lam` and `0 < Lam`. -/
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

/-- If `lam ≤ Lam`, then the Davies–Gaffney decay rate `c = √λ / (4 Λ)` satisfies
`16 λ c² ≤ 1`. -/
theorem mul_daviesGaffneyRate_sq_le_one {lam Lam : ℝ} (h : lam ≤ Lam) :
    16 * lam * daviesGaffneyRate lam Lam ^ 2 ≤ 1 := by
  rw [daviesGaffneyRate_def]
  rcases le_total lam 0 with h0 | h0
  · simp [Real.sqrt_eq_zero_of_nonpos h0]
  · rw [div_pow, Real.sq_sqrt h0]
    calc 16 * lam * (lam / (4 * Lam) ^ 2) = (lam / Lam) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (div_nonneg h0 (h0.trans h)) (div_le_one_of_le₀ h (h0.trans h))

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

/-- Pointwise weighted coercivity lower bound against the Davies–Gaffney test vector
`(ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)`, for a weight parameter `α` of
either sign: if `0 ≤ ψ`, `‖g‖ ≤ 1`, `lam * ‖gu‖ ^ 2 ≤ (⟪w, gu⟫_ℂ).re`, and `‖w‖ ≤ Lam * ‖gu‖`,
then `lam * ψ * ‖gu‖ ^ 2 - 2 * |α| * Lam * ψ * ‖gu‖ * ‖ux‖ ≤
(⟪w, (ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ).re`.
In the Davies–Gaffney application, `w = A(x) ∇u(x)`, `gu = ∇u(x)`, `ux = u(x)`, `ψ` is the
exponential weight `exp (2 α φ(x))`, and `g = ∇φ(x)`. -/
theorem sub_le_re_inner_smul_add_ofRealCLM {ι : Type*} [Fintype ι] {lam Lam ψ α : ℝ}
    (hψ : 0 ≤ ψ) {w gu : EuclideanSpace ℂ ι}
    (hacc : lam * ‖gu‖ ^ 2 ≤ (⟪w, gu⟫_ℂ).re)
    (hw : ‖w‖ ≤ Lam * ‖gu‖)
    {g : EuclideanSpace ℝ ι} (hg : ‖g‖ ≤ 1) (ux : ℂ) :
    lam * ψ * ‖gu‖ ^ 2 - 2 * |α| * Lam * ψ * ‖gu‖ * ‖ux‖ ≤
      (⟪w, (ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ).re := by
  have hbase := TauCeti.sub_le_re_inner_smul_add hψ hacc hw
    (v := ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g))
  have hnorm_vec : ‖ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)‖ ≤ 2 * |α| * ψ * ‖ux‖ := by
    rw [norm_smul, EuclideanSpace.norm_ofRealCLM, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hψ, abs_two]
    exact (by gcongr : ‖ux‖ * (2 * |α| * ψ * ‖g‖) ≤ ‖ux‖ * (2 * |α| * ψ * 1)).trans_eq (by ring)
  have hcross := mul_le_mul_of_nonneg_left hnorm_vec ((norm_nonneg w).trans hw)
  linarith

/-- Integrated Davies–Gaffney weighted energy estimate for `ψ(x) = exp (2 * (c / t) * φ(x))`
with `c = daviesGaffneyRate lam Lam`: if `0 ≤ lam`, `lam * ‖gu x‖ ^ 2 ≤ (⟪w x, gu x⟫_ℂ).re`
a.e., `‖w x‖ ≤ Lam * ‖gu x‖` a.e., `‖∇ φ x‖ ≤ 1` a.e., the weighted `L²` norm of `u` and
the weighted form integrand are integrable with respect to `μ`, and the weighted gradient density
`ψ ‖gu‖²` is a.e. strongly measurable with respect to `μ`, then
`(3 / 4) * ∫ ψ ‖u‖² + (3 * lam / 4) * t² * ∫ ψ ‖gu‖² ≤ ∫ ψ ‖u‖² + t² * ∫ Re ⟪w, ψ • gu + u • ∇ψ⟫`.
The weighted gradient density need not be assumed integrable; a.e. strong measurability suffices.

This is the energy step of Davies' exponential-conjugation argument for off-diagonal bounds of
the resolvent of a uniformly elliptic operator `L = -div A ∇`. With `w = A ∇u` and `gu = ∇u`,
and writing `J(u, v) = ∫ ⟪A ∇u, ∇v⟫` for the sesquilinear form of `L`, the right-hand side equals
`Re (⟨u, ψ u⟩ + t² J(u, ψ u))`. This identification (not proved here) uses that `ψ u` lies in
the form domain with weak gradient `ψ ∇u + u ∇ψ`. -/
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
    (hform_int : MeasureTheory.Integrable (fun x ↦ (⟪w x,
      (Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) : ℂ) • gu x +
      u x • EuclideanSpace.ofRealCLM
        (∇ (fun y ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ y)) x)⟫_ℂ).re) μ)
    (hgu_meas : MeasureTheory.AEStronglyMeasurable
      (fun x ↦ Real.exp (2 * (daviesGaffneyRate lam Lam / t) * φ x) * ‖gu x‖ ^ 2) μ) :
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
  have hpt : ∀ᵐ x ∂μ, (3 * lam / 4) * t ^ 2 * (ψ x * ‖gu x‖ ^ 2) ≤
      (1 / 4) * (ψ x * ‖u x‖ ^ 2) + t ^ 2 * (⟪w x,
        (ψ x : ℂ) • gu x + u x • EuclideanSpace.ofRealCLM (∇ ψ x)⟫_ℂ).re := by
    filter_upwards [hacc, hw, hφ] with x haccx hwx hφx
    have hψ : 0 ≤ ψ x := Real.exp_nonneg _
    rw [gradient_exp_const_mul φ (2 * α) x]
    have hcoerc := sub_le_re_inner_smul_add_ofRealCLM (α := α) hψ haccx hwx hφx (u x)
    have hamgm : 2 * |α| * Lam * t ^ 2 * ‖gu x‖ * ‖u x‖ ≤
        (lam / 4) * t ^ 2 * ‖gu x‖ ^ 2 + (1 / 4) * ‖u x‖ ^ 2 := by
      by_cases hgu0 : gu x = 0
      · simp only [hgu0, norm_zero, mul_zero, zero_mul]; positivity
      have hLam : 0 ≤ Lam :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hwx) (norm_pos_iff.mpr hgu0)
      rw [abs_div, abs_of_nonneg (daviesGaffneyRate_nonneg lam hLam), ← sq_abs t]
      exact two_mul_daviesGaffneyRate_div_le hlam
    linarith [mul_le_mul_of_nonneg_left hamgm hψ, mul_le_mul_of_nonneg_left hcoerc (sq_nonneg t)]
  have hrhs_int := (hu_int.const_mul (1 / 4)).add (hform_int.const_mul (t ^ 2))
  have hlhs_int := hrhs_int.mono' (hgu_meas.const_mul _)
    (hpt.mono fun x hx ↦ (Real.norm_of_nonneg (by positivity)).le.trans hx)
  have hint := MeasureTheory.integral_mono_ae hlhs_int hrhs_int hpt
  simp only [Pi.add_apply] at hint
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add (hu_int.const_mul _)
    (hform_int.const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hint
  linarith

end TauCeti.PDE
