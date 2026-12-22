/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Davies–Gaffney off-diagonal estimates for complex divergence-form operators

Foundational exponential-weight gradient identities and bounds, weighted `L²` integrability,
AM-GM cross-term bounds, and pointwise weighted coercivity estimates with decay rate
`c = √λ / (4 Λ)` (`TauCeti.PDE.daviesGaffneyRate`).

## References

* P. Auscher et al., *The solution of the Kato square root problem for second order elliptic
  operators on `ℝⁿ`*, Ann. of Math. 156 (2002), 633–654, §2.
* E. B. Davies, *Uniformly elliptic operators with measurable coefficients*, J. Funct. Anal. 132
  (1995), 141–169.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.PDE

/-- The explicit Davies–Gaffney exponential decay rate `c = √λ / (4 Λ)`. -/
@[expose] def daviesGaffneyRate (lam Lam : ℝ) : ℝ := Real.sqrt lam / (4 * Lam)

/-- Positivity of the Davies–Gaffney decay rate `c = √λ / (4 Λ)`. -/
theorem daviesGaffneyRate_pos {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) :
    0 < daviesGaffneyRate lam Lam := by
  unfold daviesGaffneyRate
  positivity

/-- Pointwise gradient chain rule for an exponential weight `x ↦ exp (c * φ x)`. -/
theorem gradient_exp_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (c : ℝ) (x : E) :
    gradient (fun y => Real.exp (c * φ y)) x =
      (c * Real.exp (c * φ x)) • gradient φ x := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · have hfd : HasFDerivAt (fun y => Real.exp (c * φ y))
        ((c * Real.exp (c * φ x)) • fderiv ℝ φ x) x := by
      simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using
        (hφ.hasFDerivAt.const_mul c).exp
    rw [gradient, hfd.fderiv, map_smul, gradient]
  · by_cases hc : c = 0
    · subst hc; simp [gradient]
    · have hng : ¬ DifferentiableAt ℝ (fun y => Real.exp (c * φ y)) x := fun hg => by
        have hlog := ((Real.differentiableAt_log (Real.exp_pos _).ne').comp x hg).const_mul c⁻¹
        refine hφ (hlog.congr_of_eventuallyEq (.of_forall fun y => ?_))
        simp [Real.log_exp, inv_mul_cancel_left₀ hc]
      rw [gradient, fderiv_zero_of_not_differentiableAt hng, gradient,
        fderiv_zero_of_not_differentiableAt hφ, map_zero, smul_zero]

/-- Pointwise gradient norm bound for an exponential weight `x ↦ exp (c * φ x)` when `φ x ≤ M`
and `‖∇φ x‖ ≤ L`. -/
theorem norm_gradient_exp_const_mul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {c M L : ℝ} {x : E} (hc : 0 ≤ c) (hφ : φ x ≤ M)
    (hgrad : ‖gradient φ x‖ ≤ L) :
    ‖gradient (fun y => Real.exp (c * φ y)) x‖ ≤ c * Real.exp (c * M) * L := by
  rw [gradient_exp_const_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hc (Real.exp_nonneg _))]
  gcongr

/-- Integrability of `exp (c * φ x) * ‖g x‖ ^ 2` for `g ∈ L²(μ)` and a.e. bounded-above
measurable weight `φ`. -/
@[fun_prop]
theorem integrable_exp_mul_norm_sq {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ)
    {c M : ℝ} (hc : 0 ≤ c) (hφ_le : ∀ᵐ x ∂μ, φ x ≤ M) {g : X → F} (hg : MemLp g 2 μ) :
    Integrable (fun x => Real.exp (c * φ x) * ‖g x‖ ^ 2) μ := by
  refine (hg.norm.integrable_sq).bdd_mul (c := Real.exp (c * M))
    (Real.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hφ))
    (hφ_le.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hc)

/-- AM-GM bound for the Davies–Gaffney cross term with `α = daviesGaffneyRate lam Lam / t`:
`2 α Λ t² a b ≤ (λ / 4) t² a² + (1 / 4) b²`. -/
theorem two_mul_daviesGaffneyRate_div_le {lam Lam t a b : ℝ} (hlam : 0 ≤ lam) :
    2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b ≤
      (lam / 4) * t ^ 2 * a ^ 2 + (1 / 4) * b ^ 2 := by
  by_cases h0 : Lam = 0 ∨ t = 0
  · rcases h0 with rfl | rfl <;>
      simp only [daviesGaffneyRate, mul_zero, div_zero, zero_mul] <;> positivity
  · push Not at h0
    have hmul : 2 * (daviesGaffneyRate lam Lam / t) * Lam * t ^ 2 * a * b =
        (Real.sqrt lam / 2) * t * a * b := by
      simp only [daviesGaffneyRate]; field_simp [h0.1, h0.2]; ring
    have h1 : ((Real.sqrt lam / 2) * t * a) ^ 2 = (lam / 4) * t ^ 2 * a ^ 2 := by
      calc ((Real.sqrt lam / 2) * t * a) ^ 2
          = (Real.sqrt lam ^ 2 / 4) * t ^ 2 * a ^ 2 := by ring
        _ = (lam / 4) * t ^ 2 * a ^ 2 := by rw [Real.sq_sqrt hlam]
    have hsq : 0 ≤ ((Real.sqrt lam / 2) * t * a - (1 / 2) * b) ^ 2 := by positivity
    rw [hmul]; nlinarith [hsq, h1]

-- nolint: placement
/-- Pointwise weighted coercivity lower bound for a vector `w` satisfying accretivity
`lam * ‖gu‖ ^ 2 ≤ Re ⟪w, gu⟫_ℂ` and boundedness `‖⟪w, ζ⟫_ℂ‖ ≤ Lam * ‖gu‖ * ‖ζ‖` against the
weighted test vector `(ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)`. -/
theorem sub_le_re_inner_smul_add_ofRealCLM {ι : Type*} [Fintype ι] {lam Lam ψ α : ℝ}
    (hψ : 0 ≤ ψ) (hα : 0 ≤ α) {w gu : EuclideanSpace ℂ ι}
    (hacc : lam * ‖gu‖ ^ 2 ≤ (⟪w, gu⟫_ℂ).re)
    (hbdd : ∀ ζ : EuclideanSpace ℂ ι, ‖⟪w, ζ⟫_ℂ‖ ≤ Lam * ‖gu‖ * ‖ζ‖)
    {g : EuclideanSpace ℝ ι} (hg : ‖g‖ ≤ 1) (ux : ℂ) :
    lam * ψ * ‖gu‖ ^ 2 - 2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ ≤
      (⟪w, (ψ : ℂ) • gu + ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ).re := by
  by_cases hgu : gu = 0
  · subst hgu
    have h0 : ⟪w, ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ = 0 :=
      norm_le_zero_iff.mp (by simpa using hbdd (ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)))
    rw [smul_zero, zero_add, h0]
    simp
  have hLam : 0 ≤ Lam := by
    nlinarith [hbdd gu, norm_nonneg (⟪w, gu⟫_ℂ), sq_pos_of_pos (norm_pos_iff.mpr hgu)]
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have hmain := mul_le_mul_of_nonneg_left hacc hψ
  have hnorm_vec : ‖ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)‖ ≤ 2 * α * ψ * ‖ux‖ := by
    rw [norm_smul, EuclideanSpace.norm_ofRealCLM, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact (by gcongr : ‖ux‖ * (2 * α * ψ * ‖g‖) ≤ ‖ux‖ * (2 * α * ψ * 1)).trans_eq (by ring)
  have hle : ‖⟪w, ux • EuclideanSpace.ofRealCLM ((2 * α * ψ) • g)⟫_ℂ‖ ≤
      2 * α * Lam * ψ * ‖gu‖ * ‖ux‖ :=
    (hbdd _).trans <| (by gcongr : Lam * ‖gu‖ * _ ≤ Lam * ‖gu‖ * (2 * α * ψ * ‖ux‖)).trans_eq
      (by ring)
  linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) hle)).1]

end TauCeti.PDE
