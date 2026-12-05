/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Criterion
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel
import TauCeti.Analysis.PositiveDefinite.Integral

/-!
# Space–time covariance functions

Positive definite functions on space–time `ℝ^d × ℝ`: the Cressie–Huang criterion, the damping
criterion, and Gneiting's nonseparable space–time covariances.

## Main results

* `TauCeti.isPositiveDefiniteSub_iff_ae_spatialFourier`: **the Cressie–Huang criterion**, a
  continuous integrable real `C` is positive definite if and only if, for almost every spatial
  frequency `ω`, the spatial Fourier transform `u ↦ ∫ e^{−i⟨h, ω⟩} C(h, u) dh` agrees almost
  everywhere with a continuous positive definite function of the time lag.
* `TauCeti.isPositiveDefiniteSub_iff_forall_exp_mul`: **the damping criterion**, a real `C` is
  positive definite if and only if `e^{−a‖h‖−b|u|} C(h, u)` is for all `a, b > 0`.
* `TauCeti.isPositiveDefiniteSub_gneiting`: **Gneiting's construction**
  `σ² ψ(u²)^{−d/2} φ(‖h‖²/ψ(u²))` for `φ` completely monotone and `ψ` a positive Bernstein
  function.
* `TauCeti.isPositiveDefiniteSub_gneiting_family`: the parametric family
  `φ(t) = e^{−c t^γ}`, `ψ(t) = (a t^α + 1)^β`.

## Implementation notes

The Cressie–Huang criterion is the partial-Fourier criterion
`TauCeti.isPositiveDefiniteSub_iff_ae_exists_fourier_fst`, rescaled from ordinary to angular
frequency. The damping criterion multiplies by the positive definite `e^{−a‖h‖} e^{−b|u|}` and
passes to the pointwise limit `a = b → 0`. Gneiting's construction writes `φ` by Bernstein's
theorem as a mixture of `e^{−rt}`; for each `r`, the function `ψ(u²)^{−d/2} e^{−r‖h‖²/ψ(u²)}`
is, up to a constant, the Gaussian integral `∫ e^{−ψ(u²)‖ξ‖²} e^{2i√r⟨h, ξ⟩} dξ`, a mixture of
products of the characters `e^{2i√r⟨h, ξ⟩}` with `e^{−ψ(u²)‖ξ‖²}`, which is positive definite in
`u` because `t ↦ e^{−‖ξ‖² ψ(t)}` is completely monotone.

The results and their proofs follow `MSSS/RandomFields/SpaceTime.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).

## References

* T. Gneiting, *Nonseparable, stationary covariance functions for space–time data*, J. Amer.
  Statist. Assoc. 97 (2002), 590–600, Theorems 1 and 2.
* A. E. Gelfand, P. J. Diggle, M. Fuentes, P. Guttorp (eds.), *Handbook of Spatial Statistics*,
  CRC Press, 2010, Chapter 23.
-/

public section

noncomputable section

open MeasureTheory Set Complex Filter Topology
open scoped ComplexConjugate ComplexOrder FourierTransform NNReal RealInnerProductSpace

namespace TauCeti

variable {d : ℕ}

/-- **The damping criterion**: a real `C` on `ℝ^d × ℝ` is positive definite if and only if
`e^{−a‖h‖ − b|u|} C(h, u)` is positive definite for all `a, b > 0`. -/
theorem isPositiveDefiniteSub_iff_forall_exp_mul
    {C : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} :
    IsPositiveDefiniteSub (fun z ↦ (C z : ℂ)) ↔
      ∀ a b : ℝ, 0 < a → 0 < b → IsPositiveDefiniteSub fun z ↦
        ((Real.exp (-a * ‖z.1‖ - b * |z.2|) * C z : ℝ) : ℂ) := by
  constructor
  · intro h a b ha hb
    have hpd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ)
        (hc : 0 ≤ c) : IsPositiveDefiniteSub fun x : E ↦ (Real.exp (-c * ‖x‖) : ℂ) := by
      have hcm := isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow hc
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] using
        (isPositiveDefiniteSub_completelyMonotone_sq_norm (E := E) hcm)
    have hsp := (hpd (E := EuclideanSpace ℝ (Fin d)) a ha.le).comp_addMonoidHom
      (AddMonoidHom.fst (EuclideanSpace ℝ (Fin d)) ℝ)
    have htm := (hpd (E := ℝ) b hb.le).comp_addMonoidHom
      (AddMonoidHom.snd (EuclideanSpace ℝ (Fin d)) ℝ)
    simpa only [AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, Real.norm_eq_abs,
      sub_eq_add_neg, neg_mul, Real.exp_add, ofReal_mul] using (hsp.mul htm).mul h
  · intro h
    -- Use TauCeti's pointwise-limit theorem as both damping parameters tend to zero.
    apply IsPositiveDefiniteSub.of_tendsto (l := 𝓝[>] (0 : ℝ)) (F := fun a z ↦
      (Real.exp (-a * ‖z.1‖ - a * |z.2|) * C z : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact h a a ha ha
    · intro z
      have hcont : Continuous fun a : ℝ ↦
          ((Real.exp (-a * ‖z.1‖ - a * |z.2|) * C z : ℝ) : ℂ) := by fun_prop
      simpa only [neg_zero, zero_mul, sub_zero, Real.exp_zero, one_mul] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- Convert the spatial Fourier integral from angular to ordinary frequency. -/
private theorem angularSpatialFourier_eq_fourier {C : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (ξ : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    (∫ h : EuclideanSpace ℝ (Fin d), exp (-(⟪h, (2 * Real.pi) • ξ⟫ : ℂ) * I) * C (h, u)) =
      𝓕 (fun h : EuclideanSpace ℝ (Fin d) ↦ (C (h, u) : ℂ)) ξ := by
  rw [fourier_eq_integral_fourierAtom_mul]
  apply integral_congr_ae <| ae_of_all _ fun h ↦ ?_
  rw [fourierAtom_apply, real_inner_smul_right, ofReal_mul]
  push_cast
  congr 2
  ring

/-- **The Cressie–Huang criterion**: a continuous integrable real `C` on `ℝ^d × ℝ` is positive
definite if and only if, for almost every `ω`, the spatial Fourier transform
`u ↦ ∫ e^{−i⟨h, ω⟩} C(h, u) dh` agrees almost everywhere with a continuous positive definite
function of the time lag. -/
theorem isPositiveDefiniteSub_iff_ae_spatialFourier
    {C : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hc : Continuous C) (hi : Integrable C) :
    IsPositiveDefiniteSub (fun z ↦ (C z : ℂ)) ↔
      ∀ᵐ ξ : EuclideanSpace ℝ (Fin d), ∃ F : ℝ → ℂ, Continuous F ∧
        IsPositiveDefiniteSub F ∧
        (fun u : ℝ ↦ ∫ h : EuclideanSpace ℝ (Fin d), exp (-(⟪h, ξ⟫ : ℂ) * I) * C (h, u))
          =ᵐ[volume] F := by
  have hpos : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [isPositiveDefiniteSub_iff_ae_exists_fourier_fst (C := fun z ↦ (C z : ℂ))
    (continuous_ofReal.comp hc) hi.ofReal]
  constructor
  · intro h
    have hscale := Measure.quasiMeasurePreserving_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (inv_ne_zero hpos.ne')
    filter_upwards [hscale.ae h] with ξ hξ
    rcases hξ with ⟨F, hFc, hFpd, hF⟩
    refine ⟨F, hFc, hFpd, ?_⟩
    filter_upwards [hF] with u hu
    have he : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [← he, angularSpatialFourier_eq_fourier]
    exact hu
  · intro h
    have hscale := Measure.quasiMeasurePreserving_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hpos.ne'
    filter_upwards [hscale.ae h] with ξ hξ
    rcases hξ with ⟨F, hFc, hFpd, hF⟩
    refine ⟨F, hFc, hFpd, ?_⟩
    filter_upwards [hF] with u hu
    rw [← angularSpatialFourier_eq_fourier]
    exact hu

/-- The spatial Gaussian Fourier integral with a Bernstein function in the temporal factor. -/
private theorem isPositiveDefiniteSub_integral_gaussian {ψ : ℝ → ℝ}
    (hψ : IsBernsteinFunction ψ) (r : ℝ≥0)
    (hψpos : ∀ t, 0 ≤ t → 0 < ψ t) :
    IsPositiveDefiniteSub fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        exp (-((ψ (z.2 ^ 2) : ℝ) : ℂ) * ‖ξ‖ ^ 2 +
          (2 * Real.sqrt r * I) * ⟪z.1, ξ⟫) := by
  apply isPositiveDefiniteSub_integral
  · intro ξ
    have hsp : IsPositiveDefiniteSub fun h : EuclideanSpace ℝ (Fin d) ↦
        exp ((2 * Real.sqrt r * I) * ⟪h, ξ⟫) := by
      have hp := isPositiveDefiniteSub_charFun
        (μ := Measure.dirac ((2 * Real.sqrt r : ℝ) • ξ))
      convert hp using 1
      funext h
      rw [charFun_dirac, real_inner_smul_left, real_inner_comm ξ h]
      push_cast
      ring_nf
    have hcm := (IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
      (isCompletelyMonotone_exp_neg_mul (sq_nonneg ‖ξ‖))).comp_isBernsteinFunction hψ
    have htm : IsPositiveDefiniteSub fun u : ℝ ↦
        exp (-((ψ (u ^ 2) : ℝ) : ℂ) * ‖ξ‖ ^ 2) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs, sq_abs, ofReal_exp, ofReal_mul, ofReal_neg,
        ofReal_pow, neg_mul, mul_neg, mul_comm] using
        (isPositiveDefiniteSub_completelyMonotone_sq_norm (E := ℝ) hcm)
    simpa only [exp_add, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd] using
      (htm.comp_addMonoidHom (AddMonoidHom.snd (EuclideanSpace ℝ (Fin d)) ℝ)).mul
        (hsp.comp_addMonoidHom (AddMonoidHom.fst (EuclideanSpace ℝ (Fin d)) ℝ))
  · intro z
    exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (by simpa only [ofReal_re] using hψpos (z.2 ^ 2) (sq_nonneg z.2)) _ _

/-- A Gaussian spatial profile with Bernstein temporal scaling gives a positive definite kernel. -/
private theorem isPositiveDefiniteSub_gneiting_gaussian {ψ : ℝ → ℝ}
    (hψ : IsBernsteinFunction ψ) (hψpos : ∀ t, 0 ≤ t → 0 < ψ t) (r : ℝ≥0) :
    IsPositiveDefiniteSub fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ((ψ (z.2 ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z.1‖ ^ 2 / ψ (z.2 ^ 2) * r)) : ℝ) : ℂ) := by
  have hp := (isPositiveDefiniteSub_integral_gaussian (d := d) hψ r hψpos).real_smul
    (r := Real.pi ^ (-(d : ℝ) / 2)) (by positivity)
  convert hp using 1
  funext z
  let b := ψ (z.2 ^ 2)
  have hb : 0 < b := hψpos _ (sq_nonneg _)
  dsimp only [Pi.smul_apply, real_smul]
  -- Mathlib's Gaussian Fourier integral leaves a real Gaussian profile.
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace (b := (b : ℂ))
    (by simpa only [ofReal_re] using hb), Fintype.card_fin]
  have he : (2 * Real.sqrt r * I : ℂ) ^ 2 * ‖z.1‖ ^ 2 / (4 * (b : ℂ)) =
      ((-(‖z.1‖ ^ 2 / b * (r : ℝ)) : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, I_sq, mul_pow, ← ofReal_pow, Real.sq_sqrt r.coe_nonneg]
    ring
  have hc : (Real.pi / (b : ℂ)) ^ ((d : ℂ) / 2) =
      ((Real.pi / b) ^ ((d : ℝ) / 2) : ℝ) := by
    rw [ofReal_cpow (by positivity : 0 ≤ Real.pi / b), ofReal_div, ofReal_div, ofReal_natCast]
    norm_num
  rw [he, hc, ← ofReal_exp, ← ofReal_mul, ← ofReal_mul]
  apply congrArg Complex.ofReal
  have hnum : b ^ (-(d : ℝ) / 2) =
      Real.pi ^ (-(d : ℝ) / 2) * (Real.pi / b) ^ ((d : ℝ) / 2) := by
    rw [neg_div, Real.div_rpow Real.pi_pos.le hb.le, Real.rpow_neg Real.pi_pos.le,
      Real.rpow_neg hb.le]
    field_simp [(Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)).ne',
      (Real.rpow_pos_of_pos hb ((d : ℝ) / 2)).ne']
  rw [← mul_assoc]
  exact congrArg (· * Real.exp (-(‖z.1‖ ^ 2 / b * r))) hnum

/-- **Gneiting's construction**: for `φ` continuous completely monotone, `ψ` continuous and
positive on `[0, ∞)` and differentiable on `(0, ∞)` with completely monotone derivative, and
`σ² ≥ 0`, `C(h, u) = σ² ψ(u²)^{−d/2} φ(‖h‖²/ψ(u²))` is positive definite on `ℝ^d × ℝ`. -/
theorem isPositiveDefiniteSub_gneiting {φ ψ : ℝ → ℝ}
    (hφ : IsContinuousCompletelyMonotoneOnIoi φ) (hψc : ContinuousOn ψ (Ici 0))
    (hψpos : ∀ t, 0 ≤ t → 0 < ψ t) (hψd : DifferentiableOn ℝ ψ (Ioi 0))
    (hψ' : IsCompletelyMonotoneOnIoi (deriv ψ)) {σsq : ℝ} (hσ : 0 ≤ σsq) :
    IsPositiveDefiniteSub fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ((σsq / ψ (z.2 ^ 2) ^ ((d : ℝ) / 2) * φ (‖z.1‖ ^ 2 / ψ (z.2 ^ 2)) : ℝ) : ℂ) := by
  have hψ : IsBernsteinFunction ψ := isBernsteinFunction_iff.mpr
    ⟨hψc, (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr ⟨hψd, hψ'.contDiffOn⟩,
      fun t ht ↦ (hψpos t ht).le, hψ'⟩
  -- Decompose the spatial profile into Gaussian profiles using the Laplace representation.
  obtain ⟨μ, hμ⟩ := exists_representsLaplace_of_isContinuousCompletelyMonotoneOnIoi hφ
  let := hμ.isFiniteMeasure
  have hp := (isPositiveDefiniteSub_integral
    (μ := μ) (isPositiveDefiniteSub_gneiting_gaussian (d := d) hψ hψpos)
    (fun z ↦ ((integrable_exp_neg_mul μ (div_nonneg (sq_nonneg ‖z.1‖)
      (hψpos _ (sq_nonneg z.2)).le)).const_mul _).ofReal)).real_smul hσ
  convert hp using 1
  funext z
  rw [hμ.eq_laplaceTransform (div_nonneg (sq_nonneg ‖z.1‖) (hψpos _ (sq_nonneg _)).le),
    laplaceTransform_apply]
  dsimp only [Pi.smul_apply, real_smul]
  rw [neg_div, Real.rpow_neg (hψpos _ (sq_nonneg _)).le]
  simp only [ofReal_mul, integral_const_mul, integral_complex_ofReal, div_eq_mul_inv,
    ofReal_inv, mul_assoc]

/-- **Gneiting's parametric family**: `φ(t) = e^{−c t^γ}`, `ψ(t) = (a t^α + 1)^β` with
`a, c ≥ 0`, `α, β, γ ∈ [0, 1]` and `σ² ≥ 0`; `β = 0` gives a separable covariance and `β`
measures space–time interaction. -/
theorem isPositiveDefiniteSub_gneiting_family {a c α β γ σsq : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hσ : 0 ≤ σsq) :
    IsPositiveDefiniteSub fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ((σsq / ((a * (z.2 ^ 2) ^ α + 1) ^ β) ^ ((d : ℝ) / 2) *
        Real.exp (-c * (‖z.1‖ ^ 2 / (a * (z.2 ^ 2) ^ α + 1) ^ β) ^ γ) : ℝ) : ℂ) := by
  have hφ := isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow hc hγ₀ hγ₁
  have hψ : IsBernsteinFunction (fun t : ℝ ↦ (a * t ^ α + 1) ^ β) := by
    refine ((isBernsteinFunction_rpow hβ₀ hβ₁).comp
      (((isBernsteinFunction_rpow hα₀ hα₁).smul ha).const_add zero_le_one)).congr ?_
    intro t _
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, add_comm]
  have hψpos (t : ℝ) (ht : 0 ≤ t) : 0 < (a * t ^ α + 1) ^ β :=
    Real.rpow_pos_of_pos (by positivity) _
  exact isPositiveDefiniteSub_gneiting hφ hψ.continuousOn hψpos hψ.differentiableOn
    hψ.deriv_isCompletelyMonotoneOnIoi hσ

end TauCeti
