/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.MellinTransform.Plancherel
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Plancherel's identity for the Mellin transform on a vertical line

For a real number `c` let `X²_c` be the `L²` space of the measure `x ^ (2c - 1) dx` on `(0, ∞)`,
`TauCeti.mellinL2Measure c`. If `f` lies in `X²_c` and its Mellin transform converges absolutely on
the line `Re s = c`, then `τ ↦ mellin f (c + τ i)` is square integrable and

`∫₀^∞ ‖f(x)‖² x ^ (2c - 1) dx = (2π)⁻¹ ∫ ‖mellin f (c + τ i)‖² dτ`.

Multiplication by `x ^ (c - 1/2)` carries `X²_c` to `L²(0, ∞)` and translates the Mellin transform
by `c - 1/2`, which reduces the identity to the line `Re s = 1/2`, proved in
`TauCeti.Analysis.MellinTransform.Plancherel`. The functions take values in a complex Hilbert
space.

## Main declarations

* `TauCeti.mellinL2Measure`: the measure `x ^ (2c - 1) dx` on `(0, ∞)`. It is Lebesgue measure on
  `(0, ∞)` for `c = 1/2`, has the same null sets for every `c`, and
  `∫ g ∂(mellinL2Measure c) = ∫₀^∞ x ^ (2c - 1) g(x) dx`.
* `TauCeti.eLpNorm_mellinL2Measure`: the `L²` norm of `f` in `X²_c` is the `L²(0, ∞)` norm of
  `x ^ (c - 1/2) f(x)`.
* `TauCeti.memLp_mellinL2Measure_iff`: `f ∈ X²_c` if and only if `x ^ (c - 1/2) f(x)` is in
  `L²(0, ∞)`.
* `TauCeti.eLpNorm_mellinL2Measure_eq_multHaar`, `TauCeti.memLp_mellinL2Measure_iff_multHaar`:
  multiplication by `x ^ c` is isometric from `X²_c` to `L²(dx / x)`.
* `TauCeti.eLpNorm_rpow_neg_smul_comp_log_mellinL2Measure`: `u ↦ x ^ (-c) u(log x)` is isometric
  from `L²(ℝ)` to `X²_c`.
* `MellinConvergent.integral_norm_sq_mul_rpow_eq`: square integrability of the transform on the line
  and Plancherel's identity.
* `MellinConvergent.integral_rpow_smul_inner_eq`: the polarized identity, for inner products.

## References

* C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory, and
  Applications*, Birkhäuser, 2025, Proposition 7.1, p. 201, and Lemmas 7.4–7.5, p. 204.
* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, (3.1.11)–(3.1.14), p. 83.

The statements for complex-valued functions are adapted from B. Braams, `lean-SFIT`
(<https://github.com/bjbraams/lean-SFIT>), `SFIT/Mellin/Plancherel.lean`; the proofs here use
the case `c = 1/2` instead.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open Complex (I)
open scoped InnerProductSpace Real

namespace TauCeti

/-- The measure `x ^ (2c - 1) dx` on the half-line `(0, ∞)`, as a measure on `ℝ`. Its `L²` space is
the natural domain of the Mellin transform on the line `Re s = c`. -/
def mellinL2Measure (c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (x ^ (2 * c - 1))

/-- The defining formula of `TauCeti.mellinL2Measure`. -/
theorem mellinL2Measure_def (c : ℝ) : mellinL2Measure c =
    (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (x ^ (2 * c - 1)) := (rfl)

/-- The measure `x ^ (2c - 1) dx` is σ-finite. -/
instance (c : ℝ) : SigmaFinite (mellinL2Measure c) := by
  rw [mellinL2Measure_def]
  infer_instance

/-- For `c = 1/2` the measure `x ^ (2c - 1) dx` is Lebesgue measure on `(0, ∞)`. -/
@[simp]
theorem mellinL2Measure_one_half : mellinL2Measure 2⁻¹ = volume.restrict (Ioi 0) := by
  simp [mellinL2Measure_def]

/-- The measure `x ^ (2c - 1) dx` has the same null sets as Lebesgue measure on `(0, ∞)`. -/
theorem ae_mellinL2Measure (c : ℝ) : ae (mellinL2Measure c) = ae (volume.restrict (Ioi 0)) := by
  refine le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (absolutelyContinuous_withDensity_ofReal (by fun_prop) ?_).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using Real.rpow_pos_of_pos hx _

/-- The measure `x ^ (2c - 1) dx` lives on `(0, ∞)`. -/
@[simp]
theorem mellinL2Measure_Iic_zero (c : ℝ) : mellinL2Measure c (Iic 0) = 0 := by
  have h : ∀ᵐ x ∂mellinL2Measure c, x ∉ Iic 0 := by
    rw [ae_mellinL2Measure]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using notMem_Iic.2 hx
  simpa only [not_not, ofPred_mem_eq] using ae_iff.1 h

/-- The integral against `x ^ (2c - 1) dx` is the weighted integral over `(0, ∞)`. -/
theorem integral_mellinL2Measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (g : ℝ → E) :
    ∫ x, g x ∂mellinL2Measure c = ∫ x in Ioi 0, x ^ (2 * c - 1) • g x := by
  refine MeasureTheory.integral_withDensity_ofReal (by fun_prop) ?_ g
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using Real.rpow_nonneg hx.le _

/-- The `L²` norm for `x ^ (2c - 1) dx` of `f` is the `L²` norm on `(0, ∞)` of
`x ^ (c - 1/2) f(x)`. -/
theorem eLpNorm_mellinL2Measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (f : ℝ → E) :
    eLpNorm f 2 (mellinL2Measure c) =
      eLpNorm (fun x => x ^ (c - 1 / 2) • f x) 2 (volume.restrict (Ioi 0)) := by
  by_cases hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))
  · have hm : Measurable fun x : ℝ => x ^ (2 * c - 1) := by fun_prop
    have hsqrt : (fun x => √(x ^ (2 * c - 1)) • f x) =ᵐ[volume.restrict (Ioi 0)]
        fun x => x ^ (c - 1 / 2) • f x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mem_Ioi.1 hx).le]
      ring_nf
    rw [← eLpNorm_congr_ae hsqrt, eLpNorm_sqrt_smul_eq_eLpNorm_withDensity _ _ hm.aemeasurable hf,
      mellinL2Measure_def]
  -- Otherwise both sides are `∞`: the two measures have the same null sets, and multiplication
  -- by `x ^ (c - 1/2)` can be undone on `(0, ∞)`.
  have h₁ : ¬ AEStronglyMeasurable f (mellinL2Measure c) := fun h ↦
    hf (h.mono_ac (Measure.ae_le_iff_absolutelyContinuous.1 (ae_mellinL2Measure c).ge))
  have h₂ : ¬ AEStronglyMeasurable (fun x => x ^ (c - 1 / 2) • f x)
      (volume.restrict (Ioi 0)) := fun hg ↦ by
    have hinv : AEStronglyMeasurable (fun x : ℝ => x ^ (-(c - 1 / 2)))
        (volume.restrict (Ioi 0)) := by fun_prop
    refine hf ((hinv.smul hg).congr ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.smul_apply', smul_smul, ← Real.rpow_add (mem_Ioi.1 hx), neg_add_cancel,
      Real.rpow_zero, one_smul]
  rw [eLpNorm_of_not_aestronglyMeasurable h₁, eLpNorm_of_not_aestronglyMeasurable h₂]

/-- A function is square integrable for `x ^ (2c - 1) dx` if and only if `x ^ (c - 1/2) f(x)` is
square integrable on `(0, ∞)`. -/
theorem memLp_mellinL2Measure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    {f : ℝ → E} :
    MemLp f 2 (mellinL2Measure c) ↔
      MemLp (fun x => x ^ (c - 1 / 2) • f x) 2 (volume.restrict (Ioi 0)) := by
  simp only [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_mellinL2Measure]

/-- The `L²` norm for `x ^ (2c - 1) dx` of `f` is the `L²(dx / x)` norm of `x ^ c f(x)`. -/
theorem eLpNorm_mellinL2Measure_eq_multHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ → E) :
    eLpNorm f 2 (mellinL2Measure c) = eLpNorm (fun x ↦ x ^ c • f x) 2 multHaar := by
  have hsqrt : (fun x ↦ √x⁻¹ • x ^ c • f x) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ x ^ (c - 1 / 2) • f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [smul_smul, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_add hx,
      neg_add_eq_sub]
  rw [eLpNorm_mellinL2Measure, ← eLpNorm_congr_ae hsqrt]
  by_cases hg : AEStronglyMeasurable (fun x ↦ x ^ c • f x) (volume.restrict (Ioi 0))
  · rw [eLpNorm_sqrt_smul_eq_eLpNorm_withDensity _ _ (by fun_prop) hg, multHaar_def]
  -- Otherwise both sides are `∞`: multiplication by `√x⁻¹` can be undone on `(0, ∞)`.
  rw [eLpNorm_of_not_aestronglyMeasurable (mt aestronglyMeasurable_volume_Ioi_iff_multHaar.2 hg),
    eLpNorm_of_not_aestronglyMeasurable fun h ↦ hg ?_]
  have hsq : AEStronglyMeasurable (fun x : ℝ ↦ √x) (volume.restrict (Ioi 0)) :=
    Real.continuous_sqrt.aestronglyMeasurable
  refine (hsq.smul h).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Pi.smul_apply', Real.sqrt_inv, smul_inv_smul₀ (Real.sqrt_pos.2 hx).ne']

/-- A function is square integrable for `x ^ (2c - 1) dx` if and only if `x ^ c f(x)` is square
integrable for `dx / x`. -/
theorem memLp_mellinL2Measure_iff_multHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {f : ℝ → E} :
    MemLp f 2 (mellinL2Measure c) ↔ MemLp (fun x ↦ x ^ c • f x) 2 multHaar := by
  simp only [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_mellinL2Measure_eq_multHaar]

/-- In the variable `u = log x`, the weight `x ^ (-c)` turns the `L²` norm of a function of `u` for
Lebesgue measure on `ℝ` into the `L²` norm for `x ^ (2c - 1) dx` on `(0, ∞)`. -/
theorem eLpNorm_rpow_neg_smul_comp_log_mellinL2Measure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (u : ℝ → E) :
    eLpNorm (fun x ↦ x ^ (-c) • u (Real.log x)) 2 (mellinL2Measure c) = eLpNorm u 2 volume := by
  rw [eLpNorm_mellinL2Measure_eq_multHaar, ← eLpNorm_comp_log_multHaar]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_pos_multHaar] with x hx
  rw [smul_smul, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_smul]

end TauCeti

namespace MellinConvergent

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f g : ℝ → E} {c : ℝ}

/-- **Plancherel's identity for the Mellin transform on the line `Re s = c`.** If the Mellin
transform of `f` converges absolutely at `c` and `f` is square integrable for `x ^ (2c - 1) dx` on
`(0, ∞)`, then `τ ↦ mellin f (c + τ i)` is square integrable, and
`∫₀^∞ ‖f(x)‖² x ^ (2c - 1) dx = (2π)⁻¹ ∫ ‖mellin f (c + τ i)‖² dτ`. -/
theorem integral_norm_sq_mul_rpow_eq (hf : MellinConvergent f c)
    (hf₂ : MemLp f 2 (mellinL2Measure c)) :
    MemLp (fun τ : ℝ => mellin f (c + τ * I)) 2 volume ∧
      ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) =
        (2 * π)⁻¹ * ∫ τ : ℝ, ‖mellin f (c + τ * I)‖ ^ 2 := by
  set a : ℂ := c - 1 / 2 with ha
  let h : ℝ → E := fun x => (x : ℂ) ^ a • f x
  have hh : MellinConvergent h (1 / 2) := by
    refine MellinConvergent.cpow_smul.2 ?_
    rwa [add_sub_cancel]
  have hnorm : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ^ a = ((x ^ (c - 1 / 2) : ℝ) : ℂ) := fun x hx => by
    rw [Complex.ofReal_cpow (mem_Ioi.1 hx).le, ha]
    push_cast
    ring_nf
  have hh₂ : MemLp h 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_congr_ae ?_).1 (memLp_mellinL2Measure_iff.1 hf₂)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [h, hnorm x hx, Complex.coe_smul]
  have hmellin (τ : ℝ) : mellin h (1 / 2 + τ * I) = mellin f (c + τ * I) := by
    rw [mellin_cpow_smul]
    congr 1
    ring
  have hsq : ∫ x in Ioi 0, ‖h x‖ ^ 2 = ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [h, hnorm x hx, Complex.coe_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (mem_Ioi.1 hx).le _), mul_pow,
      ← Real.rpow_mul_natCast (mem_Ioi.1 hx).le]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have h₁ := hh₂.memLp_mellin_one_half_add_mul_I hh
  have h₂ := hh₂.integral_norm_mellin_one_half_add_mul_I_sq hh
  simp only [hmellin] at h₁ h₂
  refine ⟨h₁, ?_⟩
  rw [h₂, hsq, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- **Parseval's identity for the Mellin transform on the line `Re s = c`**, the polarized form of
`MellinConvergent.integral_norm_sq_mul_rpow_eq`: for `f` and `g` whose Mellin transforms converge
absolutely at `c` and which are square integrable for `x ^ (2c - 1) dx` on `(0, ∞)`,
`∫₀^∞ x ^ (2c - 1) ⟪f(x), g(x)⟫ dx = (2π)⁻¹ ∫ ⟪mellin f (c + τ i), mellin g (c + τ i)⟫ dτ`. -/
theorem integral_rpow_smul_inner_eq (hf : MellinConvergent f c)
    (hf₂ : MemLp f 2 (mellinL2Measure c)) (hg : MellinConvergent g c)
    (hg₂ : MemLp g 2 (mellinL2Measure c)) :
    ∫ x in Ioi 0, x ^ (2 * c - 1) • ⟪f x, g x⟫_ℂ =
      (2 * π : ℂ)⁻¹ * ∫ τ : ℝ, ⟪mellin f (c + τ * I), mellin g (c + τ * I)⟫_ℂ := by
  have hP {h : ℝ → E} (hh : MellinConvergent h c) (hh₂ : MemLp h 2 (mellinL2Measure c)) :
      ∫ x, ‖h x‖ ^ 2 ∂mellinL2Measure c =
        (2 * π)⁻¹ * ∫ τ : ℝ, ‖mellin h (c + τ * I)‖ ^ 2 := by
    rw [integral_mellinL2Measure, ← (hh.integral_norm_sq_mul_rpow_eq hh₂).2]
    simp only [smul_eq_mul, mul_comm]
  have hline {h : ℝ → E} (hh : MellinConvergent h c) (τ : ℝ) : MellinConvergent h (c + τ * I) :=
    hh.of_re_mem_Icc hh (by simp)
  have hI := hg.const_smul (RCLike.I : ℂ)
  have hI₂ := hg₂.const_smul (RCLike.I : ℂ)
  have hmI (τ : ℝ) : mellin (fun x => (RCLike.I : ℂ) • g x) (c + τ * I) =
      (RCLike.I : ℂ) • mellin g (c + τ * I) :=
    mellin_const_smul g _ _
  have hm := (hf.integral_norm_sq_mul_rpow_eq hf₂).1
  have hn := (hg.integral_norm_sq_mul_rpow_eq hg₂).1
  rw [← integral_mellinL2Measure, hf₂.integral_inner_eq_sum_integral_norm_sq_div_four hg₂,
    hm.integral_inner_eq_sum_integral_norm_sq_div_four hn,
    hP (hasMellin_add hf hg).1 (hf₂.add hg₂), hP (hasMellin_sub hf hg).1 (hf₂.sub hg₂),
    hP (hasMellin_sub hf hI).1 (hf₂.sub hI₂), hP (hasMellin_add hf hI).1 (hf₂.add hI₂)]
  simp only [(hasMellin_add (hline hf _) (hline hg _)).2,
    (hasMellin_sub (hline hf _) (hline hg _)).2, (hasMellin_add (hline hf _) (hline hI _)).2,
    (hasMellin_sub (hline hf _) (hline hI _)).2, hmI, RCLike.ofReal_eq_complex_ofReal]
  push_cast
  ring

end MellinConvergent
