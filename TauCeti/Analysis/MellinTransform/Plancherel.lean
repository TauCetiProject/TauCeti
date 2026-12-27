/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Mellin energy on the critical line

The measure `dt` on the positive half-line corresponds under the Mellin transform to
`dv / (2π)` on `s = 1/2 + iv`. In logarithmic coordinates this follows from Mathlib's
`mellin_eq_fourier` and the `L¹ ∩ L²` Plancherel identity
`MeasureTheory.Integrable.integral_norm_fourier_sq_eq` in `TauCeti.Analysis.Fourier.LpSpace`.
For a function continuous on `(0, ∞)` with compact support there,
`ContinuousOn.integrable_and_integral_norm_mellin_one_half_add_mul_I_sq` gives integrability of
the squared norm on the critical line and the identity with the energy over all of `ℝ`.
-/

public section

open MeasureTheory Set
open scoped FourierTransform Real

namespace MeasureTheory.MemLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f : ℝ → E}

private theorem mellin_plancherel (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hm : MellinConvergent f (1 / 2)) :
    MemLp (fun v : ℝ ↦ mellin f (1 / 2 + v * Complex.I)) 2 ∧
    (∫ v : ℝ, ‖mellin f (1 / 2 + v * Complex.I)‖ ^ 2) =
      2 * π * ∫ t in Ioi 0, ‖f t‖ ^ 2 := by
  let F (u : ℝ) := Real.exp (-(1 / 2) * u) • f (Real.exp (-u))
  have hF : Integrable F := by
    apply (TauCeti.mellinConvergent_ofReal_iff_integrable_exp_smul f (1 / 2)).mp
    push_cast
    exact hm
  have hsq (u : ℝ) :
      ‖Real.exp (-(1 / 2) * u) • f (Real.exp (-u))‖ ^ 2 =
        Real.exp (-u) • ‖f (Real.exp (-u))‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq, ← Real.exp_add,
      smul_eq_mul]
    ring_nf
  have hF₂ : MemLp F 2 := by
    rw [memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable]
    simp_rw [F, hsq]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      ((integrable_comp_exp (fun t ↦ ‖f t‖ ^ 2)).mpr hf.norm.integrable_sq)
  have heq (v : ℝ) : mellin f (1 / 2 + v * Complex.I) = 𝓕 F (v / (2 * π)) := by
    rw [mellin_eq_fourier]
    norm_num [F, Complex.div_ofNat_re, Complex.div_ofNat_im]
  simp_rw [heq]
  constructor
  · have hcont : Continuous fun v : ℝ ↦ 𝓕 F (v / (2 * π)) :=
      hF.continuous_fourier.comp (by fun_prop)
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    exact (hF.memLp_fourier_two hF₂).norm.integrable_sq.comp_div (by positivity)
  have hscale : (∫ v : ℝ, ‖𝓕 F (v / (2 * π))‖ ^ 2) = 2 * π * ∫ v, ‖𝓕 F v‖ ^ 2 := by
    rw [Measure.integral_comp_div (fun v ↦ ‖𝓕 F v‖ ^ 2), abs_of_pos (by positivity), smul_eq_mul]
  rw [hscale, hF.integral_norm_fourier_sq_eq hF₂]
  simp_rw [F, hsq]
  rw [integral_neg_eq_self (fun u ↦ Real.exp u • ‖f (Real.exp u)‖ ^ 2),
    integral_comp_exp (fun t ↦ ‖f t‖ ^ 2)]

/-- An absolutely convergent Mellin transform at `1/2` of a square-integrable function
on the positive half-line is square integrable along the critical line. -/
theorem memLp_mellin_one_half_add_mul_I (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hm : MellinConvergent f (1 / 2)) :
    MemLp (fun v : ℝ ↦ mellin f (1 / 2 + v * Complex.I)) 2 :=
  (hf.mellin_plancherel hm).1

/-- **Mellin Plancherel identity.** For a square-integrable function on the positive
half-line with absolutely convergent Mellin transform at `1/2`, the integral of the
squared norm along `Re s = 1/2` is `2π` times the original squared norm. -/
theorem integral_norm_mellin_one_half_add_mul_I_sq (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hm : MellinConvergent f (1 / 2)) :
    ∫ v : ℝ, ‖mellin f (1 / 2 + v * Complex.I)‖ ^ 2 =
      2 * π * ∫ t in Ioi 0, ‖f t‖ ^ 2 :=
  (hf.mellin_plancherel hm).2

/-- If `f` is continuous on `(0, ∞)` and its closed support is a compact subset of `(0, ∞)`, then
`‖𝓜f(1/2 + iv)‖²` is integrable over `v ∈ ℝ`, with integral `2π ∫ ‖f‖²` over all of `ℝ`. -/
theorem _root_.ContinuousOn.integrable_and_integral_norm_mellin_one_half_add_mul_I_sq
    (hf : ContinuousOn f (Ioi 0)) (hc : IsCompact (tsupport f ∩ Ioi 0)) (hs : tsupport f ⊆ Ioi 0) :
    Integrable (fun v : ℝ ↦ ‖mellin f (1 / 2 + v * Complex.I)‖ ^ 2) ∧
      ∫ v : ℝ, ‖mellin f (1 / 2 + v * Complex.I)‖ ^ 2 = 2 * π * ∫ t, ‖f t‖ ^ 2 := by
  have hm := (hf.locallyIntegrableOn measurableSet_Ioi)
    |>.mellinConvergent_of_isCompact_tsupport_inter_Ioi hc (1 / 2)
  have h₂ : MemLp f 2 (volume.restrict (Ioi 0)) :=
    (hf.continuous_of_tsupport_subset isOpen_Ioi hs).memLp_of_hasCompactSupport
      (by rwa [inter_eq_self_of_subset_left hs] at hc)
  refine ⟨(h₂.memLp_mellin_one_half_add_mul_I hm).integrable_norm_pow two_ne_zero, ?_⟩
  rw [h₂.integral_norm_mellin_one_half_add_mul_I_sq hm,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport (mt (@hs t) ht)]]

end MeasureTheory.MemLp
