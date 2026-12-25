/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DeBranges.Kernel
public import TauCeti.Analysis.Fourier.PaleyWiener.Space
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.DeBranges.Boundary
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Multiplier
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.PaleyWiener
import TauCeti.Analysis.Fourier.PaleyWiener.Converse
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Paley–Wiener spaces as de Branges spaces

For `t ≥ 0`, the de Branges space of `E(z) = e^{-itz}` is the Paley–Wiener space `PW_t` with the
norm of `L²(ℝ)`, and its reproducing kernel is `sin(t(z - conj w)) / (π(z - conj w))`.

A function `F` in `PW_t` has `e^{itz} F ∈ H²(ℂ₊)`, and the same holds for its reflection. Conversely
the point bounds of the de Branges space, together with its invariance under real translations, give
`|F(z)| ≤ B e^{t|z|}`, and the Paley–Wiener theorem applies.

## Main results

* `TauCeti.memDeBranges_cexp_iff_mem_paleyWienerSpace`: the two spaces agree.
* `TauCeti.MemDeBranges.deBrangesNorm_cexp`: the de Branges norm is the `L²(ℝ)` norm.
* `TauCeti.deBrangesKernel_cexp`: the kernels agree.

More generally, if `H` is holomorphic without zeros in the upper half-plane and `H(z) / e^{-itz}`
and its inverse are bounded there, then the de Branges space of `H` is still `PW_t`
(`TauCeti.memDeBranges_iff_mem_paleyWienerSpace_of_norm_div_le`), with a norm equivalent to the
norm of `L²(ℝ)` (`TauCeti.MemDeBranges.toReal_eLpNorm_le_mul_deBrangesNorm`,
`TauCeti.deBrangesNorm_le_mul_toReal_eLpNorm`).

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968, §19.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {t : ℝ} {F : ℂ → ℂ}

/-- The exponential `e^{-itz}` is entire. -/
private theorem differentiable_cexp_neg_I_mul (t : ℝ) :
    Differentiable ℂ fun z : ℂ ↦ cexp (-I * t * z) := by
  fun_prop

namespace MemDeBranges

/-- The restriction to the real line of a function in the de Branges space of `e^{-itz}` is square
integrable. -/
theorem memLp_ofReal_of_cexp (hF : MemDeBranges (fun z ↦ cexp (-I * t * z)) F) :
    MemLp (fun x : ℝ ↦ F x) 2 := by
  refine (hF.memLp_div_ofReal (differentiable_cexp_neg_I_mul t)).congr_norm
    (hF.differentiable.continuous.comp continuous_ofReal).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [norm_div, norm_cexp_neg_I_mul, ofReal_im, mul_zero, Real.exp_zero, div_one]

/-- The de Branges norm for `e^{-itz}` is the `L²` norm on the real line. -/
theorem deBrangesNorm_cexp (hF : MemDeBranges (fun z ↦ cexp (-I * t * z)) F) :
    deBrangesNorm (fun z ↦ cexp (-I * t * z)) F =
      (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal := by
  rw [hF.deBrangesNorm_eq_eLpNorm (differentiable_cexp_neg_I_mul t),
    eLpNorm_congr_norm_ae
      (hF.memLp_div_ofReal (differentiable_cexp_neg_I_mul t)).aestronglyMeasurable
      hF.memLp_ofReal_of_cexp.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [norm_div, norm_cexp_neg_I_mul, ofReal_im, mul_zero, Real.exp_zero, div_one])]

/-- The de Branges space of `e^{-itz}` is invariant under real translations. -/
theorem comp_add_ofReal_of_cexp (hF : MemDeBranges (fun z ↦ cexp (-I * t * z)) F) (a : ℝ) :
    MemDeBranges (fun z ↦ cexp (-I * t * z)) fun z ↦ F (z + a) := by
  have hE (z : ℂ) : cexp (-I * t * (z + a)) = cexp (-I * t * a) * cexp (-I * t * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have key {G : ℂ → ℂ} (hG : MemUpperHalfPlaneHardy 2 fun z ↦ G z / cexp (-I * t * z)) :
      MemUpperHalfPlaneHardy 2 fun z ↦ G (z + a) / cexp (-I * t * z) := by
    refine ((hG.comp_add_ofReal a).const_smul (cexp (-I * t * a))).congr fun z _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, hE]
    field_simp
  refine memDeBranges_iff.2 ⟨hF.differentiable.comp (differentiable_id.add_const _),
    key hF.memUpperHalfPlaneHardy_div, ?_⟩
  simpa using key (G := fun z ↦ conj (F (conj z))) hF.memUpperHalfPlaneHardy_conj_div

/-- A function in the de Branges space of `e^{-itz}` is of exponential type at most `|t|`: it is
even bounded by a constant times `e^{|t||z|}`. -/
theorem exists_norm_le_mul_exp_of_cexp (hF : MemDeBranges (fun z ↦ cexp (-I * t * z)) F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖F z‖ ≤ B * Real.exp (|t| * ‖z‖) := by
  have hE0 (z : ℂ) : cexp (-I * t * z) ≠ 0 := exp_ne_zero _
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_apply_le_mul_deBrangesNorm
    (differentiable_cexp_neg_I_mul t) (fun z _ ↦ hE0 z) 1
  set N := deBrangesNorm (fun z ↦ cexp (-I * t * z)) F with hN
  have hN0 : 0 ≤ N := deBrangesNorm_nonneg _ _
  refine ⟨C * N + N, by positivity, fun z ↦ ?_⟩
  -- Off the strip `|Im z| < 1`, use the point bounds of the Hardy space.
  have hoff (y : ℝ) (hy : 1 ≤ y) (hyz : y ≤ ‖z‖)
      (h : ‖F z‖ ^ 2 ≤ Real.exp (t * y) ^ 2 * (N ^ 2 / (4 * π * y))) :
      ‖F z‖ ≤ N * Real.exp (|t| * ‖z‖) := by
    have hpi : 1 ≤ 4 * π * y := by nlinarith [Real.two_le_pi]
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc ‖F z‖ ^ 2 ≤ Real.exp (t * y) ^ 2 * (N ^ 2 / (4 * π * y)) := h
      _ ≤ Real.exp (|t| * ‖z‖) ^ 2 * N ^ 2 := by
        have : t * y ≤ |t| * ‖z‖ := by
          gcongr
          exact le_abs_self t
        gcongr
        exact div_le_self (by positivity) hpi
      _ = (N * Real.exp (|t| * ‖z‖)) ^ 2 := by ring
  have hle : N * Real.exp (|t| * ‖z‖) ≤ (C * N + N) * Real.exp (|t| * ‖z‖) := by
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  rcases le_or_gt 1 z.im with h1 | h1
  · refine (hoff z.im h1 (im_le_norm z) ?_).trans hle
    simpa only [norm_cexp_neg_I_mul] using hF.norm_apply_sq_le (hE0 z) (by linarith)
  rcases le_or_gt z.im (-1) with h2 | h2
  · refine (hoff (-z.im) (by linarith) ((neg_le_abs _).trans (abs_im_le_norm z)) ?_).trans hle
    simpa only [norm_cexp_neg_I_mul, conj_im] using
      hF.norm_apply_sq_le_of_im_neg (differentiable_cexp_neg_I_mul t) (hE0 _) (by linarith)
  -- In the strip, translate `z` to the imaginary axis.
  have hs := hC _ (hF.comp_add_ofReal_of_cexp z.re) (z.im * I) (by
    simpa using abs_le.2 ⟨h2.le, h1.le⟩)
  have hnorm : deBrangesNorm (fun z ↦ cexp (-I * t * z)) (fun u ↦ F (u + z.re)) = N := by
    rw [hN, (hF.comp_add_ofReal_of_cexp z.re).deBrangesNorm_cexp, hF.deBrangesNorm_cexp]
    congr 1
    simpa using eLpNorm_comp_add_right (mu := volume) (p := 2) (fun x : ℝ ↦ F x) z.re
  rw [hnorm, add_comm, re_add_im] at hs
  calc ‖F z‖ ≤ C * N := hs
    _ ≤ (C * N + N) * 1 := by linarith
    _ ≤ (C * N + N) * Real.exp (|t| * ‖z‖) := by
      gcongr
      exact Real.one_le_exp (by positivity)

end MemDeBranges

/-- **The de Branges space of `e^{-itz}` is the Paley–Wiener space** `PW_t`. -/
theorem memDeBranges_cexp_iff_mem_paleyWienerSpace (ht : 0 ≤ t) :
    MemDeBranges (fun z ↦ cexp (-I * t * z)) F ↔ F ∈ paleyWienerSpace t ht := by
  constructor
  · intro hF
    obtain ⟨B, hB0, hB⟩ := hF.exists_norm_le_mul_exp_of_cexp
    rw [abs_of_nonneg ht] at hB
    refine (mem_paleyWienerSpace_iff ht).2 <| exists_paleyWienerFunction_of_exp_type ht
      hF.differentiable hF.memLp_ofReal_of_cexp fun ε hε ↦ ⟨B, fun z ↦ (hB z).trans ?_⟩
    gcongr
    linarith
  · intro hF
    have key {G : ℂ → ℂ} (hG : G ∈ paleyWienerSpace t ht) :
        MemUpperHalfPlaneHardy 2 fun z ↦ G z / cexp (-I * t * z) := by
      obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerSpace_iff ht).1 hG
      refine (memUpperHalfPlaneHardy_cexp_mul_paleyWienerFunction ht hφ).congr fun z _ ↦ ?_
      simp only [neg_mul, Complex.exp_neg, div_inv_eq_mul]
      exact mul_comm _ _
    exact memDeBranges_iff.2 ⟨differentiable_of_mem_paleyWienerSpace ht hF, key hF,
      key (conj_mem_paleyWienerSpace ht hF)⟩

/-- The de Branges kernel of `e^{-itz}` is the Paley–Wiener kernel
`sin(t(z - conj w)) / (π(z - conj w))`. -/
theorem deBrangesKernel_cexp (t : ℝ) (w z : ℂ) :
    deBrangesKernel (fun z ↦ cexp (-I * t * z)) w z = paleyWienerKernel t w z := by
  have h (u : ℂ) (hu : u ≠ conj w) :
      deBrangesKernel (fun z ↦ cexp (-I * t * z)) w u = paleyWienerKernel t w u := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h1 : u - conj w ≠ 0 := sub_ne_zero.2 hu
    have h2 : conj w - u ≠ 0 := sub_ne_zero.2 hu.symm
    -- The products of exponentials in the kernel are the exponentials in `sin (t (u - conj w))`.
    have hE : cexp (-I * t * u) * conj (cexp (-I * t * w)) = cexp (-(t * (u - conj w)) * I) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp only [map_neg, map_mul, conj_I, conj_ofReal]
      congr 1
      ring
    have hE' : conj (cexp (-I * t * conj u)) * cexp (-I * t * conj w) =
        cexp (t * (u - conj w) * I) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp only [map_neg, map_mul, conj_I, conj_ofReal, conj_conj]
      congr 1
      ring
    rw [deBrangesKernel_of_ne hu, paleyWienerKernel_eq t hu, Complex.sin, hE, hE',
      div_eq_div_iff (by simp [hπ, h2]) (mul_ne_zero hπ h1)]
    linear_combination (cexp (-(t * (u - conj w)) * I) - cexp (t * (u - conj w) * I)) *
      π * (u - conj w) * I_sq
  -- Both sides are continuous in `z`, so they also agree at `z = conj w`.
  have hc : Continuous (paleyWienerKernel t w) := by
    rw [funext (paleyWienerKernel_def t w)]
    exact (differentiable_paleyWienerFunction t _).continuous
  exact congrFun ((differentiable_deBrangesKernel
    (differentiable_cexp_neg_I_mul t) w).continuous.ext_on
      (dense_compl_singleton (conj w)) hc h) z

section Comparable

/-! ### Denominators comparable to `e^{-itz}` -/

variable {H : ℂ → ℂ}

/-- **De Branges spaces of denominators comparable to `e^{-itz}`.** If `H` is holomorphic and has
no zeros in the upper half-plane, and both `H(z) / e^{-itz}` and `e^{-itz} / H(z)` are bounded
there, then the de Branges space of `H` is the Paley–Wiener space `PW_t`. -/
theorem memDeBranges_iff_mem_paleyWienerSpace_of_norm_div_le (ht : 0 ≤ t)
    (hH : DifferentiableOn ℂ H upperHalfPlaneSet) (hH0 : ∀ z : ℂ, 0 < z.im → H z ≠ 0)
    {C C' : ℝ} (h₁ : ∀ z ∈ upperHalfPlaneSet, ‖H z / cexp (-I * t * z)‖ ≤ C)
    (h₂ : ∀ z ∈ upperHalfPlaneSet, ‖cexp (-I * t * z) / H z‖ ≤ C') :
    MemDeBranges H F ↔ F ∈ paleyWienerSpace t ht := by
  rw [← memDeBranges_cexp_iff_mem_paleyWienerSpace ht]
  exact ⟨fun hF ↦ hF.of_norm_div_le hH0
      (hH.div (differentiable_cexp_neg_I_mul t).differentiableOn fun _ _ ↦ exp_ne_zero _) h₁,
    fun hF ↦ hF.of_norm_div_le (fun _ _ ↦ exp_ne_zero _)
      ((differentiable_cexp_neg_I_mul t).differentiableOn.div hH hH0) h₂⟩

/-- If `H` is holomorphic and has no zeros in the upper half-plane, and `|H(z) / e^{-itz}| ≤ C`
there, then `‖F‖_{L²(ℝ)} ≤ C ‖F‖_H` for every function `F` in the de Branges space of `H`. -/
theorem MemDeBranges.toReal_eLpNorm_le_mul_deBrangesNorm (hF : MemDeBranges H F)
    (hH : DifferentiableOn ℂ H upperHalfPlaneSet) (hH0 : ∀ z : ℂ, 0 < z.im → H z ≠ 0) {C : ℝ}
    (h₁ : ∀ z ∈ upperHalfPlaneSet, ‖H z / cexp (-I * t * z)‖ ≤ C) :
    (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal ≤ C * deBrangesNorm H F := by
  have hd : DifferentiableOn ℂ (fun z ↦ H z / cexp (-I * t * z)) upperHalfPlaneSet :=
    hH.div (differentiable_cexp_neg_I_mul t).differentiableOn fun _ _ ↦ exp_ne_zero _
  rw [← (hF.of_norm_div_le hH0 hd h₁).deBrangesNorm_cexp]
  exact hF.deBrangesNorm_le_of_norm_div_le hH0 h₁

/-- If `|e^{-itz} / H(z)| ≤ C'` on the upper half-plane, then `‖F‖_H ≤ C' ‖F‖_{L²(ℝ)}` for every
`F ∈ PW_t`. -/
theorem deBrangesNorm_le_mul_toReal_eLpNorm (ht : 0 ≤ t) (hF : F ∈ paleyWienerSpace t ht) {C' : ℝ}
    (h₂ : ∀ z ∈ upperHalfPlaneSet, ‖cexp (-I * t * z) / H z‖ ≤ C') :
    deBrangesNorm H F ≤ C' * (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal := by
  have hF' := (memDeBranges_cexp_iff_mem_paleyWienerSpace ht).2 hF
  rw [← hF'.deBrangesNorm_cexp]
  exact hF'.deBrangesNorm_le_of_norm_div_le (fun _ _ ↦ exp_ne_zero _) h₂

end Comparable

end TauCeti
