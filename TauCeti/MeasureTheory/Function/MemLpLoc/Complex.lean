/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.MeasureTheory.Function.MemLpLoc.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Function.MemLpLoc.NormInv

/-!
# Planar inverse-norm local `Lᵖ` criteria

On the complex plane `ℂ`, the two components `z ↦ z.re / ‖z‖ ^ 2` and `z ↦ z.im / ‖z‖ ^ 2` of
the gradient of `log ‖z‖` lie in `TauCeti.MemLpLoc p U` on any neighbourhood `U` of the origin if
and only if `p < 2` (`TauCeti.memLpLoc_re_div_and_im_div_iff`).
-/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {p : ℝ≥0∞} {U : Set ℂ}

/-- **The components of the gradient of `log ‖z‖` are locally `Lᵖ` near the origin exactly for
`p < 2`.** These are `Re z / ‖z‖²` and `Im z / ‖z‖²`, the divergence-form data of `log ‖z‖`. -/
theorem memLpLoc_re_div_and_im_div_iff (hU : U ∈ 𝓝 0) :
    (MemLpLoc p U (fun z : ℂ => z.re / ‖z‖ ^ 2) ∧ MemLpLoc p U fun z : ℂ => z.im / ‖z‖ ^ 2) ↔
      p < 2 := by
  let f : ℂ → ℂ := fun z => starRingEnd ℂ (z⁻¹)
  have hcoord :
      (MemLpLoc p U (fun z : ℂ => z.re / ‖z‖ ^ 2) ∧ MemLpLoc p U fun z : ℂ => z.im / ‖z‖ ^ 2) ↔
        MemLpLoc p U f := by
    have h0 : (fun z : ℂ => Complex.basisOneI.repr (f z) 0) = fun z : ℂ => z.re / ‖z‖ ^ 2 := by
      ext z
      simp [f, Complex.coe_basisOneI_repr, Complex.inv_re, Complex.normSq_eq_norm_sq]
    have h1 : (fun z : ℂ => Complex.basisOneI.repr (f z) 1) = fun z : ℂ => z.im / ‖z‖ ^ 2 := by
      ext z
      simp [f, Complex.coe_basisOneI_repr, Complex.inv_im, Complex.normSq_eq_norm_sq]
    simp only [Complex.basisOneI.memLpLoc_iff, Fin.forall_fin_two, h0, h1]
  rw [hcoord]
  have hnorm : MemLpLoc p U (fun z : ℂ => ‖z‖⁻¹) ↔ p < 2 := by
    simpa [Complex.finrank_real_complex] using memLpLoc_norm_inv_iff_lt_finrank (p := p) hU
  rw [← hnorm]
  refine ⟨fun hf => ?_, fun hn => ?_⟩
  · simpa only [f, Complex.norm_conj, norm_inv] using hf.norm
  · exact hn.of_le (by fun_prop : Measurable f).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun z => by simp [f])

end TauCeti
