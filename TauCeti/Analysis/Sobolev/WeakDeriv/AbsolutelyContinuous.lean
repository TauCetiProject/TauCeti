/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Weak derivatives of absolutely continuous curves

An interval integrable almost-everywhere derivative of an absolutely continuous curve in a real
Banach space is its weak derivative on the open interval
(`AbsolutelyContinuousOnInterval.hasWeakLineDerivOn_of_ae_hasDerivAt`). In a finite-dimensional
space the classical derivative always qualifies
(`AbsolutelyContinuousOnInterval.hasWeakLineDerivOn`), and so it does in a space with the
Radon–Nikodým property, see
`AbsolutelyContinuousOnInterval.hasWeakLineDerivOn_of_hasRNP`. Together with the
continuous-representative theorem, this gives the one-dimensional identification of weakly
differentiable functions with absolutely continuous representatives.

Testing this weak derivative against the restriction of a function `φ` on a real normed space `E`
to a line `t ↦ x + t • v` gives the integration by parts formula along the line,
`∫ ∂ᵥφ (x + t • v) • u (x + t • v) dt = -∫ φ (x + t • v) • ∂ᵥu (x + t • v) dt`, whenever the
restriction of `u` to the line is absolutely continuous on an interval containing the support of
the restriction of `φ`. Integrated over a family of parallel lines, this is how maps that are
absolutely continuous on lines are shown to be weakly differentiable.

The proof uses the fundamental theorem of calculus for absolutely continuous curves with an
interval integrable derivative in
`TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun` and the existing
weak derivative of an integral primitive.

## References

* G. Leoni, *A First Course in Sobolev Spaces*, Theorem 7.13.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace AbsolutelyContinuousOnInterval

section Banach

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ}
  {f V : ℝ → F}

/-- An interval integrable almost-everywhere derivative `V` of an absolutely continuous curve in a
real Banach space is its weak derivative on the open interval. -/
theorem hasWeakLineDerivOn_of_ae_hasDerivAt (hf : AbsolutelyContinuousOnInterval f a b)
    (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (V t) t) (hVi : IntervalIntegrable V volume a b) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f V 1 := by
  rcases le_or_gt b a with hba | hab
  · have h0 : volume.restrict (Ioo a b) = 0 := by simp [Ioo_eq_empty_of_le hba]
    exact (TauCeti.hasWeakLineDerivOn_zero.congr_ae (by simp [h0, EventuallyEq])).congr_ae_deriv
      (by simp [h0, EventuallyEq])
  have h := (TauCeti.hasWeakLineDerivOn_const
    (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1) (f a)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hVi))
  refine (h.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
  apply (ae_restrict_iff' measurableSet_Ioo).2
  exact Eventually.of_forall fun t ht ↦ by
    have hsub : uIcc a t ⊆ uIcc a b :=
      uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self ht))
    have hsub' : uIoc a t ⊆ uIoc a b := by
      rw [uIoc_of_le ht.1.le, uIoc_of_le hab.le]
      exact Ioc_subset_Ioc_right ht.2.le
    have hVt : ∀ᵐ s, s ∈ uIoc a t → HasDerivAt f (V s) s := by
      filter_upwards [hV] with s hs hmem using hs (hsub' hmem)
    simp only [Pi.add_apply]
    rw [(hf.mono hsub).integral_eq_sub_of_ae_hasDerivAt_of_intervalIntegrable hVt
      (hVi.mono_set hsub)]
    exact add_sub_cancel _ _

end Banach

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {a b : ℝ} {f : ℝ → F}

/-- The classical derivative of an absolutely continuous finite-dimensional curve is its
weak derivative on the open interval. No integrability hypothesis beyond absolute continuity
is needed. -/
theorem hasWeakLineDerivOn (hf : AbsolutelyContinuousOnInterval f a b) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f (deriv f) 1 := by
  refine hf.hasWeakLineDerivOn_of_ae_hasDerivAt ?_ hf.intervalIntegrable_deriv_of_finiteDimensional
  filter_upwards [hf.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt

/-- **Integration by parts along a line.** Let `u : E → F` and `φ : E → ℝ`. If the restriction
`t ↦ u (x + t • v)` of `u` to the line through `x` in the direction `v` is absolutely continuous on
`[a, b]`, and the restriction `t ↦ φ (x + t • v)` of `φ` is smooth with support in `(a, b)`, then
`∫ ∂ᵥφ (x + t • v) • u (x + t • v) dt = -∫ φ (x + t • v) • ∂ᵥu (x + t • v) dt`, where
`∂ᵥ = lineDeriv ℝ · · v` is the derivative along `v`. -/
theorem integral_lineDeriv_smul_eq_neg_integral_smul_lineDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → F} {φ : E → ℝ} {x v : E}
    (hu : AbsolutelyContinuousOnInterval (fun t ↦ u (x + t • v)) a b)
    (hφ : ContDiff ℝ ∞ fun t : ℝ ↦ φ (x + t • v))
    (hφs : tsupport (fun t : ℝ ↦ φ (x + t • v)) ⊆ Ioo a b) :
    ∫ t : ℝ, lineDeriv ℝ φ (x + t • v) v • u (x + t • v) =
      -∫ t : ℝ, φ (x + t • v) • lineDeriv ℝ u (x + t • v) v := by
  have hφ' (t : ℝ) : lineDeriv ℝ φ (x + t • v) v = lineDeriv ℝ (fun t ↦ φ (x + t • v)) t 1 := by
    simp only [lineDeriv, smul_eq_mul, mul_one, add_smul, add_assoc]
  have hu' (t : ℝ) : lineDeriv ℝ u (x + t • v) v = deriv (fun t ↦ u (x + t • v)) t := by
    have : (fun s : ℝ ↦ u (x + t • v + s • v)) = fun s ↦ u (x + (s + t) • v) := by
      funext s
      rw [add_smul, add_comm (s • v), add_assoc]
    rw [lineDeriv, this, deriv_comp_add_const (fun s ↦ u (x + s • v)), zero_add]
  have hφc : HasCompactSupport fun t : ℝ ↦ φ (x + t • v) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hφs.trans Ioo_subset_Icc_self)
  simp only [hφ', hu']
  exact hu.hasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul ⟨_, hφ, hφc, hφs⟩

end AbsolutelyContinuousOnInterval
