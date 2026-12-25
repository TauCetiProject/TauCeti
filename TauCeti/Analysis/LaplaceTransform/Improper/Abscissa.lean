/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The abscissae of convergence of a Laplace integral

The abscissa of convergence `σ_c(f)` of the Laplace integral `∫₀^∞ e^{-st} f(t) dt` is the infimum
of the real points at which the integral converges as an improper integral, and the abscissa of
absolute convergence `σ_a(f)` is the infimum of the real points at which it converges absolutely.
Both are elements of `EReal`: the value `⊤` means convergence at no real point, and `⊥` means
convergence at every real point.

The integral converges for `Re s > σ_c(f)` and diverges for `Re s < σ_c(f)`; the same holds for
absolute convergence and `σ_a(f)`. On the line `Re s = σ_c(f)` both can occur. In general
`σ_c(f) ≤ σ_a(f)`, with equality for a nonnegative function.

## Main definitions

* `TauCeti.laplaceAbscissaOfConv f`: the abscissa of convergence `σ_c(f)`.
* `TauCeti.laplaceAbscissaOfAbsConv f`: the abscissa of absolute convergence `σ_a(f)`.

## Main results

* `TauCeti.improperLaplaceConvergent_of_laplaceAbscissaOfConv_lt`,
  `TauCeti.not_improperLaplaceConvergent_of_lt_laplaceAbscissaOfConv`: the half-plane of
  convergence.
* `TauCeti.integrableOn_of_laplaceAbscissaOfAbsConv_lt`,
  `TauCeti.not_integrableOn_of_lt_laplaceAbscissaOfAbsConv`: the half-plane of absolute convergence.
* `TauCeti.laplaceAbscissaOfConv_le_laplaceAbscissaOfAbsConv`: `σ_c(f) ≤ σ_a(f)`.
* `TauCeti.laplaceAbscissaOfConv_eq_laplaceAbscissaOfAbsConv_of_nonneg`: equality for a function
  that is nonnegative almost everywhere on `(0, ∞)`.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), §3, Theorems 3.1–3.5, pp. 13–18.
* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser (2011), §1.4, pp. 27–29.
* Adapted from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Laplace/Basic/Abscissa.lean`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {s : ℂ} {a : EReal}

/-! ### The abscissa of convergence -/

section Conv

/-- The abscissa of convergence `σ_c(f) ∈ [-∞, ∞]` of the Laplace integral of `f`: the infimum of
the real `x` at which the improper integral converges. It is `⊤` when the integral converges at no
real point and `⊥` when it converges at every real point. -/
def laplaceAbscissaOfConv [CompleteSpace E] (f : ℝ → E) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | ImproperLaplaceConvergent f x})

variable [CompleteSpace E]

/-- The defining formula of `TauCeti.laplaceAbscissaOfConv`. -/
theorem laplaceAbscissaOfConv_def (f : ℝ → E) :
    laplaceAbscissaOfConv f = sInf (Real.toEReal '' {x : ℝ | ImproperLaplaceConvergent f x}) :=
  (rfl)

/-- `σ_c(f) < a` exactly when the Laplace integral converges at some real `x < a`. -/
theorem laplaceAbscissaOfConv_lt_iff :
    laplaceAbscissaOfConv f < a ↔ ∃ x : ℝ, ImproperLaplaceConvergent f x ∧ (x : EReal) < a := by
  rw [laplaceAbscissaOfConv, sInf_lt_iff, exists_mem_image]
  rfl

/-- `a ≤ σ_c(f)` exactly when `a ≤ x` for every real `x` at which the Laplace integral
converges. -/
theorem le_laplaceAbscissaOfConv_iff :
    a ≤ laplaceAbscissaOfConv f ↔ ∀ x : ℝ, ImproperLaplaceConvergent f x → a ≤ x := by
  rw [laplaceAbscissaOfConv, le_sInf_iff, forall_mem_image]
  rfl

/-- **The half-plane of convergence**: the improper Laplace integral converges for
`Re s > σ_c(f)`. -/
theorem improperLaplaceConvergent_of_laplaceAbscissaOfConv_lt
    (h : laplaceAbscissaOfConv f < (s.re : EReal)) : ImproperLaplaceConvergent f s := by
  obtain ⟨x, hx, hxs⟩ := laplaceAbscissaOfConv_lt_iff.mp h
  exact hx.of_re_lt (by simpa using hxs)

/-- If the improper Laplace integral converges at `s`, then `σ_c(f) ≤ Re s`. -/
theorem ImproperLaplaceConvergent.laplaceAbscissaOfConv_le (h : ImproperLaplaceConvergent f s) :
    laplaceAbscissaOfConv f ≤ (s.re : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.mp fun x hx ↦ sInf_le (mem_image_of_mem _ ?_)
  exact h.of_re_lt (by simpa using hx)

/-- **The half-plane of convergence**: the improper Laplace integral diverges for
`Re s < σ_c(f)`. -/
theorem not_improperLaplaceConvergent_of_lt_laplaceAbscissaOfConv
    (h : (s.re : EReal) < laplaceAbscissaOfConv f) : ¬ ImproperLaplaceConvergent f s :=
  fun hs ↦ hs.laplaceAbscissaOfConv_le.not_gt h

end Conv

/-! ### The abscissa of absolute convergence -/

/-- The abscissa of absolute convergence `σ_a(f) ∈ [-∞, ∞]` of the Laplace integral of `f`: the
infimum of the real `x` at which `t ↦ e^{-xt} f(t)` is integrable on `(0, ∞)`. It is `⊤` when there
is no such `x` and `⊥` when every real `x` is one. -/
def laplaceAbscissaOfAbsConv (f : ℝ → E) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | IntegrableOn (fun t : ℝ ↦ cexp (-(x : ℂ) * t) • f t) (Ioi 0)})

/-- The defining formula of `TauCeti.laplaceAbscissaOfAbsConv`. -/
theorem laplaceAbscissaOfAbsConv_def (f : ℝ → E) :
    laplaceAbscissaOfAbsConv f = sInf (Real.toEReal ''
      {x : ℝ | IntegrableOn (fun t : ℝ ↦ cexp (-(x : ℂ) * t) • f t) (Ioi 0)}) :=
  (rfl)

/-- `σ_a(f) < a` exactly when the Laplace integral converges absolutely at some real `x < a`. -/
theorem laplaceAbscissaOfAbsConv_lt_iff :
    laplaceAbscissaOfAbsConv f < a ↔
      ∃ x : ℝ, IntegrableOn (fun t : ℝ ↦ cexp (-(x : ℂ) * t) • f t) (Ioi 0) ∧ (x : EReal) < a := by
  rw [laplaceAbscissaOfAbsConv, sInf_lt_iff, exists_mem_image]
  rfl

/-- `a ≤ σ_a(f)` exactly when `a ≤ x` for every real `x` at which the Laplace integral converges
absolutely. -/
theorem le_laplaceAbscissaOfAbsConv_iff :
    a ≤ laplaceAbscissaOfAbsConv f ↔
      ∀ x : ℝ, IntegrableOn (fun t : ℝ ↦ cexp (-(x : ℂ) * t) • f t) (Ioi 0) → a ≤ x := by
  rw [laplaceAbscissaOfAbsConv, le_sInf_iff, forall_mem_image]
  rfl

/-- **The half-plane of absolute convergence**: the Laplace integral converges absolutely for
`Re s > σ_a(f)`. -/
theorem integrableOn_of_laplaceAbscissaOfAbsConv_lt
    (h : laplaceAbscissaOfAbsConv f < (s.re : EReal)) :
    IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • f t) (Ioi 0) := by
  obtain ⟨x, hx, hxs⟩ := laplaceAbscissaOfAbsConv_lt_iff.mp h
  exact hx.hasLaplace.integrableOn_of_re_le (by simpa using (EReal.coe_lt_coe_iff.mp hxs).le)

/-- If the Laplace integral converges absolutely at `s`, then `σ_a(f) ≤ Re s`. -/
theorem _root_.MeasureTheory.IntegrableOn.laplaceAbscissaOfAbsConv_le
    (h : IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • f t) (Ioi 0)) :
    laplaceAbscissaOfAbsConv f ≤ (s.re : EReal) :=
  sInf_le (mem_image_of_mem _ (h.hasLaplace.integrableOn_of_re_le (s := (s.re : ℂ)) (by simp)))

/-- **The half-plane of absolute convergence**: the Laplace integral does not converge absolutely
for `Re s < σ_a(f)`. -/
theorem not_integrableOn_of_lt_laplaceAbscissaOfAbsConv
    (h : (s.re : EReal) < laplaceAbscissaOfAbsConv f) :
    ¬ IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • f t) (Ioi 0) :=
  fun hs ↦ hs.laplaceAbscissaOfAbsConv_le.not_gt h

/-! ### Comparison of the abscissae -/

/-- **Comparison of the abscissae**: `σ_c(f) ≤ σ_a(f)`. -/
theorem laplaceAbscissaOfConv_le_laplaceAbscissaOfAbsConv [CompleteSpace E] (f : ℝ → E) :
    laplaceAbscissaOfConv f ≤ laplaceAbscissaOfAbsConv f :=
  le_laplaceAbscissaOfAbsConv_iff.mpr fun _ hx ↦ by
    simpa using hx.hasLaplace.hasImproperLaplace.improperLaplaceConvergent.laplaceAbscissaOfConv_le

/-- For a real function that is nonnegative almost everywhere on `(0, ∞)`, convergence of the
improper Laplace integral at a real point is absolute convergence. -/
theorem ImproperLaplaceConvergent.integrableOn_of_nonneg {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) {x : ℝ}
    (h : ImproperLaplaceConvergent (fun t : ℝ ↦ (f t : ℂ)) x) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(x : ℂ) * t) • (f t : ℂ)) (Ioi 0) := by
  obtain ⟨F, hF⟩ := improperLaplaceConvergent_iff.mp h
  have hreal (t : ℝ) : cexp (-(x : ℂ) * t) • (f t : ℂ) = ((Real.exp (-x * t) * f t : ℝ) : ℂ) := by
    simp
  have hloc := hF.locallyIntegrableOn.continuousOn_smul isClosed_Ici.isLocallyClosed
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ cexp (-(x : ℂ) * t)) (Ici 0))
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto ‖F‖ 0
    (fun T ↦ hloc.integrableOn_Ioc_of_Ici T) tendsto_id (hF.tendsto.norm.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ Real.exp (-x * t) * f t :=
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hf).mono fun t ht ↦
      mul_nonneg (Real.exp_nonneg _) ht
  simp only [hreal, intervalIntegral.integral_ofReal, norm_real]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    Real.norm_of_nonneg (integral_nonneg_of_ae hnonneg)]
  exact integral_congr_ae (hnonneg.mono fun t ht ↦ (Real.norm_of_nonneg ht).symm)

/-- **Comparison of the abscissae**: `σ_c(f) = σ_a(f)` for a real function that is nonnegative
almost everywhere on `(0, ∞)`. -/
theorem laplaceAbscissaOfConv_eq_laplaceAbscissaOfAbsConv_of_nonneg {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    laplaceAbscissaOfConv (fun t : ℝ ↦ (f t : ℂ)) =
      laplaceAbscissaOfAbsConv (fun t : ℝ ↦ (f t : ℂ)) :=
  (laplaceAbscissaOfConv_le_laplaceAbscissaOfAbsConv _).antisymm <|
    le_laplaceAbscissaOfConv_iff.mpr fun _ hx ↦ by
      simpa using (hx.integrableOn_of_nonneg hf).laplaceAbscissaOfAbsConv_le

end TauCeti
