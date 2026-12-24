/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.GapInterpolation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Integrating a derivative over a closed part of an interval

For data on a closed set and the two endpoints, the error in recovering the increment
from the derivative on the set is at most the Lipschitz constant times the missing length.
No bound on the derivative in the gaps is required. This is the nonempty slice estimate
in the proof of Looman–Menchoff by J. D. Gray and S. A. Morris, *When Is a Function That
Satisfies the Cauchy–Riemann Equations Analytic?*, Amer. Math. Monthly 85 (1978),
Appendix, Lemma 1, pp. 252–254.

The interpolant has a derivative except at countably many sites. Mathlib's
`MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le` therefore applies even for
Banach-valued data. We use `deriv` on the exceptional set as well, since changing its
values there leaves both integrals unchanged.
-/

public section

open Set MeasureTheory Filter Topology
open scoped NNReal

variable {a b : ℝ} {s : Set ℝ} {K : ℝ≥0}

namespace LipschitzOnWith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f d : ℝ → E}

/-- For a Lipschitz curve differentiable off a countable set, integrating its derivative
over a measurable subset recovers the increment up to the Lipschitz cost of the omission. -/
theorem norm_sub_sub_setIntegral_deriv_le (hf : LipschitzOnWith K f (Icc a b))
    (hab : a ≤ b) {t : Set ℝ} (ht : t.Countable)
    (hd : ∀ x ∈ Ioo a b \ t, DifferentiableAt ℝ f x)
    (hs : MeasurableSet s) (hsub : s ⊆ Icc a b) :
    ‖f b - f a - ∫ x in s, deriv f x‖ ≤ K * volume.real (Icc a b \ s) := by
  have hbound : ∀ᵐ x ∂volume.restrict (Icc a b), ‖deriv f x‖ ≤ K := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hf
  have hi := IntegrableOn.of_bound measure_Icc_lt_top
    (stronglyMeasurable_deriv f).aestronglyMeasurable K hbound
  have he := integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hab ht hf.continuousOn
    (fun x hx ↦ (hd x hx).hasDerivAt) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi)
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc] at he
  rw [← he, ← setIntegral_sdiff hs hi hsub]
  exact norm_setIntegral_le_of_norm_le_const_ae
    (measure_lt_top_mono sdiff_subset measure_Icc_lt_top)
    (hbound.filter_mono (ae_mono (Measure.restrict_mono_set _ sdiff_subset)))

/-- **Closed slice estimate.** Only the data and the two endpoints must be Lipschitz
together. The derivative on the slice can be specified relative to the slice itself.
The error is at most the Lipschitz constant times the length of the gaps. -/
theorem norm_sub_sub_setIntegral_le_of_isClosed
    (hf : LipschitzOnWith K f (insert a (insert b s)))
    (hs : IsClosed s) (hsub : s ⊆ Icc a b) (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, x ∈ s → HasDerivWithinAt f (d x) s x) :
    ‖f b - f a - ∫ x in s, d x‖ ≤ K * volume.real (Icc a b \ s) := by
  let S := insert a (insert b s)
  have hS : IsClosed S := (hs.insert b).insert a
  have ha : a ∈ S := mem_insert _ _
  have hb : b ∈ S := mem_insert_of_mem _ (mem_insert _ _)
  have hsites (x : ℝ) (hx : x ∈ Ioo a b) (h : x ∈ S) : x ∈ s := by
    simpa only [S, mem_insert_iff, hx.1.ne', hx.2.ne, false_or] using h
  have hD (x : ℝ) (hx : x ∈ Ioo a b) (h : x ∈ S) : HasDerivWithinAt f (d x) S x := by
    apply (hd x hx (hsites x hx h)).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds hx.1 hx.2)) self_mem_nhdsWithin) fun y hy ↦ hsites y hy.1 hy.2
  obtain ⟨t, ht, hdiff⟩ := hS.exists_countable_differentiableAt_gapInterpolate ha hb hD
  have heq : deriv (S.gapInterpolate f) =ᵐ[volume.restrict s] d := by
    rw [EventuallyEq, ae_restrict_iff' hs.measurableSet]
    filter_upwards [ht.ae_notMem volume, Ioo_ae_eq_Icc (a := a) (b := b)] with x hxt hi hxs
    exact (hdiff x ⟨hi.mpr (hsub hxs), hxt⟩).2 (mem_insert_of_mem _ (mem_insert_of_mem _ hxs))
  have he := (hf.gapInterpolate hS ha hb).norm_sub_sub_setIntegral_deriv_le hab ht
    (fun x hx ↦ (hdiff x hx).1) hs.measurableSet hsub
  rwa [gapInterpolate_of_mem ha, gapInterpolate_of_mem hb, integral_congr_ae heq] at he

end LipschitzOnWith
