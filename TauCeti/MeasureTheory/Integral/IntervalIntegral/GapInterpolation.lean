/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.GapInterpolation
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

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
    simpa only [S, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_insert] using
      hd x hx (hsites x hx h)
  obtain ⟨t, ht, hdiff⟩ := hS.exists_countable_differentiableAt_gapInterpolate ha hb hD
  have heq : deriv (S.gapInterpolate f) =ᵐ[volume.restrict s] d := by
    rw [EventuallyEq, ae_restrict_iff' hs.measurableSet]
    filter_upwards [ht.ae_notMem volume, Ioo_ae_eq_Icc (a := a) (b := b)] with x hxt hi hxs
    exact (hdiff x ⟨hi.mpr (hsub hxs), hxt⟩).2 (mem_insert_of_mem _ (mem_insert_of_mem _ hxs))
  have he := (hf.gapInterpolate hS ha hb).norm_sub_sub_setIntegral_deriv_le hab ht
    (fun x hx ↦ (hdiff x hx).1) hs.measurableSet hsub
  rwa [gapInterpolate_of_mem ha, gapInterpolate_of_mem hb, integral_congr_ae heq] at he

end LipschitzOnWith
